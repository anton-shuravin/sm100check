// ============================================================================
// litmus_cutlass2974_tcgen05_fence.cu
//
// Target Architecture : NVIDIA Blackwell sm_100a (B200/GB200) or sm_103a (B300/GB300)
// Bug Class           : NVIDIA/CUTLASS #2098 / #2974 (Missing tcgen05 Thread-Sync Fence)
// Formal Trace        : traces/cutlass_2974_bug.trace vs traces/cutlass_2974_fixed.trace
// Lean 4 Theorem      : BlackwellSm100.cutlass_issue_2974_missing_tcgen05_thread_sync_fence
// Static Audit (CPU)  : bin/sm100check.exe --stages 2 --group 1 --tiles 1 traces/cutlass_2974_bug.trace
//
// HARDWARE EXECUTION DISCLOSURE:
//   READY-TO-RUN ON PHYSICAL NVIDIA BLACKWELL sm_100a / B200 HARDWARE.
//   NOT EXECUTED LOCALLY (this artifact was verified on a CPU-only host).
//
// Build & Run on physical Blackwell (CUDA 12.8+ / 13.x):
//   Buggy build (omits tcgen05.fence::after_thread_sync before tcgen05.ld):
//     nvcc -O3 -arch=sm_100a litmus_cutlass2974_tcgen05_fence.cu -o litmus_2974_bug
//     compute-sanitizer --tool racecheck ./litmus_2974_bug
//     compute-sanitizer --tool synccheck ./litmus_2974_bug
//
//   Repaired build (pairs tcgen05.fence::before_thread_sync & after_thread_sync):
//     nvcc -O3 -arch=sm_100a -DFIX_BUG litmus_cutlass2974_tcgen05_fence.cu -o litmus_2974_fixed
//     compute-sanitizer --tool racecheck ./litmus_2974_fixed
//     compute-sanitizer --tool synccheck ./litmus_2974_fixed
//
// Protocol Summary:
//   When one warp issues asynchronous `tcgen05.mma` and another epilogue warp
//   consumes the TMEM accumulator via `tcgen05.ld` across an `mbarrier` / CTA
//   synchronization point, PTX ISA 8.7+ requires BOTH
//   `tcgen05.fence::before_thread_sync` (prior to thread synchronization) and
//   `tcgen05.fence::after_thread_sync` (after thread synchronization, before
//   `tcgen05.ld`). Omitting either half violates TMEM ordering
//   (`FaultReason.missingTcgen05Fence`).
// ============================================================================

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>

namespace {

__device__ __forceinline__ uint32_t to_smem_u32(const void* ptr) {
    return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

__device__ __forceinline__ void mbar_init(uint64_t* bar, uint32_t count) {
    uint32_t addr = to_smem_u32(bar);
    asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;\n" :: "r"(addr), "r"(count) : "memory");
}

__device__ __forceinline__ void mbar_wait_parity(uint64_t* bar, uint32_t parity) {
    uint32_t addr = to_smem_u32(bar);
    asm volatile(
        "{\n"
        "  .reg .pred p;\n"
        "WAIT_LOOP_2974:\n"
        "  mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n"
        "  @!p bra WAIT_LOOP_2974;\n"
        "}\n"
        :: "r"(addr), "r"(parity) : "memory");
}

__device__ __forceinline__ uint64_t make_smem_desc(uint32_t smem_addr) {
    uint64_t start = static_cast<uint64_t>((smem_addr & 0x3FFFFu) >> 4);
    uint64_t lbo   = 1ull;
    uint64_t sbo   = 8ull;
    return start | (lbo << 16) | (sbo << 32) | (1ull << 46);
}

__device__ __forceinline__ uint32_t make_mma_idesc_f16() {
    return (1u << 4) | (8u << 17) | (4u << 24);
}

} // namespace

__global__ void litmus_cutlass2974_kernel(float* __restrict__ gmem_out) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 1000)
    __shared__ alignas(128) uint4 smem_a[256];
    __shared__ alignas(128) uint4 smem_b[256];
    __shared__ alignas(8) uint64_t bar_mma;
    __shared__ alignas(4) uint32_t tmem_base_smem;

    const uint32_t tid = threadIdx.x;
    const uint32_t warp_id = tid >> 5;

    smem_a[tid] = make_uint4(0x3C003C00u, 0x3C003C00u, 0x3C003C00u, 0x3C003C00u);
    smem_b[tid] = make_uint4(0x3C003C00u, 0x3C003C00u, 0x3C003C00u, 0x3C003C00u);
    if (tid == 0) {
        mbar_init(&bar_mma, 1);
    }
    asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
    __syncthreads();

    if (warp_id == 0) {
        uint32_t tmem_smem_ptr = to_smem_u32(&tmem_base_smem);
        asm volatile(
            "tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;\n"
            :: "r"(tmem_smem_ptr), "r"(64u) : "memory");
    }
    __syncthreads();
    const uint32_t tmem_addr = tmem_base_smem;

    // Warp 0 Lane 0 issues `tcgen05.mma` and commits onto `bar_mma`.
    if (tid == 0) {
        uint64_t desc_a = make_smem_desc(to_smem_u32(smem_a));
        uint64_t desc_b = make_smem_desc(to_smem_u32(smem_b));
        uint32_t idesc  = make_mma_idesc_f16();
        uint32_t bar_mma_addr = to_smem_u32(&bar_mma);
        asm volatile(
            "{\n"
            "  .reg .pred p;\n"
            "  setp.ne.b32 p, 0, 0;\n"
            "  tcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n"
            "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%4];\n"
            "}\n"
            :: "r"(tmem_addr), "l"(desc_a), "l"(desc_b), "r"(idesc), "r"(bar_mma_addr)
            : "memory");
    }

    // Half 1: Producer/sync side orders prior async tcgen05 operations before thread sync.
    asm volatile("tcgen05.fence::before_thread_sync;\n" ::: "memory");
    mbar_wait_parity(&bar_mma, 0);
    __syncthreads();

#ifdef FIX_BUG
    // REPAIRED (CUTLASS #2098 / #2974 fix): Consumer warp issues the matching
    // `tcgen05.fence::after_thread_sync` after barrier wait and before `tcgen05.ld`.
    asm volatile("tcgen05.fence::after_thread_sync;\n" ::: "memory");
#else
    // BUG (CUTLASS #2098 / #2974): Missing `tcgen05.fence::after_thread_sync`!
    // Epilogue warp immediately issues `tcgen05.ld` with `tcFenceAfterSync = false`.
#endif

    uint32_t acc_bits = 0;
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n"
                 : "=r"(acc_bits) : "r"(tmem_addr) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;\n" ::: "memory");
    gmem_out[tid] = __uint_as_float(acc_bits);

    __syncthreads();
    if (warp_id == 0) {
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;\n"
                     :: "r"(tmem_addr), "r"(64u) : "memory");
    }
#else
    (void)gmem_out;
#endif
}

int main() {
    float* d_out = nullptr;
    cudaMalloc(&d_out, 128 * sizeof(float));
    cudaMemset(d_out, 0, 128 * sizeof(float));

    litmus_cutlass2974_kernel<<<1, 128>>>(d_out);
    cudaError_t err = cudaDeviceSynchronize();
#ifdef FIX_BUG
    std::printf("[litmus_cutlass2974 FIXED] cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#else
    std::printf("[litmus_cutlass2974 BUG]   cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#endif
    cudaFree(d_out);
    return (err == cudaSuccess) ? 0 : 1;
}
