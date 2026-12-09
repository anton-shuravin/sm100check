// ============================================================================
// litmus_cutlass3948_cpasync_proxy.cu
//
// Target Architecture : NVIDIA Blackwell sm_100a (B200/GB200) or sm_103a (B300/GB300)
// Bug Class           : NVIDIA/CUTLASS #3948 (Generic-to-Async Forward Proxy Fence)
// Formal Trace        : traces/cutlass_3948_bug.trace vs traces/cutlass_3948_fixed.trace
// Lean 4 Theorem      : BlackwellSm100.cutlass_issue_3948_cpasync_missing_fwd_proxy_fence
// Static Audit (CPU)  : bin/sm100check.exe --stages 2 --group 1 --tiles 1 traces/cutlass_3948_bug.trace
//
// HARDWARE EXECUTION DISCLOSURE:
//   READY-TO-RUN ON PHYSICAL NVIDIA BLACKWELL sm_100a / B200 HARDWARE.
//   NOT EXECUTED LOCALLY (this artifact was verified on a CPU-only host).
//
// Build & Run on physical Blackwell (CUDA 12.8+ / 13.x):
//   Buggy build (omits fence.proxy.async.shared::cta):
//     nvcc -O3 -arch=sm_100a litmus_cutlass3948_cpasync_proxy.cu -o litmus_3948_bug
//     compute-sanitizer --tool racecheck ./litmus_3948_bug
//     compute-sanitizer --tool synccheck ./litmus_3948_bug
//
//   Repaired build (inserts fence.proxy.async.shared::cta after cp.async):
//     nvcc -O3 -arch=sm_100a -DFIX_BUG litmus_cutlass3948_cpasync_proxy.cu -o litmus_3948_fixed
//     compute-sanitizer --tool racecheck ./litmus_3948_fixed
//     compute-sanitizer --tool synccheck ./litmus_3948_fixed
//
// Protocol Summary:
//   Non-bulk `cp.async.ca.shared.global` writes shared memory through the
//   GENERIC proxy, whereas `tcgen05.mma` reads shared-memory descriptors
//   through the ASYNC proxy. Synchronizing via `mbarrier` alone orders thread
//   execution but does NOT establish generic-to-async proxy visibility without
//   an explicit `fence.proxy.async.shared::cta` prior to `tcgen05.mma`.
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

__device__ __forceinline__ void mbar_arrive(uint64_t* bar) {
    uint32_t addr = to_smem_u32(bar);
    asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];\n" :: "r"(addr) : "memory");
}

__device__ __forceinline__ void mbar_wait_parity(uint64_t* bar, uint32_t parity) {
    uint32_t addr = to_smem_u32(bar);
    asm volatile(
        "{\n"
        "  .reg .pred p;\n"
        "WAIT_LOOP_3948:\n"
        "  mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n"
        "  @!p bra WAIT_LOOP_3948;\n"
        "}\n"
        :: "r"(addr), "r"(parity) : "memory");
}

// Construct a minimal canonical 64-bit SMEM matrix descriptor (no-swizzle 128B layout).
__device__ __forceinline__ uint64_t make_smem_desc(uint32_t smem_addr) {
    uint64_t start = static_cast<uint64_t>((smem_addr & 0x3FFFFu) >> 4);
    uint64_t lbo   = 1ull; // 16-byte unit leading stride
    uint64_t sbo   = 8ull; // 128-byte stride between 16B rows
    return start | (lbo << 16) | (sbo << 32) | (1ull << 46);
}

// Minimal instruction descriptor for 64x64x16 FP16->FP32 tcgen05.mma.cta_group::1.kind::f16.
__device__ __forceinline__ uint32_t make_mma_idesc_f16() {
    // D=FP32 (1), A=FP16 (0), B=FP16 (0), N=64 (64>>3=8), M=64 (64>>4=4)
    return (1u << 4) | (8u << 17) | (4u << 24);
}

} // namespace

__global__ void litmus_cutlass3948_kernel(const uint4* __restrict__ gmem_a,
                                          const uint4* __restrict__ gmem_b,
                                          float* __restrict__ gmem_out) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 1000)
    __shared__ alignas(128) uint4 smem_a[256];
    __shared__ alignas(128) uint4 smem_b[256];
    __shared__ alignas(8) uint64_t bar_full;
    __shared__ alignas(8) uint64_t bar_mma;
    __shared__ alignas(4) uint32_t tmem_base_smem;

    const uint32_t tid = threadIdx.x;
    const uint32_t warp_id = tid >> 5;

    if (tid == 0) {
        mbar_init(&bar_full, 128);
        mbar_init(&bar_mma, 1);
    }
    __syncthreads();

    // Step 1: Allocate TMEM columns (warp-collective in Warp 0).
    if (warp_id == 0) {
        uint32_t tmem_smem_ptr = to_smem_u32(&tmem_base_smem);
        asm volatile(
            "tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;\n"
            :: "r"(tmem_smem_ptr), "r"(64u) : "memory");
    }
    __syncthreads();
    const uint32_t tmem_addr = tmem_base_smem;

    // Step 2: Populate SMEM using non-bulk `cp.async.ca` (GENERIC proxy write).
    uint32_t dst_a = to_smem_u32(&smem_a[tid]);
    uint32_t dst_b = to_smem_u32(&smem_b[tid]);
    asm volatile("cp.async.ca.shared.global [%0], [%1], 16;\n" :: "r"(dst_a), "l"(gmem_a + tid) : "memory");
    asm volatile("cp.async.ca.shared.global [%0], [%1], 16;\n" :: "r"(dst_b), "l"(gmem_b + tid) : "memory");
    asm volatile("cp.async.commit_group;\n" ::: "memory");
    asm volatile("cp.async.wait_group 0;\n" ::: "memory");

#ifdef FIX_BUG
    // REPAIRED (CUTLASS #3948 fix): Establish generic-proxy -> async-proxy visibility
    // before signaling `bar_full` and issuing `tcgen05.mma`.
    asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
#else
    // BUG (CUTLASS #3948): Missing `fence.proxy.async.shared::cta`!
    // Slot proxy state remains `genericDirty` even after `bar_full` flips.
#endif

    mbar_arrive(&bar_full);
    mbar_wait_parity(&bar_full, 0);

    // Step 3: Single-thread issue of `tcgen05.mma` (ASYNC proxy read of SMEM).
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

    // Step 4: Paired tcgen05 fences around thread synchronization before `tcgen05.ld`.
    asm volatile("tcgen05.fence::before_thread_sync;\n" ::: "memory");
    mbar_wait_parity(&bar_mma, 0);
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;\n" ::: "memory");

    // Step 5: Load accumulator slice from TMEM -> registers and wait for completion.
    uint32_t acc_bits = 0;
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n"
                 : "=r"(acc_bits) : "r"(tmem_addr) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;\n" ::: "memory");
    gmem_out[tid] = __uint_as_float(acc_bits);

    // Step 6: Clean TMEM deallocation after `tcgen05.wait::ld`.
    __syncthreads();
    if (warp_id == 0) {
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;\n"
                     :: "r"(tmem_addr), "r"(64u) : "memory");
    }
#else
    (void)gmem_a;
    (void)gmem_b;
    (void)gmem_out;
#endif
}

int main() {
    uint4* d_a = nullptr;
    uint4* d_b = nullptr;
    float* d_out = nullptr;
    cudaMalloc(&d_a, 256 * sizeof(uint4));
    cudaMalloc(&d_b, 256 * sizeof(uint4));
    cudaMalloc(&d_out, 128 * sizeof(float));
    cudaMemset(d_a, 0x3C, 256 * sizeof(uint4));
    cudaMemset(d_b, 0x3C, 256 * sizeof(uint4));
    cudaMemset(d_out, 0, 128 * sizeof(float));

    litmus_cutlass3948_kernel<<<1, 128>>>(d_a, d_b, d_out);
    cudaError_t err = cudaDeviceSynchronize();
#ifdef FIX_BUG
    std::printf("[litmus_cutlass3948 FIXED] cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#else
    std::printf("[litmus_cutlass3948 BUG]   cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#endif
    cudaFree(d_a);
    cudaFree(d_b);
    cudaFree(d_out);
    return (err == cudaSuccess) ? 0 : 1;
}
