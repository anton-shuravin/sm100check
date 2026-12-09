// ============================================================================
// litmus_cutlass3947_tmem_sf.cu
//
// Target Architecture : NVIDIA Blackwell sm_100a (B200/GB200) or sm_103a (B300/GB300)
// Bug Class           : NVIDIA/CUTLASS #3947 (TMEM Scale-Factor Overwrite Race)
// Formal Trace        : traces/cutlass_3947_bug.trace vs traces/cutlass_3947_fixed.trace
// Lean 4 Theorem      : BlackwellSm100.cutlass_issue_3947_tmem_scale_factor_overwrite
// Static Audit (CPU)  : bin/sm100check.exe --stages 2 --group 1 --tiles 1 traces/cutlass_3947_bug.trace
//
// HARDWARE EXECUTION DISCLOSURE:
//   READY-TO-RUN ON PHYSICAL NVIDIA BLACKWELL sm_100a / B200 HARDWARE.
//   NOT EXECUTED LOCALLY (this artifact was verified on a CPU-only host).
//
// Build & Run on physical Blackwell (CUDA 12.8+ / 13.x):
//   Buggy build (next k-tile tcgen05.cp overlaps in-flight tcgen05.mma):
//     nvcc -O3 -arch=sm_100a litmus_cutlass3947_tmem_sf.cu -o litmus_3947_bug
//     compute-sanitizer --tool racecheck ./litmus_3947_bug
//     compute-sanitizer --tool synccheck ./litmus_3947_bug
//
//   Repaired build (waits for MMA commit mbarrier before next tcgen05.cp):
//     nvcc -O3 -arch=sm_100a -DFIX_BUG litmus_cutlass3947_tmem_sf.cu -o litmus_3947_fixed
//     compute-sanitizer --tool racecheck ./litmus_3947_fixed
//     compute-sanitizer --tool synccheck ./litmus_3947_fixed
//
// Protocol Summary:
//   In Blackwell block-scaled GEMMs (e.g., MXFP8 / NVFP4), scale factors are
//   copied from SMEM to TMEM via asynchronous `tcgen05.cp`. Issuing the next
//   k-tile's `tcgen05.cp` into the same TMEM scale-factor columns before the
//   prior `tcgen05.mma` has committed via `mbarrier` creates a TMEM WAR race
//   (`FaultReason.tmemScaleFactorRace`).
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
        "WAIT_LOOP_3947:\n"
        "  mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n"
        "  @!p bra WAIT_LOOP_3947;\n"
        "}\n"
        :: "r"(addr), "r"(parity) : "memory");
}

__device__ __forceinline__ uint64_t make_smem_desc(uint32_t smem_addr) {
    uint64_t start = static_cast<uint64_t>((smem_addr & 0x3FFFFu) >> 4);
    uint64_t lbo   = 1ull;
    uint64_t sbo   = 8ull;
    return start | (lbo << 16) | (sbo << 32) | (1ull << 46);
}

// Block-scaled MXF8F6F4 instruction descriptor (A=E4M3, B=E4M3, UE8M0 scales, M=128, N=64).
__device__ __forceinline__ uint32_t make_mma_idesc_mxf8f6f4_block_scale() {
    return (8u << 17) | (1u << 23) | (8u << 24);
}

} // namespace

__global__ void litmus_cutlass3947_kernel(float* __restrict__ gmem_out) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 1000)
    __shared__ alignas(128) uint4 smem_a[256];
    __shared__ alignas(128) uint4 smem_b[256];
    __shared__ alignas(128) uint4 smem_sf0[64];
    __shared__ alignas(128) uint4 smem_sf1[64];
    __shared__ alignas(8) uint64_t bar_cp0;
    __shared__ alignas(8) uint64_t bar_mma;
    __shared__ alignas(8) uint64_t bar_cp1;
    __shared__ alignas(4) uint32_t tmem_base_smem;

    const uint32_t tid = threadIdx.x;
    const uint32_t warp_id = tid >> 5;

    // FP8 E4M3 (0x38 = 1.0) matrix tiles and UE8M0 (0x7F = 2^0, 0x80 = 2^1) scale factors.
    smem_a[tid] = make_uint4(0x38383838u, 0x38383838u, 0x38383838u, 0x38383838u);
    smem_b[tid] = make_uint4(0x38383838u, 0x38383838u, 0x38383838u, 0x38383838u);
    if (tid < 64) {
        smem_sf0[tid] = make_uint4(0x7F7F7F7Fu, 0x7F7F7F7Fu, 0x7F7F7F7Fu, 0x7F7F7F7Fu);
        smem_sf1[tid] = make_uint4(0x80808080u, 0x80808080u, 0x80808080u, 0x80808080u);
    }
    if (tid == 0) {
        mbar_init(&bar_cp0, 1);
        mbar_init(&bar_mma, 1);
        mbar_init(&bar_cp1, 1);
    }
    // Establish generic -> async proxy visibility for the initialized SMEM tiles.
    asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
    __syncthreads();

    // Allocate 128 TMEM columns: [0..63] accumulator, [64..127] scale-factor staging.
    if (warp_id == 0) {
        uint32_t tmem_smem_ptr = to_smem_u32(&tmem_base_smem);
        asm volatile(
            "tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;\n"
            :: "r"(tmem_smem_ptr), "r"(128u) : "memory");
    }
    __syncthreads();
    const uint32_t tmem_acc  = tmem_base_smem;
    const uint32_t tmem_sf   = tmem_base_smem + 64u;
    const uint32_t tmem_sf_a = tmem_sf;
    const uint32_t tmem_sf_b = tmem_sf + 16u;

    // K-tile 0: Stage scale factors into TMEM (`tmem_sf`) via `tcgen05.cp` and wait.
    if (tid == 0) {
        uint64_t sf0_desc = make_smem_desc(to_smem_u32(smem_sf0));
        uint32_t bar_cp0_addr = to_smem_u32(&bar_cp0);
        asm volatile(
            "tcgen05.cp.cta_group::1.32x128b.warpx4 [%0], %1;\n"
            "tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%2];\n"
            :: "r"(tmem_sf), "l"(sf0_desc), "r"(bar_cp0_addr) : "memory");
    }
    mbar_wait_parity(&bar_cp0, 0);

    // Issue K-tile 0 block-scaled `tcgen05.mma` reading scale factors from [tmem_sf_a]/[tmem_sf_b]
    // (explicitly pointing into the same `tmem_sf` columns overwritten by K-tile 1's `tcgen05.cp`).
    if (tid == 0) {
        uint64_t desc_a = make_smem_desc(to_smem_u32(smem_a));
        uint64_t desc_b = make_smem_desc(to_smem_u32(smem_b));
        uint32_t idesc  = make_mma_idesc_mxf8f6f4_block_scale();
        uint32_t bar_mma_addr = to_smem_u32(&bar_mma);
        asm volatile(
            "{\n"
            "  .reg .pred p;\n"
            "  setp.ne.b32 p, 0, 0;\n"
            "  tcgen05.mma.cta_group::1.kind::mxf8f6f4.block_scale.scale_vec::1X [%0], %1, %2, %3, [%4], [%5], p;\n"
            "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%6];\n"
            "}\n"
            :: "r"(tmem_acc), "l"(desc_a), "l"(desc_b), "r"(idesc),
               "r"(tmem_sf_a), "r"(tmem_sf_b), "r"(bar_mma_addr)
            : "memory");
    }

#ifdef FIX_BUG
    // REPAIRED (CUTLASS #3947 fix): Wait for K-tile 0 MMA to complete before
    // overwriting the TMEM scale-factor columns with K-tile 1's `tcgen05.cp`.
    mbar_wait_parity(&bar_mma, 0);
    if (tid == 0) {
        uint64_t sf1_desc = make_smem_desc(to_smem_u32(smem_sf1));
        uint32_t bar_cp1_addr = to_smem_u32(&bar_cp1);
        asm volatile(
            "tcgen05.cp.cta_group::1.32x128b.warpx4 [%0], %1;\n"
            "tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%2];\n"
            :: "r"(tmem_sf), "l"(sf1_desc), "r"(bar_cp1_addr) : "memory");
    }
    mbar_wait_parity(&bar_cp1, 0);
#else
    // BUG (CUTLASS #3947): Overwrite `tmem_sf` with K-tile 1's `tcgen05.cp`
    // while K-tile 0's `tcgen05.mma` is still in flight (mmaInflight > 0).
    if (tid == 0) {
        uint64_t sf1_desc = make_smem_desc(to_smem_u32(smem_sf1));
        uint32_t bar_cp1_addr = to_smem_u32(&bar_cp1);
        asm volatile(
            "tcgen05.cp.cta_group::1.32x128b.warpx4 [%0], %1;\n"
            "tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%2];\n"
            :: "r"(tmem_sf), "l"(sf1_desc), "r"(bar_cp1_addr) : "memory");
    }
    mbar_wait_parity(&bar_cp1, 0);
    mbar_wait_parity(&bar_mma, 0);
#endif

    // Paired tcgen05 fences, epilogue TMEM load, wait, and dealloc.
    asm volatile("tcgen05.fence::before_thread_sync;\n" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;\n" ::: "memory");

    uint32_t acc_bits = 0;
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n"
                 : "=r"(acc_bits) : "r"(tmem_acc) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;\n" ::: "memory");
    gmem_out[tid] = __uint_as_float(acc_bits);

    __syncthreads();
    if (warp_id == 0) {
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;\n"
                     :: "r"(tmem_base_smem), "r"(128u) : "memory");
    }
#else
    (void)gmem_out;
#endif
}

int main() {
    float* d_out = nullptr;
    cudaMalloc(&d_out, 128 * sizeof(float));
    cudaMemset(d_out, 0, 128 * sizeof(float));

    litmus_cutlass3947_kernel<<<1, 128>>>(d_out);
    cudaError_t err = cudaDeviceSynchronize();
#ifdef FIX_BUG
    std::printf("[litmus_cutlass3947 FIXED] cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#else
    std::printf("[litmus_cutlass3947 BUG]   cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#endif
    cudaFree(d_out);
    return (err == cudaSuccess) ? 0 : 1;
}
