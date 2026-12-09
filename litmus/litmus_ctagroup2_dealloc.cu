// ============================================================================
// litmus_ctagroup2_dealloc.cu
//
// Target Architecture : NVIDIA Blackwell sm_100a (B200/GB200) or sm_103a (B300/GB300)
// Bug Class           : Blackwell cta_group::2 Unsynced Cluster TMEM Deallocation Trap
// Formal Trace        : traces/ctagroup2_dealloc_bug.trace vs traces/ctagroup2_dealloc_fixed.trace
// Lean 4 Theorem      : BlackwellSm100.cta_group2_unsynced_cluster_dealloc_trap
// Static Audit (CPU)  : bin/sm100check.exe --stages 2 --group 2 --tiles 1 traces/ctagroup2_dealloc_bug.trace
//
// HARDWARE EXECUTION DISCLOSURE:
//   READY-TO-RUN ON PHYSICAL NVIDIA BLACKWELL sm_100a / B200 HARDWARE.
//   NOT EXECUTED LOCALLY (this artifact was verified on a CPU-only host).
//
// Build & Run on physical Blackwell (CUDA 12.8+ / 13.x):
//   Buggy build (omits barrier.cluster before tcgen05.dealloc.cta_group::2):
//     nvcc -O3 -arch=sm_100a litmus_ctagroup2_dealloc.cu -o litmus_ctagroup2_bug
//     compute-sanitizer --tool synccheck ./litmus_ctagroup2_bug
//     compute-sanitizer --tool memcheck  ./litmus_ctagroup2_bug
//
//   Repaired build (inserts barrier.cluster.arrive/wait before peer TMEM dealloc):
//     nvcc -O3 -arch=sm_100a -DFIX_BUG litmus_ctagroup2_dealloc.cu -o litmus_ctagroup2_fixed
//     compute-sanitizer --tool synccheck ./litmus_ctagroup2_fixed
//     compute-sanitizer --tool memcheck  ./litmus_ctagroup2_fixed
//
// Protocol Summary:
//   In Blackwell `cta_group::2` cooperative clusters (2 CTAs per cluster pair),
//   BOTH peer CTAs must allocate TMEM and synchronize via `barrier.cluster`
//   before issuing paired `tcgen05.mma.cta_group::2`, and BOTH peer CTAs must
//   finish `tcgen05.wait::ld` and synchronize via `barrier.cluster` again
//   before EITHER CTA executes `tcgen05.dealloc.cta_group::2`. Omitting the
//   deallocation cluster barrier traps with `FaultReason.clusterUnsyncedCtaGroup2`.
// ============================================================================

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>

namespace {

__device__ __forceinline__ uint32_t to_smem_u32(const void* ptr) {
    return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

__device__ __forceinline__ uint32_t cluster_cta_rank() {
    uint32_t rank = 0;
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 900)
    asm volatile("mov.u32 %0, %%cluster_ctarank;\n" : "=r"(rank));
#endif
    return rank;
}

__device__ __forceinline__ void cluster_sync() {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 900)
    asm volatile("barrier.cluster.arrive.aligned;\n" ::: "memory");
    asm volatile("barrier.cluster.wait.aligned;\n" ::: "memory");
#endif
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
        "WAIT_LOOP_CG2:\n"
        "  mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n"
        "  @!p bra WAIT_LOOP_CG2;\n"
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

__global__ void __cluster_dims__(2, 1, 1)
litmus_ctagroup2_dealloc_kernel(float* __restrict__ gmem_out) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 1000)
    __shared__ alignas(128) uint4 smem_a[256];
    __shared__ alignas(128) uint4 smem_b[256];
    __shared__ alignas(8) uint64_t bar_mma;
    __shared__ alignas(4) uint32_t tmem_base_smem;

    const uint32_t tid = threadIdx.x;
    const uint32_t warp_id = tid >> 5;
    const uint32_t cta_rank = cluster_cta_rank();

    smem_a[tid] = make_uint4(0x3C003C00u, 0x3C003C00u, 0x3C003C00u, 0x3C003C00u);
    smem_b[tid] = make_uint4(0x3C003C00u, 0x3C003C00u, 0x3C003C00u, 0x3C003C00u);
    if (tid == 0) {
        mbar_init(&bar_mma, 1);
    }
    asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
    __syncthreads();

    // Step 1: Both peer CTAs allocate TMEM in cta_group::2 mode and cluster-sync.
    if (warp_id == 0) {
        uint32_t tmem_smem_ptr = to_smem_u32(&tmem_base_smem);
        asm volatile(
            "tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;\n"
            :: "r"(tmem_smem_ptr), "r"(64u) : "memory");
    }
    __syncthreads();
    cluster_sync(); // Models `cluster_barrier_alloc`
    const uint32_t tmem_addr = tmem_base_smem;

    // Step 2: Leader CTA (rank 0) issues paired `tcgen05.mma.cta_group::2` and
    // broadcasts completion to both CTAs in the cluster (mask 0x3).
    if (cta_rank == 0 && tid == 0) {
        uint64_t desc_a = make_smem_desc(to_smem_u32(smem_a));
        uint64_t desc_b = make_smem_desc(to_smem_u32(smem_b));
        uint32_t idesc  = make_mma_idesc_f16();
        uint32_t bar_mma_addr = to_smem_u32(&bar_mma);
        uint16_t cta_mask = 0x3u;
        asm volatile(
            "{\n"
            "  .reg .pred p;\n"
            "  setp.ne.b32 p, 0, 0;\n"
            "  tcgen05.mma.cta_group::2.kind::f16 [%0], %1, %2, %3, p;\n"
            "  tcgen05.commit.cta_group::2.mbarrier::arrive::one.multicast::cluster.b64 [%4], %5;\n"
            "}\n"
            :: "r"(tmem_addr), "l"(desc_a), "l"(desc_b), "r"(idesc), "r"(bar_mma_addr), "h"(cta_mask)
            : "memory");
    }

    // Step 3: Paired tcgen05 fences and epilogue `tcgen05.ld` + `wait::ld` on both CTAs.
    asm volatile("tcgen05.fence::before_thread_sync;\n" ::: "memory");
    mbar_wait_parity(&bar_mma, 0);
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;\n" ::: "memory");

    uint32_t acc_bits = 0;
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n"
                 : "=r"(acc_bits) : "r"(tmem_addr) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;\n" ::: "memory");
    gmem_out[cta_rank * 128u + tid] = __uint_as_float(acc_bits);

    __syncthreads();
#ifdef FIX_BUG
    // REPAIRED: Cluster barrier ensures peer CTA has completed `tcgen05.wait::ld`
    // before EITHER CTA executes `tcgen05.dealloc.cta_group::2`.
    cluster_sync(); // Models `cluster_barrier_dealloc`
#else
    // BUG: Missing `barrier.cluster` before `tcgen05.dealloc.cta_group::2`!
    // Fast CTA 0 can tear down cooperative TMEM while peer CTA 1 is still loading.
#endif

    if (warp_id == 0) {
        asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;\n"
                     :: "r"(tmem_addr), "r"(64u) : "memory");
    }
#else
    (void)gmem_out;
#endif
}

int main() {
    float* d_out = nullptr;
    cudaMalloc(&d_out, 256 * sizeof(float));
    cudaMemset(d_out, 0, 256 * sizeof(float));

    // Launch a 2-CTA cooperative cluster (1 cluster of 2 CTAs x 128 threads).
    litmus_ctagroup2_dealloc_kernel<<<2, 128>>>(d_out);
    cudaError_t err = cudaDeviceSynchronize();
#ifdef FIX_BUG
    std::printf("[litmus_ctagroup2_dealloc FIXED] cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#else
    std::printf("[litmus_ctagroup2_dealloc BUG]   cudaStatus=%d (%s)\n", static_cast<int>(err), cudaGetErrorString(err));
#endif
    cudaFree(d_out);
    return (err == cudaSuccess) ? 0 : 1;
}
