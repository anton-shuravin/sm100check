# sm100check

**Pure-kernel Lean 4.36.0 formal verifier and sub-microsecond native trace checker for NVIDIA Blackwell (`sm_100a` / `sm_103a`) asynchronous pipelines.**

[![Paper (alphaXiv)](https://img.shields.io/badge/Paper-alphaXiv-b31b1b)](https://www.alphaxiv.org/abs/2612.blackwell-async-pipeline-verification)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Pure%20Kernel-blue)](lean/BlackwellAsyncVerify.lean)
[![leanchecker-paranoid](https://img.shields.io/badge/leanchecker--paranoid-888%20consts-purple)](.github/workflows/verify.yml)
[![MIT License](https://img.shields.io/badge/License-MIT-green)](LICENSE)
[![CPU Latency](https://img.shields.io/badge/sm100check-0.803%20us%20mean%20(CPU)-orange)](artifact_receipt.json)

**Paper:** [Verifying NVIDIA Blackwell Asynchronous Pipelines: Cross-Proxy Safety and Exact Cutoffs in Lean 4 (alphaXiv)](https://www.alphaxiv.org/abs/2612.blackwell-async-pipeline-verification) | **LaTeX source:** [`paper/main.tex`](paper/main.tex) | **Repository:** `https://github.com/anton-shuravin/sm100check`

![CUTLASS #3948 Blackwell Proxy Hazard](assets/hero_cutlass3948_trap.png)

---

## The 30-Second Bug: NVIDIA/CUTLASS #3948

Look at this 4-line Blackwell `sm_100a` PTX mainloop distilled from [NVIDIA/CUTLASS #3948](https://github.com/NVIDIA/cutlass/issues/3948):

```ptx
cp.async.ca.shared.global [smem_a], [gmem_a], 16;   // writes SMEM via GENERIC proxy
mbarrier.arrive.expect_tx.shared::cta.b64 [bar], 128;
mbarrier.try_wait.parity.shared::cta.b64  p, [bar], 0;
tcgen05.mma.cta_group::1.kind::f16 [tmem], dA, dB, idesc, p; // reads SMEM via ASYNC proxy!
```

Every thread-level barrier looks right, yet this violates the PTX ISA 8.7--9.0 memory model. Non-bulk `cp.async.ca` writes shared memory through the **generic proxy**, while `tcgen05.mma` reads shared-memory descriptors through the **async proxy**. Because `mbarrier` synchronizes threads rather than proxies, omitting a forward proxy fence lets the tensor core consume stale SMEM data.

### Catch It Deterministically in `0.391 us` (CPU)

Build `sm100check` from source in ~10 seconds (see [Build & Verification](#build--one-command-verification)) or grab the pre-built Windows binary from [GitHub Releases](https://github.com/anton-shuravin/sm100check/releases):

```bash
# Buggy trace (exit code 2)
./sm100check --stages 2 --group 1 --tiles 1 traces/cutlass_3948_bug.trace
```

```json
{"status":"FAIL_FAULT","fault":"missingFwdProxyFence","fault_step":4,"steps":10,"stages":2,"group":"cta_group::1","tiles_expected":1,"tiles_produced":1,"tiles_consumed":0}
```

### 1-Line Verified Repair

Insert one forward proxy fence between generic-proxy completion and `tcgen05.mma`:

```diff
  mbarrier.try_wait.parity.shared::cta.b64  p, [bar], 0;
+ fence.proxy.async.shared::cta;   // promotes slot: genericDirty -> asyncVisible
  tcgen05.mma.cta_group::1.kind::f16 [tmem], dA, dB, idesc, p;
```

```bash
# Repaired trace (exit code 0, 0.751 us steady-state)
./sm100check --stages 2 --group 1 --tiles 1 traces/cutlass_3948_fixed.trace
# -> {"status":"PASS_CLEAN_EXIT","fault":null,"fault_step":null,"steps":11,...}
```

Or run directly on annotated Blackwell PTX in one command:

```bash
python -B tools/ptx_to_trace.py --check --checker ./sm100check --stages 2 --group 1 --tiles 1 kernel.ptx
```

---

## New Upstream Blackwell Fixes Submitted (December 2026)

Applying this Blackwell PTX protocol checklist and `sm100check` against current `main` branches across six major `sm_100a` / `sm_103a` repositories surfaced **7 previously unreported bugs** (all with 0 prior GitHub issues or PRs at submission). Pull requests have been opened upstream:

| # | Upstream PR | Target File(s) | Bug Summary | Protocol Check |
| :- | :--- | :--- | :--- | :--- |
| 1 | **[NVIDIA/cutlass#4008](https://github.com/NVIDIA/cutlass/pull/4008)** | `sm100_mma_mixed_tma_cpasync_warpspecialized.hpp`, `sm100_blockscaled_mma_mixed_tma_cpasync_warpspecialized.hpp` | Missing `fence_view_async_shared()` after `cp.async` wait before 1SM/2SM `tcgen05.mma` and peer `mma_trampoline_barrier.arrive` | `sm100check --group 2`: `missingFwdProxyFence` -> `PASS_CLEAN_EXIT` |
| 2 | **[Dao-AILab/flash-attention#3346](https://github.com/Dao-AILab/flash-attention/pull/3346)** | `flash_fwd_mla_sm100.py`, `flash_bwd_mla_sm100.py` (`relay_inner`) | Missing `fence_view_async_shared()` between 2-CTA `cp.async` completion and `pipeline_mma.producer_commit` for `tcgen05.mma.cta_group::2` | `sm100check --group 2`: `missingFwdProxyFence` -> `PASS_CLEAN_EXIT` |
| 3 | **[HazyResearch/ThunderKittens#231](https://github.com/HazyResearch/ThunderKittens/pull/231)** | `include/types/tensor/tensor.cuh` (`~tensor_allocator`) | Unsynchronized `tcgen05.dealloc` (`ncta == 1`) and warp-0-only `barrier.cluster.*.aligned` (`ncta == 2`) without `tcgen05.fence::{before,after}_thread_sync` | `sm100check --group 1/2`: `prematureTmemDealloc` / `clusterUnsyncedCtaGroup2` -> `PASS_CLEAN_EXIT` |
| 4 | **[flashinfer-ai/flashinfer#10613](https://github.com/flashinfer-ai/flashinfer/pull/10613)** | `csrc/cake_fmha/cuda/decode_balanced_hd256/default.cu` | TMEM `O` WAR race (`tmem_ld_x8` immediately followed by `mbarrier_arrive(o_empty_addr)` with 0 `tcgen05.wait::ld`), wrong SMEM proxy fence on TMEM store, missing `tcgen05.fence` pairs | `sm100check --group 1`: `prematureTmemDealloc` -> `PASS_CLEAN_EXIT` |
| 5 | **[deepseek-ai/DeepGEMM#557](https://github.com/deepseek-ai/DeepGEMM/pull/557)** | `deep_gemm/include/deep_gemm/impls/sm100_sparse_mqa_logits.cuh` | Missing `__syncwarp()` between per-lane `fence_view_async_shared()` and elected-lane `UTCCP`, plus missing `tcgen05_after_thread_sync()` (present in sibling `sm100_mqa_logits.cuh`) | Companion PTX audit (intra-warp ITS + TMEM fence) |
| 6 | **[triton-lang/triton#13184](https://github.com/triton-lang/triton/pull/13184)** | `OptimizeTMemLayouts.cpp` (+ `tmem_layouts.mlir` lit test) | `TMemStoreJoinPattern` drops `storeOp.getPred()` and emits hardcoded `true` predicates on both split `ttng.tmem_store` ops | Companion Blackwell compiler audit |
| 7 | **[triton-lang/triton#13185](https://github.com/triton-lang/triton/pull/13185)** | `InterleaveTMem.cpp` (+ `interleave_tmem.mlir` lit tests) | `sinkOps` sinks `tmem_load` past nested `scf.if { ttng.arrive_barrier }` (`SharedKind::Barrier` ignored); `findBufferAccess` drops trailing dim on `memdesc_index` and omits `rankOffset` in `TMEMSubSliceOp` | Companion Blackwell compiler audit |

---

## 7 Historical 2025--2026 Blackwell Bug Classes Formalized & Proven

Every class below has a machine-checked Lean 4 bug-and-repair proof in [`lean/BlackwellAsyncVerify.lean`](lean/BlackwellAsyncVerify.lean) and executable regression traces in [`traces/`](traces/):

| # | Bug Class / Issue | Lean 4 Theorem | `FaultReason` | Step | Minimal 1-Step Repair |
| :- | :--- | :--- | :--- | :-: | :--- |
| 1 | **NVIDIA/CUTLASS #3948** (`cp.async` generic -> `tcgen05.mma`) | `cutlass_issue_3948_cpasync_missing_fwd_proxy_fence` | `missingFwdProxyFence` | 4 | Insert `fence.proxy.async.shared::cta` |
| 2 | **NVIDIA/CUTLASS #3947** (`tcgen05.cp` overwriting TMEM scale factors) | `cutlass_issue_3947_tmem_scale_factor_overwrite` | `tmemScaleFactorRace` | 7 | Wait MMA commit before next `tcgen05.cp` |
| 3 | **NVIDIA/TensorRT-LLM #23366** (transform-warp SMEM vs TMA refill) | `trtllm_issue_23366_transform_warp_tma_refill_proxy` | `missingFwdProxyFence` | 8 | Insert forward proxy fence before refill |
| 4 | **Triton `ProxyFenceInsertion`** (reverse proxy SMEM reuse) | `triton_reverse_proxy_buffer_reuse_bug` | `missingRevProxyFence` | 7 | Insert reverse proxy release fence |
| 5 | **NVIDIA/CUTLASS #2098 / #2974** (missing `tcgen05.fence` before `ld`) | `cutlass_issue_2974_missing_tcgen05_thread_sync_fence` | `missingTcgen05Fence` | 7 | Pair `before_thread_sync` and `after_thread_sync` |
| 6 | **Blackwell `cta_group::2`** (unsynced peer cluster TMEM dealloc) | `cta_group2_unsynced_cluster_dealloc_trap` | `clusterUnsyncedCtaGroup2` | 12 | Insert `barrier.cluster` before peer dealloc |
| 7 | **Classic Blackwell B1 / B3 / B4** (wrap parity, `expect_tx`, dealloc) | `blackwell_b1_parity_b3_expect_tx_b4_premature_dealloc` | `wrongWaitParity` / `expectTxMismatch` / `prematureTmemDealloc` | 14 / 2 / 9 | Flip parity / match bytes / `tcgen05.wait::ld` |

---

## Cutoff Theorems & Measured CPU Benchmarks

![Cutoff Theorem & Benchmarks](assets/cutoff_and_benchmarks.png)

All numbers below are taken verbatim from [`artifact_receipt.json`](artifact_receipt.json) (CPU-only AMD64 verification host):

- **Trusted Computing Base (TCB):** Pure kernel of **Lean 4.36.0** with **zero Mathlib**, **zero external SMT**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, **zero `bv_decide`**, **zero `partial`**, **zero `unsafe`**.
- **Proof & Replay Audit:** **76 user theorems** (`36` public + `40` private), **888 total kernel constants** (`763` in `BlackwellAsyncVerify` + `125` in `Main`), all replayed independently under `leanchecker-paranoid` with `0` compiler warnings. Transitive axiom set strictly `{propext, Classical.choice, Quot.sound}` via `CoreM` `Lean.collectAxioms`.
- **Native `sm100check` Speed (Measured Live on CPU):**
  - **All 14 artifact traces (`--iters 10000`, anti-DCE checksum):** `0.803 us` mean steady-state (`0.167 us` min, `0.730 us` median, `1.770 us` max; `0.391 us` on `cutlass_3948_bug.trace`).
  - **Scale stress (`10,002` ops, prime stage depth `S = 7`, `K = 2,499` tiles):** `1.744 ms` per evaluation (`174.4 ns/op`, `checksum = 300000`, `PASS_CLEAN_EXIT`).
  - **Built-in `--self-test`:** `21/21` pass in `0.161 ms` total; cold OS process spawn mean `29.55 ms`.

### Core Parametric Theorems (`lean/BlackwellAsyncVerify.lean`)

| Result | Lean 4 Theorem(s) | Parametric Guarantee (All `S >= 1`, `K >= 1`, `cta_group::1/2`) |
| :--- | :--- | :--- |
| **Signed MBarrier Laws** | `mbar_arrive_complete_comm`, `mbar_tx_mismatch_deadlocks`, `mbar_multichunk_underflow_deadlocks` | Signed `txRem` commutativity (DMA completing before `arrive.expect_tx`) and deadlock on byte mismatch or chunk underflow |
| **Non-Stuttering Fault Sink** | `stepBlackwell_absorbing`, `sticky_fault_absorbing`, `stageValid_exact_5mode_partition` | Any protocol violation permanently latches `fault = some r`; every valid slot falls into exactly 1 of 5 disjoint modes |
| **Theorem 1: Monitor Soundness** | `monitor_soundness_smem_proxy_tmem_safety` | `fin.fault = none` guarantees SMEM RAW/WAR exclusion, `asyncVisible` proxy during MMA, TMEM MMA/CP/LD exclusion, and cluster-safe `cta_group::2` deallocation |
| **Theorem 2: Zero-False-Positive Progress** | `zero_false_positive_tma_pipeline_progress`, `zero_false_positive_cpasync_fenced_pipeline_progress`, `skewed_overlap_pipelines_clean_exit` | Rules out vacuous monitor rejection: canonical TMA, bidirectionally fenced `cp.async`, and skewed overlapped pipelines never fault and reach `cleanBlackwellExit = true` |
| **Theorem 3A: Ring-Wrap Cutoff** | `ring_wrap_cutoff_necessity_and_sufficiency` | `K*(S) = S + 1` is exact: every prefix `k <= S` is fault-free (`k = S` exits cleanly), and tile `k = S + 1` traps `wrongWaitParity` |
| **Theorem 3B: Overlap Cutoff** | `cross_stage_overlap_cutoff_s2` | `S* = 2` is necessary and sufficient for simultaneous `filling` and `mmaReading`; minimal overlapped wrap is `(S*, K*) = (2, 3)` |

---

## Build & One-Command Verification

### 1. Full Local Verification (Windows / Python + Lean 4.36.0)

```powershell
$env:PYTHONDONTWRITEBYTECODE="1"
python -u -B verify_artifact.py              # Runs all 4 gates + writes artifact_receipt.json
python -u -B verify_artifact.py --check-only # Verifies SHA-256 manifest + verbatim timing parity
```

### 2. Build Native `sm100check` From Source on Linux / macOS (Lean 4.36.0)

GitHub Actions runs this exact clean-room pipeline on `ubuntu-latest` in [`.github/workflows/verify.yml`](.github/workflows/verify.yml):

```bash
mkdir -p /tmp/sm100_build
export LEAN_PATH="/tmp/sm100_build:${LEAN_PATH:-}"

lean -R lean -Dlinter.unusedVariables=true -Dlinter.deprecated=true \
  -o /tmp/sm100_build/BlackwellAsyncVerify.olean \
  -c /tmp/sm100_build/BlackwellAsyncVerify.c lean/BlackwellAsyncVerify.lean

lean -R lean -Dlinter.unusedVariables=true -Dlinter.deprecated=true \
  -o /tmp/sm100_build/Main.olean \
  -c /tmp/sm100_build/Main.c lean/Main.lean

leanc -O3 -DNDEBUG /tmp/sm100_build/BlackwellAsyncVerify.c /tmp/sm100_build/Main.c -o /tmp/sm100_build/sm100check
/tmp/sm100_build/sm100check --self-test
```

---

## B200 (`sm_100a`) Hardware Litmus Challenge

> **Hardware Execution Disclosure:** All Lean 4.36.0 proofs, `leanchecker-paranoid` replays, `sm100check.exe` benchmarks, and `ptx_to_trace.py` runs in this repository were executed live on a **CPU-only** host. No physical NVIDIA Blackwell B200 / GB200 (`sm_100a`) GPU was attached locally, the four `litmus/*.cu` kernels were **NOT executed locally**, and no Blackwell GPU runtime outputs are claimed.

If you have access to a physical NVIDIA B200 / GB200 (`sm_100a`) or B300 (`sm_103a`) node with CUDA 12.8+ / 13.x, we invite you to run our 4 ready-to-run CUDA/PTX litmus kernels (each includes a `-DFIX_BUG` compile-time toggle) under `compute-sanitizer` and share your hardware logs in [GitHub Issues](https://github.com/anton-shuravin/sm100check/issues):

```bash
# Example on a physical Blackwell sm_100a GPU:
nvcc -O3 -arch=sm_100a litmus/litmus_cutlass3948_cpasync_proxy.cu -o litmus_3948_bug
compute-sanitizer --tool racecheck ./litmus_3948_bug
compute-sanitizer --tool synccheck ./litmus_3948_bug

nvcc -O3 -arch=sm_100a -DFIX_BUG litmus/litmus_cutlass3948_cpasync_proxy.cu -o litmus_3948_fixed
compute-sanitizer --tool racecheck ./litmus_3948_fixed
```

| Litmus Kernel (`litmus/`) | Hazard Tested (`-DFIX_BUG` toggles the 1-line repair) |
| :--- | :--- |
| [`litmus_cutlass3948_cpasync_proxy.cu`](litmus/litmus_cutlass3948_cpasync_proxy.cu) | `cp.async.ca` -> `mbarrier` -> `tcgen05.mma` toggling `fence.proxy.async.shared::cta` |
| [`litmus_cutlass3947_tmem_sf.cu`](litmus/litmus_cutlass3947_tmem_sf.cu) | `tcgen05.cp` overwriting TMEM scale factors while block-scaled `tcgen05.mma` is in flight |
| [`litmus_cutlass2974_tcgen05_fence.cu`](litmus/litmus_cutlass2974_tcgen05_fence.cu) | `tcgen05.ld` toggling paired `tcgen05.fence::after_thread_sync` |
| [`litmus_ctagroup2_dealloc.cu`](litmus/litmus_ctagroup2_dealloc.cu) | `__cluster_dims__(2,1,1)` toggling `barrier.cluster` before `tcgen05.dealloc.cta_group::2` |

---

## Scope & Limitations

- **Protocol-level trace automaton, not floating-point functional equivalence:** `sm100check` formally verifies asynchronous synchronization, bidirectional generic/async proxy visibility, signed `mbarrier` byte accounting, TMEM exclusion, and `cta_group::2` cluster lifecycle. It does **not** verify matrix multiplication algebra, swizzled SMEM descriptor byte layouts, or floating-point rounding error.
- **Complementary to `TensorLean` (`arXiv:2612.05654`):** Recent work such as `TensorLean` (Columbia University / CertiK) performs per-instance functional and floating-point round-off verification of production PTX in Lean 4 backed by external SMT solvers and user hints. `sm100check` targets the complementary end of the design space: **zero-SMT, pure-kernel parametric cutoff theorems** (`K*(S) = S + 1`, `S* = 2`) and a sub-microsecond compiled Blackwell protocol monitor for `tcgen05`, cross-proxy fences, TMEM scale-factor races, and `cta_group::2` clusters.
- **Annotated PTX front-end (`tools/ptx_to_trace.py`):** Translates PTX streams annotated with `@stage`, `@parity`, and byte-count tags (or symbolic loop unrollings up to `K >= S + 1`) rather than executing full PTX control-flow/alias recovery.

---

## Paper & Repository Layout

The published preprint is available on [alphaXiv](https://www.alphaxiv.org/abs/2612.blackwell-async-pipeline-verification), and the full self-contained LaTeX source lives directly inside [`paper/`](paper/) (standard TeX Live packages only; compile locally with `pdflatex main && bibtex main && pdflatex main && pdflatex main` or upload [`paper/arxiv_upload_bundle.zip`](paper/arxiv_upload_bundle.zip) to Overleaf):

| Path | Description |
| :--- | :--- |
| [`lean/BlackwellAsyncVerify.lean`](lean/BlackwellAsyncVerify.lean) | Core pure-kernel Lean 4.36.0 formalization (`2,674` LOC, `76` theorems, `763` constants) |
| [`lean/Main.lean`](lean/Main.lean) | Executable CLI compiled to native `sm100check` (`424` LOC, `125` constants) |
| [`tools/ptx_to_trace.py`](tools/ptx_to_trace.py) | Annotated Blackwell PTX to `sm100check` trace converter (`--check` support) |
| [`traces/`](traces/) | `14` regression traces covering all `7` real-world Blackwell bug classes and repairs |
| [`litmus/`](litmus/) | `4` ready-to-run `sm_100a` CUDA/PTX litmus kernels (not executed locally) |
| [`assets/`](assets/) | Metadata-stripped architectural & benchmark visuals for documentation |
| [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib) | Self-contained LaTeX paper and bibliography (+ [`paper/arxiv_upload_bundle.zip`](paper/arxiv_upload_bundle.zip)) |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Clean-room Ubuntu CI: Lean 4.36.0 compile, `leanchecker-paranoid`, native build, 21/21 + 14/14 + PTX checks |
| [`verify_artifact.py`](verify_artifact.py), [`artifact_receipt.json`](artifact_receipt.json) | Reproducible 4-gate artifact verifier and deterministic SHA-256 verification receipt |
| [`LICENSE`](LICENSE) | MIT License |

---

## Citation

If you use `sm100check`, the Lean 4 formalization, or the Blackwell cutoff theorems in your work, please cite:

```bibtex
@misc{shuravin2026blackwell,
  title  = {Verifying NVIDIA Blackwell Asynchronous Pipelines: Cross-Proxy Safety and Exact Cutoffs in Lean 4},
  author = {Shuravin, Anton},
  year   = {2026},
  url    = {https://www.alphaxiv.org/abs/2612.blackwell-async-pipeline-verification},
  note   = {Companion artifact: https://github.com/anton-shuravin/sm100check}
}
```
