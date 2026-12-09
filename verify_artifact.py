#!/usr/bin/env python3
"""
verify_artifact.py - 1-Command Zero-Trust Artifact Verifier for
Blackwell sm_100a / sm_103a Asynchronous Pipeline Verification.

Run:
  $env:PYTHONDONTWRITEBYTECODE="1"
  python -u -B verify_artifact.py

Gates:
  1. Lean 4.36.0 compilation (-Dlinter.unusedVariables=true -Dlinter.deprecated=true, 0 warnings),
     independent leanchecker-paranoid replay, and CoreM Lean.collectAxioms audit
     (axioms subset of {propext, Classical.choice, Quot.sound}) in a temp dir.
  2. Native bin/sm100check.exe --self-test (21/21), all 14/14 trace files in traces/
     (exact exit code, status, FaultReason, fault_step, steps, steady-state latency),
     plus a 10,002-op prime-stage (S=7, K=2499) stress trace.
  3. End-to-end tools/ptx_to_trace.py --check on buggy and 1-line repaired CUTLASS #3948 PTX.
  4. Static audit of paper/main.tex, paper/references.bib, litmus/*.cu, README.md,
     and repository hygiene (balanced envs/braces, valid citations/refs, every cited Lean
     theorem exists in BlackwellAsyncVerify.lean, 0 unescaped underscores in prose,
     0 Unicode em/en dashes, 0 .tmp_*/__pycache__/*.pyc).
  5. Deterministic artifact_receipt.json with SHA-256 hashes of all artifact files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parent

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

# Expected verdicts for all 14 files in traces/
TRACE_SPECS: List[Tuple[str, int, int, int, int, str, Any, Any, int]] = [
    # (filename, stages, group, tiles, exp_rc, exp_status, exp_fault, exp_fstep, exp_steps)
    ("cutlass_3948_bug.trace", 2, 1, 1, 2, "FAIL_FAULT", "missingFwdProxyFence", 4, 10),
    ("cutlass_3948_fixed.trace", 2, 1, 1, 0, "PASS_CLEAN_EXIT", None, None, 11),
    ("cutlass_3947_bug.trace", 2, 1, 1, 2, "FAIL_FAULT", "tmemScaleFactorRace", 7, 14),
    ("cutlass_3947_fixed.trace", 2, 1, 1, 0, "PASS_CLEAN_EXIT", None, None, 14),
    ("trtllm_23366_bug.trace", 1, 1, 2, 2, "FAIL_FAULT", "missingFwdProxyFence", 8, 16),
    ("trtllm_23366_fixed.trace", 1, 1, 2, 0, "PASS_CLEAN_EXIT", None, None, 17),
    ("triton_revproxy_bug.trace", 1, 1, 2, 2, "FAIL_FAULT", "missingRevProxyFence", 7, 16),
    ("triton_revproxy_fixed.trace", 1, 1, 2, 0, "PASS_CLEAN_EXIT", None, None, 17),
    ("cutlass_2974_bug.trace", 2, 1, 1, 2, "FAIL_FAULT", "missingTcgen05Fence", 7, 9),
    ("cutlass_2974_fixed.trace", 2, 1, 1, 0, "PASS_CLEAN_EXIT", None, None, 10),
    ("ctagroup2_dealloc_bug.trace", 2, 2, 1, 2, "FAIL_FAULT", "clusterUnsyncedCtaGroup2", 12, 13),
    ("ctagroup2_dealloc_fixed.trace", 2, 2, 1, 0, "PASS_CLEAN_EXIT", None, None, 14),
    ("b1_parity_wrap_s3_k4_bug.trace", 3, 1, 4, 2, "FAIL_FAULT", "wrongWaitParity", 14, 22),
    ("b3_expect_tx_bug.trace", 2, 1, 1, 2, "FAIL_FAULT", "expectTxMismatch", 2, 10),
]

EXPECTED_LITMUS_FILES: List[str] = [
    "litmus/litmus_cutlass3948_cpasync_proxy.cu",
    "litmus/litmus_cutlass3947_tmem_sf.cu",
    "litmus/litmus_cutlass2974_tcgen05_fence.cu",
    "litmus/litmus_ctagroup2_dealloc.cu",
]

PTX_CUTLASS3948_BUG = """\
tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [tmem], 64; // @cta=0
cp.async.ca.shared.global [smem], [gmem], 16; // @stage=0 @parity=0 @expect=128 @dma=128
// @dma_complete @stage=0 @bytes=128
tcgen05.mma.cta_group::1.kind::f16 [tmem], dA, dB, idesc, p; // @stage=0 @parity=1
tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [bar]; // @stage=0
tcgen05.fence::before_thread_sync;
tcgen05.fence::after_thread_sync;
tcgen05.ld.sync.aligned.32x32b.x1.b32 {r0}, [tmem];
tcgen05.wait::ld.sync.aligned;
tcgen05.dealloc.cta_group::1.sync.aligned.b32 tmem, 64; // @cta=0
"""

PTX_CUTLASS3948_FIXED = """\
tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [tmem], 64; // @cta=0
cp.async.ca.shared.global [smem], [gmem], 16; // @stage=0 @parity=0 @expect=128 @dma=128
// @dma_complete @stage=0 @bytes=128
fence.proxy.async.shared::cta; // @stage=0 @dir=fwd
tcgen05.mma.cta_group::1.kind::f16 [tmem], dA, dB, idesc, p; // @stage=0 @parity=1
tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [bar]; // @stage=0
tcgen05.fence::before_thread_sync;
tcgen05.fence::after_thread_sync;
tcgen05.ld.sync.aligned.32x32b.x1.b32 {r0}, [tmem];
tcgen05.wait::ld.sync.aligned;
tcgen05.dealloc.cta_group::1.sync.aligned.b32 tmem, 64; // @cta=0
"""


def fail(msg: str) -> None:
    print(f"[FAIL] {msg}", file=sys.stderr)
    raise SystemExit(1)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def locate_leanchecker_paranoid() -> pathlib.Path:
    proc = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
    prefix = pathlib.Path(proc.stdout.strip())
    for name in ("leanchecker-paranoid.exe", "leanchecker-paranoid"):
        cand = prefix / "bin" / name
        if cand.exists():
            return cand
    found = shutil.which("leanchecker-paranoid")
    if found:
        return pathlib.Path(found)
    fail(f"Could not locate leanchecker-paranoid under {prefix / 'bin'}")
    raise AssertionError("unreachable")


def gate1_lean_and_paranoid() -> Dict[str, Any]:
    print("=== GATE 1: Lean 4.36.0 Compile + leanchecker-paranoid + CoreM collectAxioms ===")
    lean_ver = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    lcp = locate_leanchecker_paranoid()
    lean_dir = ROOT / "lean"
    bw_src = lean_dir / "BlackwellAsyncVerify.lean"
    main_src = lean_dir / "Main.lean"

    bw_text = bw_src.read_text(encoding="utf-8")
    main_text = main_src.read_text(encoding="utf-8")

    # Source-level purity checks (strip /- ... -/ block comments and -- line comments)
    def strip_lean_comments(src: str) -> str:
        no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
        return re.sub(r"--[^\n]*", "", no_blk)

    for fname, txt in (("BlackwellAsyncVerify.lean", bw_text), ("Main.lean", main_text)):
        code_only = strip_lean_comments(txt)
        for bad_pat, label in (
            (r"\bsorry\b", "sorry"),
            (r"^\s*axiom\b", "custom axiom"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bbv_decide\b", "bv_decide"),
            (r"\bpartial\s+def\b", "partial def"),
            (r"\bunsafe\b", "unsafe"),
            (r"^\s*import\s+Mathlib", "Mathlib import"),
        ):
            if re.search(bad_pat, code_only, re.M):
                fail(f"{fname} contains forbidden construct: {label}")

    pub_thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", bw_text, re.M)
    priv_thms = re.findall(r"^private\s+theorem\s+([A-Za-z0-9_]+)", bw_text, re.M)
    user_thms = len(pub_thms) + len(priv_thms)
    if user_thms != 76:
        fail(f"Expected 76 user theorems in BlackwellAsyncVerify.lean, got {user_thms}")

    tmp_dir = pathlib.Path(tempfile.gettempdir()) / f".tmp_arxiv_verify_{os.getpid()}"
    if tmp_dir.exists():
        shutil.rmtree(tmp_dir)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp_dir) + os.pathsep + env.get("LEAN_PATH", "")

        t0 = time.perf_counter()
        r1 = subprocess.run(
            [
                "lean", "-R", str(lean_dir),
                "-Dlinter.unusedVariables=true",
                "-Dlinter.deprecated=true",
                "-o", str(tmp_dir / "BlackwellAsyncVerify.olean"),
                str(bw_src),
            ],
            capture_output=True, text=True, env=env,
        )
        t1 = time.perf_counter()
        if r1.returncode != 0 or r1.stdout.strip() or r1.stderr.strip():
            fail(f"lean BlackwellAsyncVerify failed or warned: rc={r1.returncode} out={r1.stdout!r} err={r1.stderr!r}")

        t2 = time.perf_counter()
        r2 = subprocess.run(
            [
                "lean", "-R", str(lean_dir),
                "-Dlinter.unusedVariables=true",
                "-Dlinter.deprecated=true",
                "-o", str(tmp_dir / "Main.olean"),
                str(main_src),
            ],
            capture_output=True, text=True, env=env,
        )
        t3 = time.perf_counter()
        if r2.returncode != 0 or r2.stdout.strip() or r2.stderr.strip():
            fail(f"lean Main failed or warned: rc={r2.returncode} out={r2.stdout!r} err={r2.stderr!r}")

        t4 = time.perf_counter()
        r3 = subprocess.run([str(lcp), "BlackwellAsyncVerify"], capture_output=True, text=True, env=env)
        t5 = time.perf_counter()
        if r3.returncode != 0:
            fail(f"leanchecker-paranoid BlackwellAsyncVerify failed: rc={r3.returncode} {r3.stdout} {r3.stderr}")

        t6 = time.perf_counter()
        r4 = subprocess.run([str(lcp), "Main"], capture_output=True, text=True, env=env)
        t7 = time.perf_counter()
        if r4.returncode != 0:
            fail(f"leanchecker-paranoid Main failed: rc={r4.returncode} {r4.stdout} {r4.stderr}")

        audit_lean = tmp_dir / "AuditAxioms.lean"
        audit_lean.write_text(
            """import Lean
open Lean

def collectForNames (names : Array Name) : CoreM (List String) := do
  let mut acc : NameSet := {}
  for nm in names do
    let axs ← Lean.collectAxioms nm
    for a in axs do
      acc := acc.insert a
  return acc.toList.map Name.toString

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `BlackwellAsyncVerify }, { module := `Main }] {}
  let bModIdx := env.getModuleIdx? `BlackwellAsyncVerify |>.get!
  let mModIdx := env.getModuleIdx? `Main |>.get!
  let bData := env.header.moduleData[bModIdx.toNat]!
  let mData := env.header.moduleData[mModIdx.toNat]!
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let (axB, _) ← Core.CoreM.toIO (collectForNames bData.constNames) ctx { env := env }
  let (axM, _) ← Core.CoreM.toIO (collectForNames mData.constNames) ctx { env := env }
  IO.println ("BLACKWELL_CONSTS=" ++ toString bData.constNames.size)
  IO.println ("MAIN_CONSTS=" ++ toString mData.constNames.size)
  IO.println ("AXIOMS_B=" ++ String.intercalate "," axB)
  IO.println ("AXIOMS_M=" ++ String.intercalate "," axM)
""",
            encoding="utf-8",
        )
        r5 = subprocess.run(["lean", "--run", str(audit_lean)], capture_output=True, text=True, env=env)
        if r5.returncode != 0:
            fail(f"CoreM Lean.collectAxioms failed: rc={r5.returncode} out={r5.stdout} err={r5.stderr}")

        kv: Dict[str, str] = {}
        for line in r5.stdout.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                kv[k.strip()] = v.strip()

        bw_consts = int(kv["BLACKWELL_CONSTS"])
        main_consts = int(kv["MAIN_CONSTS"])
        ax_b = sorted(x for x in kv["AXIOMS_B"].split(",") if x)
        ax_m = sorted(x for x in kv["AXIOMS_M"].split(",") if x)

        if not set(ax_b).issubset(ALLOWED_AXIOMS):
            fail(f"BlackwellAsyncVerify uses disallowed axioms: {ax_b}")
        if not set(ax_m).issubset(ALLOWED_AXIOMS):
            fail(f"Main uses disallowed axioms: {ax_m}")

        print(
            f"[PASS] Lean 4 compile (0 warnings), paranoid replay ({bw_consts}+{main_consts}="
            f"{bw_consts+main_consts} constants), {user_thms} user theorems, axioms={ax_b}"
        )
        return {
            "lean_version": lean_ver,
            "leanchecker_paranoid": str(lcp.name),
            "blackwell_loc": len(bw_text.splitlines()),
            "main_loc": len(main_text.splitlines()),
            "user_theorems_total": user_thms,
            "user_theorems_public": len(pub_thms),
            "user_theorems_private": len(priv_thms),
            "blackwell_constants": bw_consts,
            "main_constants": main_consts,
            "total_constants_replayed": bw_consts + main_consts,
            "axioms_blackwell": ax_b,
            "axioms_main": ax_m,
            "compile_blackwell_sec": round(t1 - t0, 3),
            "compile_main_sec": round(t3 - t2, 3),
            "paranoid_blackwell_sec": round(t5 - t4, 3),
            "paranoid_main_sec": round(t7 - t6, 3),
            "warnings": 0,
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def ensure_native_checker_built() -> pathlib.Path:
    bin_name = "sm100check.exe" if os.name == "nt" else "sm100check"
    exe = ROOT / "bin" / bin_name
    if exe.exists():
        return exe
    exe.parent.mkdir(parents=True, exist_ok=True)
    lean = find_tool("lean")
    leanc = find_tool("leanc")
    tmp_dir = ROOT / ".tmp_verify_build_bin"
    if tmp_dir.exists():
        shutil.rmtree(tmp_dir, ignore_errors=True)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        env = dict(os.environ)
        env["LEAN_PATH"] = str(tmp_dir) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        for mod, rel in (("BlackwellAsyncVerify", "lean/BlackwellAsyncVerify.lean"), ("Main", "lean/Main.lean")):
            r = subprocess.run(
                [lean, "-R", str(ROOT / "lean"), "-o", str(tmp_dir / f"{mod}.olean"), "-c", str(tmp_dir / f"{mod}.c"), str(ROOT / rel)],
                capture_output=True, text=True, env=env,
            )
            if r.returncode != 0:
                fail(f"Failed emitting C for {rel}: {r.stdout} {r.stderr}")
        rc_c = subprocess.run(
            [leanc, "-O3", "-DNDEBUG", str(tmp_dir / "BlackwellAsyncVerify.c"), str(tmp_dir / "Main.c"), "-o", str(exe)],
            capture_output=True, text=True, env=env,
        )
        if rc_c.returncode != 0:
            fail(f"Failed compiling {exe}: {rc_c.stdout} {rc_c.stderr}")
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
    return exe


def gate2_sm100check_and_traces() -> Dict[str, Any]:
    print("=== GATE 2: Native sm100check --self-test + 14/14 Traces + 10,002-Op Stress ===")
    exe = ensure_native_checker_built()

    # 2A. Built-in self-test
    r_st = subprocess.run([str(exe), "--self-test"], capture_output=True, text=True)
    if r_st.returncode != 0:
        fail(f"sm100check --self-test failed: rc={r_st.returncode} {r_st.stdout} {r_st.stderr}")
    st_data = json.loads(r_st.stdout.strip())
    if st_data["failed"] != 0 or st_data["passed"] != 21 or st_data["total"] != 21:
        fail(f"Unexpected self-test result: {st_data}")

    # 2A2. Missing-file IO_ERROR JSON check (no uncaught stderr exception)
    r_io = subprocess.run(
        [str(exe), "--stages", "1", "--group", "1", "--tiles", "1", str(ROOT / "traces" / "__nonexistent__.trace")],
        capture_output=True, text=True,
    )
    if r_io.returncode != 1 or r_io.stderr.strip():
        fail(f"sm100check missing-file expected rc=1 and empty stderr, got rc={r_io.returncode} err={r_io.stderr!r}")
    io_data = json.loads(r_io.stdout.strip())
    if io_data.get("status") != "IO_ERROR":
        fail(f"sm100check missing-file expected status=IO_ERROR, got {io_data}")

    # Verify all trace files in traces/ are covered (no untested extra files)
    actual_traces = sorted(p.name for p in (ROOT / "traces").glob("*.trace"))
    expected_traces = sorted(spec[0] for spec in TRACE_SPECS)
    if actual_traces != expected_traces:
        fail(f"traces/ mismatch: actual={actual_traces} expected={expected_traces}")

    # 2B. Run all 14 traces (cold single-run + steady-state --iters 10000)
    trace_results: List[Dict[str, Any]] = []
    steady_us_list: List[float] = []
    cold_ms_list: List[float] = []

    for fname, s, g, k, exp_rc, exp_status, exp_fault, exp_fstep, exp_steps in TRACE_SPECS:
        tpath = ROOT / "traces" / fname
        tc0 = time.perf_counter()
        rcold = subprocess.run(
            [str(exe), "--stages", str(s), "--group", str(g), "--tiles", str(k), str(tpath)],
            capture_output=True, text=True,
        )
        tc1 = time.perf_counter()
        cold_ms = (tc1 - tc0) * 1000.0
        cold_ms_list.append(cold_ms)
        if rcold.returncode != exp_rc:
            fail(f"{fname}: expected rc={exp_rc}, got {rcold.returncode} ({rcold.stdout})")

        rbench = subprocess.run(
            [str(exe), "--stages", str(s), "--group", str(g), "--tiles", str(k), "--iters", "10000", str(tpath)],
            capture_output=True, text=True,
        )
        if rbench.returncode != exp_rc:
            fail(f"{fname} bench: expected rc={exp_rc}, got {rbench.returncode}")
        d = json.loads(rbench.stdout.strip())
        if (
            d["status"] != exp_status
            or d["fault"] != exp_fault
            or d["fault_step"] != exp_fstep
            or d["steps"] != exp_steps
            or d["checksum"] <= 0
        ):
            fail(f"{fname}: verdict mismatch: got {d}")
        steady_us = d["per_iter_ns"] / 1000.0
        steady_us_list.append(steady_us)
        trace_results.append({
            "trace": fname,
            "stages": s,
            "group": g,
            "tiles": k,
            "exit_code": rcold.returncode,
            "status": d["status"],
            "fault": d["fault"],
            "fault_step": d["fault_step"],
            "steps": d["steps"],
            "checksum": d["checksum"],
            "steady_us": round(steady_us, 3),
            "cold_ms": round(cold_ms, 2),
        })

    # 2C. 10,002-op prime-stage S=7, K=2499 stress test in temp dir
    tmp_dir = pathlib.Path(tempfile.gettempdir()) / f".tmp_arxiv_stress_{os.getpid()}"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        S, K = 7, 2499
        lines = ["tmem_alloc 0"]
        for idx in range(K):
            stg = idx % S
            ep = idx // S
            pp = ep % 2
            cp = 1 - pp
            lines.append(f"tma_bulk_issue {stg} {pp} 128 128")
            lines.append(f"dma_complete {stg} 128")
            lines.append(f"tcgen05_mma_start {stg} {cp}")
            lines.append(f"tcgen05_mma_end {stg}")
        lines += [
            "tcgen05_fence_before_sync",
            "tcgen05_fence_after_sync",
            "tcgen05_ld_issue",
            "tcgen05_wait_ld",
            "tmem_dealloc 0",
        ]
        big_file = tmp_dir / "stress_s7_10002.trace"
        big_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        rbig = subprocess.run(
            [str(exe), "--stages", str(S), "--group", "1", "--tiles", str(K), "--iters", "20", str(big_file)],
            capture_output=True, text=True,
        )
        if rbig.returncode != 0:
            fail(f"10,002-op stress trace failed: rc={rbig.returncode} {rbig.stdout}")
        dbig = json.loads(rbig.stdout.strip())
        if dbig["status"] != "PASS_CLEAN_EXIT" or dbig["steps"] != 10002 or dbig["checksum"] != 300000:
            fail(f"Unexpected stress result: {dbig}")
        stress_ms = dbig["per_iter_ns"] / 1e6
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    mean_us = statistics.mean(steady_us_list)
    mean_cold_ms = statistics.mean(cold_ms_list)
    print(
        f"[PASS] self-test 21/21 ({st_data['total_eval_ns']/1e6:.3f} ms), "
        f"14/14 traces (mean steady={mean_us:.3f} us, mean cold={mean_cold_ms:.2f} ms), "
        f"10,002-op S=7 stress={stress_ms:.3f} ms"
    )
    return {
        "self_test_passed": st_data["passed"],
        "self_test_total": st_data["total"],
        "self_test_total_eval_ns": st_data["total_eval_ns"],
        "traces_verified": len(trace_results),
        "mean_steady_us": round(mean_us, 3),
        "median_steady_us": round(statistics.median(steady_us_list), 3),
        "min_steady_us": round(min(steady_us_list), 3),
        "max_steady_us": round(max(steady_us_list), 3),
        "mean_cold_ms": round(mean_cold_ms, 2),
        "stress_10002_s7_ms": round(stress_ms, 3),
        "stress_10002_checksum": dbig["checksum"],
        "traces": trace_results,
    }


def gate3_ptx_to_trace() -> Dict[str, Any]:
    print("=== GATE 3: tools/ptx_to_trace.py --check End-to-End ===")
    script = ROOT / "tools" / "ptx_to_trace.py"
    if not script.exists():
        fail(f"Missing {script}")

    tmp_dir = pathlib.Path(tempfile.gettempdir()) / f".tmp_arxiv_ptx_{os.getpid()}"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        bug_ptx = tmp_dir / "cutlass_3948_bug.ptx"
        fix_ptx = tmp_dir / "cutlass_3948_fixed.ptx"
        bug_ptx.write_text(PTX_CUTLASS3948_BUG, encoding="utf-8")
        fix_ptx.write_text(PTX_CUTLASS3948_FIXED, encoding="utf-8")

        r_bug = subprocess.run(
            [sys.executable, "-B", str(script), "--check", "--stages", "2", "--group", "1", "--tiles", "1", str(bug_ptx)],
            capture_output=True, text=True,
        )
        if r_bug.returncode != 2:
            fail(f"ptx_to_trace buggy PTX expected rc=2, got {r_bug.returncode}: {r_bug.stdout} {r_bug.stderr}")
        d_bug = json.loads(r_bug.stdout.strip())
        if d_bug["fault"] != "missingFwdProxyFence" or d_bug["fault_step"] != 4 or d_bug["steps"] != 10:
            fail(f"ptx_to_trace buggy verdict mismatch: {d_bug}")

        r_fix = subprocess.run(
            [sys.executable, "-B", str(script), "--check", "--stages", "2", "--group", "1", "--tiles", "1", str(fix_ptx)],
            capture_output=True, text=True,
        )
        if r_fix.returncode != 0:
            fail(f"ptx_to_trace fixed PTX expected rc=0, got {r_fix.returncode}: {r_fix.stdout} {r_fix.stderr}")
        d_fix = json.loads(r_fix.stdout.strip())
        if d_fix["status"] != "PASS_CLEAN_EXIT" or d_fix["steps"] != 11:
            fail(f"ptx_to_trace fixed verdict mismatch: {d_fix}")

        bad_ptx = tmp_dir / "malformed.ptx"
        bad_ptx.write_text("cp.async.bulk [smem], [gmem]; // @stage=notanint\n", encoding="utf-8")
        r_bad = subprocess.run(
            [sys.executable, "-B", str(script), str(bad_ptx)],
            capture_output=True, text=True,
        )
        if r_bad.returncode != 1 or "Traceback" in r_bad.stderr or "error:" not in r_bad.stderr:
            fail(f"ptx_to_trace malformed annotation should exit 1 cleanly: rc={r_bad.returncode} err={r_bad.stderr!r}")

        print("[PASS] ptx_to_trace.py --check caught missingFwdProxyFence (step 4), passed 1-line repair, and handled malformed input cleanly")
        return {
            "buggy_exit_code": r_bug.returncode,
            "buggy_fault": d_bug["fault"],
            "buggy_fault_step": d_bug["fault_step"],
            "fixed_exit_code": r_fix.returncode,
            "fixed_status": d_fix["status"],
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def strip_latex_comments_and_listings(tex: str) -> str:
    # Remove lstlisting blocks first, then % comments
    no_lst = re.sub(r"\\begin\{lstlisting\}.*?\\end\{lstlisting\}", "", tex, flags=re.S)
    out_lines = []
    for line in no_lst.splitlines():
        # Strip unescaped %
        m = re.search(r"(?<!\\)%", line)
        out_lines.append(line[: m.start()] if m else line)
    return "\n".join(out_lines)


def gate4_paper_litmus_hygiene() -> Dict[str, Any]:
    print("=== GATE 4: LaTeX / BibTeX / Theorem Sync / Litmus / Hygiene Audit ===")
    tex_path = ROOT / "paper" / "main.tex"
    bib_path = ROOT / "paper" / "references.bib"
    readme_path = ROOT / "README.md"
    bw_path = ROOT / "lean" / "BlackwellAsyncVerify.lean"

    for req in (tex_path, bib_path, readme_path):
        if not req.exists():
            fail(f"Missing required file: {req}")

    tex = tex_path.read_text(encoding="utf-8")
    bib = bib_path.read_text(encoding="utf-8")
    readme = readme_path.read_text(encoding="utf-8")
    bw_src = bw_path.read_text(encoding="utf-8")

    # 4A. Balanced \begin{...} / \end{...}
    clean_tex = strip_latex_comments_and_listings(tex)
    env_stack: List[str] = []
    for m in re.finditer(r"\\(begin|end)\{([A-Za-z0-9_*]+)\}", clean_tex):
        kind, env_name = m.group(1), m.group(2)
        if kind == "begin":
            env_stack.append(env_name)
        else:
            if not env_stack or env_stack[-1] != env_name:
                fail(f"Mismatched LaTeX environment: \\end{{{env_name}}} (stack={env_stack})")
            env_stack.pop()
    if env_stack:
        fail(f"Unclosed LaTeX environments: {env_stack}")

    # 4B. Balanced { and } outside comments/listings
    depth = 0
    i = 0
    while i < len(clean_tex):
        if clean_tex[i] == "\\" and i + 1 < len(clean_tex):
            i += 2
            continue
        if clean_tex[i] == "{":
            depth += 1
        elif clean_tex[i] == "}":
            depth -= 1
            if depth < 0:
                fail("Extra closing brace '}' in paper/main.tex")
        i += 1
    if depth != 0:
        fail(f"Unbalanced braces in paper/main.tex: remaining depth={depth}")

    # 4C. All \cite{...} keys exist in references.bib
    bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib))
    cited_keys: Set[str] = set()
    for m in re.finditer(r"\\cite\{([^}]+)\}", clean_tex):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited_keys.add(k)
    missing_cites = sorted(cited_keys - bib_keys)
    if missing_cites:
        fail(f"Missing BibTeX entries for citations: {missing_cites}")

    # 4D. All \ref{...} exist in \label{...}
    labels = set(re.findall(r"\\label\{([^}]+)\}", clean_tex))
    refs = set(re.findall(r"\\ref\{([^}]+)\}", clean_tex))
    missing_refs = sorted(refs - labels)
    if missing_refs:
        fail(f"Undefined LaTeX \\ref targets: {missing_refs}")

    # 4E. Check zero unescaped _ outside math mode, \label/\ref/\cite/\url, and lstlisting
    no_math = re.sub(r"\\begin\{align\*?\}.*?\\end\{align\*?\}", "", clean_tex, flags=re.S)
    no_math = re.sub(r"\\\[.*?\\\]", "", no_math, flags=re.S)
    no_math = re.sub(r"\$.*?\$", "", no_math, flags=re.S)
    no_math = re.sub(r"\\(label|ref|cite|url|texttt\{sm\\_100a\})\{[^}]*\}", "", no_math)
    unescaped_us = list(re.finditer(r"(?<!\\)_", no_math))
    if unescaped_us:
        samples = [no_math[max(0, m.start() - 25): m.end() + 25] for m in unescaped_us[:5]]
        fail(f"Found {len(unescaped_us)} unescaped '_' in paper/main.tex prose: {samples}")

    # 4F. Every Lean theorem name mentioned in main.tex exists in BlackwellAsyncVerify.lean
    all_lean_decls = set(
        re.findall(r"^(?:private\s+)?(?:theorem|def|inductive|structure)\s+([A-Za-z0-9_]+)", bw_src, re.M)
    )
    all_lean_thms = set(
        re.findall(r"^(?:private\s+)?theorem\s+([A-Za-z0-9_]+)", bw_src, re.M)
    )
    # Extract identifiers from \id{...} and \code{...} that look like theorem names (snake_case)
    mentioned_thms: Set[str] = set()
    for m in re.finditer(r"\\(?:id|code)\{([^}]+)\}", clean_tex):
        raw = m.group(1).replace(r"\_", "_")
        # Skip filenames, PTX opcodes, CLI flags, C++ attributes, status codes, or multi-word expressions
        if any(ch in raw for ch in (" ", "/", ".", ":", "-", "{", "}", "=", "(", ")")):
            continue
        if "_" in raw and not raw.isupper() and not raw.startswith("mode"):
            if raw in all_lean_thms:
                mentioned_thms.add(raw)
            elif raw not in all_lean_decls and raw not in {"expect_tx", "native_decide", "bv_decide", "fault_step", "eval_ns", "per_iter_ns", "cta_group", "sm_100a", "sm_103a", "before_thread_sync", "after_thread_sync", "complete_tx"}:
                fail(f"Identifier '{raw}' cited in paper/main.tex not found in BlackwellAsyncVerify.lean")

    required_headline_thms = {
        "mbar_arrive_complete_comm",
        "mbar_tx_mismatch_deadlocks",
        "mbar_multichunk_underflow_deadlocks",
        "stepBlackwell_absorbing",
        "sticky_fault_absorbing",
        "stageValid_exact_5mode_partition",
        "monitor_soundness_smem_proxy_tmem_safety",
        "zero_false_positive_tma_pipeline_progress",
        "zero_false_positive_cpasync_fenced_pipeline_progress",
        "skewed_overlap_pipelines_clean_exit",
        "ring_wrap_cutoff_necessity_and_sufficiency",
        "cross_stage_overlap_cutoff_s2",
        "cutlass_issue_3948_cpasync_missing_fwd_proxy_fence",
        "cutlass_issue_3947_tmem_scale_factor_overwrite",
        "trtllm_issue_23366_transform_warp_tma_refill_proxy",
        "triton_reverse_proxy_buffer_reuse_bug",
        "cutlass_issue_2974_missing_tcgen05_thread_sync_fence",
        "cta_group2_unsynced_cluster_dealloc_trap",
        "blackwell_b1_parity_b3_expect_tx_b4_premature_dealloc",
    }
    missing_headline = sorted(required_headline_thms - mentioned_thms)
    if missing_headline:
        fail(f"Headline theorems missing from paper/main.tex: {missing_headline}")

    # 4F2. arXiv abstract plain-text length check (strictly <= 1800 chars, under arXiv's 1920-char limit)
    abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", clean_tex, flags=re.S)
    if not abs_m:
        fail("Missing \\begin{abstract}...\\end{abstract} in paper/main.tex")
    abs_plain = abs_m.group(1)
    for pat, repl in (
        (r"\\smhundred\{\}", "sm_100a"),
        (r"\\smhundredthree\{\}", "sm_103a"),
        (r"\\ctagone\{\}", "cta_group::1"),
        (r"\\ctagtwo\{\}", "cta_group::2"),
        (r"\\(?:code|ptx|id|emph|textbf)\{([^}]*)\}", r"\1"),
        (r"\\#", "#"),
        (r"\\_", "_"),
        (r"\\,", " "),
        (r"\\mu\\mathrm\{s\}", "us"),
        (r"\\mathrm\{ms\}", "ms"),
        (r"~", " "),
        (r"---", " -- "),
        (r"--", "-"),
    ):
        abs_plain = re.sub(pat, repl, abs_plain)
    abs_plain = re.sub(r"[ \t]+", " ", abs_plain)
    abs_plain = re.sub(r"\n{3,}", "\n\n", abs_plain).strip()
    if len(abs_plain) > 1800:
        fail(f"LaTeX abstract plain-text length {len(abs_plain)} exceeds 1800 chars (arXiv limit 1920)")

    arxiv_abs_path = ROOT / "paper" / "arxiv_abstract.txt"
    if not arxiv_abs_path.exists():
        fail(f"Missing {arxiv_abs_path}")
    arxiv_abs_txt = arxiv_abs_path.read_text(encoding="utf-8").strip()
    if len(arxiv_abs_txt) > 1800:
        fail(f"paper/arxiv_abstract.txt length {len(arxiv_abs_txt)} exceeds 1800 chars (arXiv limit 1920)")
    if len(arxiv_abs_txt) < 500:
        fail(f"paper/arxiv_abstract.txt suspiciously short ({len(arxiv_abs_txt)} chars)")

    # 4G. README hardware execution disclosure + Litmus kernels check
    if "CPU-only" not in readme or "verify_artifact.py" not in readme:
        fail("README.md missing CPU-only hardware disclosure or verify_artifact.py instructions")
    for rel in EXPECTED_LITMUS_FILES:
        lp = ROOT / rel
        if not lp.exists():
            fail(f"Missing litmus kernel: {rel}")
        ltxt = lp.read_text(encoding="utf-8")
        if "HARDWARE EXECUTION DISCLOSURE" not in ltxt or "NOT EXECUTED LOCALLY" not in ltxt or "#ifdef FIX_BUG" not in ltxt:
            fail(f"Litmus kernel {rel} missing hardware execution banner or #ifdef FIX_BUG")
        if ltxt.count("{") != ltxt.count("}"):
            fail(f"Unbalanced braces in {rel}")

    # 4H. Repository-wide hygiene: 0 Unicode em/en dashes, 0 .tmp_*/__pycache__/*.pyc
    text_exts = {".tex", ".bib", ".cu", ".py", ".md", ".lean", ".trace", ".txt"}
    for p in ROOT.rglob("*"):
        if p.name.startswith(".tmp_") or p.name == "__pycache__" or p.suffix == ".pyc":
            fail(f"Forbidden temporary/bytecode leftover found: {p}")
        if p.is_file() and p.suffix in text_exts:
            raw = p.read_text(encoding="utf-8")
            if "\u2014" in raw or "\u2013" in raw:
                fail(f"Unicode em/en dash found in {p.relative_to(ROOT)}")

    print(
        f"[PASS] LaTeX/BibTeX valid ({len(cited_keys)} citations, {len(refs)} refs, "
        f"{len(mentioned_thms)} verified Lean theorems, abstract={len(abs_plain)}/{len(arxiv_abs_txt)} chars), "
        f"4/4 litmus kernels, 0 em/en dashes, 0 temp/pyc leftovers"
    )
    return {
        "citations_verified": len(cited_keys),
        "bib_entries": len(bib_keys),
        "refs_verified": len(refs),
        "latex_abstract_plain_chars": len(abs_plain),
        "arxiv_abstract_txt_chars": len(arxiv_abs_txt),
        "lean_theorems_cited_and_verified": sorted(mentioned_thms),
        "litmus_kernels_verified": len(EXPECTED_LITMUS_FILES),
        "unicode_em_en_dashes": 0,
        "temp_or_pyc_leftovers": 0,
    }


def compute_artifact_file_hashes() -> Dict[str, Dict[str, Any]]:
    file_hashes: Dict[str, Dict[str, Any]] = {}
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if rel == "artifact_receipt.json" or rel.startswith(".git/") or rel.startswith("bin/"):
            continue
        file_hashes[rel] = {
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
        }
    return file_hashes


def write_receipt(g1: Dict[str, Any], g2: Dict[str, Any], g3: Dict[str, Any], g4: Dict[str, Any]) -> pathlib.Path:
    receipt_path = ROOT / "artifact_receipt.json"
    file_hashes = compute_artifact_file_hashes()

    receipt = {
        "schema_version": "1.0",
        "overall_status": "ALL_GATES_PASS",
        "hardware_disclosure": (
            "All Lean 4 proofs, leanchecker-paranoid replays, sm100check.exe timings, "
            "and ptx_to_trace.py checks executed live on a CPU-only host. "
            "litmus/*.cu kernels are ready-to-run on physical NVIDIA Blackwell sm_100a hardware "
            "and were NOT executed locally."
        ),
        "host": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python": platform.python_version(),
        },
        "gate1_lean_pure_kernel": g1,
        "gate2_sm100check_native": g2,
        "gate3_ptx_to_trace": g3,
        "gate4_paper_litmus_hygiene": g4,
        "artifact_files": file_hashes,
    }
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[PASS] Wrote deterministic receipt: {receipt_path.name} ({len(file_hashes)} files hashed)")
    return receipt_path


def refresh_manifest_only() -> int:
    receipt_path = ROOT / "artifact_receipt.json"
    if not receipt_path.exists():
        fail(f"Cannot refresh manifest: missing {receipt_path}")
    g4 = gate4_paper_litmus_hygiene()
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    receipt["gate4_paper_litmus_hygiene"] = g4
    receipt["artifact_files"] = compute_artifact_file_hashes()
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[PASS] Refreshed SHA-256 manifest in {receipt_path.name} "
        f"({len(receipt['artifact_files'])} files hashed; live Gate 1-3 timings preserved)"
    )
    return 0


def check_only() -> int:
    print("=== CHECK-ONLY MODE: Gate 4 + Exact SHA-256 Manifest + Timing Parity ===")
    receipt_path = ROOT / "artifact_receipt.json"
    if not receipt_path.exists():
        fail(f"Missing {receipt_path}")
    g4 = gate4_paper_litmus_hygiene()
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

    # 1. Exact SHA-256 & byte-size manifest parity across ALL files
    recorded = receipt.get("artifact_files", {})
    actual = compute_artifact_file_hashes()
    if recorded != actual:
        rec_keys = set(recorded.keys())
        act_keys = set(actual.keys())
        missing = sorted(rec_keys - act_keys)
        extra = sorted(act_keys - rec_keys)
        changed = sorted(k for k in (rec_keys & act_keys) if recorded[k] != actual[k])
        fail(f"SHA-256 manifest mismatch: missing={missing}, extra={extra}, changed={changed}")

    # 2. Exact verbatim numeric parity for headline timings in main.tex, arxiv_abstract.txt, README.md
    g2 = receipt["gate2_sm100check_native"]
    mean_us_str = f"{g2['mean_steady_us']:.3f}"
    stress_ms_str = f"{g2['stress_10002_s7_ms']:.3f}"
    for rel in ("paper/main.tex", "paper/arxiv_abstract.txt", "README.md"):
        txt = (ROOT / rel).read_text(encoding="utf-8")
        if mean_us_str not in txt:
            fail(f"Timing parity mismatch: mean_steady_us={mean_us_str} not found in {rel}")
        if stress_ms_str not in txt:
            fail(f"Timing parity mismatch: stress_10002_s7_ms={stress_ms_str} not found in {rel}")

    if receipt.get("gate4_paper_litmus_hygiene") != g4:
        fail("gate4_paper_litmus_hygiene in artifact_receipt.json is out of sync; run --refresh-manifest")

    print(
        f"[PASS] CHECK-ONLY: {len(actual)}/{len(actual)} files SHA-256 verified, "
        f"headline timings ({mean_us_str} us, {stress_ms_str} ms) synced verbatim across paper/README/receipt"
    )
    return 0


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-trust verifier for the Blackwell sm_100a/sm_103a Lean 4 artifact.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--refresh-manifest",
        action="store_true",
        help="Re-run Gate 4 and refresh ONLY the SHA-256 file manifest in artifact_receipt.json without re-timing.",
    )
    mode.add_argument(
        "--check-only",
        action="store_true",
        help="Verify Gate 4, exact SHA-256 parity for all files, and verbatim timing parity against artifact_receipt.json.",
    )
    args = parser.parse_args(argv)
    if args.refresh_manifest:
        return refresh_manifest_only()
    if args.check_only:
        return check_only()
    g1 = gate1_lean_and_paranoid()
    g2 = gate2_sm100check_and_traces()
    g3 = gate3_ptx_to_trace()
    g4 = gate4_paper_litmus_hygiene()
    write_receipt(g1, g2, g3, g4)
    print("\n=== ALL GATES PASS ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
