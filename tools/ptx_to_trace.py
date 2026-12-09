#!/usr/bin/env python3
"""
ptx_to_trace.py - Annotated NVIDIA Blackwell (sm_100a / sm_103a) PTX to sm100check trace converter.

Translates PTX instruction streams (with optional inline `@key=value` stage/parity/byte
annotations) into the line-based trace language accepted by `bin/sm100check.exe`.

Supported PTX patterns:
  - tcgen05.alloc.*                      [@cta=0]                         -> tmem_alloc <cta>
  - barrier.cluster.wait                 @phase=alloc|dealloc             -> cluster_barrier_alloc | cluster_barrier_dealloc
  - cp.async.bulk*                       @stage=S @parity=P @expect=E @dma=D -> tma_bulk_issue S P E D
  - cp.async.(ca|cg)*                    @stage=S @parity=P @expect=E @dma=D -> cp_async_generic_issue S P E D
  - mbarrier.complete_tx / @dma_complete @stage=S @bytes=B                -> dma_complete S B
  - st.shared*                           @stage=S                         -> generic_smem_write S
  - fence.proxy.async.shared::cta        @stage=S [@dir=fwd|rev]          -> fence_proxy_async S | fence_proxy_reverse S
  - tcgen05.cp.*                                                          -> tcgen05_cp_start
  - @cp_end                                                               -> tcgen05_cp_end
  - tcgen05.mma.*                        @stage=S @parity=P               -> tcgen05_mma_start S P
  - tcgen05.commit.* / @mma_end          @stage=S                         -> tcgen05_mma_end S
  - tcgen05.fence::before_thread_sync                                     -> tcgen05_fence_before_sync
  - tcgen05.fence::after_thread_sync                                      -> tcgen05_fence_after_sync
  - tcgen05.ld.*                                                          -> tcgen05_ld_issue
  - tcgen05.wait::ld.*                                                    -> tcgen05_wait_ld
  - tcgen05.dealloc.*                    [@cta=0]                         -> tmem_dealloc <cta>
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional

TAG_RE = re.compile(r"@([a-zA-Z_][a-zA-Z0-9_]*)(?:=([^\s,;]+))?")


def parse_tags(line: str) -> Dict[str, str]:
    tags: Dict[str, str] = {}
    for m in TAG_RE.finditer(line):
        key = m.group(1).lower()
        val = m.group(2) if m.group(2) is not None else "1"
        tags[key] = val
    return tags


def req_int(tags: Dict[str, str], key: str, line_no: int, default: Optional[int] = None) -> int:
    if key in tags:
        try:
            v = int(tags[key])
            if v < 0:
                raise ValueError("negative")
            return v
        except ValueError as exc:
            raise ValueError(f"line {line_no}: expected non-negative int for @{key}, got '{tags[key]}'") from exc
    if default is not None:
        return default
    raise ValueError(f"line {line_no}: missing required annotation @{key}")


def ptx_line_to_op(line_no: int, raw_line: str) -> Optional[str]:
    stripped = raw_line.strip()
    if not stripped:
        return None

    tags = parse_tags(stripped)
    code_part = stripped.split("//", 1)[0].strip()

    # Pure annotation events modeling asynchronous hardware completions
    if not code_part:
        if "dma_complete" in tags:
            stage = req_int(tags, "stage", line_no, 0)
            nbytes = req_int(tags, "bytes", line_no)
            return f"dma_complete {stage} {nbytes}"
        if "cp_end" in tags:
            return "tcgen05_cp_end"
        if "mma_end" in tags:
            stage = req_int(tags, "stage", line_no, 0)
            return f"tcgen05_mma_end {stage}"
        return None

    # Strip optional PTX predicate prefix `@p0` or `@!p0`
    if code_part.startswith("@"):
        parts = code_part.split(None, 1)
        code_part = parts[1].strip() if len(parts) > 1 else ""
    if not code_part:
        return None

    opcode = code_part.split(None, 1)[0].rstrip(";").lower()

    if opcode.startswith("tcgen05.alloc"):
        cta = req_int(tags, "cta", line_no, 0)
        return f"tmem_alloc {cta}"

    if opcode.startswith("barrier.cluster.wait") or opcode == "barrier.cluster":
        phase = tags.get("phase", "alloc").lower()
        if phase == "alloc":
            return "cluster_barrier_alloc"
        if phase == "dealloc":
            return "cluster_barrier_dealloc"
        raise ValueError(f"line {line_no}: unknown barrier.cluster @phase='{phase}' (expected alloc or dealloc)")

    if opcode.startswith("cp.async.bulk"):
        stage = req_int(tags, "stage", line_no, 0)
        parity = req_int(tags, "parity", line_no, 0)
        expect_b = req_int(tags, "expect", line_no, 128)
        dma_b = req_int(tags, "dma", line_no, expect_b)
        return f"tma_bulk_issue {stage} {parity} {expect_b} {dma_b}"

    if opcode.startswith("cp.async.ca") or opcode.startswith("cp.async.cg") or opcode == "cp.async":
        stage = req_int(tags, "stage", line_no, 0)
        parity = req_int(tags, "parity", line_no, 0)
        expect_b = req_int(tags, "expect", line_no, 128)
        dma_b = req_int(tags, "dma", line_no, expect_b)
        return f"cp_async_generic_issue {stage} {parity} {expect_b} {dma_b}"

    if opcode.startswith("mbarrier.complete_tx"):
        stage = req_int(tags, "stage", line_no, 0)
        nbytes = req_int(tags, "bytes", line_no, 128)
        return f"dma_complete {stage} {nbytes}"

    if opcode.startswith("st.shared"):
        stage = req_int(tags, "stage", line_no, 0)
        return f"generic_smem_write {stage}"

    if opcode.startswith("fence.proxy.async"):
        stage = req_int(tags, "stage", line_no, 0)
        direction = tags.get("dir", "fwd").lower()
        if direction in ("rev", "reverse") or "release" in opcode:
            return f"fence_proxy_reverse {stage}"
        return f"fence_proxy_async {stage}"

    if opcode.startswith("tcgen05.cp"):
        return "tcgen05_cp_start"

    if opcode.startswith("tcgen05.mma"):
        stage = req_int(tags, "stage", line_no, 0)
        parity = req_int(tags, "parity", line_no, 1)
        return f"tcgen05_mma_start {stage} {parity}"

    if opcode.startswith("tcgen05.commit"):
        stage = req_int(tags, "stage", line_no, 0)
        return f"tcgen05_mma_end {stage}"

    if opcode.startswith("tcgen05.fence::before_thread_sync"):
        return "tcgen05_fence_before_sync"

    if opcode.startswith("tcgen05.fence::after_thread_sync"):
        return "tcgen05_fence_after_sync"

    if opcode.startswith("tcgen05.ld"):
        return "tcgen05_ld_issue"

    if opcode.startswith("tcgen05.wait::ld"):
        return "tcgen05_wait_ld"

    if opcode.startswith("tcgen05.dealloc"):
        cta = req_int(tags, "cta", line_no, 0)
        return f"tmem_dealloc {cta}"

    # Non-protocol PTX instructions (ALU, ld.param, bra, mov, etc.) are ignored.
    return None


def convert_ptx_to_trace(ptx_text: str) -> List[str]:
    ops: List[str] = []
    for idx, line in enumerate(ptx_text.splitlines(), start=1):
        op = ptx_line_to_op(idx, line)
        if op is not None:
            ops.append(op)
    return ops


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Convert annotated Blackwell sm_100a/sm_103a PTX into sm100check trace format."
    )
    parser.add_argument("input_ptx", help="Path to annotated PTX file (or '-' for stdin)")
    parser.add_argument("-o", "--output", help="Output .trace file path (defaults to stdout)")
    parser.add_argument("--check", action="store_true", help="Invoke sm100check.exe on generated trace")
    parser.add_argument("--stages", type=int, default=2, help="Ring stage depth S (for --check)")
    parser.add_argument("--group", type=int, choices=[1, 2], default=1, help="CTA group mode 1|2 (for --check)")
    parser.add_argument("--tiles", type=int, default=1, help="Expected tile count K (for --check)")
    parser.add_argument(
        "--checker",
        default=str(pathlib.Path(__file__).resolve().parent.parent / "bin" / "sm100check.exe"),
        help="Path to sm100check executable",
    )
    args = parser.parse_args(argv)

    try:
        if args.input_ptx == "-":
            ptx_text = sys.stdin.read()
        else:
            ptx_text = pathlib.Path(args.input_ptx).read_text(encoding="utf-8")
        ops = convert_ptx_to_trace(ptx_text)
    except (ValueError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    trace_body = "\n".join(ops) + ("\n" if ops else "")

    if args.output:
        out_path = pathlib.Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(trace_body, encoding="utf-8")
    elif not args.check:
        sys.stdout.write(trace_body)

    if args.check:
        if args.output:
            target_file = pathlib.Path(args.output)
            cleanup = False
        else:
            import tempfile
            fd, tmp_name = tempfile.mkstemp(prefix="sm100_ptx_", suffix=".trace")
            pathlib.Path(tmp_name).write_text(trace_body, encoding="utf-8")
            import os
            os.close(fd)
            target_file = pathlib.Path(tmp_name)
            cleanup = True
        try:
            proc = subprocess.run(
                [
                    args.checker,
                    "--stages", str(args.stages),
                    "--group", str(args.group),
                    "--tiles", str(args.tiles),
                    str(target_file),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            sys.stdout.write(proc.stdout)
            if proc.stderr:
                sys.stderr.write(proc.stderr)
            return proc.returncode
        finally:
            if cleanup and target_file.exists():
                target_file.unlink()

    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
