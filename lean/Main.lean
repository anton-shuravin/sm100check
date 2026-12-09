import BlackwellAsyncVerify

set_option autoImplicit false

/-!
# sm100check: Native Executable Trace Checker for Blackwell sm_100a / sm_103a Pipelines

Pure Lean 4 CLI compiled natively via `lean -c` and `leanc`, executing the
machine-checked `BlackwellSm100.stepBlackwell` / `cleanBlackwellExit`
transition semantics directly with zero `partial`, zero `unsafe`, and zero
external dependencies.
-/

namespace Sm100CheckCli

open BlackwellSm100

def faultReasonName : FaultReason → String
  | .invalidStage            => "invalidStage"
  | .wrongWaitParity         => "wrongWaitParity"
  | .expectTxMismatch        => "expectTxMismatch"
  | .stageNotReady           => "stageNotReady"
  | .missingFwdProxyFence    => "missingFwdProxyFence"
  | .missingRevProxyFence    => "missingRevProxyFence"
  | .tmemScaleFactorRace     => "tmemScaleFactorRace"
  | .missingTcgen05Fence     => "missingTcgen05Fence"
  | .prematureTmemDealloc    => "prematureTmemDealloc"
  | .clusterUnsyncedCtaGroup2 => "clusterUnsyncedCtaGroup2"
  | .lifecycleViolation      => "lifecycleViolation"

def groupModeName : CtaGroupMode → String
  | .ctaGroup1 => "cta_group::1"
  | .ctaGroup2 => "cta_group::2"

def jsonEscape (s : String) : String :=
  let chars := s.toList.map fun c =>
    if c == '"' then "\\\""
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c == '\r' then ""
    else String.singleton c
  String.join chars

def stripComment (line : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | '#' :: _ => []
    | '/' :: '/' :: _ => []
    | c :: rest => c :: go rest
  (String.ofList (go line.toList)).trimAscii.toString

def splitTokens (line : String) : List String :=
  let cleaned := line.replace "," " "
  (cleaned.splitOn " ").filter (fun tok => !tok.isEmpty) |>.foldr
    (fun tok acc =>
      let parts := (tok.splitOn "\t").filter (fun p => !p.isEmpty)
      parts ++ acc)
    []

def parseNatTok (tok : String) : Option Nat :=
  tok.toNat?

def parseOpLine (lineNo : Nat) (raw : String) : Except String (Option BlackwellOp) :=
  let s := stripComment raw
  if s.isEmpty then
    .ok none
  else
    match splitTokens s with
    | ["tmem_alloc", ctaS] =>
        match parseNatTok ctaS with
        | some cta => .ok (some (.tmemAlloc cta))
        | none => .error s!"line {lineNo}: invalid nat '{ctaS}' for tmem_alloc"
    | ["cluster_barrier_alloc"] =>
        .ok (some .clusterBarrierAlloc)
    | ["tma_bulk_issue", stgS, wpS, expS, dmaS] =>
        match parseNatTok stgS, parseNatTok wpS, parseNatTok expS, parseNatTok dmaS with
        | some stg, some wp, some expB, some dmaB =>
            .ok (some (.tmaBulkIssue stg wp expB dmaB))
        | _, _, _, _ =>
            .error s!"line {lineNo}: invalid arguments for tma_bulk_issue"
    | ["cp_async_generic_issue", stgS, wpS, expS, dmaS] =>
        match parseNatTok stgS, parseNatTok wpS, parseNatTok expS, parseNatTok dmaS with
        | some stg, some wp, some expB, some dmaB =>
            .ok (some (.cpAsyncGenericIssue stg wp expB dmaB))
        | _, _, _, _ =>
            .error s!"line {lineNo}: invalid arguments for cp_async_generic_issue"
    | ["dma_complete", stgS, bytesS] =>
        match parseNatTok stgS, parseNatTok bytesS with
        | some stg, some b => .ok (some (.dmaChunkComplete stg b))
        | _, _ => .error s!"line {lineNo}: invalid arguments for dma_complete"
    | ["generic_smem_write", stgS] =>
        match parseNatTok stgS with
        | some stg => .ok (some (.genericSmemWrite stg))
        | none => .error s!"line {lineNo}: invalid stage '{stgS}' for generic_smem_write"
    | ["fence_proxy_async", stgS] =>
        match parseNatTok stgS with
        | some stg => .ok (some (.fenceProxyAsync stg))
        | none => .error s!"line {lineNo}: invalid stage '{stgS}' for fence_proxy_async"
    | ["fence_proxy_reverse", stgS] =>
        match parseNatTok stgS with
        | some stg => .ok (some (.fenceProxyReverse stg))
        | none => .error s!"line {lineNo}: invalid stage '{stgS}' for fence_proxy_reverse"
    | ["tcgen05_cp_start"] =>
        .ok (some .tcgen05CpStart)
    | ["tcgen05_cp_end"] =>
        .ok (some .tcgen05CpEnd)
    | ["tcgen05_mma_start", stgS, wpS] =>
        match parseNatTok stgS, parseNatTok wpS with
        | some stg, some wp => .ok (some (.tcgen05MmaStart stg wp))
        | _, _ => .error s!"line {lineNo}: invalid arguments for tcgen05_mma_start"
    | ["tcgen05_mma_end", stgS] =>
        match parseNatTok stgS with
        | some stg => .ok (some (.tcgen05MmaEnd stg))
        | none => .error s!"line {lineNo}: invalid stage '{stgS}' for tcgen05_mma_end"
    | ["tcgen05_fence_before_sync"] =>
        .ok (some .tcgen05FenceBeforeSync)
    | ["tcgen05_fence_after_sync"] =>
        .ok (some .tcgen05FenceAfterSync)
    | ["tcgen05_ld_issue"] =>
        .ok (some .tcgen05LdIssue)
    | ["tcgen05_wait_ld"] =>
        .ok (some .tcgen05WaitLd)
    | ["cluster_barrier_dealloc"] =>
        .ok (some .clusterBarrierDealloc)
    | ["tmem_dealloc", ctaS] =>
        match parseNatTok ctaS with
        | some cta => .ok (some (.tmemDealloc cta))
        | none => .error s!"line {lineNo}: invalid nat '{ctaS}' for tmem_dealloc"
    | toks =>
        .error s!"line {lineNo}: unrecognized op or arity: '{String.intercalate " " toks}'"

def parseTraceText (content : String) : Except String (List BlackwellOp) :=
  let lines := content.splitOn "\n"
  let rec go (lineNo : Nat) (acc : List BlackwellOp) : List String → Except String (List BlackwellOp)
    | [] => .ok acc.reverse
    | l :: ls =>
        match parseOpLine lineNo l with
        | .error e => .error e
        | .ok none => go (lineNo + 1) acc ls
        | .ok (some op) => go (lineNo + 1) (op :: acc) ls
  go 1 [] lines

structure RunSummary where
  finalState : BlackwellState
  faultStep  : Option Nat
  steps      : Nat

def runTracked (st0 : BlackwellState) (ops : List BlackwellOp) : RunSummary :=
  let rec go (st : BlackwellState) (stepIdx : Nat) (fStep : Option Nat) : List BlackwellOp → RunSummary
    | [] => { finalState := st, faultStep := fStep, steps := stepIdx }
    | op :: rest =>
        let st' := stepBlackwell st op
        let fStep' :=
          match fStep, st'.fault with
          | none, some _ => some (stepIdx + 1)
          | _, _ => fStep
        go st' (stepIdx + 1) fStep' rest
  go st0 0 none ops

def summaryTag (s : RunSummary) : Nat :=
  s.steps + s.finalState.prodIdx + s.finalState.consIdx +
    match s.faultStep with
    | some k => k
    | none => 0

def runBenchIters (iters : Nat) (stages : Nat) (g : CtaGroupMode) (ops : List BlackwellOp) :
    IO (RunSummary × Nat) := do
  let n := if iters == 0 then 1 else iters
  let mut last : RunSummary := { finalState := initBlackwell stages g, faultStep := none, steps := 0 }
  let mut checksum : Nat := 0
  for _ in List.range n do
    let res := runTracked (initBlackwell stages g) ops
    checksum := checksum + summaryTag res
    last := res
  return (last, checksum)

def formatVerdictJson (stages kTiles iters checksum : Nat) (g : CtaGroupMode)
    (summary : RunSummary) (elapsedNs : Nat) : String × UInt32 :=
  let fin := summary.finalState
  let perIterNs := if iters == 0 then elapsedNs else elapsedNs / iters
  match fin.fault with
  | some r =>
      let fStepStr := match summary.faultStep with
        | some idx => toString idx
        | none => "null"
      let body :=
        "{\"status\":\"FAIL_FAULT\"" ++
        ",\"fault\":\"" ++ faultReasonName r ++ "\"" ++
        ",\"fault_step\":" ++ fStepStr ++
        ",\"steps\":" ++ toString summary.steps ++
        ",\"stages\":" ++ toString stages ++
        ",\"group\":\"" ++ groupModeName g ++ "\"" ++
        ",\"tiles_expected\":" ++ toString kTiles ++
        ",\"tiles_produced\":" ++ toString fin.prodIdx ++
        ",\"tiles_consumed\":" ++ toString fin.consIdx ++
        ",\"iters\":" ++ toString iters ++
        ",\"checksum\":" ++ toString checksum ++
        ",\"eval_ns\":" ++ toString elapsedNs ++
        ",\"per_iter_ns\":" ++ toString perIterNs ++ "}"
      (body, 2)
  | none =>
      if cleanBlackwellExit fin kTiles then
        let body :=
          "{\"status\":\"PASS_CLEAN_EXIT\"" ++
          ",\"fault\":null" ++
          ",\"fault_step\":null" ++
          ",\"steps\":" ++ toString summary.steps ++
          ",\"stages\":" ++ toString stages ++
          ",\"group\":\"" ++ groupModeName g ++ "\"" ++
          ",\"tiles_expected\":" ++ toString kTiles ++
          ",\"tiles_produced\":" ++ toString fin.prodIdx ++
          ",\"tiles_consumed\":" ++ toString fin.consIdx ++
          ",\"iters\":" ++ toString iters ++
          ",\"checksum\":" ++ toString checksum ++
          ",\"eval_ns\":" ++ toString elapsedNs ++
          ",\"per_iter_ns\":" ++ toString perIterNs ++ "}"
        (body, 0)
      else
        let body :=
          "{\"status\":\"FAIL_INCOMPLETE_EXIT\"" ++
          ",\"fault\":\"incompleteExit\"" ++
          ",\"fault_step\":null" ++
          ",\"steps\":" ++ toString summary.steps ++
          ",\"stages\":" ++ toString stages ++
          ",\"group\":\"" ++ groupModeName g ++ "\"" ++
          ",\"tiles_expected\":" ++ toString kTiles ++
          ",\"tiles_produced\":" ++ toString fin.prodIdx ++
          ",\"tiles_consumed\":" ++ toString fin.consIdx ++
          ",\"iters\":" ++ toString iters ++
          ",\"checksum\":" ++ toString checksum ++
          ",\"eval_ns\":" ++ toString elapsedNs ++
          ",\"per_iter_ns\":" ++ toString perIterNs ++ "}"
        (body, 2)

structure SelfTestCase where
  name          : String
  stages        : Nat
  group         : CtaGroupMode
  tiles         : Nat
  ops           : List BlackwellOp
  expectedFault : Option FaultReason

def builtInSelfTests : List SelfTestCase :=
  [ { name := "cutlass_3948_bug", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass3948Bug, expectedFault := some .missingFwdProxyFence },
    { name := "cutlass_3948_fixed", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass3948Fixed, expectedFault := none },
    { name := "cutlass_3947_bug", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass3947Bug, expectedFault := some .tmemScaleFactorRace },
    { name := "cutlass_3947_fixed", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass3947Fixed, expectedFault := none },
    { name := "trtllm_23366_bug", stages := 1, group := .ctaGroup1, tiles := 2,
      ops := traceTrtllm23366Bug, expectedFault := some .missingFwdProxyFence },
    { name := "trtllm_23366_fixed", stages := 1, group := .ctaGroup1, tiles := 2,
      ops := traceTrtllm23366Fixed, expectedFault := none },
    { name := "triton_revproxy_bug", stages := 1, group := .ctaGroup1, tiles := 2,
      ops := traceTritonRevProxyBug, expectedFault := some .missingRevProxyFence },
    { name := "triton_revproxy_fixed", stages := 1, group := .ctaGroup1, tiles := 2,
      ops := traceTritonRevProxyFixed, expectedFault := none },
    { name := "cutlass_2974_bug", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass2974Bug, expectedFault := some .missingTcgen05Fence },
    { name := "cutlass_2974_fixed", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceCutlass2974Fixed, expectedFault := none },
    { name := "ctagroup2_dealloc_bug", stages := 2, group := .ctaGroup2, tiles := 1,
      ops := traceCtaGroup2DeallocBug, expectedFault := some .clusterUnsyncedCtaGroup2 },
    { name := "ctagroup2_dealloc_fixed", stages := 2, group := .ctaGroup2, tiles := 1,
      ops := traceCtaGroup2DeallocFixed, expectedFault := none },
    { name := "b1_parity_wrap_s3_k4_bug", stages := 3, group := .ctaGroup1, tiles := 4,
      ops := traceB1ParityWrapS3K4Bug, expectedFault := some .wrongWaitParity },
    { name := "b3_expect_tx_bug", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceB3ExpectTxBug, expectedFault := some .expectTxMismatch },
    { name := "b4_premature_dealloc_bug", stages := 2, group := .ctaGroup1, tiles := 1,
      ops := traceB4PrematureDeallocBug, expectedFault := some .prematureTmemDealloc },
    { name := "skewed_overlap_s2_k3", stages := 2, group := .ctaGroup1, tiles := 3,
      ops := skewedOverlapS2K3Full, expectedFault := none },
    { name := "skewed_overlap_s3_k4_g2", stages := 3, group := .ctaGroup2, tiles := 4,
      ops := skewedOverlapS3K4Full, expectedFault := none },
    { name := "canonical_tma_s2_k5_g1", stages := 2, group := .ctaGroup1, tiles := 5,
      ops := canonicalTmaPipeline 2 5 128 .ctaGroup1, expectedFault := none },
    { name := "canonical_tma_s3_k7_g2", stages := 3, group := .ctaGroup2, tiles := 7,
      ops := canonicalTmaPipeline 3 7 256 .ctaGroup2, expectedFault := none },
    { name := "canonical_tma_s4_k9_g1", stages := 4, group := .ctaGroup1, tiles := 9,
      ops := canonicalTmaPipeline 4 9 512 .ctaGroup1, expectedFault := none },
    { name := "canonical_cpasync_s7_k15_g2", stages := 7, group := .ctaGroup2, tiles := 15,
      ops := canonicalCpAsyncFencedPipeline 7 15 128 .ctaGroup2, expectedFault := none } ]

def runSelfTests : IO UInt32 := do
  let tAll0 ← IO.monoNanosNow
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  let mut entries : List String := []
  for tc in builtInSelfTests do
    let t0 ← IO.monoNanosNow
    let summary := runTracked (initBlackwell tc.stages tc.group) tc.ops
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    let ok :=
      match tc.expectedFault with
      | some exp => summary.finalState.fault == some exp
      | none => summary.finalState.fault.isNone && cleanBlackwellExit summary.finalState tc.tiles
    if ok then
      passed := passed + 1
    else
      failed := failed + 1
    let gotFault := match summary.finalState.fault with
      | some r => "\"" ++ faultReasonName r ++ "\""
      | none => "null"
    let expFault := match tc.expectedFault with
      | some r => "\"" ++ faultReasonName r ++ "\""
      | none => "null"
    let entry :=
      "{\"name\":\"" ++ tc.name ++ "\"" ++
      ",\"pass\":" ++ (if ok then "true" else "false") ++
      ",\"steps\":" ++ toString summary.steps ++
      ",\"expected_fault\":" ++ expFault ++
      ",\"actual_fault\":" ++ gotFault ++
      ",\"eval_ns\":" ++ toString dt ++ "}"
    entries := entry :: entries
  let tAll1 ← IO.monoNanosNow
  let totalNs := tAll1 - tAll0
  let json :=
    "{\"mode\":\"self_test\"" ++
    ",\"passed\":" ++ toString passed ++
    ",\"failed\":" ++ toString failed ++
    ",\"total\":" ++ toString (passed + failed) ++
    ",\"total_eval_ns\":" ++ toString totalNs ++
    ",\"cases\":[" ++ String.intercalate "," entries.reverse ++ "]}"
  IO.println json
  return if failed == 0 then 0 else 1

structure CliOpts where
  stages    : Option Nat := none
  group     : CtaGroupMode := .ctaGroup1
  tiles     : Option Nat := none
  iters     : Nat := 1
  traceFile : Option String := none
  selfTest  : Bool := false
  showHelp  : Bool := false

def parseArgs (args : List String) : Except String CliOpts :=
  let rec go (opts : CliOpts) : List String → Except String CliOpts
    | [] => .ok opts
    | "--self-test" :: rest => go { opts with selfTest := true } rest
    | "--help" :: rest => go { opts with showHelp := true } rest
    | "-h" :: rest => go { opts with showHelp := true } rest
    | "--stages" :: val :: rest =>
        match val.toNat? with
        | some s =>
            if s >= 1 then go { opts with stages := some s } rest
            else .error "--stages must be >= 1"
        | none => .error s!"invalid --stages value '{val}'"
    | "--group" :: val :: rest =>
        if val == "1" || val == "cta_group::1" then
          go { opts with group := .ctaGroup1 } rest
        else if val == "2" || val == "cta_group::2" then
          go { opts with group := .ctaGroup2 } rest
        else
          .error s!"invalid --group value '{val}' (expected 1 or 2)"
    | "--tiles" :: val :: rest =>
        match val.toNat? with
        | some k => go { opts with tiles := some k } rest
        | none => .error s!"invalid --tiles value '{val}'"
    | "--iters" :: val :: rest =>
        match val.toNat? with
        | some n =>
            if n >= 1 then go { opts with iters := n } rest
            else .error "--iters must be >= 1"
        | none => .error s!"invalid --iters value '{val}'"
    | arg :: rest =>
        if arg.startsWith "-" then
          .error s!"unknown option '{arg}'"
        else
          match opts.traceFile with
          | none => go { opts with traceFile := some arg } rest
          | some _ => .error s!"unexpected extra positional argument '{arg}'"
  go {} args

def usageText : String :=
  "Usage:\n" ++
  "  sm100check --stages S --group 1|2 --tiles K [--iters N] <trace_file>\n" ++
  "  sm100check --self-test\n"

end Sm100CheckCli

def main (args : List String) : IO UInt32 := do
  match Sm100CheckCli.parseArgs args with
  | .error msg =>
      IO.println ("{\"status\":\"CLI_ERROR\",\"message\":\"" ++ Sm100CheckCli.jsonEscape msg ++ "\"}")
      return 1
  | .ok opts =>
      if opts.showHelp then
        IO.println Sm100CheckCli.usageText
        return 0
      else if opts.selfTest then
        Sm100CheckCli.runSelfTests
      else
        match opts.stages, opts.tiles, opts.traceFile with
        | some s, some k, some path =>
            let readRes : Except String String ←
              try
                let content ← IO.FS.readFile path
                pure (.ok content)
              catch e =>
                pure (.error (toString e))
            match readRes with
            | .error ioErr =>
                IO.println ("{\"status\":\"IO_ERROR\",\"message\":\"" ++ Sm100CheckCli.jsonEscape ioErr ++ "\"}")
                return 1
            | .ok content =>
                match Sm100CheckCli.parseTraceText content with
                | .error err =>
                    IO.println ("{\"status\":\"PARSE_ERROR\",\"message\":\"" ++ Sm100CheckCli.jsonEscape err ++ "\"}")
                    return 1
                | .ok ops =>
                    let t0 ← IO.monoNanosNow
                    let (summary, checksum) ← Sm100CheckCli.runBenchIters opts.iters s opts.group ops
                    let t1 ← IO.monoNanosNow
                    let elapsed := t1 - t0
                    let (json, rc) := Sm100CheckCli.formatVerdictJson s k opts.iters checksum opts.group summary elapsed
                    IO.println json
                    return rc
        | _, _, _ =>
            IO.println "{\"status\":\"CLI_ERROR\",\"message\":\"missing required arguments (--stages S --tiles K <trace_file> or --self-test)\"}"
            return 1
