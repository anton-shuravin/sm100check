set_option autoImplicit false

/-!
# Formal Verification of NVIDIA Blackwell (sm_100a / sm_103a) Asynchronous Pipelines

Pure-kernel Lean 4.36.0 formalization of a parametric, non-stuttering 5-mode
protocol automaton for NVIDIA Blackwell Tensor Core (`tcgen05`), asynchronous
TMA / `cp.async`, `mbarrier`, cross-proxy (`generic` <-> `async`) memory
consistency fences, TMEM lifecycle, and `cta_group::1` / `cta_group::2`
cluster synchronization.

Zero Mathlib, zero axioms, zero `sorry`, zero `native_decide`, zero `bv_decide`.
-/

namespace BlackwellSm100

/-! ## 1. MBarrier Model and Core Arithmetic Laws -/

structure MBarrier where
  phase  : Nat
  arrRem : Nat
  txRem  : Int
  deriving Repr, DecidableEq

def mbarInit (expectedArrivals : Nat) : MBarrier :=
  { phase := 0, arrRem := expectedArrivals, txRem := 0 }

def mbarCheckFlip (initArr : Nat) (mb : MBarrier) : MBarrier :=
  if mb.arrRem == 0 && mb.txRem == 0 then
    { phase := (mb.phase + 1) % 2, arrRem := initArr, txRem := 0 }
  else
    mb

def mbarArriveExpectTx (initArr : Nat) (mb : MBarrier) (expectBytes : Nat) : MBarrier :=
  let arr' := if mb.arrRem > 0 then mb.arrRem - 1 else 0
  let tx'  := mb.txRem + (expectBytes : Int)
  mbarCheckFlip initArr { mb with arrRem := arr', txRem := tx' }

def mbarCompleteTx (initArr : Nat) (mb : MBarrier) (txBytes : Nat) : MBarrier :=
  let tx' := mb.txRem - (txBytes : Int)
  mbarCheckFlip initArr { mb with txRem := tx' }

theorem mbarCheckFlip_phase_lt_two (initArr : Nat) (mb : MBarrier)
    (h : mb.phase = 0 ∨ mb.phase = 1) :
    (mbarCheckFlip initArr mb).phase = 0 ∨ (mbarCheckFlip initArr mb).phase = 1 := by
  unfold mbarCheckFlip
  split
  · dsimp only
    omega
  · exact h

theorem mbarArriveExpectTx_phase_lt_two (initArr : Nat) (mb : MBarrier) (e : Nat)
    (h : mb.phase = 0 ∨ mb.phase = 1) :
    (mbarArriveExpectTx initArr mb e).phase = 0 ∨ (mbarArriveExpectTx initArr mb e).phase = 1 := by
  unfold mbarArriveExpectTx
  exact mbarCheckFlip_phase_lt_two initArr _ h

theorem mbarCompleteTx_phase_lt_two (initArr : Nat) (mb : MBarrier) (c : Nat)
    (h : mb.phase = 0 ∨ mb.phase = 1) :
    (mbarCompleteTx initArr mb c).phase = 0 ∨ (mbarCompleteTx initArr mb c).phase = 1 := by
  unfold mbarCompleteTx
  exact mbarCheckFlip_phase_lt_two initArr _ h

/--
Commutativity of `mbarrier.arrive.expect_tx` and `mbarrier.complete_tx` when
`initArr >= 1`, at least one arrival remains (`1 <= mb.arrRem`), and
`arrive.expect_tx` does not immediately flip the phase before a non-zero
`complete_tx` arrives (covering the real hardware case where async DMA
completes before the thread's `arrive.expect_tx`, driving `txRem` negative).
-/
theorem mbar_arrive_complete_comm (initArr : Nat) (mb : MBarrier) (e c : Nat)
    (hInit : 1 ≤ initArr)
    (hArr : 1 ≤ mb.arrRem)
    (hNoEarlyFlip : mb.txRem + (e : Int) ≠ 0 ∨ c = 0) :
    mbarCompleteTx initArr (mbarArriveExpectTx initArr mb e) c =
    mbarArriveExpectTx initArr (mbarCompleteTx initArr mb c) e := by
  rcases mb with ⟨p, a, t⟩
  dsimp only at hArr hNoEarlyFlip
  unfold mbarArriveExpectTx mbarCompleteTx mbarCheckFlip
  have hArrPos : a > 0 := by omega
  have hArrNe0 : (a == 0) = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  simp only [hArrPos, ↓reduceIte, hArrNe0, Bool.false_and, Bool.false_eq_true]
  by_cases hOne : a = 1
  · subst hOne
    simp only [Nat.sub_self, beq_self_eq_true, Bool.true_and]
    rcases hNoEarlyFlip with hNe | rfl
    · have hBeqFalse : ((t + (e : Int)) == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        exact hNe
      simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      have hEq : t + (e : Int) - (c : Int) = t - (c : Int) + (e : Int) := by omega
      rw [hEq]
    · simp only [Int.ofNat_zero, Int.sub_zero]
      by_cases hZero : t + (e : Int) = 0
      · have hInitNe0 : (initArr == 0) = false := by
          cases initArr with
          | zero => omega
          | succ _ => rfl
        have hBeqTrue : ((t + (e : Int)) == 0) = true := by
          simp [hZero]
        simp [hBeqTrue, hInitNe0]
      · have hBeqFalse : ((t + (e : Int)) == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          exact hZero
        simp [hBeqFalse]
  · have hSubNe0 : ((a - 1) == 0) = false := by
      cases h : a - 1 with
      | zero => omega
      | succ _ => rfl
    simp only [hSubNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hEq : t + (e : Int) - (c : Int) = t - (c : Int) + (e : Int) := by omega
    rw [hEq]

/--
Transaction-byte mismatch deadlock law (`Bug B3`): if `expectBytes > 0` and the
completed DMA byte count `dmaBytes != expectBytes`, a single-arrival `mbarrier`
never flips its phase (`phase` remains `0`) and leaves a non-zero residual
transaction counter `txRem = expectBytes - dmaBytes`.
-/
theorem mbar_tx_mismatch_deadlocks (expectBytes dmaBytes : Nat)
    (hExp : 0 < expectBytes) (hNe : dmaBytes ≠ expectBytes) :
    let mb1 := mbarArriveExpectTx 1 (mbarInit 1) expectBytes
    let mb2 := mbarCompleteTx 1 mb1 dmaBytes
    mb2.phase = 0 ∧ mb2.txRem = (expectBytes : Int) - (dmaBytes : Int) ∧ mb2.txRem ≠ 0 := by
  have hExpNe0 : expectBytes ≠ 0 := by omega
  have hMb1 : mbarArriveExpectTx 1 (mbarInit 1) expectBytes =
      { phase := 0, arrRem := 0, txRem := (expectBytes : Int) } := by
    unfold mbarArriveExpectTx mbarInit mbarCheckFlip
    simp [hExpNe0]
  have hMb2 : mbarCompleteTx 1 { phase := 0, arrRem := 0, txRem := (expectBytes : Int) } dmaBytes =
      { phase := 0, arrRem := 0, txRem := (expectBytes : Int) - (dmaBytes : Int) } := by
    unfold mbarCompleteTx mbarCheckFlip
    have hDiffNe : (expectBytes : Int) - (dmaBytes : Int) ≠ 0 := by omega
    simp [hDiffNe]
  dsimp only
  rw [hMb1, hMb2]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  omega

/--
Multi-chunk underflow deadlock law: if a sequence of DMA chunks completes
strictly fewer bytes than `expectBytes`, the `mbarrier` never flips its phase.
-/
theorem mbar_multichunk_underflow_deadlocks (expectBytes : Nat) (chunks : List Nat)
    (hUnder : chunks.sum < expectBytes) :
    let mb0 := mbarArriveExpectTx 1 (mbarInit 1) expectBytes
    let mbFin := chunks.foldl (mbarCompleteTx 1) mb0
    mbFin.phase = 0 ∧ mbFin.arrRem = 0 ∧
      mbFin.txRem = (expectBytes : Int) - (chunks.sum : Int) ∧ mbFin.txRem > 0 := by
  have hStep : ∀ (cs : List Nat) (mb : MBarrier),
      mb.phase = 0 → mb.arrRem = 0 → (cs.sum : Int) < mb.txRem →
      let res := cs.foldl (mbarCompleteTx 1) mb
      res.phase = 0 ∧ res.arrRem = 0 ∧ res.txRem = mb.txRem - (cs.sum : Int) ∧ res.txRem > 0 := by
    intro cs
    induction cs with
    | nil =>
        intro mb hp ha hlt
        simp only [List.foldl_nil, List.sum_nil, Int.natCast_zero] at hlt ⊢
        refine ⟨hp, ha, by omega, hlt⟩
    | cons c rest ih =>
        intro mb hp ha hlt
        simp only [List.foldl_cons, List.sum_cons, Int.natCast_add] at hlt ⊢
        have hNext : mbarCompleteTx 1 mb c = { mb with txRem := mb.txRem - (c : Int) } := by
          unfold mbarCompleteTx mbarCheckFlip
          have hDiffNe : mb.txRem - (c : Int) ≠ 0 := by omega
          simp [ha, hDiffNe]
        rw [hNext]
        have hRec := ih { mb with txRem := mb.txRem - (c : Int) } hp ha (by dsimp only; omega)
        rcases hRec with ⟨hp', ha', htx', hpos'⟩
        refine ⟨hp', ha', ?_, hpos'⟩
        dsimp only at htx'
        omega
  dsimp only
  have hExpNe0 : expectBytes ≠ 0 := by omega
  have hMb0 : mbarArriveExpectTx 1 (mbarInit 1) expectBytes =
      { phase := 0, arrRem := 0, txRem := (expectBytes : Int) } := by
    unfold mbarArriveExpectTx mbarInit mbarCheckFlip
    simp [hExpNe0]
  rw [hMb0]
  exact hStep chunks { phase := 0, arrRem := 0, txRem := (expectBytes : Int) } rfl rfl (by dsimp only; omega)


/-! ## 2. Blackwell sm_100a / sm_103a Protocol State and 5-Mode Automaton -/

inductive ProxyState where
  | clean
  | genericDirty
  | asyncVisible
  | asyncDirty
  deriving Repr, DecidableEq

inductive SlotMode where
  | modeA_Idle
  | modeB_FillInFlight
  | modeC1_FilledGenericDirty
  | modeC2_FilledAsyncVisible
  | modeD_MmaReading
  deriving Repr, DecidableEq

structure StageSlot where
  full          : MBarrier
  empty         : MBarrier
  dmaRem        : Nat
  filling       : Bool
  fillIsGeneric : Bool
  mmaReading    : Bool
  proxy         : ProxyState
  prodEpoch     : Nat
  consEpoch     : Nat
  deriving Repr, DecidableEq

def slotMode (s : StageSlot) : SlotMode :=
  if s.mmaReading then
    .modeD_MmaReading
  else if s.filling then
    .modeB_FillInFlight
  else if s.prodEpoch == s.consEpoch then
    .modeA_Idle
  else
    match s.proxy with
    | .asyncVisible => .modeC2_FilledAsyncVisible
    | _             => .modeC1_FilledGenericDirty

def initSlot : StageSlot :=
  { full          := mbarInit 1
    empty         := mbarInit 1
    dmaRem        := 0
    filling       := false
    fillIsGeneric := false
    mmaReading    := false
    proxy         := .clean
    prodEpoch     := 0
    consEpoch     := 0 }

inductive CtaGroupMode where
  | ctaGroup1
  | ctaGroup2
  deriving Repr, DecidableEq

inductive FaultReason where
  | invalidStage
  | wrongWaitParity
  | expectTxMismatch
  | stageNotReady
  | missingFwdProxyFence
  | missingRevProxyFence
  | tmemScaleFactorRace
  | missingTcgen05Fence
  | prematureTmemDealloc
  | clusterUnsyncedCtaGroup2
  | lifecycleViolation
  deriving Repr, DecidableEq

structure BlackwellState where
  numStages            : Nat
  groupMode            : CtaGroupMode
  stages               : List StageSlot
  prodIdx              : Nat
  consIdx              : Nat
  tmemAlloc0           : Bool
  tmemAlloc1           : Bool
  clusterAllocSynced   : Bool
  clusterDeallocSynced : Bool
  mmaInflight          : Nat
  sfCopyInflight       : Nat
  ldInflight           : Nat
  tcFenceBeforeSync    : Bool
  tcFenceAfterSync     : Bool
  ldCompleted          : Bool
  tmemDealloc0         : Bool
  tmemDealloc1         : Bool
  fault                : Option FaultReason
  deriving Repr, DecidableEq

inductive BlackwellOp where
  | tmemAlloc (cta : Nat)
  | clusterBarrierAlloc
  | tmaBulkIssue (stage waitParity expectBytes dmaBytes : Nat)
  | cpAsyncGenericIssue (stage waitParity expectBytes dmaBytes : Nat)
  | dmaChunkComplete (stage bytes : Nat)
  | genericSmemWrite (stage : Nat)
  | fenceProxyAsync (stage : Nat)
  | fenceProxyReverse (stage : Nat)
  | tcgen05CpStart
  | tcgen05CpEnd
  | tcgen05MmaStart (stage waitParity : Nat)
  | tcgen05MmaEnd (stage : Nat)
  | tcgen05FenceBeforeSync
  | tcgen05FenceAfterSync
  | tcgen05LdIssue
  | tcgen05WaitLd
  | clusterBarrierDealloc
  | tmemDealloc (cta : Nat)
  deriving Repr, DecidableEq

def initBlackwell (numStages : Nat) (groupMode : CtaGroupMode) : BlackwellState :=
  { numStages            := numStages
    groupMode            := groupMode
    stages               := List.replicate numStages initSlot
    prodIdx              := 0
    consIdx              := 0
    tmemAlloc0           := false
    tmemAlloc1           := false
    clusterAllocSynced   := false
    clusterDeallocSynced := false
    mmaInflight          := 0
    sfCopyInflight       := 0
    ldInflight           := 0
    tcFenceBeforeSync    := false
    tcFenceAfterSync     := false
    ldCompleted          := false
    tmemDealloc0         := false
    tmemDealloc1         := false
    fault                := none }

def faultWith (st : BlackwellState) (r : FaultReason) : BlackwellState :=
  { st with fault := some r }

def slotIdle (s : StageSlot) : Bool :=
  !s.filling && !s.mmaReading && s.prodEpoch == s.consEpoch

def allSlotsIdle (stages : List StageSlot) : Bool :=
  stages.all slotIdle

def checkActiveLifecycle (st : BlackwellState) : Option FaultReason :=
  if st.tmemDealloc0 || st.tmemDealloc1 || st.clusterDeallocSynced then
    some .lifecycleViolation
  else
    match st.groupMode with
    | .ctaGroup1 =>
        if st.tmemAlloc0 then none else some .lifecycleViolation
    | .ctaGroup2 =>
        if st.tmemAlloc0 && st.tmemAlloc1 && st.clusterAllocSynced then
          none
        else if st.tmemAlloc0 || st.tmemAlloc1 then
          some .clusterUnsyncedCtaGroup2
        else
          some .lifecycleViolation

def tmemFullyDeallocated (st : BlackwellState) : Bool :=
  match st.groupMode with
  | .ctaGroup1 =>
      st.tmemAlloc0 && st.tmemDealloc0
  | .ctaGroup2 =>
      st.tmemAlloc0 && st.tmemAlloc1 && st.clusterAllocSynced &&
      st.clusterDeallocSynced && st.tmemDealloc0 && st.tmemDealloc1

def cleanBlackwellExit (st : BlackwellState) (kTiles : Nat) : Bool :=
  st.fault.isNone &&
  st.prodIdx == kTiles &&
  st.consIdx == kTiles &&
  st.mmaInflight == 0 &&
  st.sfCopyInflight == 0 &&
  st.ldInflight == 0 &&
  st.ldCompleted &&
  allSlotsIdle st.stages &&
  tmemFullyDeallocated st


/-! ## 3. Non-Stuttering Small-Step Transition Semantics -/

def stepTmemAlloc (st : BlackwellState) (cta : Nat) : BlackwellState :=
  if st.tmemDealloc0 || st.tmemDealloc1 || st.clusterDeallocSynced then
    faultWith st .lifecycleViolation
  else if cta == 0 then
    if st.tmemAlloc0 then faultWith st .lifecycleViolation
    else { st with tmemAlloc0 := true }
  else if cta == 1 then
    if st.groupMode == .ctaGroup1 || st.tmemAlloc1 then
      faultWith st .lifecycleViolation
    else
      { st with tmemAlloc1 := true }
  else
    faultWith st .lifecycleViolation

def stepClusterBarrierAlloc (st : BlackwellState) : BlackwellState :=
  if st.groupMode == .ctaGroup1 || st.clusterAllocSynced ||
     st.tmemDealloc0 || st.tmemDealloc1 || st.clusterDeallocSynced then
    faultWith st .lifecycleViolation
  else if !st.tmemAlloc0 || !st.tmemAlloc1 then
    faultWith st .clusterUnsyncedCtaGroup2
  else
    { st with clusterAllocSynced := true }

def stepTmaBulkIssue (st : BlackwellState) (stage waitParity expectBytes dmaBytes : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if st.numStages == 0 then
            faultWith st .invalidStage
          else if stage != st.prodIdx % st.numStages then
            faultWith st .stageNotReady
          else if slot.filling || slot.mmaReading || slot.prodEpoch != slot.consEpoch then
            faultWith st .stageNotReady
          else if waitParity != slot.empty.phase || waitParity != slot.prodEpoch % 2 then
            faultWith st .wrongWaitParity
          else if expectBytes != dmaBytes then
            faultWith st .expectTxMismatch
          else if slot.proxy == .genericDirty then
            faultWith st .missingFwdProxyFence
          else
            let slot' : StageSlot := { slot with
              full          := mbarArriveExpectTx 1 slot.full expectBytes
              dmaRem        := dmaBytes
              filling       := true
              fillIsGeneric := false
            }
            { st with
              stages  := st.stages.set stage slot'
              prodIdx := st.prodIdx + 1
            }

def stepCpAsyncGenericIssue (st : BlackwellState) (stage waitParity expectBytes dmaBytes : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if st.numStages == 0 then
            faultWith st .invalidStage
          else if stage != st.prodIdx % st.numStages then
            faultWith st .stageNotReady
          else if slot.filling || slot.mmaReading || slot.prodEpoch != slot.consEpoch then
            faultWith st .stageNotReady
          else if waitParity != slot.empty.phase || waitParity != slot.prodEpoch % 2 then
            faultWith st .wrongWaitParity
          else if expectBytes != dmaBytes then
            faultWith st .expectTxMismatch
          else if slot.proxy == .asyncDirty then
            faultWith st .missingRevProxyFence
          else
            let slot' : StageSlot := { slot with
              full          := mbarArriveExpectTx 1 slot.full expectBytes
              dmaRem        := dmaBytes
              filling       := true
              fillIsGeneric := true
            }
            { st with
              stages  := st.stages.set stage slot'
              prodIdx := st.prodIdx + 1
            }

def stepDmaChunkComplete (st : BlackwellState) (stage bytes : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if !slot.filling || slot.mmaReading then
            faultWith st .stageNotReady
          else if bytes > slot.dmaRem then
            faultWith st .stageNotReady
          else if slot.dmaRem > 0 && bytes == 0 then
            faultWith st .stageNotReady
          else
            let full' := mbarCompleteTx 1 slot.full bytes
            let rem'  := slot.dmaRem - bytes
            let slot' : StageSlot :=
              if rem' == 0 then
                { slot with
                  full          := full'
                  dmaRem        := 0
                  filling       := false
                  fillIsGeneric := false
                  proxy         := if slot.fillIsGeneric then .genericDirty else .asyncVisible
                  prodEpoch     := slot.prodEpoch + 1
                }
              else
                { slot with
                  full   := full'
                  dmaRem := rem'
                }
            { st with stages := st.stages.set stage slot' }

def stepGenericSmemWrite (st : BlackwellState) (stage : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if slot.filling || slot.mmaReading then
            faultWith st .stageNotReady
          else if slot.proxy == .asyncDirty then
            faultWith st .missingRevProxyFence
          else
            let slot' := { slot with proxy := .genericDirty }
            { st with stages := st.stages.set stage slot' }

def stepFenceProxyAsync (st : BlackwellState) (stage : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if slot.filling || slot.mmaReading then
            faultWith st .stageNotReady
          else if slot.proxy == .asyncDirty then
            faultWith st .missingRevProxyFence
          else if slot.proxy == .genericDirty then
            let slot' := { slot with proxy := .asyncVisible }
            { st with stages := st.stages.set stage slot' }
          else
            st

def stepFenceProxyReverse (st : BlackwellState) (stage : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if slot.filling || slot.mmaReading || slot.prodEpoch != slot.consEpoch then
            faultWith st .stageNotReady
          else
            let slot' := { slot with proxy := .clean }
            { st with stages := st.stages.set stage slot' }

def stepTcgen05CpStart (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if st.mmaInflight > 0 then
        faultWith st .tmemScaleFactorRace
      else if st.ldInflight > 0 then
        faultWith st .stageNotReady
      else
        { st with
          sfCopyInflight    := st.sfCopyInflight + 1
          tcFenceBeforeSync := false
          tcFenceAfterSync  := false
          ldCompleted       := false
        }

def stepTcgen05CpEnd (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if st.sfCopyInflight == 0 then
        faultWith st .stageNotReady
      else
        { st with sfCopyInflight := st.sfCopyInflight - 1 }

def stepTcgen05MmaStart (st : BlackwellState) (stage waitParity : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if st.numStages == 0 then
            faultWith st .invalidStage
          else if st.sfCopyInflight > 0 then
            faultWith st .tmemScaleFactorRace
          else if st.ldInflight > 0 then
            faultWith st .stageNotReady
          else if stage != st.consIdx % st.numStages then
            faultWith st .stageNotReady
          else if slot.filling || slot.mmaReading || slot.prodEpoch != slot.consEpoch + 1 then
            faultWith st .stageNotReady
          else if waitParity != slot.full.phase || waitParity != 1 - (slot.consEpoch % 2) then
            faultWith st .wrongWaitParity
          else if slot.proxy != .asyncVisible then
            faultWith st .missingFwdProxyFence
          else
            let slot' := { slot with mmaReading := true }
            { st with
              stages            := st.stages.set stage slot'
              consIdx           := st.consIdx + 1
              mmaInflight       := st.mmaInflight + 1
              tcFenceBeforeSync := false
              tcFenceAfterSync  := false
              ldCompleted       := false
            }

def stepTcgen05MmaEnd (st : BlackwellState) (stage : Nat) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      match st.stages[stage]? with
      | none => faultWith st .invalidStage
      | some slot =>
          if !slot.mmaReading || st.mmaInflight == 0 then
            faultWith st .stageNotReady
          else
            let slot' := { slot with
              empty      := mbarArriveExpectTx 1 slot.empty 0
              mmaReading := false
              proxy      := .asyncDirty
              consEpoch  := slot.consEpoch + 1
            }
            { st with
              stages            := st.stages.set stage slot'
              mmaInflight       := st.mmaInflight - 1
              tcFenceBeforeSync := false
              tcFenceAfterSync  := false
              ldCompleted       := false
            }

def stepTcgen05FenceBeforeSync (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if st.mmaInflight > 0 || st.sfCopyInflight > 0 || st.ldInflight > 0 || st.consIdx == 0 then
        faultWith st .missingTcgen05Fence
      else
        { st with tcFenceBeforeSync := true }

def stepTcgen05FenceAfterSync (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if !st.tcFenceBeforeSync || st.mmaInflight > 0 || st.sfCopyInflight > 0 || st.ldInflight > 0 then
        faultWith st .missingTcgen05Fence
      else
        { st with tcFenceAfterSync := true }

def stepTcgen05LdIssue (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if !st.tcFenceBeforeSync || !st.tcFenceAfterSync || st.mmaInflight > 0 || st.sfCopyInflight > 0 then
        faultWith st .missingTcgen05Fence
      else
        { st with
          ldInflight  := st.ldInflight + 1
          ldCompleted := false
        }

def stepTcgen05WaitLd (st : BlackwellState) : BlackwellState :=
  match checkActiveLifecycle st with
  | some r => faultWith st r
  | none =>
      if st.ldInflight == 0 then
        faultWith st .stageNotReady
      else
        { st with
          ldInflight  := 0
          ldCompleted := true
        }

def stepClusterBarrierDealloc (st : BlackwellState) : BlackwellState :=
  if st.groupMode == .ctaGroup1 || st.tmemDealloc0 || st.tmemDealloc1 || st.clusterDeallocSynced then
    faultWith st .lifecycleViolation
  else if !st.tmemAlloc0 || !st.tmemAlloc1 || !st.clusterAllocSynced then
    faultWith st .clusterUnsyncedCtaGroup2
  else if !(st.ldCompleted && st.prodIdx == st.consIdx &&
            st.mmaInflight == 0 && st.sfCopyInflight == 0 &&
            st.ldInflight == 0 && allSlotsIdle st.stages) then
    faultWith st .prematureTmemDealloc
  else
    { st with clusterDeallocSynced := true }

def stepTmemDealloc (st : BlackwellState) (cta : Nat) : BlackwellState :=
  if cta >= 2 || (cta == 1 && st.groupMode == .ctaGroup1) then
    faultWith st .lifecycleViolation
  else if (cta == 0 && (!st.tmemAlloc0 || st.tmemDealloc0)) ||
          (cta == 1 && (!st.tmemAlloc1 || st.tmemDealloc1)) then
    faultWith st .lifecycleViolation
  else if !(st.ldCompleted && st.prodIdx == st.consIdx &&
            st.mmaInflight == 0 && st.sfCopyInflight == 0 &&
            st.ldInflight == 0 && allSlotsIdle st.stages) then
    faultWith st .prematureTmemDealloc
  else if st.groupMode == .ctaGroup2 &&
          !(st.tmemAlloc0 && st.tmemAlloc1 && st.clusterAllocSynced && st.clusterDeallocSynced) then
    faultWith st .clusterUnsyncedCtaGroup2
  else if cta == 0 then
    { st with tmemDealloc0 := true }
  else
    { st with tmemDealloc1 := true }

def stepBlackwell (st : BlackwellState) (op : BlackwellOp) : BlackwellState :=
  if st.fault.isSome then
    st
  else
    match op with
    | .tmemAlloc cta => stepTmemAlloc st cta
    | .clusterBarrierAlloc => stepClusterBarrierAlloc st
    | .tmaBulkIssue stage waitParity expectBytes dmaBytes =>
        stepTmaBulkIssue st stage waitParity expectBytes dmaBytes
    | .cpAsyncGenericIssue stage waitParity expectBytes dmaBytes =>
        stepCpAsyncGenericIssue st stage waitParity expectBytes dmaBytes
    | .dmaChunkComplete stage bytes => stepDmaChunkComplete st stage bytes
    | .genericSmemWrite stage => stepGenericSmemWrite st stage
    | .fenceProxyAsync stage => stepFenceProxyAsync st stage
    | .fenceProxyReverse stage => stepFenceProxyReverse st stage
    | .tcgen05CpStart => stepTcgen05CpStart st
    | .tcgen05CpEnd => stepTcgen05CpEnd st
    | .tcgen05MmaStart stage waitParity => stepTcgen05MmaStart st stage waitParity
    | .tcgen05MmaEnd stage => stepTcgen05MmaEnd st stage
    | .tcgen05FenceBeforeSync => stepTcgen05FenceBeforeSync st
    | .tcgen05FenceAfterSync => stepTcgen05FenceAfterSync st
    | .tcgen05LdIssue => stepTcgen05LdIssue st
    | .tcgen05WaitLd => stepTcgen05WaitLd st
    | .clusterBarrierDealloc => stepClusterBarrierDealloc st
    | .tmemDealloc cta => stepTmemDealloc st cta

def runBlackwell (st : BlackwellState) (ops : List BlackwellOp) : BlackwellState :=
  ops.foldl stepBlackwell st

theorem runBlackwell_nil (st : BlackwellState) :
    runBlackwell st [] = st := rfl

theorem runBlackwell_cons (st : BlackwellState) (op : BlackwellOp) (ops : List BlackwellOp) :
    runBlackwell st (op :: ops) = runBlackwell (stepBlackwell st op) ops := rfl

theorem runBlackwell_append (st : BlackwellState) (xs ys : List BlackwellOp) :
    runBlackwell st (xs ++ ys) = runBlackwell (runBlackwell st xs) ys := by
  unfold runBlackwell
  exact List.foldl_append


/-! ## 4. Sticky Absorbing Fault Law -/

theorem stepBlackwell_absorbing (st : BlackwellState) (r : FaultReason) (op : BlackwellOp)
    (hFault : st.fault = some r) :
    stepBlackwell st op = st := by
  unfold stepBlackwell
  simp [hFault]

theorem sticky_fault_absorbing (st : BlackwellState) (r : FaultReason) (ops : List BlackwellOp)
    (hFault : st.fault = some r) :
    (runBlackwell st ops).fault = some r ∧ runBlackwell st ops = st := by
  induction ops with
  | nil =>
      exact ⟨hFault, rfl⟩
  | cons op rest ih =>
      rw [runBlackwell_cons, stepBlackwell_absorbing st r op hFault]
      exact ih


/-! ## 5. Theorem 1: Protocol Monitor Soundness (SMEM / Proxy / TMEM / Cluster Safety) -/

def StageValid (s : StageSlot) : Prop :=
  (s.filling = false ∨ s.mmaReading = false) ∧
  (s.mmaReading = true → s.proxy = .asyncVisible) ∧
  (s.filling = false → s.dmaRem = 0) ∧
  (s.prodEpoch = s.consEpoch ∨ s.prodEpoch = s.consEpoch + 1) ∧
  (s.filling = true → s.prodEpoch = s.consEpoch) ∧
  (s.mmaReading = true → s.prodEpoch = s.consEpoch + 1) ∧
  (s.filling = false ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch + 1 →
    s.proxy = .genericDirty ∨ s.proxy = .asyncVisible) ∧
  (s.full.phase = 0 ∨ s.full.phase = 1) ∧
  (s.empty.phase = 0 ∨ s.empty.phase = 1)

/--
Every valid stage slot lies in exactly one of the 5 disjoint modes of the
paper's 5-mode protocol automaton.
-/
theorem stageValid_exact_5mode_partition (s : StageSlot) (hv : StageValid s) :
    match slotMode s with
    | .modeA_Idle =>
        s.filling = false ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch ∧ s.dmaRem = 0
    | .modeB_FillInFlight =>
        s.filling = true ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch
    | .modeC1_FilledGenericDirty =>
        s.filling = false ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch + 1 ∧
        s.proxy = .genericDirty ∧ s.dmaRem = 0
    | .modeC2_FilledAsyncVisible =>
        s.filling = false ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch + 1 ∧
        s.proxy = .asyncVisible ∧ s.dmaRem = 0
    | .modeD_MmaReading =>
        s.filling = false ∧ s.mmaReading = true ∧ s.prodEpoch = s.consEpoch + 1 ∧
        s.proxy = .asyncVisible ∧ s.dmaRem = 0 := by
  rcases hv with ⟨hDisj, hMmaVis, hRem, hEp, hFillEp, hMmaEp, hCProxy, _, _⟩
  unfold slotMode
  cases hMma : s.mmaReading with
  | true =>
      have hFillF : s.filling = false := by
        rcases hDisj with hF | hM
        · exact hF
        · rw [hMma] at hM; cases hM
      exact ⟨hFillF, rfl, hMmaEp hMma, hMmaVis hMma, hRem hFillF⟩
  | false =>
      cases hFill : s.filling with
      | true =>
          exact ⟨rfl, rfl, hFillEp hFill⟩
      | false =>
          by_cases hEq : s.prodEpoch = s.consEpoch
          · simp [hEq, hRem hFill]
          · have hSucc : s.prodEpoch = s.consEpoch + 1 := by
              rcases hEp with h0 | h1
              · exact False.elim (hEq h0)
              · exact h1
            have hP := hCProxy ⟨hFill, hMma, hSucc⟩
            rcases hP with hGD | hAV
            · simp [hGD, hSucc, hRem hFill]
            · simp [hAV, hSucc, hRem hFill]

def countMmaReading : List StageSlot → Nat
  | []      => 0
  | s :: xs => (if s.mmaReading then 1 else 0) + countMmaReading xs

theorem countMmaReading_replicate_init (n : Nat) :
    countMmaReading (List.replicate n initSlot) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, countMmaReading, ih]
      rfl

theorem countMmaReading_set_same (xs : List StageSlot) (idx : Nat) (s s' : StageSlot)
    (hGet : xs[idx]? = some s) (hEq : s'.mmaReading = s.mmaReading) :
    countMmaReading (xs.set idx s') = countMmaReading xs := by
  induction xs generalizing idx with
  | nil => simp at hGet
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
          subst hGet
          simp [List.set_cons_zero, countMmaReading, hEq]
      | succ k =>
          simp only [List.getElem?_cons_succ] at hGet
          simp [List.set_cons_succ, countMmaReading, ih k hGet]

theorem countMmaReading_set_inc (xs : List StageSlot) (idx : Nat) (s s' : StageSlot)
    (hGet : xs[idx]? = some s) (hOld : s.mmaReading = false) (hNew : s'.mmaReading = true) :
    countMmaReading (xs.set idx s') = countMmaReading xs + 1 := by
  induction xs generalizing idx with
  | nil => simp at hGet
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
          subst hGet
          simp [List.set_cons_zero, countMmaReading, hOld, hNew]
          omega
      | succ k =>
          simp only [List.getElem?_cons_succ] at hGet
          simp only [List.set_cons_succ, countMmaReading, ih k hGet]
          omega

theorem countMmaReading_set_dec (xs : List StageSlot) (idx : Nat) (s s' : StageSlot)
    (hGet : xs[idx]? = some s) (hOld : s.mmaReading = true) (hNew : s'.mmaReading = false) :
    countMmaReading (xs.set idx s') = countMmaReading xs - 1 ∧ 1 ≤ countMmaReading xs := by
  induction xs generalizing idx with
  | nil => simp at hGet
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
          subst hGet
          simp [List.set_cons_zero, countMmaReading, hOld, hNew]
      | succ k =>
          simp only [List.getElem?_cons_succ] at hGet
          have ⟨hRec, hPos⟩ := ih k hGet
          simp only [List.set_cons_succ, countMmaReading, hRec]
          omega

theorem forall_mem_set {α : Type} (P : α → Prop) (xs : List α) (idx : Nat) (v : α)
    (hAll : ∀ x ∈ xs, P x) (hv : P v) :
    ∀ x ∈ xs.set idx v, P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hOld | rfl
  · exact hAll x hOld
  · exact hv

theorem mem_of_getElem?_eq_some {α : Type} {xs : List α} {idx : Nat} {v : α}
    (h : xs[idx]? = some v) : v ∈ xs := by
  rw [List.getElem?_eq_some_iff] at h
  rcases h with ⟨hlt, rfl⟩
  exact List.getElem_mem hlt

theorem allSlotsIdle_iff (stages : List StageSlot) :
    allSlotsIdle stages = true ↔
      ∀ s ∈ stages, s.filling = false ∧ s.mmaReading = false ∧ s.prodEpoch = s.consEpoch := by
  unfold allSlotsIdle slotIdle
  rw [List.all_eq_true]
  constructor
  · intro h s hs
    have h1 := h s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · intro h s hs
    rcases h s hs with ⟨hf, hm, he⟩
    simp [hf, hm, he]

def BlackwellInv (S : Nat) (g : CtaGroupMode) (st : BlackwellState) : Prop :=
  st.fault = none →
    st.numStages = S ∧
    st.groupMode = g ∧
    st.stages.length = S ∧
    (∀ s ∈ st.stages, StageValid s) ∧
    st.mmaInflight = countMmaReading st.stages ∧
    (st.mmaInflight > 0 → st.sfCopyInflight = 0 ∧ st.ldInflight = 0) ∧
    (st.sfCopyInflight > 0 → st.mmaInflight = 0 ∧ st.ldInflight = 0) ∧
    (st.ldInflight > 0 → st.mmaInflight = 0 ∧ st.sfCopyInflight = 0) ∧
    (st.tmemDealloc0 = true →
      st.mmaInflight = 0 ∧
      st.sfCopyInflight = 0 ∧
      st.ldInflight = 0 ∧
      st.ldCompleted = true ∧
      (∀ s ∈ st.stages, s.filling = false ∧ s.mmaReading = false) ∧
      (g = .ctaGroup2 → st.tmemAlloc1 = true ∧ st.clusterDeallocSynced = true))

theorem initSlot_valid : StageValid initSlot := by
  unfold StageValid initSlot mbarInit
  refine ⟨Or.inl rfl, ?_, ?_, Or.inl rfl, ?_, ?_, ?_, Or.inl rfl, Or.inl rfl⟩ <;> simp

theorem initBlackwell_inv (S : Nat) (g : CtaGroupMode) :
    BlackwellInv S g (initBlackwell S g) := by
  intro _
  refine ⟨rfl, rfl, List.length_replicate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [initBlackwell, List.mem_replicate] at hs
    rw [hs.2]
    exact initSlot_valid
  · simp [initBlackwell, countMmaReading_replicate_init]
  · simp [initBlackwell]
  · simp [initBlackwell]
  · simp [initBlackwell]
  · simp [initBlackwell]

private theorem checkActiveLifecycle_none_implies_not_dealloc0 {st : BlackwellState}
    (h : checkActiveLifecycle st = none) :
    st.tmemDealloc0 = false := by
  unfold checkActiveLifecycle at h
  cases hd0 : st.tmemDealloc0 with
  | false => rfl
  | true => simp [hd0] at h

private theorem ite_bool_fault_none {c : Bool} {st k : BlackwellState} {r : FaultReason}
    (h : (if c = true then faultWith st r else k).fault = none) :
    c = false ∧ k.fault = none := by
  cases hc : c with
  | true => simp [hc, faultWith] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem ite_prop_fault_none {P : Prop} [Decidable P] {st k : BlackwellState} {r : FaultReason}
    (h : (if P then faultWith st r else k).fault = none) :
    ¬ P ∧ k.fault = none := by
  by_cases hp : P
  · simp [hp, faultWith] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private theorem or_eq_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a <;> simp at h ⊢

private theorem or_eq_false_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a <;> cases b <;> simp at h ⊢

private theorem stepTmemAlloc_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState) (cta : Nat)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTmemAlloc st cta) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepTmemAlloc at hF ⊢
  have ⟨h1, hF⟩ := ite_bool_fault_none hF
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  have hd0F : st.tmemDealloc0 = false := or_eq_false_left (or_eq_false_left h1)
  by_cases hC0 : (cta == 0) = true
  · simp only [hC0, ↓reduceIte] at hF ⊢
    have ⟨h2, _⟩ := ite_bool_fault_none hF
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
    intro hd0; rw [hd0F] at hd0; cases hd0
  · simp only [hC0] at hF ⊢
    by_cases hC1 : (cta == 1) = true
    · simp only [hC1, ↓reduceIte] at hF ⊢
      have ⟨h2, _⟩ := ite_bool_fault_none hF
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
      intro hd0; rw [hd0F] at hd0; cases hd0
    · simp only [hC1, faultWith] at hF
      cases hF

private theorem stepClusterBarrierAlloc_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepClusterBarrierAlloc st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepClusterBarrierAlloc at hF ⊢
  have ⟨h1, hF⟩ := ite_bool_fault_none hF
  have ⟨h2, _⟩ := ite_bool_fault_none hF
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  have hd0F : st.tmemDealloc0 = false :=
    or_eq_false_right (or_eq_false_left (or_eq_false_left h1))
  refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
  intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTmaBulkIssue_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage waitParity expectBytes dmaBytes : Nat)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTmaBulkIssue st stage waitParity expectBytes dmaBytes) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepTmaBulkIssue at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, hF⟩ := ite_bool_fault_none hF
          have ⟨h3, hF⟩ := ite_bool_fault_none hF
          have ⟨h4, hF⟩ := ite_bool_fault_none hF
          have ⟨h5, hF⟩ := ite_bool_fault_none hF
          have ⟨h6, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, _, _, _, _, _, hFP, hEP⟩
          have hNotMma : slot.mmaReading = false := or_eq_false_right (or_eq_false_left h3)
          have hEpNeF : (slot.prodEpoch != slot.consEpoch) = false := or_eq_false_right h3
          have hEpEq : slot.prodEpoch = slot.consEpoch := by
            simp only [bne_eq_false_iff_eq] at hEpNeF
            exact hEpNeF
          let slot' : StageSlot := { slot with
            full          := mbarArriveExpectTx 1 slot.full expectBytes
            dmaRem        := dmaBytes
            filling       := true
            fillIsGeneric := false
          }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inr hNotMma, ?_, ?_, Or.inl hEpEq, ?_, ?_, ?_,
              mbarArriveExpectTx_phase_lt_two 1 slot.full expectBytes hFP, hEP⟩
            · intro hm; simp [slot', hNotMma] at hm
            · intro hf; simp [slot'] at hf
            · intro _; exact hEpEq
            · intro hm; simp [slot', hNotMma] at hm
            · intro h; simp [slot'] at h
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
          · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepCpAsyncGenericIssue_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage waitParity expectBytes dmaBytes : Nat)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepCpAsyncGenericIssue st stage waitParity expectBytes dmaBytes) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepCpAsyncGenericIssue at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, hF⟩ := ite_bool_fault_none hF
          have ⟨h3, hF⟩ := ite_bool_fault_none hF
          have ⟨h4, hF⟩ := ite_bool_fault_none hF
          have ⟨h5, hF⟩ := ite_bool_fault_none hF
          have ⟨h6, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, _, _, _, _, _, hFP, hEP⟩
          have hNotMma : slot.mmaReading = false := or_eq_false_right (or_eq_false_left h3)
          have hEpNeF : (slot.prodEpoch != slot.consEpoch) = false := or_eq_false_right h3
          have hEpEq : slot.prodEpoch = slot.consEpoch := by
            simp only [bne_eq_false_iff_eq] at hEpNeF
            exact hEpNeF
          let slot' : StageSlot := { slot with
            full          := mbarArriveExpectTx 1 slot.full expectBytes
            dmaRem        := dmaBytes
            filling       := true
            fillIsGeneric := true
          }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inr hNotMma, ?_, ?_, Or.inl hEpEq, ?_, ?_, ?_,
              mbarArriveExpectTx_phase_lt_two 1 slot.full expectBytes hFP, hEP⟩
            · intro hm; simp [slot', hNotMma] at hm
            · intro hf; simp [slot'] at hf
            · intro _; exact hEpEq
            · intro hm; simp [slot', hNotMma] at hm
            · intro h; simp [slot'] at h
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
          · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepDmaChunkComplete_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage bytes : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepDmaChunkComplete st stage bytes) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepDmaChunkComplete at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, hF⟩ := ite_prop_fault_none hF
          have ⟨h3, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, _, _, hFillEp, _, _, hFP, hEP⟩
          have hNotFillF : (!slot.filling) = false := or_eq_false_left h1
          have hFillT : slot.filling = true := by
            cases h : slot.filling with
            | true => rfl
            | false => simp [h] at hNotFillF
          have hNotMma : slot.mmaReading = false := or_eq_false_right h1
          have hEpEq : slot.prodEpoch = slot.consEpoch := hFillEp hFillT
          by_cases hRem0 : slot.dmaRem - bytes = 0
          · have hBeq0 : (slot.dmaRem - bytes == 0) = true := by simp [hRem0]
            simp only [hBeq0, ↓reduceIte]
            let slot' : StageSlot := { slot with
              full          := mbarCompleteTx 1 slot.full bytes
              dmaRem        := 0
              filling       := false
              fillIsGeneric := false
              proxy         := if slot.fillIsGeneric then .genericDirty else .asyncVisible
              prodEpoch     := slot.prodEpoch + 1
            }
            have hProxyOk : slot'.proxy = .genericDirty ∨ slot'.proxy = .asyncVisible := by
              cases slot.fillIsGeneric <;> simp [slot']
            have hSlot'V : StageValid slot' := by
              refine ⟨Or.inl rfl, ?_, ?_, Or.inr (by dsimp only [slot']; omega), ?_, ?_, ?_,
                mbarCompleteTx_phase_lt_two 1 slot.full bytes hFP, hEP⟩
              · intro hm; simp [slot', hNotMma] at hm
              · intro _; rfl
              · intro hf; simp [slot'] at hf
              · intro hm; simp [slot', hNotMma] at hm
              · intro _; exact hProxyOk
            refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
              forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
              ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
            · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
            · intro hd0; rw [hd0F] at hd0; cases hd0
          · have hBeqF : (slot.dmaRem - bytes == 0) = false := by simp [hRem0]
            simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
            let slot' : StageSlot := { slot with
              full   := mbarCompleteTx 1 slot.full bytes
              dmaRem := slot.dmaRem - bytes
            }
            have hSlot'V : StageValid slot' := by
              refine ⟨Or.inr hNotMma, ?_, ?_, Or.inl hEpEq, ?_, ?_, ?_,
                mbarCompleteTx_phase_lt_two 1 slot.full bytes hFP, hEP⟩
              · intro hm; simp [slot', hNotMma] at hm
              · intro hf; simp [slot', hFillT] at hf
              · intro _; exact hEpEq
              · intro hm; simp [slot', hNotMma] at hm
              · intro h; simp [slot', hFillT] at h
            refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
              forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
              ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
            · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
            · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepGenericSmemWrite_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepGenericSmemWrite st stage) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepGenericSmemWrite at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, hRem, hEp, _, _, _, hFP, hEP⟩
          have hNotFill : slot.filling = false := or_eq_false_left h1
          have hNotMma : slot.mmaReading = false := or_eq_false_right h1
          let slot' : StageSlot := { slot with proxy := .genericDirty }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inl hNotFill, ?_, ?_, hEp, ?_, ?_, ?_, hFP, hEP⟩
            · intro hm; simp [slot', hNotMma] at hm
            · intro _; exact hRem hNotFill
            · intro hf; simp [slot', hNotFill] at hf
            · intro hm; simp [slot', hNotMma] at hm
            · intro _; exact Or.inl rfl
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
          · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepFenceProxyAsync_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepFenceProxyAsync st stage) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, hDealloc0⟩
  unfold stepFenceProxyAsync at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          by_cases hGD : (slot.proxy == .genericDirty) = true
          · simp only [hGD, ↓reduceIte]
            have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
            rcases hSlotV with ⟨_, _, hRem, hEp, _, _, _, hFP, hEP⟩
            have hNotFill : slot.filling = false := or_eq_false_left h1
            have hNotMma : slot.mmaReading = false := or_eq_false_right h1
            let slot' : StageSlot := { slot with proxy := .asyncVisible }
            have hSlot'V : StageValid slot' := by
              refine ⟨Or.inl hNotFill, ?_, ?_, hEp, ?_, ?_, ?_, hFP, hEP⟩
              · intro _; rfl
              · intro _; exact hRem hNotFill
              · intro hf; simp [slot', hNotFill] at hf
              · intro hm; simp [slot', hNotMma] at hm
              · intro _; exact Or.inr rfl
            refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
              forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
              ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
            · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
            · intro hd0; rw [hd0F] at hd0; cases hd0
          · simp only [hGD]
            exact ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, hDealloc0⟩

private theorem stepFenceProxyReverse_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepFenceProxyReverse st stage) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepFenceProxyReverse at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, _⟩ := ite_bool_fault_none hF
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, hRem, _, _, _, _, hFP, hEP⟩
          have hNotFill : slot.filling = false := or_eq_false_left (or_eq_false_left h1)
          have hNotMma : slot.mmaReading = false := or_eq_false_right (or_eq_false_left h1)
          have hEpNeF : (slot.prodEpoch != slot.consEpoch) = false := or_eq_false_right h1
          have hEpEq : slot.prodEpoch = slot.consEpoch := by
            simp only [bne_eq_false_iff_eq] at hEpNeF
            exact hEpNeF
          let slot' : StageSlot := { slot with proxy := .clean }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inl hNotFill, ?_, ?_, Or.inl hEpEq, ?_, ?_, ?_, hFP, hEP⟩
            · intro hm; simp [slot', hNotMma] at hm
            · intro _; exact hRem hNotFill
            · intro hf; simp [slot', hNotFill] at hf
            · intro hm; simp [slot', hNotMma] at hm
            · intro ⟨_, _, hSucc⟩; simp [slot'] at hSucc; omega
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, hMmaEx, hSfEx, hLdEx, ?_⟩
          · rw [countMmaReading_set_same st.stages stage slot slot' hGet rfl]; exact hCnt
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05CpStart_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05CpStart st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, _, _, _, _⟩
  unfold stepTcgen05CpStart at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, hF⟩ := ite_prop_fault_none hF
      have ⟨h2, _⟩ := ite_prop_fault_none hF
      simp only [h1, h2, ↓reduceIte]
      have hMma0 : st.mmaInflight = 0 := by omega
      have hLd0 : st.ldInflight = 0 := by omega
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, ?_, ?_, ?_, ?_⟩
      · intro h; dsimp only at h
      · intro _; exact ⟨hMma0, hLd0⟩
      · intro h; dsimp only at h
      · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05CpEnd_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05CpEnd st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, _, hSfEx, _, _⟩
  unfold stepTcgen05CpEnd at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, _⟩ := ite_bool_fault_none hF
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hPos : st.sfCopyInflight > 0 := by
        cases h : st.sfCopyInflight with
        | zero => simp [h] at h1
        | succ _ => omega
      have ⟨hMma0, hLd0⟩ := hSfEx hPos
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, ?_, ?_, ?_, ?_⟩
      · intro h; omega
      · intro _; exact ⟨hMma0, hLd0⟩
      · intro h; omega
      · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05MmaStart_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage waitParity : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05MmaStart st stage waitParity) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, _, _, _, _⟩
  unfold stepTcgen05MmaStart at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, hF⟩ := ite_bool_fault_none hF
          have ⟨h2, hF⟩ := ite_prop_fault_none hF
          have ⟨h3, hF⟩ := ite_prop_fault_none hF
          have ⟨h4, hF⟩ := ite_bool_fault_none hF
          have ⟨h5, hF⟩ := ite_bool_fault_none hF
          have ⟨h6, hF⟩ := ite_bool_fault_none hF
          have ⟨h7, _⟩ := ite_bool_fault_none hF
          simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨_, _, hRem, _, _, _, _, hFP, hEP⟩
          have hNotFill : slot.filling = false := or_eq_false_left (or_eq_false_left h5)
          have hNotMma : slot.mmaReading = false := or_eq_false_right (or_eq_false_left h5)
          have hEpNeF : (slot.prodEpoch != slot.consEpoch + 1) = false := or_eq_false_right h5
          have hEpSucc : slot.prodEpoch = slot.consEpoch + 1 := by
            simp only [bne_eq_false_iff_eq] at hEpNeF
            exact hEpNeF
          have hVis : slot.proxy = .asyncVisible := by
            simp only [bne_eq_false_iff_eq] at h7
            exact h7
          have hSf0 : st.sfCopyInflight = 0 := by omega
          have hLd0 : st.ldInflight = 0 := by omega
          let slot' : StageSlot := { slot with mmaReading := true }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inl hNotFill, ?_, ?_, Or.inr hEpSucc, ?_, ?_, ?_, hFP, hEP⟩
            · intro _; exact hVis
            · intro _; exact hRem hNotFill
            · intro hf; simp [slot', hNotFill] at hf
            · intro _; exact hEpSucc
            · intro ⟨_, hm, _⟩; simp [slot'] at hm
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [countMmaReading_set_inc st.stages stage slot slot' hGet hNotMma rfl, hCnt]
          · intro _; exact ⟨hSf0, hLd0⟩
          · intro h; dsimp only at h
          · intro h; dsimp only at h
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05MmaEnd_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (stage : Nat) (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05MmaEnd st stage) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, _, _, _⟩
  unfold stepTcgen05MmaEnd at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      cases hGet : st.stages[stage]? with
      | none => simp [hGet, faultWith] at hF
      | some slot =>
          simp only [hGet] at hF ⊢
          have ⟨h1, _⟩ := ite_bool_fault_none hF
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hSlotV := hSlots slot (mem_of_getElem?_eq_some hGet)
          rcases hSlotV with ⟨hDisj, _, hRem, _, _, hMmaEp, _, hFP, hEP⟩
          have hNotMmaF : (!slot.mmaReading) = false := or_eq_false_left h1
          have hSlotMma : slot.mmaReading = true := by
            cases h : slot.mmaReading with
            | true => rfl
            | false => simp [h] at hNotMmaF
          have hNotFill : slot.filling = false := by
            rcases hDisj with hF0 | hM0
            · exact hF0
            · rw [hSlotMma] at hM0; cases hM0
          have hEpSucc : slot.prodEpoch = slot.consEpoch + 1 := hMmaEp hSlotMma
          have hMma0F : (st.mmaInflight == 0) = false := or_eq_false_right h1
          have hMmaPos : st.mmaInflight > 0 := by
            cases h : st.mmaInflight with
            | zero => simp [h] at hMma0F
            | succ _ => omega
          have ⟨hSf0, hLd0⟩ := hMmaEx hMmaPos
          let slot' : StageSlot := { slot with
            empty      := mbarArriveExpectTx 1 slot.empty 0
            mmaReading := false
            proxy      := .asyncDirty
            consEpoch  := slot.consEpoch + 1
          }
          have hSlot'V : StageValid slot' := by
            refine ⟨Or.inl hNotFill, ?_, ?_, Or.inl hEpSucc, ?_, ?_, ?_,
              hFP, mbarArriveExpectTx_phase_lt_two 1 slot.empty 0 hEP⟩
            · intro hm; simp [slot'] at hm
            · intro _; exact hRem hNotFill
            · intro hf; simp [slot', hNotFill] at hf
            · intro hm; simp [slot'] at hm
            · intro ⟨_, _, hSucc⟩; simp [slot'] at hSucc; omega
          have ⟨hDec, _⟩ := countMmaReading_set_dec st.stages stage slot slot' hGet hSlotMma rfl
          refine ⟨hNum, hGrp, by rw [List.length_set, hLen],
            forall_mem_set StageValid st.stages stage slot' hSlots hSlot'V,
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [hDec, hCnt]
          · intro _; exact ⟨hSf0, hLd0⟩
          · intro h; omega
          · intro h; omega
          · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05FenceBeforeSync_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05FenceBeforeSync st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepTcgen05FenceBeforeSync at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, _⟩ := ite_bool_fault_none hF
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
      intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05FenceAfterSync_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05FenceAfterSync st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepTcgen05FenceAfterSync at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, _⟩ := ite_bool_fault_none hF
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
      intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05LdIssue_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05LdIssue st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, _, _, _, _⟩
  unfold stepTcgen05LdIssue at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, _⟩ := ite_bool_fault_none hF
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hMmaF : decide (st.mmaInflight > 0) = false := or_eq_false_right (or_eq_false_left h1)
      have hSfF : decide (st.sfCopyInflight > 0) = false := or_eq_false_right h1
      have hMma0 : st.mmaInflight = 0 := by
        simp only [decide_eq_false_iff_not] at hMmaF
        omega
      have hSf0 : st.sfCopyInflight = 0 := by
        simp only [decide_eq_false_iff_not] at hSfF
        omega
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, ?_, ?_, ?_, ?_⟩
      · intro h; omega
      · intro h; omega
      · intro _; exact ⟨hMma0, hSf0⟩
      · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTcgen05WaitLd_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTcgen05WaitLd st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, _, _, hLdEx, _⟩
  unfold stepTcgen05WaitLd at hF ⊢
  cases hLife : checkActiveLifecycle st with
  | some r => simp [hLife, faultWith] at hF
  | none =>
      simp only [hLife] at hF ⊢
      have hd0F := checkActiveLifecycle_none_implies_not_dealloc0 hLife
      have ⟨h1, _⟩ := ite_bool_fault_none hF
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hPos : st.ldInflight > 0 := by
        cases h : st.ldInflight with
        | zero => simp [h] at h1
        | succ _ => omega
      have ⟨hMma0, hSf0⟩ := hLdEx hPos
      refine ⟨hNum, hGrp, hLen, hSlots, hCnt, ?_, ?_, ?_, ?_⟩
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepClusterBarrierDealloc_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepClusterBarrierDealloc st) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, _⟩
  unfold stepClusterBarrierDealloc at hF ⊢
  have ⟨h1, hF⟩ := ite_bool_fault_none hF
  have ⟨h2, hF⟩ := ite_bool_fault_none hF
  have ⟨h3, _⟩ := ite_bool_fault_none hF
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  have hd0F : st.tmemDealloc0 = false :=
    or_eq_false_right (or_eq_false_left (or_eq_false_left h1))
  refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
  intro hd0; rw [hd0F] at hd0; cases hd0

private theorem stepTmemDealloc_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState) (cta : Nat)
    (hOld : st.fault = none) (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepTmemDealloc st cta) := by
  intro hF
  rcases hInv hOld with ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, hDealloc0⟩
  unfold stepTmemDealloc at hF ⊢
  have ⟨h1, hF⟩ := ite_bool_fault_none hF
  have ⟨h2, hF⟩ := ite_bool_fault_none hF
  have ⟨h3, hF⟩ := ite_bool_fault_none hF
  have ⟨h4, _⟩ := ite_bool_fault_none hF
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  have hPremTrue :
      (st.ldCompleted && (st.prodIdx == st.consIdx) &&
       (st.mmaInflight == 0) && (st.sfCopyInflight == 0) &&
       (st.ldInflight == 0) && allSlotsIdle st.stages) = true := by
    cases h : (st.ldCompleted && (st.prodIdx == st.consIdx) &&
       (st.mmaInflight == 0) && (st.sfCopyInflight == 0) &&
       (st.ldInflight == 0) && allSlotsIdle st.stages) with
    | true => rfl
    | false => simp [h] at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at hPremTrue
  rcases hPremTrue with ⟨⟨⟨⟨⟨hLdC, _⟩, hMma0⟩, hSf0⟩, hLd0⟩, hAllIdle⟩
  have hAllSlots : ∀ s ∈ st.stages, s.filling = false ∧ s.mmaReading = false := by
    intro s hs
    have h := (allSlotsIdle_iff st.stages).mp hAllIdle s hs
    exact ⟨h.1, h.2.1⟩
  by_cases hC0 : (cta == 0) = true
  · simp only [hC0, ↓reduceIte]
    refine ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, ?_⟩
    intro _
    refine ⟨hMma0, hSf0, hLd0, hLdC, hAllSlots, ?_⟩
    intro hg2
    have hGrp2 : st.groupMode = .ctaGroup2 := by rw [hGrp, hg2]
    rw [hGrp2] at h4
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at h4
    exact ⟨h4.1.1.2, h4.2⟩
  · simp only [hC0]
    exact ⟨hNum, hGrp, hLen, hSlots, hCnt, hMmaEx, hSfEx, hLdEx, hDealloc0⟩

theorem stepBlackwell_preserves_inv (S : Nat) (g : CtaGroupMode) (st : BlackwellState) (op : BlackwellOp)
    (hInv : BlackwellInv S g st) :
    BlackwellInv S g (stepBlackwell st op) := by
  cases hOld : st.fault with
  | some r =>
      rw [stepBlackwell_absorbing st r op hOld]
      exact hInv
  | none =>
      unfold stepBlackwell
      simp only [hOld, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases op with
      | tmemAlloc cta => exact stepTmemAlloc_inv S g st cta hOld hInv
      | clusterBarrierAlloc => exact stepClusterBarrierAlloc_inv S g st hOld hInv
      | tmaBulkIssue stage wp exp dma => exact stepTmaBulkIssue_inv S g st stage wp exp dma hOld hInv
      | cpAsyncGenericIssue stage wp exp dma => exact stepCpAsyncGenericIssue_inv S g st stage wp exp dma hOld hInv
      | dmaChunkComplete stage bytes => exact stepDmaChunkComplete_inv S g st stage bytes hOld hInv
      | genericSmemWrite stage => exact stepGenericSmemWrite_inv S g st stage hOld hInv
      | fenceProxyAsync stage => exact stepFenceProxyAsync_inv S g st stage hOld hInv
      | fenceProxyReverse stage => exact stepFenceProxyReverse_inv S g st stage hOld hInv
      | tcgen05CpStart => exact stepTcgen05CpStart_inv S g st hOld hInv
      | tcgen05CpEnd => exact stepTcgen05CpEnd_inv S g st hOld hInv
      | tcgen05MmaStart stage wp => exact stepTcgen05MmaStart_inv S g st stage wp hOld hInv
      | tcgen05MmaEnd stage => exact stepTcgen05MmaEnd_inv S g st stage hOld hInv
      | tcgen05FenceBeforeSync => exact stepTcgen05FenceBeforeSync_inv S g st hOld hInv
      | tcgen05FenceAfterSync => exact stepTcgen05FenceAfterSync_inv S g st hOld hInv
      | tcgen05LdIssue => exact stepTcgen05LdIssue_inv S g st hOld hInv
      | tcgen05WaitLd => exact stepTcgen05WaitLd_inv S g st hOld hInv
      | clusterBarrierDealloc => exact stepClusterBarrierDealloc_inv S g st hOld hInv
      | tmemDealloc cta => exact stepTmemDealloc_inv S g st cta hOld hInv

theorem runBlackwell_preserves_inv (S : Nat) (g : CtaGroupMode)
    (st : BlackwellState) (ops : List BlackwellOp)
    (hInv : BlackwellInv S g st) :
    BlackwellInv S g (runBlackwell st ops) := by
  induction ops generalizing st with
  | nil => exact hInv
  | cons op rest ih =>
      rw [runBlackwell_cons]
      exact ih (stepBlackwell st op) (stepBlackwell_preserves_inv S g st op hInv)

/--
**THEOREM 1 (Protocol Monitor Soundness):**
For arbitrary ring depth `S >= 1`, arbitrary cluster mode `g`, and arbitrary
interleaved instruction/completion trace `ops`, any fault-free execution
(`fin.fault = none`) satisfies:
  1. Ring length preservation (`fin.stages.length = S`),
  2. Slot-level SMEM & proxy safety (`StageValid`, hence zero simultaneous
     fill/MMA RAW/WAR races and zero cross-proxy stale reads during MMA),
  3. TMEM mutual exclusion (`mmaInflight` vs `sfCopyInflight` vs `ldInflight`),
  4. TMEM deallocation & `cta_group::2` cluster barrier safety.
-/
theorem monitor_soundness_smem_proxy_tmem_safety
    (S : Nat) (_hS : 1 ≤ S) (g : CtaGroupMode) (ops : List BlackwellOp) :
    let fin := runBlackwell (initBlackwell S g) ops
    fin.fault = none →
      fin.stages.length = S ∧
      (∀ s ∈ fin.stages, StageValid s ∧
        (!(s.filling && s.mmaReading) = true) ∧
        (s.mmaReading = true → s.proxy = .asyncVisible)) ∧
      (fin.mmaInflight > 0 → fin.sfCopyInflight = 0 ∧ fin.ldInflight = 0) ∧
      (fin.sfCopyInflight > 0 → fin.mmaInflight = 0) ∧
      (fin.tmemDealloc0 = true →
        fin.mmaInflight = 0 ∧
        fin.sfCopyInflight = 0 ∧
        fin.ldInflight = 0 ∧
        fin.ldCompleted = true ∧
        (∀ s ∈ fin.stages, s.filling = false ∧ s.mmaReading = false) ∧
        (g = .ctaGroup2 → fin.tmemAlloc1 = true ∧ fin.clusterDeallocSynced = true)) := by
  dsimp only
  intro hFault
  have hInv := runBlackwell_preserves_inv S g (initBlackwell S g) ops (initBlackwell_inv S g) hFault
  rcases hInv with ⟨_, _, hLen, hSlots, _, hMmaEx, hSfEx, _, hDealloc⟩
  refine ⟨hLen, ?_, hMmaEx, fun h => (hSfEx h).1, hDealloc⟩
  intro s hs
  have hv := hSlots s hs
  refine ⟨hv, ?_, hv.2.1⟩
  rcases hv.1 with hF | hM
  · simp [hF]
  · simp [hM]


/-! ## 6. Theorem 2: Zero-False-Positive Pipeline Progress (Arbitrary S >= 1, K >= 1) -/

def canonicalPrologue (g : CtaGroupMode) : List BlackwellOp :=
  match g with
  | .ctaGroup1 => [.tmemAlloc 0]
  | .ctaGroup2 => [.tmemAlloc 0, .tmemAlloc 1, .clusterBarrierAlloc]

def canonicalEpilogue (g : CtaGroupMode) : List BlackwellOp :=
  match g with
  | .ctaGroup1 =>
      [.tcgen05FenceBeforeSync, .tcgen05FenceAfterSync, .tcgen05LdIssue, .tcgen05WaitLd, .tmemDealloc 0]
  | .ctaGroup2 =>
      [.tcgen05FenceBeforeSync, .tcgen05FenceAfterSync, .tcgen05LdIssue, .tcgen05WaitLd,
       .clusterBarrierDealloc, .tmemDealloc 0, .tmemDealloc 1]

def canonicalTmaTile (S txBytes tileIdx : Nat) : List BlackwellOp :=
  let stage      := tileIdx % S
  let epoch      := tileIdx / S
  let prodParity := epoch % 2
  let consParity := 1 - prodParity
  [ .tmaBulkIssue stage prodParity txBytes txBytes,
    .dmaChunkComplete stage txBytes,
    .tcgen05MmaStart stage consParity,
    .tcgen05MmaEnd stage ]

def canonicalCpAsyncFencedTile (S txBytes tileIdx : Nat) : List BlackwellOp :=
  let stage      := tileIdx % S
  let epoch      := tileIdx / S
  let prodParity := epoch % 2
  let consParity := 1 - prodParity
  [ .fenceProxyReverse stage,
    .cpAsyncGenericIssue stage prodParity txBytes txBytes,
    .dmaChunkComplete stage txBytes,
    .fenceProxyAsync stage,
    .tcgen05MmaStart stage consParity,
    .tcgen05MmaEnd stage ]

def repeatTiles (f : Nat → List BlackwellOp) : Nat → List BlackwellOp
  | 0     => []
  | k + 1 => repeatTiles f k ++ f k

def canonicalTmaPipeline (S K txBytes : Nat) (g : CtaGroupMode) : List BlackwellOp :=
  canonicalPrologue g ++ repeatTiles (canonicalTmaTile S txBytes) K ++ canonicalEpilogue g

def canonicalCpAsyncFencedPipeline (S K txBytes : Nat) (g : CtaGroupMode) : List BlackwellOp :=
  canonicalPrologue g ++ repeatTiles (canonicalCpAsyncFencedTile S txBytes) K ++ canonicalEpilogue g

def slotVisits (S k i : Nat) : Nat :=
  k / S + if i < k % S then 1 else 0

def expectedSlotAfter (e : Nat) : StageSlot :=
  { full          := { phase := e % 2, arrRem := 1, txRem := 0 }
    empty         := { phase := e % 2, arrRem := 1, txRem := 0 }
    dmaRem        := 0
    filling       := false
    fillIsGeneric := false
    mmaReading    := false
    proxy         := if e == 0 then .clean else .asyncDirty
    prodEpoch     := e
    consEpoch     := e }

def expectedStagesAfter (S k : Nat) : List StageSlot :=
  List.ofFn (fun (i : Fin S) => expectedSlotAfter (slotVisits S k i.val))

def expectedStateAfterTiles (S k : Nat) (g : CtaGroupMode) : BlackwellState :=
  { numStages            := S
    groupMode            := g
    stages               := expectedStagesAfter S k
    prodIdx              := k
    consIdx              := k
    tmemAlloc0           := true
    tmemAlloc1           := match g with | .ctaGroup1 => false | .ctaGroup2 => true
    clusterAllocSynced   := match g with | .ctaGroup1 => false | .ctaGroup2 => true
    clusterDeallocSynced := false
    mmaInflight          := 0
    sfCopyInflight       := 0
    ldInflight           := 0
    tcFenceBeforeSync    := false
    tcFenceAfterSync     := false
    ldCompleted          := false
    tmemDealloc0         := false
    tmemDealloc1         := false
    fault                := none }

private theorem slotVisits_zero (S i : Nat) : slotVisits S 0 i = 0 := by
  unfold slotVisits
  simp

private theorem slotVisits_mod (S k : Nat) : slotVisits S k (k % S) = k / S := by
  unfold slotVisits
  simp

private theorem slotVisits_succ (S k i : Nat) (hS : 1 ≤ S) (hi : i < S) :
    slotVisits S (k + 1) i = slotVisits S k i + if i = k % S then 1 else 0 := by
  unfold slotVisits
  have hModLt : k % S < S := Nat.mod_lt k (by omega)
  have hDivMod : S * (k / S) + k % S = k := Nat.div_add_mod k S
  by_cases hWrap : k % S + 1 = S
  · have hMulEq : k + 1 = S * (k / S + 1) := by
      rw [Nat.mul_succ]
      omega
    have hDiv : (k + 1) / S = k / S + 1 := by
      rw [hMulEq, Nat.mul_div_right _ (by omega)]
    have hMod : (k + 1) % S = 0 := by
      rw [hMulEq, Nat.mul_mod_right]
    rw [hDiv, hMod]
    by_cases hEqI : i = k % S
    · subst hEqI
      simp
    · have hLt : i < k % S := by omega
      simp [hEqI, hLt]
  · have hLtS : k % S + 1 < S := by omega
    have hAddEq : k + 1 = S * (k / S) + (k % S + 1) := by omega
    have hDiv : (k + 1) / S = k / S := by
      rw [hAddEq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hLtS, Nat.add_zero]
    have hMod : (k + 1) % S = k % S + 1 := by
      rw [hAddEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hLtS]
    rw [hDiv, hMod]
    by_cases hEqI : i = k % S
    · subst hEqI
      simp
    · by_cases hLt : i < k % S
      · have hLt2 : i < k % S + 1 := by omega
        simp [hEqI, hLt, hLt2]
      · have hNotLt2 : ¬ (i < k % S + 1) := by omega
        simp [hEqI, hLt, hNotLt2]

private theorem expectedStagesAfter_zero (S : Nat) :
    expectedStagesAfter S 0 = List.replicate S initSlot := by
  apply List.ext_getElem
  · simp [expectedStagesAfter]
  · intro i h1 h2
    simp [expectedStagesAfter, slotVisits_zero, expectedSlotAfter, initSlot, mbarInit]

private theorem expectedStagesAfter_getElem? (S k : Nat) (hS : 1 ≤ S) :
    (expectedStagesAfter S k)[k % S]? = some (expectedSlotAfter (k / S)) := by
  have hLt : k % S < S := Nat.mod_lt k (by omega)
  have hLen : (expectedStagesAfter S k).length = S := by
    simp [expectedStagesAfter]
  rw [List.getElem?_eq_getElem (by omega)]
  simp [expectedStagesAfter, slotVisits_mod]

private theorem expectedStagesAfter_set_succ (S k : Nat) (hS : 1 ≤ S) :
    (expectedStagesAfter S k).set (k % S) (expectedSlotAfter (k / S + 1)) =
    expectedStagesAfter S (k + 1) := by
  apply List.ext_getElem
  · simp [expectedStagesAfter]
  · intro i h1 h2
    have hi : i < S := by simpa [expectedStagesAfter] using h2
    rw [List.getElem_set]
    simp only [expectedStagesAfter, List.getElem_ofFn]
    rw [slotVisits_succ S k i hS hi]
    by_cases hEq : k % S = i
    · subst hEq
      simp [slotVisits_mod]
    · have hNe' : i ≠ k % S := fun h => hEq h.symm
      simp [hEq, hNe']

private theorem mbar_full_cycle (e txBytes : Nat) :
    mbarCompleteTx 1 (mbarArriveExpectTx 1 { phase := e % 2, arrRem := 1, txRem := 0 } txBytes) txBytes =
      { phase := (e + 1) % 2, arrRem := 1, txRem := 0 } := by
  unfold mbarArriveExpectTx mbarCompleteTx mbarCheckFlip
  cases txBytes with
  | zero =>
      have hMod : (e % 2 + 1) % 2 = (e + 1) % 2 := by omega
      simp [hMod]
  | succ b =>
      have hNe0 : (b : Int) + 1 ≠ 0 := by omega
      have hMod : (e % 2 + 1) % 2 = (e + 1) % 2 := by omega
      simp [hNe0, hMod]

private theorem mbar_empty_flip (e : Nat) :
    mbarArriveExpectTx 1 { phase := e % 2, arrRem := 1, txRem := 0 } 0 =
      { phase := (e + 1) % 2, arrRem := 1, txRem := 0 } := by
  unfold mbarArriveExpectTx mbarCheckFlip
  have hMod : (e % 2 + 1) % 2 = (e + 1) % 2 := by omega
  simp [hMod]

private theorem parity_complement (e : Nat) :
    1 - e % 2 = (e + 1) % 2 := by omega

private theorem prologue_reaches_zero_tiles (S : Nat) (g : CtaGroupMode) :
    runBlackwell (initBlackwell S g) (canonicalPrologue g) = expectedStateAfterTiles S 0 g := by
  cases g with
  | ctaGroup1 =>
      simp [canonicalPrologue, runBlackwell, stepBlackwell, stepTmemAlloc, initBlackwell,
            expectedStateAfterTiles, expectedStagesAfter_zero]
  | ctaGroup2 =>
      simp [canonicalPrologue, runBlackwell, stepBlackwell, stepTmemAlloc,
            stepClusterBarrierAlloc, initBlackwell, expectedStateAfterTiles,
            expectedStagesAfter_zero]

private theorem canonicalTmaTile_step (S k txBytes : Nat) (hS : 1 ≤ S) (g : CtaGroupMode) :
    runBlackwell (expectedStateAfterTiles S k g) (canonicalTmaTile S txBytes k) =
    expectedStateAfterTiles S (k + 1) g := by
  have hSNe0 : (S == 0) = false := by
    cases S with
    | zero => omega
    | succ _ => rfl
  have hGet0 := expectedStagesAfter_getElem? S k hS
  have hLt : k % S < (expectedStagesAfter S k).length := by
    simp [expectedStagesAfter]
    exact Nat.mod_lt k (by omega)
  have hNoZero : (decide (txBytes > 0) && (txBytes == 0)) = false := by
    cases txBytes <;> rfl
  have hParEq : 1 - (k / S) % 2 = (k / S + 1) % 2 := parity_complement (k / S)
  let s1 : StageSlot := { expectedSlotAfter (k / S) with
    full          := mbarArriveExpectTx 1 (expectedSlotAfter (k / S)).full txBytes
    dmaRem        := txBytes
    filling       := true
    fillIsGeneric := false
  }
  let s2 : StageSlot := { s1 with
    full          := { phase := (k / S + 1) % 2, arrRem := 1, txRem := 0 }
    dmaRem        := 0
    filling       := false
    fillIsGeneric := false
    proxy         := .asyncVisible
    prodEpoch     := k / S + 1
  }
  let s3 : StageSlot := { s2 with mmaReading := true }
  have hLife : ∀ (stgs : List StageSlot) (p c m : Nat),
      checkActiveLifecycle { expectedStateAfterTiles S k g with
        stages := stgs, prodIdx := p, consIdx := c, mmaInflight := m } = none := by
    intro stgs p c m
    cases g <;> simp [checkActiveLifecycle, expectedStateAfterTiles]
  have hStep1 : stepBlackwell (expectedStateAfterTiles S k g)
      (.tmaBulkIssue (k % S) ((k / S) % 2) txBytes txBytes) =
      { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s1
        prodIdx := k + 1 } := by
    unfold stepBlackwell stepTmaBulkIssue
    have hL := hLife (expectedStagesAfter S k) k k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, hGet0]
    have hP : (if S = 0 ∨ k < S then ProxyState.clean else ProxyState.asyncDirty) ≠ .genericDirty := by
      split <;> decide
    simp [hSNe0, expectedSlotAfter, s1, hP]
  have hStep2 : stepBlackwell { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s1
        prodIdx := k + 1 }
      (.dmaChunkComplete (k % S) txBytes) =
      { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s2
        prodIdx := k + 1 } := by
    unfold stepBlackwell stepDmaChunkComplete
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s1) (k + 1) k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [s1, s2, hNoZero, mbar_full_cycle, expectedSlotAfter]
  have hStep3 : stepBlackwell { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s2
        prodIdx := k + 1 }
      (.tcgen05MmaStart (k % S) (1 - (k / S) % 2)) =
      { expectedStateAfterTiles S k g with
        stages      := (expectedStagesAfter S k).set (k % S) s3
        prodIdx     := k + 1
        consIdx     := k + 1
        mmaInflight := 1 } := by
    unfold stepBlackwell stepTcgen05MmaStart
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s2) (k + 1) k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [s3, s2, s1, hSNe0, hParEq, expectedSlotAfter]
  have hStep4 : stepBlackwell { expectedStateAfterTiles S k g with
        stages      := (expectedStagesAfter S k).set (k % S) s3
        prodIdx     := k + 1
        consIdx     := k + 1
        mmaInflight := 1 }
      (.tcgen05MmaEnd (k % S)) =
      expectedStateAfterTiles S (k + 1) g := by
    unfold stepBlackwell stepTcgen05MmaEnd
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s3) (k + 1) (k + 1) 1
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    have hSlotEq : { s3 with
        empty      := mbarArriveExpectTx 1 s3.empty 0
        mmaReading := false
        proxy      := .asyncDirty
        consEpoch  := s3.consEpoch + 1 } = expectedSlotAfter (k / S + 1) := by
      simp [s3, s2, s1, expectedSlotAfter, mbar_empty_flip]
    simp [s3, hSlotEq, expectedStagesAfter_set_succ S k hS]
  unfold canonicalTmaTile
  rw [runBlackwell_cons, hStep1, runBlackwell_cons, hStep2,
      runBlackwell_cons, hStep3, runBlackwell_cons, hStep4, runBlackwell_nil]

private theorem canonicalCpAsyncFencedTile_step (S k txBytes : Nat) (hS : 1 ≤ S) (g : CtaGroupMode) :
    runBlackwell (expectedStateAfterTiles S k g) (canonicalCpAsyncFencedTile S txBytes k) =
    expectedStateAfterTiles S (k + 1) g := by
  have hSNe0 : (S == 0) = false := by
    cases S with
    | zero => omega
    | succ _ => rfl
  have hGet0 := expectedStagesAfter_getElem? S k hS
  have hLt : k % S < (expectedStagesAfter S k).length := by
    simp [expectedStagesAfter]
    exact Nat.mod_lt k (by omega)
  have hNoZero : (decide (txBytes > 0) && (txBytes == 0)) = false := by
    cases txBytes <;> rfl
  have hParEq : 1 - (k / S) % 2 = (k / S + 1) % 2 := parity_complement (k / S)
  let s0 : StageSlot := { expectedSlotAfter (k / S) with proxy := .clean }
  let s1 : StageSlot := { s0 with
    full          := mbarArriveExpectTx 1 s0.full txBytes
    dmaRem        := txBytes
    filling       := true
    fillIsGeneric := true
  }
  let s2 : StageSlot := { s1 with
    full          := { phase := (k / S + 1) % 2, arrRem := 1, txRem := 0 }
    dmaRem        := 0
    filling       := false
    fillIsGeneric := false
    proxy         := .genericDirty
    prodEpoch     := k / S + 1
  }
  let s3 : StageSlot := { s2 with proxy := .asyncVisible }
  let s4 : StageSlot := { s3 with mmaReading := true }
  have hLife : ∀ (stgs : List StageSlot) (p c m : Nat),
      checkActiveLifecycle { expectedStateAfterTiles S k g with
        stages := stgs, prodIdx := p, consIdx := c, mmaInflight := m } = none := by
    intro stgs p c m
    cases g <;> simp [checkActiveLifecycle, expectedStateAfterTiles]
  have hStep1 : stepBlackwell (expectedStateAfterTiles S k g) (.fenceProxyReverse (k % S)) =
      { expectedStateAfterTiles S k g with
        stages := (expectedStagesAfter S k).set (k % S) s0 } := by
    unfold stepBlackwell stepFenceProxyReverse
    have hL := hLife (expectedStagesAfter S k) k k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, hGet0]
    simp [expectedSlotAfter, s0]
  have hStep2 : stepBlackwell { expectedStateAfterTiles S k g with
        stages := (expectedStagesAfter S k).set (k % S) s0 }
      (.cpAsyncGenericIssue (k % S) ((k / S) % 2) txBytes txBytes) =
      { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s1
        prodIdx := k + 1 } := by
    unfold stepBlackwell stepCpAsyncGenericIssue
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s0) k k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [hSNe0, s0, s1, expectedSlotAfter]
  have hStep3 : stepBlackwell { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s1
        prodIdx := k + 1 }
      (.dmaChunkComplete (k % S) txBytes) =
      { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s2
        prodIdx := k + 1 } := by
    unfold stepBlackwell stepDmaChunkComplete
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s1) (k + 1) k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [s1, s2, s0, hNoZero, mbar_full_cycle, expectedSlotAfter]
  have hStep4 : stepBlackwell { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s2
        prodIdx := k + 1 }
      (.fenceProxyAsync (k % S)) =
      { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s3
        prodIdx := k + 1 } := by
    unfold stepBlackwell stepFenceProxyAsync
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s2) (k + 1) k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [s3, s2, s1, s0, expectedSlotAfter]
  have hStep5 : stepBlackwell { expectedStateAfterTiles S k g with
        stages  := (expectedStagesAfter S k).set (k % S) s3
        prodIdx := k + 1 }
      (.tcgen05MmaStart (k % S) (1 - (k / S) % 2)) =
      { expectedStateAfterTiles S k g with
        stages      := (expectedStagesAfter S k).set (k % S) s4
        prodIdx     := k + 1
        consIdx     := k + 1
        mmaInflight := 1 } := by
    unfold stepBlackwell stepTcgen05MmaStart
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s3) (k + 1) k 0
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    simp [s4, s3, s2, s1, s0, hSNe0, hParEq, expectedSlotAfter]
  have hStep6 : stepBlackwell { expectedStateAfterTiles S k g with
        stages      := (expectedStagesAfter S k).set (k % S) s4
        prodIdx     := k + 1
        consIdx     := k + 1
        mmaInflight := 1 }
      (.tcgen05MmaEnd (k % S)) =
      expectedStateAfterTiles S (k + 1) g := by
    unfold stepBlackwell stepTcgen05MmaEnd
    have hL := hLife ((expectedStagesAfter S k).set (k % S) s4) (k + 1) (k + 1) 1
    simp only [expectedStateAfterTiles] at hL ⊢
    rw [hL, List.getElem?_set_self hLt]
    have hSlotEq : { s4 with
        empty      := mbarArriveExpectTx 1 s4.empty 0
        mmaReading := false
        proxy      := .asyncDirty
        consEpoch  := s4.consEpoch + 1 } = expectedSlotAfter (k / S + 1) := by
      simp [s4, s3, s2, s1, s0, expectedSlotAfter, mbar_empty_flip]
    simp [s4, hSlotEq, expectedStagesAfter_set_succ S k hS]
  unfold canonicalCpAsyncFencedTile
  rw [runBlackwell_cons, hStep1, runBlackwell_cons, hStep2,
      runBlackwell_cons, hStep3, runBlackwell_cons, hStep4,
      runBlackwell_cons, hStep5, runBlackwell_cons, hStep6, runBlackwell_nil]

private theorem canonicalTma_prefix_state (S K txBytes : Nat) (hS : 1 ≤ S) (g : CtaGroupMode) :
    runBlackwell (initBlackwell S g)
      (canonicalPrologue g ++ repeatTiles (canonicalTmaTile S txBytes) K) =
    expectedStateAfterTiles S K g := by
  induction K with
  | zero =>
      simp [repeatTiles, prologue_reaches_zero_tiles]
  | succ k ih =>
      simp only [repeatTiles]
      rw [← List.append_assoc, runBlackwell_append, ih]
      exact canonicalTmaTile_step S k txBytes hS g

private theorem canonicalCpAsync_prefix_state (S K txBytes : Nat) (hS : 1 ≤ S) (g : CtaGroupMode) :
    runBlackwell (initBlackwell S g)
      (canonicalPrologue g ++ repeatTiles (canonicalCpAsyncFencedTile S txBytes) K) =
    expectedStateAfterTiles S K g := by
  induction K with
  | zero =>
      simp [repeatTiles, prologue_reaches_zero_tiles]
  | succ k ih =>
      simp only [repeatTiles]
      rw [← List.append_assoc, runBlackwell_append, ih]
      exact canonicalCpAsyncFencedTile_step S k txBytes hS g

private theorem allSlotsIdle_expectedStagesAfter (S K : Nat) :
    allSlotsIdle (expectedStagesAfter S K) = true := by
  rw [allSlotsIdle_iff]
  intro s hs
  simp only [expectedStagesAfter, List.mem_ofFn] at hs
  rcases hs with ⟨i, rfl⟩
  simp [expectedSlotAfter]

private theorem epilogue_clean_exit (S K : Nat) (hK : 1 ≤ K) (g : CtaGroupMode) :
    let fin := runBlackwell (expectedStateAfterTiles S K g) (canonicalEpilogue g)
    fin.fault = none ∧ cleanBlackwellExit fin K = true := by
  have hKNe0 : (K == 0) = false := by
    cases K with
    | zero => omega
    | succ _ => rfl
  have hIdle := allSlotsIdle_expectedStagesAfter S K
  cases g with
  | ctaGroup1 =>
      simp [canonicalEpilogue, runBlackwell, stepBlackwell,
            stepTcgen05FenceBeforeSync, stepTcgen05FenceAfterSync,
            stepTcgen05LdIssue, stepTcgen05WaitLd, stepTmemDealloc,
            expectedStateAfterTiles, checkActiveLifecycle,
            cleanBlackwellExit, tmemFullyDeallocated, hKNe0, hIdle]
  | ctaGroup2 =>
      simp [canonicalEpilogue, runBlackwell, stepBlackwell,
            stepTcgen05FenceBeforeSync, stepTcgen05FenceAfterSync,
            stepTcgen05LdIssue, stepTcgen05WaitLd,
            stepClusterBarrierDealloc, stepTmemDealloc,
            expectedStateAfterTiles, checkActiveLifecycle,
            cleanBlackwellExit, tmemFullyDeallocated, hKNe0, hIdle]

/--
**THEOREM 2A (Zero-False-Positive Bulk TMA Pipeline Progress):**
For arbitrary ring depth `S >= 1`, arbitrary tile count `K >= 1`, arbitrary
transfer size `txBytes`, and both `cta_group::1` and `cta_group::2`, the
canonical TMA pipeline completes with `fault = none` and `cleanBlackwellExit = true`.
-/
theorem zero_false_positive_tma_pipeline_progress
    (S K txBytes : Nat) (hS : 1 ≤ S) (hK : 1 ≤ K) (g : CtaGroupMode) :
    let fin := runBlackwell (initBlackwell S g) (canonicalTmaPipeline S K txBytes g)
    fin.fault = none ∧ cleanBlackwellExit fin K = true := by
  dsimp only [canonicalTmaPipeline]
  rw [runBlackwell_append, canonicalTma_prefix_state S K txBytes hS g]
  exact epilogue_clean_exit S K hK g

/--
**THEOREM 2B (Zero-False-Positive Fenced `cp.async` Generic-Proxy Pipeline Progress):**
For arbitrary `S >= 1`, `K >= 1`, `txBytes`, and cluster mode `g`, the
canonical generic-proxy `cp.async` pipeline with explicit reverse & forward
proxy fences completes with `fault = none` and `cleanBlackwellExit = true`.
-/
theorem zero_false_positive_cpasync_fenced_pipeline_progress
    (S K txBytes : Nat) (hS : 1 ≤ S) (hK : 1 ≤ K) (g : CtaGroupMode) :
    let fin := runBlackwell (initBlackwell S g) (canonicalCpAsyncFencedPipeline S K txBytes g)
    fin.fault = none ∧ cleanBlackwellExit fin K = true := by
  dsimp only [canonicalCpAsyncFencedPipeline]
  rw [runBlackwell_append, canonicalCpAsync_prefix_state S K txBytes hS g]
  exact epilogue_clean_exit S K hK g

/--
Genuine skewed multi-stage overlapped producer/consumer pipelines for
`(S = 2, K = 3)` and `(S = 3, K = 4)`: producer fills stage `j+1` concurrently
while consumer executes `tcgen05.mma` on stage `j`, then wraps cleanly around
the ring with flipped parities and exits cleanly.
-/
def skewedOverlapS2K3Prefix : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 64,
    .dmaChunkComplete 0 64,
    .tcgen05MmaStart 0 1,
    .tmaBulkIssue 1 0 128 128 ]

def skewedOverlapS2K3Full : List BlackwellOp :=
  skewedOverlapS2K3Prefix ++
  [ .tcgen05MmaEnd 0,
    .dmaChunkComplete 1 128,
    .tcgen05MmaStart 1 1,
    .tmaBulkIssue 0 1 128 128,
    .tcgen05MmaEnd 1,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def skewedOverlapS3K4Full : List BlackwellOp :=
  [ .tmemAlloc 0, .tmemAlloc 1, .clusterBarrierAlloc,
    .tmaBulkIssue 0 0 128 128,
    .tmaBulkIssue 1 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tmaBulkIssue 2 0 128 128,
    .tcgen05MmaEnd 0,
    .dmaChunkComplete 1 128,
    .tcgen05MmaStart 1 1,
    .tmaBulkIssue 0 1 128 128,
    .tcgen05MmaEnd 1,
    .dmaChunkComplete 2 128,
    .tcgen05MmaStart 2 1,
    .dmaChunkComplete 0 128,
    .tcgen05MmaEnd 2,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .clusterBarrierDealloc,
    .tmemDealloc 0,
    .tmemDealloc 1 ]

theorem skewed_overlap_pipelines_clean_exit :
    (let mid := runBlackwell (initBlackwell 2 .ctaGroup1) skewedOverlapS2K3Prefix
     mid.fault = none ∧
       mid.stages[0]?.map (·.mmaReading) = some true ∧
       mid.stages[1]?.map (·.filling) = some true) ∧
    (let fin2 := runBlackwell (initBlackwell 2 .ctaGroup1) skewedOverlapS2K3Full
     fin2.fault = none ∧ cleanBlackwellExit fin2 3 = true) ∧
    (let fin3 := runBlackwell (initBlackwell 3 .ctaGroup2) skewedOverlapS3K4Full
     fin3.fault = none ∧ cleanBlackwellExit fin3 4 = true) := by
  decide


/-! ## 7. Theorem 3: Exact Cutoff Theorem (Ring Wrap K* = S + 1 and Overlap S* = 2) -/

def unflippedParityTile (S txBytes tileIdx : Nat) : List BlackwellOp :=
  let stage      := tileIdx % S
  let epoch      := tileIdx / S
  let consParity := 1 - (epoch % 2)
  [ .tmaBulkIssue stage 0 txBytes txBytes,
    .dmaChunkComplete stage txBytes,
    .tcgen05MmaStart stage consParity,
    .tcgen05MmaEnd stage ]

def unflippedParityPipeline (S K txBytes : Nat) (g : CtaGroupMode) : List BlackwellOp :=
  canonicalPrologue g ++ repeatTiles (unflippedParityTile S txBytes) K ++ canonicalEpilogue g

private theorem repeatTiles_unflipped_eq_canonical (S k txBytes : Nat) (hk : k ≤ S) :
    repeatTiles (unflippedParityTile S txBytes) k =
    repeatTiles (canonicalTmaTile S txBytes) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [repeatTiles]
      rw [ih (by omega)]
      have hDiv0 : m / S = 0 := Nat.div_eq_of_lt (by omega)
      simp [unflippedParityTile, canonicalTmaTile, hDiv0]

/--
**THEOREM 3A (Exact Ring-Wrap Cutoff `K* = S + 1` - Necessity & Sufficiency):**
For arbitrary ring depth `S >= 1`, arbitrary `txBytes`, and cluster mode `g`,
consider a producer that forgets to flip `waitParity` (always passing `0`
instead of `(tile / S) % 2`):
  1. **Necessity (Blindness for `K <= S`):** For every prefix of `k <= S` tiles
     (including `k = S`), the buggy trace produces ZERO faults (`fault = none`),
     and for `k = S` even exits cleanly (`cleanBlackwellExit = true`).
  2. **Sufficiency (Immediate Trap at `K = S + 1`):** On tile `S` (the `(S+1)`-th
     tile, wrapping around to slot `0` in epoch `1`), the monitor IMMEDIATELY
     latches `fault = some .wrongWaitParity`.
-/
theorem ring_wrap_cutoff_necessity_and_sufficiency
    (S txBytes : Nat) (hS : 1 ≤ S) (g : CtaGroupMode) :
    (∀ k : Nat, k ≤ S →
      (runBlackwell (initBlackwell S g)
        (canonicalPrologue g ++ repeatTiles (unflippedParityTile S txBytes) k)).fault = none) ∧
    (let finS := runBlackwell (initBlackwell S g) (unflippedParityPipeline S S txBytes g)
     finS.fault = none ∧ cleanBlackwellExit finS S = true) ∧
    (let finWrap := runBlackwell (initBlackwell S g) (unflippedParityPipeline S (S + 1) txBytes g)
     finWrap.fault = some .wrongWaitParity) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [repeatTiles_unflipped_eq_canonical S k txBytes hk,
        canonicalTma_prefix_state S k txBytes hS g]
    rfl
  · dsimp only [unflippedParityPipeline]
    rw [repeatTiles_unflipped_eq_canonical S S txBytes (Nat.le_refl S),
        runBlackwell_append, canonicalTma_prefix_state S S txBytes hS g]
    exact epilogue_clean_exit S S hS g
  · dsimp only [unflippedParityPipeline]
    simp only [repeatTiles]
    rw [repeatTiles_unflipped_eq_canonical S S txBytes (Nat.le_refl S)]
    rw [← List.append_assoc, runBlackwell_append, runBlackwell_append]
    rw [canonicalTma_prefix_state S S txBytes hS g]
    have hMod0 : S % S = 0 := Nat.mod_self S
    have hDiv1 : S / S = 1 := Nat.div_self (by omega)
    have hSNe0 : (S == 0) = false := by
      cases S with
      | zero => omega
      | succ _ => rfl
    have hGet0 : (expectedStagesAfter S S)[0]? = some (expectedSlotAfter 1) := by
      have h := expectedStagesAfter_getElem? S S hS
      rw [hMod0, hDiv1] at h
      exact h
    have hLife : checkActiveLifecycle (expectedStateAfterTiles S S g) = none := by
      cases g <;> simp [checkActiveLifecycle, expectedStateAfterTiles]
    have hTrap : stepBlackwell (expectedStateAfterTiles S S g)
        (.tmaBulkIssue 0 0 txBytes txBytes) =
        faultWith (expectedStateAfterTiles S S g) .wrongWaitParity := by
      unfold stepBlackwell stepTmaBulkIssue
      simp only [expectedStateAfterTiles] at hLife ⊢
      rw [hLife, hGet0]
      simp [hSNe0, hMod0, expectedSlotAfter]
    unfold unflippedParityTile
    simp only [hMod0, runBlackwell_cons]
    rw [hTrap, ← runBlackwell_append]
    exact (sticky_fault_absorbing _ .wrongWaitParity _ rfl).1

/--
**THEOREM 3B (Cross-Stage Overlap Cutoff `S* = 2`):**
  1. For `S = 1`, NO reachable fault-free state can ever exhibit simultaneous
     producer `filling` and consumer `mmaReading` on any pair of stages
     (because `stages.length = 1` forces `i = j = 0`, contradicting slot mutual
     exclusion `!(s.filling && s.mmaReading)`).
  2. For `S = 2` (and arbitrary `txBytes`, both `ctaGroup1` and `ctaGroup2`),
     there exists an explicit reachable fault-free state where `slot 0` has
     `mmaReading = true` AND `slot 1` has `filling = true` simultaneously,
     whose minimal ring-wrap completion has `K* = S* + 1 = 3` tiles.
-/
theorem cross_stage_overlap_cutoff_s2 (g : CtaGroupMode) (txBytes : Nat) :
    (∀ (ops : List BlackwellOp),
      let fin := runBlackwell (initBlackwell 1 g) ops
      fin.fault = none →
        ¬ ∃ (i j : Nat) (hi : i < fin.stages.length) (hj : j < fin.stages.length),
            fin.stages[i].mmaReading = true ∧ fin.stages[j].filling = true) ∧
    (let overlapTrace := canonicalPrologue g ++
        [ .tmaBulkIssue 0 0 txBytes txBytes,
          .dmaChunkComplete 0 txBytes,
          .tcgen05MmaStart 0 1,
          .tmaBulkIssue 1 0 txBytes txBytes ]
     let mid := runBlackwell (initBlackwell 2 g) overlapTrace
     mid.fault = none ∧
       ∃ (h0 : 0 < mid.stages.length) (h1 : 1 < mid.stages.length),
         mid.stages[0].mmaReading = true ∧ mid.stages[1].filling = true) := by
  constructor
  · intro ops
    dsimp only
    intro hFault hEx
    have hSound := monitor_soundness_smem_proxy_tmem_safety 1 (Nat.le_refl 1) g ops hFault
    rcases hSound with ⟨hLen, hSlots, _, _, _⟩
    rcases hEx with ⟨i, j, hi, hj, hMma, hFill⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0
    subst hj0
    have hMem : (runBlackwell (initBlackwell 1 g) ops).stages[0] ∈
        (runBlackwell (initBlackwell 1 g) ops).stages := List.getElem_mem hi
    have hDisj := (hSlots _ hMem).2.1
    rw [hFill, hMma] at hDisj
    cases hDisj
  · dsimp only
    rw [runBlackwell_append, prologue_reaches_zero_tiles 2 g]
    have hNoZero : (decide (txBytes > 0) && (txBytes == 0)) = false := by
      cases txBytes <;> rfl
    have hFullEq : mbarCompleteTx 1 (mbarArriveExpectTx 1 initSlot.full txBytes) txBytes =
        { phase := 1, arrRem := 1, txRem := 0 } :=
      mbar_full_cycle 0 txBytes
    have hStages0 : expectedStagesAfter 2 0 = [initSlot, initSlot] := by
      rw [expectedStagesAfter_zero]
      rfl
    let s1 : StageSlot := { initSlot with
      full          := mbarArriveExpectTx 1 initSlot.full txBytes
      dmaRem        := txBytes
      filling       := true
      fillIsGeneric := false
    }
    let s2 : StageSlot := { s1 with
      full          := { phase := 1, arrRem := 1, txRem := 0 }
      dmaRem        := 0
      filling       := false
      fillIsGeneric := false
      proxy         := .asyncVisible
      prodEpoch     := 1
    }
    let s3 : StageSlot := { s2 with mmaReading := true }
    have hLife : ∀ (stgs : List StageSlot) (p c m : Nat),
        checkActiveLifecycle { expectedStateAfterTiles 2 0 g with
          stages := stgs, prodIdx := p, consIdx := c, mmaInflight := m } = none := by
      intro stgs p c m
      cases g <;> simp [checkActiveLifecycle, expectedStateAfterTiles]
    have hOp1 : stepBlackwell (expectedStateAfterTiles 2 0 g)
        (.tmaBulkIssue 0 0 txBytes txBytes) =
        { expectedStateAfterTiles 2 0 g with stages := [s1, initSlot], prodIdx := 1 } := by
      unfold stepBlackwell stepTmaBulkIssue
      have hL := hLife (expectedStagesAfter 2 0) 0 0 0
      simp only [expectedStateAfterTiles] at hL ⊢
      rw [hL, hStages0]
      simp [initSlot, mbarInit, s1]
    have hOp2 : stepBlackwell { expectedStateAfterTiles 2 0 g with stages := [s1, initSlot], prodIdx := 1 }
        (.dmaChunkComplete 0 txBytes) =
        { expectedStateAfterTiles 2 0 g with stages := [s2, initSlot], prodIdx := 1 } := by
      unfold stepBlackwell stepDmaChunkComplete
      have hL := hLife [s1, initSlot] 1 0 0
      simp only [expectedStateAfterTiles] at hL ⊢
      rw [hL]
      have hFull0 : mbarCompleteTx 1 (mbarArriveExpectTx 1 (mbarInit 1) txBytes) txBytes =
          { phase := 1, arrRem := 1, txRem := 0 } := hFullEq
      simp [s1, s2, initSlot, hNoZero, hFull0]
    have hOp3 : stepBlackwell { expectedStateAfterTiles 2 0 g with stages := [s2, initSlot], prodIdx := 1 }
        (.tcgen05MmaStart 0 1) =
        { expectedStateAfterTiles 2 0 g with
          stages := [s3, initSlot], prodIdx := 1, consIdx := 1, mmaInflight := 1 } := by
      unfold stepBlackwell stepTcgen05MmaStart
      have hL := hLife [s2, initSlot] 1 0 0
      simp only [expectedStateAfterTiles] at hL ⊢
      rw [hL]
      simp [s3, s2, s1, initSlot]
    have hOp4 : stepBlackwell { expectedStateAfterTiles 2 0 g with
          stages := [s3, initSlot], prodIdx := 1, consIdx := 1, mmaInflight := 1 }
        (.tmaBulkIssue 1 0 txBytes txBytes) =
        { expectedStateAfterTiles 2 0 g with
          stages := [s3, s1], prodIdx := 2, consIdx := 1, mmaInflight := 1 } := by
      unfold stepBlackwell stepTmaBulkIssue
      have hL := hLife [s3, initSlot] 1 1 1
      simp only [expectedStateAfterTiles] at hL ⊢
      rw [hL]
      simp [initSlot, mbarInit, s1]
    rw [runBlackwell_cons, hOp1, runBlackwell_cons, hOp2,
        runBlackwell_cons, hOp3, runBlackwell_cons, hOp4, runBlackwell_nil]
    refine ⟨rfl, by simp, by simp, rfl, rfl⟩


/-! ## 8. Theorem 4: Real-World Blackwell Bug Archaeology (All 7 Bug Classes + Repairs) -/

-- 1. NVIDIA CUTLASS #3948: non-bulk cp.async (generic proxy) without forward proxy fence
def traceCutlass3948Bug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .cpAsyncGenericIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceCutlass3948Fixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .cpAsyncGenericIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .fenceProxyAsync 0,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

theorem cutlass_issue_3948_cpasync_missing_fwd_proxy_fence :
    (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass3948Bug).fault =
      some .missingFwdProxyFence ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass3948Fixed) 1 = true := by
  decide

-- 2. NVIDIA CUTLASS #3947: tcgen05.cp overwriting TMEM scale factors while tcgen05.mma in flight
def traceCutlass3947Bug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05CpStart,
    .tcgen05CpEnd,
    .tcgen05MmaStart 0 1,
    .tcgen05CpStart,
    .tcgen05CpEnd,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceCutlass3947Fixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05CpStart,
    .tcgen05CpEnd,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05CpStart,
    .tcgen05CpEnd,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

theorem cutlass_issue_3947_tmem_scale_factor_overwrite :
    (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass3947Bug).fault =
      some .tmemScaleFactorRace ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass3947Fixed) 1 = true := by
  decide

-- 3. TensorRT-LLM #23366: transform warp generic SMEM access before stage-0 TMA refill without forward proxy fence
def traceTrtllm23366Bug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .fenceProxyReverse 0,
    .genericSmemWrite 0,
    .tmaBulkIssue 0 1 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceTrtllm23366Fixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .fenceProxyReverse 0,
    .genericSmemWrite 0,
    .fenceProxyAsync 0,
    .tmaBulkIssue 0 1 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

theorem trtllm_issue_23366_transform_warp_tma_refill_proxy :
    (runBlackwell (initBlackwell 1 .ctaGroup1) traceTrtllm23366Bug).fault =
      some .missingFwdProxyFence ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 1 .ctaGroup1) traceTrtllm23366Fixed) 2 = true := by
  decide

-- 4. Triton ProxyFenceInsertion: reverse proxy buffer reuse after tcgen05.mma without reverse fence
def traceTritonRevProxyBug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .cpAsyncGenericIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .fenceProxyAsync 0,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .cpAsyncGenericIssue 0 1 128 128,
    .dmaChunkComplete 0 128,
    .fenceProxyAsync 0,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceTritonRevProxyFixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .cpAsyncGenericIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .fenceProxyAsync 0,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .fenceProxyReverse 0,
    .cpAsyncGenericIssue 0 1 128 128,
    .dmaChunkComplete 0 128,
    .fenceProxyAsync 0,
    .tcgen05MmaStart 0 0,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

theorem triton_reverse_proxy_buffer_reuse_bug :
    (runBlackwell (initBlackwell 1 .ctaGroup1) traceTritonRevProxyBug).fault =
      some .missingRevProxyFence ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 1 .ctaGroup1) traceTritonRevProxyFixed) 2 = true := by
  decide

-- 5. NVIDIA CUTLASS #2098 / #2974: missing tcgen05.fence::{before,after}_thread_sync before tcgen05.ld
def traceCutlass2974Bug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceCutlass2974Fixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

theorem cutlass_issue_2974_missing_tcgen05_thread_sync_fence :
    (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass2974Bug).fault =
      some .missingTcgen05Fence ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 2 .ctaGroup1) traceCutlass2974Fixed) 1 = true := by
  decide

-- 6. Blackwell cta_group::2 unsynced cluster TMEM dealloc without barrier.cluster
def traceCtaGroup2DeallocBug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmemAlloc 1,
    .clusterBarrierAlloc,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0,
    .tmemDealloc 1 ]

def traceCtaGroup2DeallocFixed : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmemAlloc 1,
    .clusterBarrierAlloc,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .clusterBarrierDealloc,
    .tmemDealloc 0,
    .tmemDealloc 1 ]

theorem cta_group2_unsynced_cluster_dealloc_trap :
    (runBlackwell (initBlackwell 2 .ctaGroup2) traceCtaGroup2DeallocBug).fault =
      some .clusterUnsyncedCtaGroup2 ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 2 .ctaGroup2) traceCtaGroup2DeallocFixed) 1 = true := by
  decide

-- 7. Blackwell classic bugs: B1 parity wrap, B3 expect_tx mismatch, B4 premature TMEM dealloc
def traceB1ParityWrapS3K4Bug : List BlackwellOp :=
  unflippedParityPipeline 3 4 128 .ctaGroup1

def traceB3ExpectTxBug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 256,
    .dmaChunkComplete 0 256,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tcgen05WaitLd,
    .tmemDealloc 0 ]

def traceB4PrematureDeallocBug : List BlackwellOp :=
  [ .tmemAlloc 0,
    .tmaBulkIssue 0 0 128 128,
    .dmaChunkComplete 0 128,
    .tcgen05MmaStart 0 1,
    .tcgen05MmaEnd 0,
    .tcgen05FenceBeforeSync,
    .tcgen05FenceAfterSync,
    .tcgen05LdIssue,
    .tmemDealloc 0 ]

theorem blackwell_b1_parity_b3_expect_tx_b4_premature_dealloc :
    (runBlackwell (initBlackwell 3 .ctaGroup1) traceB1ParityWrapS3K4Bug).fault =
      some .wrongWaitParity ∧
    (runBlackwell (initBlackwell 2 .ctaGroup1) traceB3ExpectTxBug).fault =
      some .expectTxMismatch ∧
    (runBlackwell (initBlackwell 2 .ctaGroup1) traceB4PrematureDeallocBug).fault =
      some .prematureTmemDealloc ∧
    cleanBlackwellExit (runBlackwell (initBlackwell 3 .ctaGroup1) (canonicalTmaPipeline 3 4 128 .ctaGroup1)) 4 = true := by
  decide

end BlackwellSm100
