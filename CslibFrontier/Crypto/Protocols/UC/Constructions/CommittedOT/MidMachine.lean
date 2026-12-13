/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intermediate Machine `comOTMidMachine`, State Kernel `midKernel`, and Supermartingale Potential

This internal proof-support module constructs the two-mode intermediate closed machine
`comOTMidMachine cap otCap κ C` sitting between `comOTProtocol` (Hop 1, exact `0`-error intertwining
via `midKernel`) and `fComOT ∘ comOTSim` (Hop 2, 1-step supermartingale with initial budget
`≤ 3 * otCap κ * 2⁻¹ ^ κ`):

* `MidState`: `.good sim ideal track` or `.escaped real` (storing `RealFlatState`).
* `midKernel`: pushes `PMF.uniformOfFintype (FullTape (otCap κ) κ)` through `packReal ∘ realOf`
  on `.good`, and returns `PMF.pure (packReal real)` on `.escaped`.
* `comOTMidMachine`: runs `comOTSim` against `fComOT`, updates monotonic `MidTrack`, and jumps to
  `.escaped` (drawing a fresh `FullTape`) only when `escapeRecv` (at `coinOpen`) or `escapeSend`
  (at `coinSend`) holds.
* `midBudget`: per-slot supermartingale potential dominating `1` upon escape and bounded initially
  by `3 * otCap κ * 2⁻¹ ^ κ` (and identically `0` when `C = ∅`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Unpacking `RealFlatState` and running `comOTSim` purely against `fComOT` -/

/-- Unpack `(corruptRouter C (comOTProtocol cap otCap κ C)).State` into `RealFlatState`. -/
private noncomputable def unpackReal (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (comOTProtocol cap otCap κ C)).State → RealFlatState
  | (hyb, sub) =>
    let hcom : HComAndState := sub 0
    let (_, f0) := sub 1
    let (_, f1) := sub 2
    ⟨hyb, hcom, fun | 0 => f0 | 1 => f1⟩

private theorem packReal_unpackReal (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : (corruptRouter C (comOTProtocol cap otCap κ C)).State) :
    packReal cap otCap κ C (unpackReal cap otCap κ C st) = st := by
  rcases st with ⟨hyb, sub⟩
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · rfl
  · cases sub 1; rfl
  · cases sub 2; rfl

/-- Run an `FComOTRoutedSpec` program purely in `ProbComp` against `fComOT`'s deterministic
`routedPure` transition. -/
private def runWithIdealPure {α : Type} (C : Finset (Fin 2))
    (prog : ProbOracleComp FComOTRoutedSpec α) (sF : ComOTState) :
    ProbComp (α × ComOTState) :=
  match prog with
  | .pure a => pure (a, sF)
  | .liftBind (.inl k) cont =>
    ProbComp.unifFin k >>= fun r => runWithIdealPure C (cont r) sF
  | .liftBind (.inr q) cont =>
    let res := routedPure C ComOTState.stepInput ComOTState.stepBackdoor q sF
    runWithIdealPure C (cont res.1) res.2

private theorem eval_runWithIdealPure {α : Type} (C : Finset (Fin 2))
    (prog : ProbOracleComp FComOTRoutedSpec α) (sF : ComOTState) :
    (runWithIdealPure C prog sF).eval = ProbOracleComp.runWith (idealPureOracle C) prog sF := by
  induction prog using OracleComp.induction generalizing sF with
  | pure a =>
    change (pure (a, sF) : ProbComp _).eval = _
    rw [ProbComp.eval_pure, ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · have h1 : runWithIdealPure C
          (OracleComp.query (spec := probOracleSpec FComOTRoutedSpec) (.inl k) >>= cont) sF =
          (ProbComp.unifFin k >>= fun r => runWithIdealPure C (cont r) sF) := rfl
      rw [h1, ProbComp.eval_bind]
      have h2 : ProbOracleComp.runWith (idealPureOracle C)
          (OracleComp.query (spec := probOracleSpec FComOTRoutedSpec) (.inl k) >>= cont) sF =
          (ProbComp.unifFin k).eval.bind fun r =>
            ProbOracleComp.runWith (idealPureOracle C) (cont r) sF := by
        change ProbOracleComp.runWith (idealPureOracle C)
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) sF = _
        rw [ProbOracleComp.runWith_sample_bind]
      rw [h2]
      congr 1; funext r; exact ih r sF
    · have h1 : runWithIdealPure C
          (OracleComp.query (spec := probOracleSpec FComOTRoutedSpec) (.inr q) >>= cont) sF =
          let res := routedPure C ComOTState.stepInput ComOTState.stepBackdoor q sF
          runWithIdealPure C (cont res.1) res.2 := rfl
      rw [h1, ProbOracleComp.runWith_bind]
      erw [ProbOracleComp.runWith_query]
      simp only [idealPureOracle, PMF.pure_bind]
      exact ih _ _

/-! ### Deterministic post-step tracking updates and escape trigger -/

/-- Deterministic post-step `SlotTrack` update for `senderStep` on `(sender, otId)`. -/
private def updateTrackSenderStep (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim sim' : ComOTSimState) (tr : SlotTrack) : SlotTrack :=
  let r := 1 - sender
  let rBank := sim.simHCom.hcom.bank r
  let sBank' := sim'.simHCom.hcom.bank sender
  match sim.simSender sender otId with
  | .coinOpen d idx =>
    let (j, k) := decodePair κ idx
    let cS := (sBank'.opened [cSSlot c κ otId j k]).getD false
    let cBit := cS ^^ d.cRBits idx
    let surv := !cBit
    let tr1 : SlotTrack :=
      { tr with sCS := Function.update tr.sCS idx cS, sOpenedCoin := idx + 1 }
    if r ∈ C then
      let bAud := (rBank.bits (bSlot c κ otId j k cBit)).getD false
      let yAud := (rBank.bits (ySlot c κ otId j k cBit)).getD false
      let aAud := (sim'.simABits sender otId (rotIdx κ j k cBit) bAud).getD false
      let bSurv := (rBank.bits (bSlot c κ otId j k surv)).getD false
      let ySurv := (rBank.bits (ySlot c κ otId j k surv)).getD false
      let aSurv := (sim'.simABits sender otId (rotIdx κ j k surv) bSurv).getD false
      { tr1 with
        rFailedAny := tr1.rFailedAny || (yAud != aAud)
        rBadBlock :=
          if ySurv != aSurv then Function.update tr1.rBadBlock j true else tr1.rBadBlock
        pivot :=
          if (tr1.pivot j).isNone && recvSideSafe sim c κ sender otId j k surv then
            Function.update tr1.pivot j (some k)
          else tr1.pivot }
    else tr1
  | .waitDelta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let ld := [bSlot c κ otId j k sSide, uSlot c κ otId]
    if rBank.openDelivered ld then
      match rBank.opened ld with
      | some deltaVal => { tr with sDelta := Function.update tr.sDelta idx deltaVal }
      | none => tr
    else tr
  | .openAlign d j =>
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let d0 := (sBank'.opened (alignList c κ otId surv delta false j)).getD false
    let d1 := (sBank'.opened (alignList c κ otId surv delta true j)).getD false
    { tr with
      sAlign0 := Function.update tr.sAlign0 j d0
      sAlign1 := Function.update tr.sAlign1 j d1
      sOpenedAlign := j + 1 }
  | _ => tr

/-- Deterministic post-step `SlotTrack` update for `recvStep` on `(sender, otId)`. -/
private def updateTrackRecvStep (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim sim' : ComOTSimState) (tr : SlotTrack) : SlotTrack :=
  let r := 1 - sender
  let sBank := sim.simHCom.hcom.bank sender
  let rBank' := sim'.simHCom.hcom.bank r
  match sim.simRecv sender otId with
  | .coinSend _ idx =>
    let (j, k) := decodePair κ idx
    let cR := (sim'.simSentCoinR sender otId idx).getD false
    let bAud := match sim'.simRecv sender otId with
      | .coinSend d' _ | .auditStep d' _ => d'.audBBits idx
      | _ => false
    if sender ∈ C then
      let cSCom := (sBank.bits (cSSlot c κ otId j k)).getD false
      let cBit := cSCom ^^ cR
      let surv := !cBit
      { tr with
        rCoinSent := idx + 1
        rAudSide := Function.update tr.rAudSide idx cBit
        rAudB := Function.update tr.rAudB idx bAud
        sFailedAny := tr.sFailedAny || sideDisagree sim c κ sender otId j k cBit bAud
        sBadBlock :=
          if !sideConsistent sim c κ sender otId j k surv then
            Function.update tr.sBadBlock j true
          else tr.sBadBlock }
    else { tr with rCoinSent := idx + 1 }
  | .auditStep d idx =>
    if sender ∉ C then
      let record := fun (tr0 : SlotTrack) =>
        let (j, k) := decodePair κ idx
        let cSVal := (sBank.opened [cSSlot c κ otId j k]).getD false
        let cBit := cSVal ^^ d.cRBits idx
        let bAud := (rBank'.opened [bSlot c κ otId j k cBit]).getD false
        { tr0 with
          rAudited := idx + 1
          rAudSide := Function.update tr0.rAudSide idx cBit
          rAudB := Function.update tr0.rAudB idx bAud }
      match sim'.simRecv sender otId with
      | .auditStep _ idx' => if idx' = idx + 1 then record tr else tr
      | .stage1Init _ => record tr
      | _ => tr
    else tr
  | .stage1Delta d idx =>
    let (j, k) := decodePair κ idx
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let deltaVal := (rBank'.opened [bSlot c κ otId j k sSide, uSlot c κ otId]).getD false
    { tr with rOpenedDelta := idx + 1, rDelta := Function.update tr.rDelta idx deltaVal }
  | .stage2Z d j =>
    if j = 0 then tr
    else
      let surv := survSide κ d.cSBits d.cRBits
      let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
      let l0 := alignList c κ otId surv delta false j
      let l1 := alignList c κ otId surv delta true j
      if sBank.openDelivered l0 && sBank.openDelivered l1 then
        match sBank.opened l0, sBank.opened l1 with
        | some d0, some d1 =>
          { tr with
            rAlign0 := Function.update tr.rAlign0 j d0
            rAlign1 := Function.update tr.rAlign1 j d1 }
        | _, _ => tr
      else tr
  | .stage6OpenD d =>
    let dBit := (rBank'.opened (dOpenList c κ otId d.slotC)).getD false
    { tr with rOpenedD := true, rDBit := dBit }
  | _ => tr

/-- Deterministic post-step `MidTrack` update across all network queries `nq`. -/
private def updateTrack (C : Finset (Fin 2)) (c oc κ : ℕ)
    (nq : RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (sim sim' : ComOTSimState) (track : MidTrack) : MidTrack :=
  match nq with
  | .inr (.outer (.senderStep sender otId)) =>
    if sender ∉ C ∧ otId < oc then
      track.set sender otId (updateTrackSenderStep C c κ sender otId sim sim' (track sender otId))
    else track
  | .inr (.outer (.deliverCoinR sender otId bit)) =>
    if sender ∉ C ∧ otId < oc then
      match sim.simSender sender otId with
      | .waitCoinR _ idx =>
        let authOk :=
          if (1 - sender) ∈ C then true else sim.simSentCoinR sender otId idx == some bit
        if authOk then
          let tr := track sender otId
          track.set sender otId { tr with sCR := Function.update tr.sCR idx bit }
        else track
      | _ => track
    else track
  | .inr (.outer (.deliverD sender otId slotC)) =>
    if sender ∉ C ∧ otId < oc then
      match sim.simSender sender otId, sim'.simSender sender otId with
      | .waitD _, .waitFinal _ _ e0 e1 =>
        let rBank := sim.simHCom.hcom.bank (1 - sender)
        let dBit := (rBank.opened (dOpenList c κ otId slotC)).getD false
        let tr := track sender otId
        track.set sender otId { tr with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
      | _, _ => track
    else track
  | .inr (.outer (.recvStep sender otId)) =>
    if (1 - sender) ∉ C ∧ otId < oc then
      track.set sender otId (updateTrackRecvStep C c κ sender otId sim sim' (track sender otId))
    else track
  | _ => track

/-- Whether `comOTMidMachine` escapes to `.escaped` right after `(nq, sim → sim', track')`. -/
private def shouldEscape (C : Finset (Fin 2)) (oc κ : ℕ)
    (nq : RoutedNetQ 2 ComOTInput ComOTFullNetQ) (sim : ComOTSimState) (track' : MidTrack) :
    Bool :=
  match nq with
  | .inr (.outer (.senderStep sender otId)) =>
    if decide (sender ∉ C) && decide ((1 - sender) ∈ C) && decide (otId < oc) then
      match sim.simSender sender otId with
      | .coinOpen _ _ => escapeRecv κ (track' sender otId)
      | _ => false
    else false
  | .inr (.outer (.recvStep sender otId)) =>
    if decide (sender ∈ C) && decide ((1 - sender) ∉ C) && decide (otId < oc) then
      match sim.simRecv sender otId with
      | .coinSend _ _ => escapeSend κ (track' sender otId)
      | _ => false
    else false
  | _ => false

/-! ### `MidState`, `midKernel`, and `comOTMidMachine` -/

/-- Two-mode state of `comOTMidMachine`: either `.good sim ideal track` or `.escaped real`. -/
private inductive MidState : Type where
  | good (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
  | escaped (real : RealFlatState)

/-- Initial `.good` state of `comOTMidMachine`. -/
private def MidState.init (cap otCap : ℕ → ℕ) (κ : ℕ) : MidState :=
  .good { simHCom := HComAndState.init (comOTExtCap cap otCap κ) }
    (ComOTState.init (cap κ) (otCap κ)) (fun _ _ => {})

/-- Intermediate closed machine interpolating between `comOTProtocol` (Hop 1, exact `0`-error
intertwining) and `fComOT ∘ comOTSim` (Hop 2, 1-step supermartingale). -/
noncomputable def comOTMidMachine (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)) where
  State := MidState
  init := pure (MidState.init cap otCap κ)
  handle q s := match s with
    | .escaped real =>
      (fun p => (p.1, MidState.escaped (unpackReal cap otCap κ C p.2))) <$>
        ((corruptRouter C (comOTProtocol cap otCap κ C)).handle q).run
          (packReal cap otCap κ C real)
    | .good sim ideal track =>
      match q with
      | .inl (i, x) =>
        if i ∈ C then pure (none, .good sim ideal track)
        else
          let res := ideal.stepInput i x
          pure (res.1, .good sim res.2 track)
      | .inr nq =>
        ProbOracleComp.sample do
          let ((r, sim'), ideal') ←
            runWithIdealPure C (((comOTSim cap otCap κ C).handle nq).run sim) ideal
          let track' := updateTrack C (cap κ) (otCap κ) κ nq sim sim' track
          if shouldEscape C (otCap κ) κ nq sim track' then
            let τ ← ProbComp.uniform (FullTape (otCap κ) κ)
            return (r, .escaped (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))
          else
            return (r, .good sim' ideal' track')

/-- State kernel mapping `.good` states to the uniform-tape pushforward through `packReal ∘ realOf`
and `.escaped` states to `PMF.pure (packReal real)`. -/
noncomputable def midKernel (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comOTMidMachine cap otCap κ C).State →
      PMF (corruptRouter C (comOTProtocol cap otCap κ C)).State
  | .good sim ideal track =>
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim ideal track τ)
  | .escaped real => PMF.pure (packReal cap otCap κ C real)

/-- Key Hop-1 cancellation lemma: escaping to `.escaped` by sampling a fresh `FullTape` produces the
exact same distribution under `midKernel` as staying in `.good`. -/
private theorem midKernel_escape_cancel {R : Type} (cap otCap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (r : R) (sim' : ComOTSimState) (ideal' : ComOTState)
    (track' : MidTrack) (esc : Bool) :
    (ProbComp.eval (if esc then
        (ProbComp.uniform (FullTape (otCap κ) κ) >>= fun τ =>
          pure (r, MidState.escaped (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ)))
      else pure (r, MidState.good sim' ideal' track'))).bind
      (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) =
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
      (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ)) := by
  cases esc
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, midKernel,
      PMF.map_comp]
    rfl
  · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, midKernel, PMF.pure_map]
    rfl

/-- Closed evaluation of `comOTMidMachine.handle (.inr nq)` on `.good sim ideal track` composed with
`midKernel` cancels `shouldEscape` completely. -/
private theorem midKernel_bind_midHandle_inr (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : RoutedNetQ 2 ComOTInput ComOTFullNetQ) (sim : ComOTSimState) (ideal : ComOTState)
    (track : MidTrack) :
    (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inr nq)).run
        (MidState.good sim ideal track))).bind
      (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) =
    (ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle nq).run sim) ideal).bind fun ((r, sim'), ideal') =>
      let track' := updateTrack C (cap κ) (otCap κ) κ nq sim sim' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ)) := by
  erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure, PMF.bind_bind]
  congr 1; funext ⟨⟨r, sim'⟩, ideal'⟩
  exact midKernel_escape_cancel cap otCap κ C r sim' ideal' _ _

/-- Closed evaluation of `comOTMidMachine.handle q` on `.escaped real` commutes identically with
`midKernel`. -/
private theorem midKernel_bind_midHandle_escaped (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ) (real : RealFlatState) :
    (midKernel cap otCap κ C (.escaped real)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run
          (MidState.escaped real))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rw [midKernel, PMF.pure_bind]
  erw [Machine.closeEval_map, PMF.bind_map]
  symm
  refine Eq.trans (congrArg _ (funext fun ⟨r, st⟩ => ?_)) (PMF.bind_pure _)
  change PMF.map (fun s₁ => (r, s₁))
    (PMF.pure (packReal cap otCap κ C (unpackReal cap otCap κ C st))) = PMF.pure (r, st)
  rw [PMF.pure_map, packReal_unpackReal]

/-! ### Supermartingale potential `midBudget` and initial bound -/

/-- Per-slot potential for a corrupt receiver (`sender ∉ C, 1 - sender ∈ C`). -/
private noncomputable def recvSlotBudget (κ : ℕ) (tr : SlotTrack) : ℝ≥0∞ :=
  if tr.rFailedAny then 0
  else
    (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr) +
      ∑ j ∈ Finset.range (majWidth κ),
        if (tr.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j)

/-- Per-slot potential for a corrupt sender (`sender ∈ C, 1 - sender ∉ C`). -/
private noncomputable def sendSlotBudget (κ : ℕ) (tr : SlotTrack) : ℝ≥0∞ :=
  if tr.sFailedAny then 0
  else ((3 : ℝ≥0∞) / 4) ^ (majThreshold κ - sBadCount κ tr)

/-- Per-slot potential indexed by `sender : Fin 2`. -/
private noncomputable def slotBudget (C : Finset (Fin 2)) (κ : ℕ) (sender : Fin 2)
    (tr : SlotTrack) : ℝ≥0∞ :=
  if sender ∉ C ∧ (1 - sender) ∈ C then recvSlotBudget κ tr
  else if sender ∈ C ∧ (1 - sender) ∉ C then sendSlotBudget κ tr
  else 0

/-- Global Hop-2 supermartingale potential on `MidState`. -/
private noncomputable def midBudget (otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    MidState → ℝ≥0∞
  | .escaped _ => 1
  | .good _ _ track =>
    ∑ sender : Fin 2, ∑ otId ∈ Finset.range (otCap κ), slotBudget C κ sender (track sender otId)

/-- Whenever `escapeRecv` triggers, `1 ≤ recvSlotBudget κ tr`. -/
private theorem one_le_recvSlotBudget_of_escape {κ : ℕ} {tr : SlotTrack}
    (h : escapeRecv κ tr = true) : 1 ≤ recvSlotBudget κ tr := by
  simp only [escapeRecv, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hnf, hbad | hpiv⟩ := h
  · simp only [recvSlotBudget, hnf, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq_zero_of_le hbad,
      pow_zero]
    exact le_self_add
  · simp only [missingPivot, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hpiv
    obtain ⟨j, hj, hrem, hnone⟩ := hpiv
    simp only [recvSlotBudget, hnf, Bool.false_eq_true, ↓reduceIte]
    have hmem : j ∈ Finset.range (majWidth κ) := Finset.mem_range.mpr hj
    have hterm : (1 : ℝ≥0∞) ≤
        ∑ j' ∈ Finset.range (majWidth κ),
          if (tr.pivot j').isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j') := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
      cases hp : tr.pivot j
      · simp [hrem]
      · simp [hp] at hnone
    exact hterm.trans le_add_self

/-- Whenever `escapeSend` triggers, `1 ≤ sendSlotBudget κ tr`. -/
private theorem one_le_sendSlotBudget_of_escape {κ : ℕ} {tr : SlotTrack}
    (h : escapeSend κ tr = true) : 1 ≤ sendSlotBudget κ tr := by
  simp only [escapeSend, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  simp only [sendSlotBudget, h.1, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq_zero_of_le h.2,
    pow_zero, le_rfl]

private theorem recvSlotBudget_init_le (κ : ℕ) :
    recvSlotBudget κ {} ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ κ := by
  have hbad0 : rBadCount κ {} = 0 := by simp [rBadCount]
  have hrem : ∀ j, remFlip κ {} j = privRep κ := fun j => by
    unfold remFlip
    have h1 : privRep κ ≤ (j + 1) * privRep κ := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
    exact min_eq_left (by omega)
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ) ≤ (2 : ℝ≥0∞)⁻¹ ^ κ := by
    have hbase : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; norm_num
    exact pow_le_pow_of_le_one zero_le hbase (by unfold majThreshold; omega)
  have h2 : ((majWidth κ : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (privRep κ) ≤ (2 : ℝ≥0∞)⁻¹ ^ κ := by
    have hnn := ENNReal.coe_le_coe.mpr (privacy_product_bound κ)
    rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_pow,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] at hnn
    exact hnn
  simp only [recvSlotBudget, hbad0, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_none, hrem, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (2 : ℝ≥0∞)⁻¹ ^ majThreshold κ + (majWidth κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ privRep κ
      ≤ (2 : ℝ≥0∞)⁻¹ ^ κ + (2 : ℝ≥0∞)⁻¹ ^ κ := add_le_add h1 h2
    _ = 2 * (2 : ℝ≥0∞)⁻¹ ^ κ := (two_mul _).symm

private theorem sendSlotBudget_init_le (κ : ℕ) :
    sendSlotBudget κ {} ≤ (2 : ℝ≥0∞)⁻¹ ^ κ := by
  have hbad0 : sBadCount κ {} = 0 := by simp [sBadCount]
  simp only [sendSlotBudget, hbad0, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
  have hnn := ENNReal.coe_le_coe.mpr (soundness_product_bound κ)
  have h34 : (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) = (3 : ℝ≥0∞) / 4 := by
    rw [ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]; rfl
  rw [ENNReal.coe_pow, ENNReal.coe_pow, h34,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] at hnn
  exact hnn

/-- Initial budget is `0` when `C = ∅`. -/
private theorem midBudget_init_empty (cap otCap : ℕ → ℕ) (κ : ℕ) :
    midBudget otCap κ ∅ (MidState.init cap otCap κ) = 0 := by
  simp [midBudget, MidState.init, slotBudget]

/-- Initial budget is at most `3 * otCap κ * 2⁻¹ ^ κ` for every static corruption set `C`. -/
private theorem midBudget_init_le (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    midBudget otCap κ C (MidState.init cap otCap κ) ≤
      3 * (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
  simp only [midBudget, MidState.init, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Fin.sum_univ_two]
  have h01 : (1 - (0 : Fin 2)) = 1 := rfl
  have h10 : (1 - (1 : Fin 2)) = 0 := rfl
  rw [slotBudget, slotBudget, h01, h10]
  have hr := recvSlotBudget_init_le κ
  have hs := sendSlotBudget_init_le κ
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h0, h1]
  · simp only [h0, h1, not_true_eq_false, ↓reduceIte, not_false_eq_true, and_self]
    calc (otCap κ : ℝ≥0∞) * sendSlotBudget κ {} + (otCap κ : ℝ≥0∞) * recvSlotBudget κ {}
        ≤ (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ +
            (otCap κ : ℝ≥0∞) * (2 * (2 : ℝ≥0∞)⁻¹ ^ κ) :=
          add_le_add (mul_le_mul_of_nonneg_left hs zero_le) (mul_le_mul_of_nonneg_left hr zero_le)
      _ = 3 * (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by ring
  · simp only [h0, h1, not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false]
    calc (otCap κ : ℝ≥0∞) * recvSlotBudget κ {} + (otCap κ : ℝ≥0∞) * sendSlotBudget κ {}
        ≤ (otCap κ : ℝ≥0∞) * (2 * (2 : ℝ≥0∞)⁻¹ ^ κ) +
            (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ :=
          add_le_add (mul_le_mul_of_nonneg_left hr zero_le) (mul_le_mul_of_nonneg_left hs zero_le)
      _ = 3 * (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by ring
  · simp [h0, h1]

end Cslib.Crypto.Protocols.UC
