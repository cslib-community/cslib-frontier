/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveInvariant
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Ideal-Real State Kernel and Single-Step Simulation for Passive-OT Two-Party GMW

This module defines the deterministic state map `passiveIdealOfReal` from real
`gmwPassiveProtocol C_circ` states satisfying `GMWRealInv C_circ` to ideal `(gmwPassiveSim, fsfe)`
states and proves single-step kernel commutation `passive_step` across all party, routed-party,
outer-hybrid, and OT-backdoor activations. It is internal to `GMW2PC.Concrete` and is not
re-exported publicly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.passiveIdealOfReal`: state projection mapping a real
  `PassiveState` to `(GMWPassiveSimState, SFEState)`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.passiveIdealOfReal_init`: `passiveIdealOfReal` maps the initial
  real state to the initial ideal state.
* `Cslib.Crypto.Protocols.UC.GMW2PC.passive_step`: single-activation kernel commutation between
  `execMachine (fsfe ...) (gmwPassiveSim C_circ) κ C` and
  `corruptRouter C (gmwPassiveProtocol C_circ κ C)` under `GMWRealInv C_circ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Selected output bit of an `OTState Bool` once both sender messages and receiver choice are
present (`false` beforehand). -/
private def otSelectedBit (st : OTState Bool) : Bool :=
  match st.senderMsgs, st.receiverChoice with
  | some msgs, some b => msgs.select b
  | _, _ => false

/-- Reconstructed pending OT bit pair for gate `j` when simulating `1 ∈ C`. -/
private def passiveGateOTPending {n gCount : ℕ} (s : PassiveState n gCount)
    (j : Fin gCount) : Option BitPair :=
  if j.val < s.1.ctrl.gateDone then
    s.1.gateOTOut j
  else if j.val = s.1.ctrl.gateDone && s.1.ctrl.curPrep then
    if (s.2 (slot j false)).senderMsgs.isSome then
      some ⟨otSelectedBit (s.2 (slot j false)), otSelectedBit (s.2 (slot j true))⟩
    else none
  else none

/-- State projection mapping a real `PassiveState` to `(GMWPassiveSimState, SFEState)`. -/
def passiveIdealOfReal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : PassiveState n C_circ.size) :
    GMWPassiveSimState n k C_circ.size × SFEState 2 (BitString n) :=
  ({ hasMask := fun i => (s.1.ctrl.inMask i).isSome
     gateDone := s.1.ctrl.gateDone
     curPrep := s.1.ctrl.curPrep
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted
     in0 := if 0 ∈ C then s.1.inputs 0 else none
     in1 := if 1 ∈ C then s.1.inputs 1 else none
     masks := if 0 ∈ C ∨ 1 ∈ C then s.1.ctrl.inMask else fun _ => none
     gateMasks := if 0 ∈ C then s.1.gateMasks else fun _ => none
     gateShare0 := if 0 ∈ C then s.1.gateShare0 else fun _ => none
     gateShare1 := if 1 ∈ C then s.1.gateShare1 else fun _ => none
     gateOTSent := if 0 ∈ C then s.1.gateOTSent else fun _ => none
     gateOTChoices := if 1 ∈ C then s.1.gateOTChoices else fun _ => none
     gateOTPending := if 1 ∈ C then passiveGateOTPending s else fun _ => none
     gateOTOut := if 1 ∈ C then s.1.gateOTOut else fun _ => none
     peerOut0 := if 0 ∈ C && s.1.ctrl.delivered 0 then
       some fun j => s.1.wireShare1 (C_circ.outputs (finProdFinEquiv (0, j))) else none
     peerOut1 := if 1 ∈ C && s.1.ctrl.delivered 1 then
       some fun j => s.1.wireShare0 (C_circ.outputs (finProdFinEquiv (1, j))) else none
     ot := fun j => (s.2 j).status },
   { inputs := s.1.inputs
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted })

/-- `passiveIdealOfReal` maps the initial real state to the initial ideal state. -/
theorem passiveIdealOfReal_init {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2)) :
    passiveIdealOfReal C_circ C ({}, fun _ => {}) = ({}, {}) := by
  dsimp only [passiveIdealOfReal, passiveGateOTPending]
  refine Prod.ext ?_ rfl
  by_cases h1 : 1 ∈ C
  · apply GMWPassiveSimState.ext <;> (try funext x) <;>
      simp [h1, passiveGateOTPending, OTState.status]
  · apply GMWPassiveSimState.ext <;> (try funext x) <;>
      simp [h1, OTState.status]

/-- Simulated `wireShare0` agrees with real `wireShare0` whenever `0 ∈ C`. -/
private theorem passiveIdealOfReal_wireShare0 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) (h0 : 0 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare0 = s.1.wireShare0 := by
  simp only [GMWPassiveSimState.wireShare0, GMWState.wireShare0, passiveIdealOfReal, h0, true_or,
    ↓reduceIte]

/-- Simulated `wireShare1` agrees with real `wireShare1` whenever `1 ∈ C`. -/
private theorem passiveIdealOfReal_wireShare1 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) (h1 : 1 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare1 = s.1.wireShare1 := by
  simp only [GMWPassiveSimState.wireShare1, GMWState.wireShare1, passiveIdealOfReal, h1, or_true,
    ↓reduceIte]

/-- Simulated `extractView i` equals real `extractView C_circ i` for corrupted party `i ∈ C`. -/
private theorem passiveIdealOfReal_extractView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) {i : Fin 2} (hi : i ∈ C) :
    (passiveIdealOfReal C_circ C s).1.extractView i = s.1.extractView C_circ i := by
  fin_cases i
  · change (0 : Fin 2) ∈ C at hi
    simp [GMWPassiveSimState.extractView, GMWState.extractView, passiveIdealOfReal, hi]
  · change (1 : Fin 2) ∈ C at hi
    simp [GMWPassiveSimState.extractView, GMWState.extractView, passiveIdealOfReal, hi]

/-- Compatibility of `passiveIdealOfReal` with party-port step `gmwPartyStep` under `GMWRealInv`.
-/
private theorem passiveIdealOfReal_party {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (i : Fin 2) (inp : SFEInput (BitString n)) :
    let sA := (passiveIdealOfReal C_circ C s).1
    let sF := (passiveIdealOfReal C_circ C s).2
    (gmwPartyStep C_circ i inp s.1).1 =
        (SFEState.input (circuitFunctionality 2 n k C_circ) i inp sF).1 ∧
      passiveIdealOfReal C_circ C ((gmwPartyStep C_circ i inp s.1).2, s.2) =
        (if i ∈ C then
            match inp with
            | .input val =>
              if i = 0 then (if sA.in0.isNone then { sA with in0 := some val } else sA)
              else (if sA.in1.isNone then { sA with in1 := some val } else sA)
            | .query => sA
          else sA,
          (SFEState.input (circuitFunctionality 2 n k C_circ) i inp sF).2) := by
  intro sA sF
  cases inp with
  | query =>
    refine ⟨(gmwRealInv_partyOutput_eq hs i).symm, ?_⟩
    split_ifs <;> rfl
  | input val =>
    by_cases hn : (s.1.inputs i).isNone = true
    · have hd := gmwRealInv_delivered_false hs (gmwRealInv_inputsShared_false_of_input_none hs
        (Option.isNone_iff_eq_none.mp hn))
      refine ⟨by simp [gmwPartyStep, SFEState.input, sF, passiveIdealOfReal, hn], ?_⟩
      fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp_all [gmwPartyStep, SFEState.input, sA, sF, passiveIdealOfReal] <;> rfl
    · refine ⟨by simp [gmwPartyStep, SFEState.input, sF, passiveIdealOfReal,
        Bool.eq_false_iff.mpr hn], ?_⟩
      fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp_all [gmwPartyStep, SFEState.input, sA, sF, passiveIdealOfReal]

/-- Kernel step on direct party input `.inl (i, inp)`. -/
private theorem passive_step_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inl (i, inp))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inl (i, inp))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  obtain ⟨h1, h2⟩ := passiveIdealOfReal_party C_circ C hs i inp
  erw [closeEval_execMachine_ideal_inl, gmwPassive_closeEval_inl]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [PMF.pure_map]
    rfl
  · simp only [hi, ↓reduceIte] at h2 ⊢
    simp only [fsfe, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_map, h2]
    exact congrArg PMF.pure (Prod.ext h1.symm rfl)

/-- Kernel step on adversary-routed party input `.inr (.inl (i, inp))`. -/
private theorem passive_step_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inl (i, inp)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inl (i, inp)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  obtain ⟨h1, h2⟩ := passiveIdealOfReal_party C_circ C hs i inp
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inl]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte] at h2 ⊢
    simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, idealNetOracle_inl, hi, ↓reduceIte,
      ProbComp.eval_pure, pmf_norm]
    erw [PMF.pure_map, h2]
    exact congrArg PMF.pure (Prod.ext (congrArg Sum.inl h1.symm) rfl)
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, idealNetOracle_inl, hi, ↓reduceIte,
      pmf_norm]
    erw [PMF.pure_map]
    rfl

/-- Kernel step on outer `GMWNetQ.shareInput i`. -/
private theorem passive_step_outer_shareInput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer (.shareInput i))))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer (.shareInput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, gmwHybrid, runWith_norm,
    idealNetOracle_inr, SFEState.backdoor, SFEState.status, ProbComp.eval_pure, pmf_norm,
    Option.not_isSome]
  by_cases hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
  · have hd := gmwRealInv_delivered_false hs (inputsShared_ne_true_of_inMask_none
      (Option.isNone_iff_eq_none.mp (by simp only [Bool.and_eq_true] at hc; exact hc.1.2)))
    have hhm (m : BitString n) :
        (fun j => (Function.update s.1.ctrl.inMask i (some m) j).isSome) =
          Function.update (fun j => (s.1.ctrl.inMask j).isSome) i true := by
      funext j
      by_cases hji : j = i <;> simp [Function.update, hji]
    simp only [hc, ↓reduceIte]
    erw [closeEval_runFrom_liftMultiParty_sample_bind]
    by_cases h01 : 0 ∈ C ∨ 1 ∈ C <;> simp only [h01, ↓reduceIte, runWith_norm, pmf_norm] <;>
      erw [PMF.map_bind]
    · refine congrArg _ (funext fun m => ?_)
      erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [passiveIdealOfReal, hd, h01, hhm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · symm
      drop_uniform with m
      erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [passiveIdealOfReal, hd, h01, hhm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl

/-- `passiveGateOTPending` is unchanged by advancing `gateDone` past a gate with `curPrep = false`
and no recorded OT output. -/
private theorem passiveGateOTPending_advance {n gCount : ℕ} {s : PassiveState n gCount}
    {s1' : GMWState n gCount}
    (hgdone : s1'.ctrl.gateDone = s.1.ctrl.gateDone + 1)
    (hcp : s.1.ctrl.curPrep = false) (hcp' : s1'.ctrl.curPrep = false)
    (hout : s1'.gateOTOut = s.1.gateOTOut)
    (hout_cur : ∀ hlt : s.1.ctrl.gateDone < gCount,
      s.1.gateOTOut ⟨s.1.ctrl.gateDone, hlt⟩ = none) :
    passiveGateOTPending (s1', s.2) = passiveGateOTPending s := by
  funext j
  dsimp only [passiveGateOTPending]
  rw [hgdone, hcp, hcp', hout]
  by_cases hj1 : j.val < s.1.ctrl.gateDone
  · have hj2 : j.val < s.1.ctrl.gateDone + 1 := Nat.lt_trans hj1 (Nat.lt_succ_self _)
    simp only [hj1, hj2, ↓reduceIte]
  · by_cases hj2 : j.val < s.1.ctrl.gateDone + 1
    · have hj_eq : j.val = s.1.ctrl.gateDone := by omega
      have hlt : s.1.ctrl.gateDone < gCount := hj_eq ▸ j.isLt
      have hfin : j = ⟨s.1.ctrl.gateDone, hlt⟩ := Fin.ext hj_eq
      simp only [hfin, hout_cur hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
    · simp only [hj1, hj2, Bool.and_false, ↓reduceIte]

/-- Compatibility of `passiveIdealOfReal` with a local `.const` or `.not` gate transition. -/
private theorem passiveIdealOfReal_stepLocal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = false)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {c₀ c₁ c₀' c₁' : Bool}
    (h0 : 0 ∈ C → c₀' = c₀) (h1 : 1 ∈ C → c₁' = c₁) :
    let g : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let s1' : GMWState n C_circ.size := { s.1 with
      ctrl := { s.1.ctrl with gateDone := s.1.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := Function.update s.1.gateShare0 g (some c₀)
      gateShare1 := Function.update s.1.gateShare1 g (some c₁) }
    ({ sA with
        gateDone := s.1.ctrl.gateDone + 1, curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g (some c₀') else sA.gateShare0
        gateShare1 := if 1 ∈ C then Function.update sA.gateShare1 g (some c₁') else sA.gateShare1 },
      (passiveIdealOfReal C_circ C s).2) = passiveIdealOfReal C_circ C (s1', s.2) := by
  intro g sA s1'
  have hd := gmwRealInv_delivered_false_of_lt hs hlt
  have hp : passiveGateOTPending (s1', s.2) = passiveGateOTPending s :=
    passiveGateOTPending_advance rfl hcp rfl rfl fun h => hs.gateOTOut_ge ⟨_, h⟩ le_rfl
  dsimp only [passiveIdealOfReal, sA]
  by_cases h0' : 0 ∈ C <;> by_cases h1' : 1 ∈ C <;> simp [h0', h1', hd, hp, h0, h1, s1']

/-- Kernel step on outer `GMWNetQ.evalLocalGate`. -/
private theorem passive_step_outer_evalLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .evalLocalGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .evalLocalGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepEvalLocalGate, gmwHybrid,
    GMWControl.canStepGate, GMWPassiveSimState.canStepGate, GMWControl.inputsShared,
    GMWPassiveSimState.inputsShared, runWith_norm, pmf_norm]
  by_cases hcan : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && !s.1.ctrl.curPrep) = true <;>
    by_cases hlt : s.1.ctrl.gateDone < C_circ.size <;>
    simp only [hcan, hlt, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, stepLocalGate] <;>
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map] <;>
    refine congrArg PMF.pure (Prod.ext rfl ?_)
  · have hcp : s.1.ctrl.curPrep = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
      exact hcan.2
    cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
    | mk op ws =>
      cases op with
      | const b =>
        exact passiveIdealOfReal_stepLocal C_circ C hs hcp hlt (fun _ => rfl) fun _ => rfl
      | not =>
        exact passiveIdealOfReal_stepLocal C_circ C hs hcp hlt
          (fun h => congrArg (! ·) (congrFun (passiveIdealOfReal_wireShare0 C_circ s h) (ws 0)))
          (fun h => congrFun (passiveIdealOfReal_wireShare1 C_circ s h) (ws 0))
      | and | or => rfl
  all_goals rfl

/-- Status-projection effect of `prepMulOT` on an unused OT pair. -/
private theorem passive_step_outer_prepMul_ot {n gCount : ℕ} {s : PassiveState n gCount}
    {g₀ : Fin gCount}
    (hu : ∀ b : Bool, (s.2 (slot g₀ b)).senderMsgs = none ∧
      (s.2 (slot g₀ b)).receiverChoice = none)
    (a₀ b₀ a₁ b₁ r sc : Bool) :
    (fun j => (prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc j).status) =
      Function.update (Function.update (fun j => (s.2 j).status) (slot g₀ false)
        { (s.2 (slot g₀ false)).status with senderReady := true, receiverReady := true })
        (slot g₀ true)
        { (s.2 (slot g₀ true)).status with senderReady := true, receiverReady := true } := by
  have hft : slot g₀ false ≠ slot g₀ true := slot_false_ne_true _ _
  have htf : slot g₀ true ≠ slot g₀ false := (slot_false_ne_true _ _).symm
  funext j
  by_cases hjf : j = slot g₀ false
  · subst hjf
    dsimp only [prepMulOT]
    update_simp [hft, htf]
    simp [(hu false).1, (hu false).2, OTState.status]
  · by_cases hjt : j = slot g₀ true
    · subst hjt
      dsimp only [prepMulOT]
      update_simp [htf]
      simp [(hu true).1, (hu true).2, OTState.status]
    · dsimp only [prepMulOT]
      update_simp [hjf, hjt]

/-- `passiveGateOTPending` update induced by `prepMulOT`. -/
private theorem passiveGateOTPending_prepMul {n gCount : ℕ} {s : PassiveState n gCount}
    {g₀ : Fin gCount} (hg₀ : g₀.val = s.1.ctrl.gateDone)
    (hcp : s.1.ctrl.curPrep = false)
    (hu : ∀ b : Bool, (s.2 (slot g₀ b)).senderMsgs = none ∧
      (s.2 (slot g₀ b)).receiverChoice = none)
    {s1' : GMWState n gCount}
    (hgdone' : s1'.ctrl.gateDone = s.1.ctrl.gateDone) (hcp' : s1'.ctrl.curPrep = true)
    (hout' : s1'.gateOTOut = s.1.gateOTOut) (a₀ b₀ a₁ b₁ r sc : Bool) :
    passiveGateOTPending (s1', prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc) =
      Function.update (passiveGateOTPending s) g₀
        (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩) := by
  have hft : slot g₀ false ≠ slot g₀ true := slot_false_ne_true _ _
  have htf : slot g₀ true ≠ slot g₀ false := (slot_false_ne_true _ _).symm
  funext j
  by_cases hj : j = g₀
  · subst hj
    dsimp only [passiveGateOTPending, prepMulOT]
    rw [hgdone', hcp', hout']
    simp only [hg₀, Nat.lt_irrefl, ↓reduceIte,
      Function.update, ↓reduceDIte, hft, htf, (hu false).1, (hu true).1, (hu false).2, (hu true).2,
      Option.isNone_none, Option.isSome_some, otSelectedBit, OTMessages.select]
    cases b₁ <;> cases a₁ <;> simp
  · rw [Function.update_of_ne hj]
    dsimp only [passiveGateOTPending]
    rw [hgdone', hcp', hcp, hout']
    have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hj (Fin.ext (heq.trans hg₀.symm))
    have hd : decide (j.val = s.1.ctrl.gateDone) = false := decide_eq_false hjne
    simp only [hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- State-projection identity for `stepPrepMulGate` paired with `prepMulOT`. -/
private theorem passive_step_outer_prepMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (hcan : s.1.ctrl.canStepGate = true) (hlt : s.1.ctrl.gateDone < C_circ.size)
    (w₀ w₁ : Wire (2 * n) C_circ.size) (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let a₀ := s.1.wireShare0 w₀
    let b₀ := s.1.wireShare0 w₁
    let a₁ := s.1.wireShare1 w₀
    let b₁ := s.1.wireShare1 w₁
    let sA := (passiveIdealOfReal C_circ C s).1
    let otA1 := Function.update sA.ot (slot g₀ false)
      { sA.ot (slot g₀ false) with senderReady := true, receiverReady := true }
    let otA2 := Function.update otA1 (slot g₀ true)
      { otA1 (slot g₀ true) with senderReady := true, receiverReady := true }
    (passiveIdealOfReal C_circ C (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
        prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc)).1 =
      { sA with
        curPrep := true
        gateMasks := if 0 ∈ C then Function.update sA.gateMasks g₀ (some ⟨r, sc⟩) else sA.gateMasks
        gateOTSent := if 0 ∈ C then
          Function.update sA.gateOTSent g₀ (some ⟨⟨r, xor r a₀⟩, ⟨sc, xor sc b₀⟩⟩)
          else sA.gateOTSent
        gateOTChoices := if 1 ∈ C then Function.update sA.gateOTChoices g₀ (some ⟨b₁, a₁⟩)
          else sA.gateOTChoices
        gateOTPending := if 1 ∈ C then
          Function.update sA.gateOTPending g₀ (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩)
          else sA.gateOTPending
        ot := otA2 } := by
  intro g₀ a₀ b₀ a₁ b₁ sA otA1 otA2
  have hcp : s.1.ctrl.curPrep = false := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    exact hcan.2
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  have hd0 := gmwRealInv_delivered_false_of_lt hs hlt 0
  have hd1 := gmwRealInv_delivered_false_of_lt hs hlt 1
  have hot := passive_step_outer_prepMul_ot (s := s) (g₀ := g₀) hu a₀ b₀ a₁ b₁ r sc
  have hotA2 : otA2 = Function.update (Function.update (fun j => (s.2 j).status)
      (slot g₀ false) { (s.2 (slot g₀ false)).status with
        senderReady := true, receiverReady := true })
      (slot g₀ true) { (s.2 (slot g₀ true)).status with
        senderReady := true, receiverReady := true } := by
    have htf : slot g₀ true ≠ slot g₀ false := (slot_false_ne_true _ _).symm
    simp only [otA2, otA1, sA, passiveIdealOfReal, Function.update_of_ne htf]
  have hpend := passiveGateOTPending_prepMul (s := s) (g₀ := g₀) rfl hcp hu
    (s1' := stepPrepMulGate s.1 g₀ w₀ w₁ r sc) rfl rfl rfl a₀ b₀ a₁ b₁ r sc
  dsimp only [passiveIdealOfReal]
  dsimp only [a₀, b₀, a₁, b₁] at hot hpend
  rw [hot, hpend]
  dsimp only [stepPrepMulGate, a₀, b₀, a₁, b₁, sA, passiveIdealOfReal] at hotA2 ⊢
  rw [← hotA2]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp only [hd0, hd1, Bool.and_false, h0, h1, ↓reduceIte, or_true, or_false]
  all_goals rfl

/-- Kernel step on outer `GMWNetQ.prepMulGate`, using uniform OT relabeling when `0 ∉ C, 1 ∈ C`
and dropping unused simulator coins when `C = ∅`. -/
private theorem passive_step_outer_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .prepMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .prepMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepPrepMulGate, gmwHybrid,
    handlePrepMulGate, GMWControl.canStepGate, GMWPassiveSimState.canStepGate,
    GMWControl.inputsShared, GMWPassiveSimState.inputsShared]
  by_cases hcan : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && !s.1.ctrl.curPrep) = true <;>
    by_cases hlt : s.1.ctrl.gateDone < C_circ.size <;>
    simp only [hcan, hlt, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  on_goal 1 =>
    rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with _ | ⟨op, w₀, w₁⟩
  on_goal 2 =>
    conv_rhs =>
      erw [closeEval_runFrom_liftMultiParty_sample_bind]
      rw [PMF.map_bind]
      erw [PMF.map_bind]
      enter [2, r]
      erw [closeEval_runFrom_liftMultiParty_sample_bind]
      rw [PMF.map_bind]
      erw [PMF.map_bind]
      enter [2, sc]
      erw [sessionRouter_prepMulOT κ, liftMultiParty_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
    have hweq := passive_step_outer_prepMul_eq C_circ C hs hcan hlt w₀ w₁
    by_cases h0 : 0 ∈ C
    · simp only [h0, ↓reduceIte, runWith_norm, pmf_norm]
      refine congrArg _ (funext fun r => congrArg _ (funext fun sc =>
        congrArg PMF.pure (Prod.ext rfl ?_)))
      have hw := hweq r sc
      simp only [passiveIdealOfReal, h0, true_or, decide_true, Bool.true_and, ↓reduceIte,
        GMWPassiveSimState.wireShare0, GMWPassiveSimState.wireShare1,
        GMWState.wireShare0, GMWState.wireShare1] at hw ⊢
      refine Prod.ext ?_ rfl
      by_cases h1 : 1 ∈ C <;> simp only [h1, ↓reduceIte] at hw ⊢ <;> exact hw.symm
    · by_cases h1 : 1 ∈ C
      · simp only [h0, h1, ↓reduceIte, runWith_norm, pmf_norm]
        rw [ProbComp.eval_uniform]
        relabel_uniform (fun t₀ : Bool => xor t₀ (s.1.wireShare0 w₀ && s.1.wireShare1 w₁)) with r
        relabel_uniform (fun t₁ : Bool => xor t₁ (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)) with sc
        refine congrArg PMF.pure (Prod.ext rfl ?_)
        have hw := hweq (xor r (s.1.wireShare0 w₀ && s.1.wireShare1 w₁))
          (xor sc (s.1.wireShare1 w₀ && s.1.wireShare0 w₁))
        simp only [passiveIdealOfReal, h0, h1, false_or, decide_false, decide_true,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          GMWPassiveSimState.wireShare1, GMWState.wireShare1, Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false] at hw ⊢
        exact Prod.ext hw.symm rfl
      · simp only [h0, h1, ↓reduceIte, runWith_norm, pmf_norm]
        symm
        drop_uniform with r
        drop_uniform with sc
        refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
        simpa only [passiveIdealOfReal, h0, h1, or_self, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] using hweq r sc
  all_goals
    simp only [runWith_norm, pmf_norm]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl

/-- `passiveGateOTPending` preservation across `stepFinishMulGate`. -/
private theorem passiveGateOTPending_finishMul {n gCount : ℕ} {s : PassiveState n gCount}
    {g₀ : Fin gCount} (hg₀ : g₀.val = s.1.ctrl.gateDone) (hcp : s.1.ctrl.curPrep = true)
    {ms0 ms1 : OTMessages Bool} {c0 c1 : Bool}
    (hsf : (s.2 (slot g₀ false)).senderMsgs = some ms0)
    (hcf : (s.2 (slot g₀ false)).receiverChoice = some c0)
    (hst : (s.2 (slot g₀ true)).senderMsgs = some ms1)
    (hct : (s.2 (slot g₀ true)).receiverChoice = some c1)
    {s1' : GMWState n gCount}
    (hgdone' : s1'.ctrl.gateDone = s.1.ctrl.gateDone + 1) (hcp' : s1'.ctrl.curPrep = false)
    (hout : s1'.gateOTOut =
      Function.update s.1.gateOTOut g₀ (some ⟨ms0.select c0, ms1.select c1⟩)) :
    passiveGateOTPending (s1', s.2) = passiveGateOTPending s := by
  funext j
  dsimp only [passiveGateOTPending]
  rw [hgdone', hcp', hcp, hout]
  by_cases hjeq : j = g₀
  · subst hjeq
    simp [hg₀, hsf, hcf, hst, hct, otSelectedBit]
  · have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hjeq (Fin.ext (heq.trans hg₀.symm))
    by_cases hjlt : j.val < s.1.ctrl.gateDone
    · simp [hjlt, Nat.lt_succ_of_lt hjlt, Function.update_of_ne hjeq]
    · simp [hjlt, hjne, show ¬ j.val < s.1.ctrl.gateDone + 1 by omega]

/-- State-projection identity for delivered `stepFinishMulGate`. -/
private theorem passive_step_outer_finishMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (hcp : s.1.ctrl.curPrep = true) (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let masks := (sA.gateMasks g₀).getD ⟨false, false⟩
    let pend := (sA.gateOTPending g₀).getD ⟨false, false⟩
    let rm := (s.1.gateMasks g₀).getD ⟨false, false⟩
    let t₀ := (OTMessages.mk rm.fstBit (rm.fstBit ^^ s.1.wireShare0 w₀)).select (s.1.wireShare1 w₁)
    let t₁ := (OTMessages.mk rm.sndBit (rm.sndBit ^^ s.1.wireShare0 w₁)).select (s.1.wireShare1 w₀)
    { sA with
        gateDone := s.1.ctrl.gateDone + 1, curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g₀ (some
          (mulShare0 op (sA.wireShare0 w₀) (sA.wireShare0 w₁) masks.fstBit masks.sndBit))
          else sA.gateShare0
        gateShare1 := if 1 ∈ C then Function.update sA.gateShare1 g₀ (some
          (mulShare1 op (sA.wireShare1 w₀) (sA.wireShare1 w₁) pend.fstBit pend.sndBit))
          else sA.gateShare1
        gateOTOut := if 1 ∈ C then Function.update sA.gateOTOut g₀ (some pend)
          else sA.gateOTOut } =
      (passiveIdealOfReal C_circ C (stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀))
        (some (.delivered t₁)), s.2)).1 := by
  intro g₀ sA masks pend rm t₀ t₁
  have hd := gmwRealInv_delivered_false_of_lt hs hlt
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
  have hpend := passiveGateOTPending_finishMul (s := s) (g₀ := g₀) rfl hcp hsf hcf hst hct
    (s1' := stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁)))
    rfl rfl rfl
  have hpv : ∀ h1 : 1 ∈ C, pend = ⟨t₀, t₁⟩ := fun h1 => by
    simp [pend, sA, passiveIdealOfReal, h1, passiveGateOTPending, hcp, hsf, hcf, hst, hct,
      otSelectedBit, g₀, t₀, t₁, rm]
  dsimp only [passiveIdealOfReal, sA, stepFinishMulGate] at hpend hpv ⊢
  rw [hpend]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp [h0, h1, hd, hpv, GMWPassiveSimState.wireShare0, GMWPassiveSimState.wireShare1,
      GMWState.wireShare0, GMWState.wireShare1, masks, sA, passiveIdealOfReal]

/-- Kernel step on outer `GMWNetQ.finishMulGate`. -/
private theorem passive_step_outer_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .finishMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .finishMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepFinishMulGate, gmwHybrid,
    handleFinishMulGate, GMWControl.canFinishMul, GMWPassiveSimState.canFinishMul,
    GMWControl.inputsShared, GMWPassiveSimState.inputsShared, OTState.status]
  by_cases hcan : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && s.1.ctrl.curPrep) = true <;>
    by_cases hlt : s.1.ctrl.gateDone < C_circ.size <;>
    simp only [hcan, hlt, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with _ | ⟨op, w₀, w₁⟩
    · simp only [runWith_norm, pmf_norm]
      erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_map]
      rfl
    · have hcp : s.1.ctrl.curPrep = true := by
        simp only [Bool.and_eq_true] at hcan
        exact hcan.2
      obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
      erw [sessionRouter_queryOT, sessionRouter_queryOT]
      dsimp only [otPartyStep]
      simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
      erw [Function.update_eq_self, Function.update_eq_self, liftMultiParty_pure,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
      rw [receiverOutput_of_some hsf hcf, receiverOutput_of_some hst hct]
      have hfeq := passive_step_outer_finishMul_eq C_circ C hs hcp hlt hbw
      cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).aborted <;>
        cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).aborted <;>
        cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).delivered <;>
        cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).delivered <;>
        simp only [Bool.false_or, Bool.or_false, Bool.or_self, Bool.and_self, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, runWith_norm, idealNetOracle_inr,
          StateT.run, SFEState.backdoor, ProbComp.eval_pure, pmf_norm] <;>
        first
          | rfl
          | exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hfeq rfl))
  all_goals
    simp only [runWith_norm, pmf_norm]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl

/-- State-projection identity for `GMWNetQ.deliverOutput i`. -/
private theorem passiveIdealOfReal_deliver {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} {x : Fin 2 → BitString n} (hx : s.1.WireInv C_circ x)
    (hdone : s.1.ctrl.gateDone = C_circ.size) (i : Fin 2) :
    let y := circuitFunctionality 2 n k C_circ x i
    let s1 : GMWPassiveSimState n k C_circ.size :=
      { (passiveIdealOfReal C_circ C s).1 with
        delivered := Function.update s.1.ctrl.delivered i true }
    let out0 : BitString k := fun j =>
      s1.wireShare0 (C_circ.outputs (finProdFinEquiv (0, j))) ^^ y j
    let out1 : BitString k := fun j =>
      y j ^^ s1.wireShare1 (C_circ.outputs (finProdFinEquiv (1, j)))
    (if i ∈ C then
        (if i = 0 then { s1 with peerOut0 := some out0 } else { s1 with peerOut1 := some out1 })
      else s1) =
      (passiveIdealOfReal C_circ C ({ s.1 with ctrl := { s.1.ctrl with
        delivered := Function.update s.1.ctrl.delivered i true } }, s.2)).1 := by
  intro y s1 out0 out1
  have hrec := congrFun (gmwState_reconstructOutput_eq hx hdone i)
  by_cases hi : i ∈ C <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [passiveIdealOfReal, hi, s1, y, out0, out1, ← hrec, GMWState.reconstructOutput,
    GMWPassiveSimState.wireShare0, GMWPassiveSimState.wireShare1, GMWState.wireShare0,
    GMWState.wireShare1, Function.update]
  all_goals rfl

/-- Kernel step on outer `GMWNetQ.deliverOutput i`. -/
private theorem passive_step_outer_deliverOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer (.deliverOutput i))))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer (.deliverOutput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepDeliverOutput, gmwHybrid,
    GMWControl.canDeliver, GMWPassiveSimState.canDeliver, GMWControl.inputsShared,
    GMWPassiveSimState.inputsShared]
  by_cases hc : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && decide (s.1.ctrl.gateDone = C_circ.size)) = true
  · have hc' := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'
    obtain ⟨x, hx, hsub, hev⟩ := gmwRealInv_inputsShared_eval hs
      (by simp only [GMWControl.inputsShared, Bool.and_eq_true]; exact hc'.1.2)
    simp only [hc, ↓reduceIte]
    have hnab : (!s.1.ctrl.aborted) = true := by simp [hc'.1.1]
    simp only [hnab, runWith_norm, idealNetOracle_inr, StateT.run, SFEState.backdoor, hsub,
      Bool.and_self, ↓reduceIte, ProbComp.eval_pure, pmf_norm]
    have hmem := passiveIdealOfReal_deliver C_circ C hx hc'.2 i
    have hev' : (⟨s.1.inputs, Function.update s.1.ctrl.delivered i true,
        s.1.ctrl.aborted⟩ : SFEState 2 (BitString n)).eval?
          (circuitFunctionality 2 n k C_circ) =
        some (circuitFunctionality 2 n k C_circ x) := hev
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, runWith_norm, idealNetOracle_inl, StateT.run, SFEState.input,
        SFEState.partyOutput, Function.update_self, hev', Option.map_some, ProbComp.eval_pure,
        pmf_norm] at hmem ⊢
      by_cases hi0 : i = 0 <;>
        simp only [hi0, ↓reduceIte, runWith_norm, pmf_norm] at hmem ⊢ <;>
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hmem rfl))
    · simp only [hi, ↓reduceIte, runWith_norm, pmf_norm] at hmem ⊢
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hmem rfl))
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl

/-- Kernel step on outer `GMWNetQ.abort` and `GMWNetQ.readView`. -/
private theorem passive_step_outer_abort_readView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (hgq : gq = .abort ∨ ∃ i, gq = .readView i)
    {s : PassiveState n C_circ.size} :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer gq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_outer]
  rcases hgq with rfl | ⟨i, rfl⟩
  · simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, gmwHybrid, runWith_norm,
      idealNetOracle_inr, ProbComp.eval_pure, pmf_norm]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl
  · by_cases hi : i ∈ C <;>
      simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, gmwHybrid, hi, ↓reduceIte,
        runWith_norm, pmf_norm] <;>
      erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_map]
    · rw [← passiveIdealOfReal_extractView C_circ s hi]
      rfl
    · rfl

/-- Updating OT session `j` while preserving `senderMsgs` and `receiverChoice` preserves
`passiveGateOTPending`. -/
private theorem passiveGateOTPending_update_ot {n gCount : ℕ} {s : PassiveState n gCount}
    (j : Fin (2 * gCount)) {st' : OTState Bool}
    (hsm : st'.senderMsgs = (s.2 j).senderMsgs)
    (hrc : st'.receiverChoice = (s.2 j).receiverChoice) :
    passiveGateOTPending (s.1, Function.update s.2 j st') = passiveGateOTPending s :=
  funext fun g' => by
    have hsm_eq : ∀ b : Bool, (Function.update s.2 j st' (slot g' b)).senderMsgs =
        (s.2 (slot g' b)).senderMsgs := fun b => by
      by_cases h : slot g' b = j
      · subst h
        simp only [Function.update_self, hsm]
      · simp only [Function.update_of_ne h]
    have hrc_eq : ∀ b : Bool, (Function.update s.2 j st' (slot g' b)).receiverChoice =
        (s.2 (slot g' b)).receiverChoice := fun b => by
      by_cases h : slot g' b = j
      · subst h
        simp only [Function.update_self, hrc]
      · simp only [Function.update_of_ne h]
    dsimp only [passiveGateOTPending, otSelectedBit]
    simp only [hsm_eq false, hrc_eq false, hsm_eq true, hrc_eq true]

/-- Kernel step on subroutine OT network port `.inr (.inr (.sub j sq))`. -/
private theorem passive_step_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    {s : PassiveState n C_circ.size} :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.sub j sq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.sub j sq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (closeEval_execMachine_ideal_inr _ _ κ C _ _ _).trans ?_
  erw [gmwPassive_closeEval_inr_inr_sub]
  rcases sq with ⟨i, x⟩ | bq
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, pmf_norm]
    erw [PMF.pure_map]
    rfl
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, pmf_norm]
    erw [PMF.pure_map]
    obtain ⟨hsm, hrc, hst⟩ := stepOTState_fields bq (s.2 j)
    have hp := passiveGateOTPending_update_ot (s := s) j hsm hrc
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only [passiveIdealOfReal]
    congr 1
    · by_cases h1 : 1 ∈ C <;> simp only [h1, ↓reduceIte]
      exact hp.symm
    · funext j'
      by_cases hj : j' = j
      · subst hj
        simp [Function.update, hst]
      · simp [Function.update, hj]

/-- Exact single-activation kernel commutation between `execMachine (fsfe ...) (gmwPassiveSim ...)`
and `corruptRouter C (gmwPassiveProtocol C_circ κ C)` under `GMWRealInv`. -/
theorem passive_step {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size)
    (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s) :
    (PMF.pure (passiveIdealOfReal C_circ C s)).bind (fun s₁ =>
        Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
          (gmwPassiveSim C_circ) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).bind
        fun y => (PMF.pure (passiveIdealOfReal C_circ C y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind]
  erw [show (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).bind
      (fun y => (PMF.pure (passiveIdealOfReal C_circ C y.2)).map fun s₁ => (y.1, s₁)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).map
        fun y => (y.1, passiveIdealOfReal C_circ C y.2) by
    simp only [PMF.pure_map]
    rfl]
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · exact passive_step_inl C_circ κ C i inp hs
  · exact passive_step_inr_inl C_circ κ C i inp hs
  · cases gq with
    | shareInput i => exact passive_step_outer_shareInput C_circ κ C i hs
    | evalLocalGate => exact passive_step_outer_evalLocalGate C_circ κ C hs
    | prepMulGate => exact passive_step_outer_prepMul C_circ κ C hs
    | finishMulGate => exact passive_step_outer_finishMul C_circ κ C hs
    | deliverOutput i => exact passive_step_outer_deliverOutput C_circ κ C i hs
    | abort => exact passive_step_outer_abort_readView C_circ κ C .abort (.inl rfl)
    | readView i => exact passive_step_outer_abort_readView C_circ κ C (.readView i) (.inr ⟨i, rfl⟩)
  · exact passive_step_sub C_circ κ C j sq

end Cslib.Crypto.Protocols.UC.GMW2PC
