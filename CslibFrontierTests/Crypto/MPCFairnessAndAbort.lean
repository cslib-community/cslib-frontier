/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort
public import Mathlib.Algebra.Field.ZMod

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative Attack Witnesses and Non-Vacuity Tests for Malicious MPC Fairness & Identifiable Abort

Concrete finite witnesses exercising all four pillars of
`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort`, with all probabilities stated in `ℝ`
(`Pr[e]`, `Pr[μ, E]`) and all advantages/errors stated in `ℝ≥0` (`Game.succProbability`,
`Game.guessingAdvantage`, `Game.advantage`):

1. **Negative attack witness 1 (`adv = 1`) — framing attack on unauthenticated blame**:
   `falseAccusationGame` on `falseBlameAbortModel` achieves `Game.succProbability = 1`, refuting
   `IdentifiableAbort 1 ε` for every `ε < 1`.
2. **Negative attack witness 2 (`adv = 1`) — unauthenticated opening forgery**:
   without MAC checking over `ZMod 5`, corrupt party `0` shifts honest party `1`'s wire by `+1`,
   achieving `Game.succProbability (forgedOpeningGame5 1 t0) = 1` and refuting both
   `IdentifiableAbort 1 ε` and `SecureWithAbort .selective 1 ε` for every `ε < 1`.
3. **Negative attack witness 3 (`bias = 1 / 2` and `r = 2` XOR `bias = 1 / 4`) — Cleve fairness
   barrier**:
   * A 1-message coin flip (`oneMsgCoinFlip`) has exact honest agreement (`disagreeProb = 0`) yet
     an initial-abort adversary achieves exact `Game.guessingAdvantage = 1 / 2`, refuting both
     `GuaranteedOutputDelivery 1 ε` (for `ε < 1 / 6`) and `FairSecurity 1 ε` (for `ε < 1 / 9`).
   * A 2-message sequential XOR coin flip (`twoMsgXorCoinFlip`) with uniform initial backups has
     exact honest agreement and uniform honest output, yet the rushing abort strategy
     `.condAbort 1 false` achieves exact `Game.guessingAdvantage = 1 / 4 ≥ 1 / (4 * 2 + 2)`,
     refuting both `GuaranteedOutputDelivery 1 ε` (for `ε < 1 / 10`) and `FairSecurity 1 ε`
     (for `ε < 1 / 15`).
4. **Non-vacuity witnesses (`< 1`)**:
   * 3-party dishonest-majority (`k = 2 = m - 1`) SPDZ `MACCheck` circuit over `ZMod 5`:
     `IdentifiableAbort 2 (2 / 5)` with `2 / 5 < 1`, `Pr[honest] = 1`, `Pr[false accusation] = 0`,
     and `Pr[forged output] ≤ 2 / 5`.
   * 3-party dishonest-majority (`k = 2`) coin flip with identifiable abort (`0 < 1`).
   * Concrete `BlameAuditLayer.hybridMaliciousUpgrade_identifiableAbort` instantiation (`0 < 1`),
     `otCompleteness_gmw_honest_complete_prob` (`= 1`),
     `otCompleteness_authGMW2_bothHonest_advantage_zero` (`= 0 < 1`), and all four strict
     hierarchy separations.
-/

public section

namespace CslibFrontierTests.Crypto.MPCFairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.FairnessAndAbort
open Cslib.Probability
open scoped NNReal

/-! ### 1. Negative attack witness 1 (`adv = 1`): framing attack against `IdentifiableAbort` -/

/-- Checked negative witness (`adv = 1`): on `falseBlameAbortModel`, corrupt party `0` frames
honest party `1` with probability `1` (`Game.succProbability = 1`), breaking `IdentifiableAbort`
for every `ε < 1`. -/
theorem negative_witness_falseAccusation_adv_one :
    let A0 : falseBlameAbortModel.Adv {0} := PUnit.unit
    Game.succProbability (falseAccusationGame falseBlameAbortModel A0 (fun _ => false)) = 1 ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ IdentifiableAbort 1 ε falseBlameAbortModel twoPartyXorFunc := by
  refine ⟨?_, exists_unanimousAbort_not_identifiableAbort.2⟩
  have hfalse : ¬ (⟨⟨fun _ _ => none, ()⟩, some (1 : Fin 2)⟩ :
      IdentifiableAbortOutcome (Fin 2) (fun _ => Bool) {0} PUnit).NoFalseAccusation := fun h => by
    simpa using h 1 rfl
  simp [falseAccusationGame, falseBlameAbortModel, hfalse, Game.succProbability]

/-! ### 2. Negative attack witness 2 (`adv = 1`): unauthenticated opening forgery over `ZMod 5` -/

/-- Prime-field witness `Nat.Prime 5` for concrete SPDZ tests. -/
instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- 1-wire identity arithmetic circuit over `ZMod 5`. -/
def idCircuit5 : Circuit (arithSignature (ZMod 5)) 1 1 where
  program := Program.empty
  outputs := ![Wire.input 0]

/-- Input owner assignment for 2-party evaluation of `idCircuit5` where honest party `1` owns wire
`0`, preventing corrupt party `0` from simulating a wire shift via input substitution. -/
def idOwner5Honest : Fin 1 → Fin 2 := fun _ => 1

/-- Input owner assignment for 3-party evaluation of `idCircuit5`. -/
def idOwner5Three : Fin 1 → Fin 3 := fun _ => 0

/-- Unauthenticated 2-party opening model for `idCircuit5` (omitting `MACCheck`): a corrupt party
supplies an additive shift `δ : ZMod 5` and honest parties blindly accept `x 0 + δ` with
`blame = none`. -/
noncomputable def unauthOpeningModel5 :
    BlamedRealModel.{0} (Fin 2) (SPDZPartyInput 5 idOwner5Honest) (fun _ => Fin 1 → ZMod 5) where
  Adv _ := ZMod 5
  AdvOut _ := PUnit
  exec {C} shift t :=
    let x := assembleSPDZInputs idOwner5Honest t
    let d : ZMod 5 := if C.Nonempty then shift else 0
    PMF.pure ⟨⟨fun _ _ => some (fun _ => x 0 + d), PUnit.unit⟩, none⟩

/-- Forgery game outputting `true` iff honest party `1` accepts an output differing from the true
circuit value `x 0`. -/
noncomputable def forgedOpeningGame5 (shift : ZMod 5)
    (t : ∀ i, SPDZPartyInput 5 idOwner5Honest i) : Game :=
  (unauthOpeningModel5.exec (C := {0}) shift t).map fun o =>
    match o.outcome.honestOut 1 (by decide) with
    | some y => decide (y 0 ≠ assembleSPDZInputs idOwner5Honest t 0)
    | none => false

/-- Checked negative witness (`adv = 1`): without `MACCheck`, corrupt party `0` shifts honest
party `1`'s wire by `1 : ZMod 5`, forging a wrong accepted output with probability `1` and breaking
both `IdentifiableAbort 1 ε` and `SecureWithAbort .selective 1 ε` for every `ε < 1`. -/
theorem negative_witness_unauthOpening_forgery_adv_one :
    let t0 : ∀ i, SPDZPartyInput 5 idOwner5Honest i := fun _ _ => 0
    Game.succProbability (forgedOpeningGame5 1 t0) = 1 ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ IdentifiableAbort 1 ε unauthOpeningModel5
            (spdzCircuitFunctionality idCircuit5 idOwner5Honest) ∧
        ¬ SecureWithAbort .selective 1 ε unauthOpeningModel5.toRealModel
            (spdzCircuitFunctionality idCircuit5 idOwner5Honest) := by
  intro t0
  have hforg : Game.succProbability (forgedOpeningGame5 1 t0) = 1 := by
    have hgame : forgedOpeningGame5 1 t0 = PMF.pure true := by
      simp [forgedOpeningGame5, unauthOpeningModel5, assembleSPDZInputs, t0]
    rw [hgame]
    simp [Game.succProbability]
  refine ⟨hforg, fun ε hε => ?_⟩
  have hnotSel : ¬ SecureWithAbort .selective 1 ε unauthOpeningModel5.toRealModel
      (spdzCircuitFunctionality idCircuit5 idOwner5Honest) := by
    intro hsec
    let A1 : unauthOpeningModel5.toRealModel.Adv {0} := (1 : ZMod 5)
    obtain ⟨S, hS⟩ := hsec {0} (by simp) A1
    let E : Set (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 5) {0} PUnit) :=
      {o | o.honestOut 1 (by decide) = some (fun _ => (1 : ZMod 5))}
    have hdist := hS t0 E
    let o1 : ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 5) {0} PUnit :=
      ⟨fun _ _ => some (fun _ => (1 : ZMod 5)), PUnit.unit⟩
    have hreal : Pr[unauthOpeningModel5.toRealModel.exec A1 t0, E] = 1 := by
      have hexec : unauthOpeningModel5.toRealModel.exec A1 t0 = PMF.pure o1 := by
        simp [BlamedRealModel.toRealModel, unauthOpeningModel5, t0, A1, o1]
      rw [hexec]
      have hto : (PMF.pure o1).toOuterMeasure E = 1 := by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [E, o1]
      exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one
    have hideal : Pr[idealAbortWithMode .selective
        (spdzCircuitFunctionality idCircuit5 idOwner5Honest) {0} S t0, E] = 0 := by
      have hto : (idealAbortWithMode .selective
          (spdzCircuitFunctionality idCircuit5 idOwner5Honest) {0} S t0).toOuterMeasure E = 0 := by
        refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
          fun o ho hE => ?_
        simp only [idealAbortWithMode, idealWithAbort, spdzCircuitFunctionality,
          OptFunctionality.ofDeterministic, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
          PMF.mem_support_pure_iff] at ho
        rcases ho with ⟨⟨t'C, st⟩, _, y, rfl, ⟨deliv, a⟩, _, rfl⟩
        let y1 : Fin 1 → ZMod 5 := idCircuit5.eval (arithInterpretation (ZMod 5))
          (fun j => match patchOptInput {0} t0 t'C (idOwner5Honest j) with
            | some f => f ⟨j, rfl⟩
            | none => 0)
        have hE' : (if ({0} : Finset (Fin 2)).Nonempty then
            if deliv 1 (by decide) = true then some y1 else none
            else some y1) = some (fun _ => (1 : ZMod 5)) := hE
        simp only [Finset.singleton_nonempty, ↓reduceIte] at hE'
        split_ifs at hE' with hd
        simp only [Option.some.injEq] at hE'
        have hval : y1 0 = 0 := by
          simp [y1, idCircuit5, Circuit.eval, arithInterpretation, idOwner5Honest, patchOptInput,
            t0]
        have h01 := congrFun hE' 0
        rw [hval] at h01
        exact (by decide : (0 : ZMod 5) ≠ 1) h01
      exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_zero
    rw [hreal, hideal, sub_zero, abs_one] at hdist
    exact not_le_of_gt (show (ε : ℝ) < 1 from mod_cast hε) hdist
  exact ⟨fun hid => hnotSel hid.toSecureWithAbort, hnotSel⟩

/-! ### 3. Negative attack witness 3 (`bias = 1 / 2` & `r = 2` XOR `bias = 1 / 4`): Cleve barrier -/

/-- 1-message two-party coin flip: party `0` samples a uniform bit `c₀` and sends it to party `1`;
if party `0` aborts before round `0`, party `1` falls back to `true`. -/
noncomputable def oneMsgCoinFlip : TwoPartyCoinFlip.{0, 0} 1 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := PMF.uniformOfFintype Bool
  coins₁ := PMF.uniformOfFintype Bool
  sender := fun _ => 0
  out₀ := fun _ c => c.1
  out₁ := fun t c => if t = 0 then true else c.1
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => true, fun _ _ => rfl⟩
  out₀_step_const := fun _ _ _ => rfl
  out₁_step_const := fun t h => absurd h (by decide)

/-- Honest agreement is exact (`disagreeProb = 0`) on `oneMsgCoinFlip`. -/
theorem oneMsgCoinFlip_disagreeProb_zero : oneMsgCoinFlip.disagreeProb = 0 := by
  simp [TwoPartyCoinFlip.disagreeProb_eq, oneMsgCoinFlip]

/-- Checked negative witness (`bias = 1 / 2`): on `oneMsgCoinFlip`, `.abortInitial 0` achieves exact
`Game.guessingAdvantage = 1 / 2`, breaking `GuaranteedOutputDelivery 1 ε` for `ε < 1 / 6` and
`FairSecurity 1 ε` for `ε < 1 / 9`. -/
theorem negative_witness_oneMsgCoinFlip_bias_half :
    Game.guessingAdvantage
        (oneMsgCoinFlip.jointCoins.map (oneMsgCoinFlip.abortOut (.abortInitial 0))) = 1 / 2 ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 6 →
        ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel oneMsgCoinFlip)
            (coinFlipFunctionality 2)) ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 9 →
        ¬ FairSecurity 1 ε (twoPartyFailStopRealModel oneMsgCoinFlip)
            (coinFlipFunctionality 2)) := by
  have hbias : Game.guessingAdvantage
      (oneMsgCoinFlip.jointCoins.map (oneMsgCoinFlip.abortOut (.abortInitial 0))) = 1 / 2 := by
    have hmap : oneMsgCoinFlip.jointCoins.map (oneMsgCoinFlip.abortOut (.abortInitial 0)) =
        PMF.pure true := by
      have hfn : oneMsgCoinFlip.abortOut (.abortInitial 0) = Function.const _ true := by
        funext ⟨c₀, c₁⟩
        simp [TwoPartyCoinFlip.abortOut, oneMsgCoinFlip]
      rw [hfn, PMF.map_const]
    rw [hmap]
    apply NNReal.eq
    rw [Game.coe_guessingAdvantage]
    simp [Game.succProbability]
    norm_num
  refine ⟨hbias, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine not_god_twoPartyCoinFlip oneMsgCoinFlip ?_
    rw [oneMsgCoinFlip_disagreeProb_zero]
    linarith
  · refine not_fair_twoPartyCoinFlip oneMsgCoinFlip ?_
    rw [oneMsgCoinFlip_disagreeProb_zero]
    linarith

/-- Standard 2-message sequential XOR coin flip with uniform initial backups (`c₀` for party `0`,
`c₁` for party `1`): party `0` sends `c₀` in round `0`, then party `1` sends `c₁` in round `1`,
and both output `c₀ ^^ c₁`. Initial aborts produce zero bias, yet rushing on round `1` biases the
output by `1 / 4`. -/
noncomputable def twoMsgXorCoinFlip : TwoPartyCoinFlip.{0, 0} 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := PMF.uniformOfFintype Bool
  coins₁ := PMF.uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun c => c.1, fun c => c.1, fun c => Bool.xor c.1 c.2]
  out₁ := ![fun c => c.2, fun c => Bool.xor c.1 c.2, fun c => Bool.xor c.1 c.2]
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const := fun t ht _ => by
    fin_cases t
    · rfl
    · exact absurd ht (by decide)
  out₁_step_const := fun t ht _ => by
    fin_cases t
    · exact absurd ht (by decide)
    · rfl

/-- Honest agreement is exact (`disagreeProb = 0`) on `twoMsgXorCoinFlip`. -/
theorem twoMsgXorCoinFlip_disagreeProb_zero : twoMsgXorCoinFlip.disagreeProb = 0 := by
  simp [TwoPartyCoinFlip.disagreeProb_eq, twoMsgXorCoinFlip]

/-- Checked negative witness (`r = 2` XOR rushing bias `= 1 / 4 ≥ 1 / (4 * 2 + 2)`): on
`twoMsgXorCoinFlip`, party `1` rushing with `.condAbort 1 false` achieves exact
`Game.guessingAdvantage = 1 / 4`, refuting `GuaranteedOutputDelivery 1 ε` for `ε < 1 / 10` and
`FairSecurity 1 ε` for `ε < 1 / 15`. -/
theorem negative_witness_twoMsgXorCoinFlip_rushing_bias :
    Game.guessingAdvantage
        (twoMsgXorCoinFlip.jointCoins.map (twoMsgXorCoinFlip.abortOut (.condAbort 1 false))) =
        1 / 4 ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 10 →
        ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel twoMsgXorCoinFlip)
            (coinFlipFunctionality 2)) ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 15 →
        ¬ FairSecurity 1 ε (twoPartyFailStopRealModel twoMsgXorCoinFlip)
            (coinFlipFunctionality 2)) := by
  have hsucc : (Game.succProbability
      (twoMsgXorCoinFlip.jointCoins.map (twoMsgXorCoinFlip.abortOut (.condAbort 1 false))) : ℝ) =
      3 / 4 := by
    change ((twoMsgXorCoinFlip.jointCoins.map
      (twoMsgXorCoinFlip.abortOut (.condAbort 1 false))) true).toReal = 3 / 4
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [TwoPartyCoinFlip.jointCoins_apply]
    simp only [twoMsgXorCoinFlip, TwoPartyCoinFlip.abortOut]
    change (∑ x : Bool, ∑ y : Bool,
      if (x = y → x = true) then (PMF.uniformOfFintype Bool) x * (PMF.uniformOfFintype Bool) y
      else 0).toReal = 3 / 4
    simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    ennreal_to_real
    norm_num
  have hbias : Game.guessingAdvantage
      (twoMsgXorCoinFlip.jointCoins.map (twoMsgXorCoinFlip.abortOut (.condAbort 1 false))) =
      1 / 4 := by
    apply NNReal.eq
    rw [Game.coe_guessingAdvantage, hsucc]
    norm_num
  refine ⟨hbias, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine not_god_twoPartyCoinFlip twoMsgXorCoinFlip ?_
    rw [twoMsgXorCoinFlip_disagreeProb_zero]
    linarith
  · refine not_fair_twoPartyCoinFlip twoMsgXorCoinFlip ?_
    rw [twoMsgXorCoinFlip_disagreeProb_zero]
    linarith

/-! ### 4. Non-vacuity witnesses (`< 1`) -/

/-- Checked non-vacuity witness (`2 / 5 < 1`): 3-party dishonest-majority (`k = 2 = 3 - 1`) SPDZ
`MACCheck` identifiable-abort protocol for `idCircuit5` over `ZMod 5` achieves
`IdentifiableAbort 2 (2 / 5)`, `SecureWithAbort .unanimous 2 (2 / 5)`, honest completeness
`Pr[...] = 1`, and zero false accusation `Pr[...] = 0`. -/
theorem nonvacuity_spdz_dishonestMajority_zmod5 :
    ((2 : ℝ≥0) / 5) < 1 ∧
      IdentifiableAbort 2 ((2 : ℝ≥0) / 5)
        (spdzIdAbortRealModel idCircuit5 idOwner5Three)
        (spdzCircuitFunctionality idCircuit5 idOwner5Three) ∧
      SecureWithAbort .unanimous 2 ((2 : ℝ≥0) / 5)
        (spdzIdAbortRealModel idCircuit5 idOwner5Three).toRealModel
        (spdzCircuitFunctionality idCircuit5 idOwner5Three) ∧
      (∀ (t : ∀ i, SPDZPartyInput 5 idOwner5Three i),
        Pr[(spdzIdAbortRealModel idCircuit5 idOwner5Three).exec (C := ∅)
            (SPDZIdAbortAdversary.honest idCircuit5 ∅) t,
          {o | (∀ (i : Fin 3) (hi : i ∉ (∅ : Finset (Fin 3))),
              o.outcome.honestOut i hi =
                some (idCircuit5.eval (arithInterpretation (ZMod 5))
                  (assembleSPDZInputs idOwner5Three t))) ∧ o.blame = none}] = 1) ∧
      (∀ (I : Finset (Fin 3)) (adv : SPDZIdAbortAdversary idCircuit5 I)
          (t : ∀ i, SPDZPartyInput 5 idOwner5Three i),
        Pr[(spdzIdAbortRealModel idCircuit5 idOwner5Three).exec (C := I) adv t,
          {o | ¬ o.NoFalseAccusation}] = 0) :=
  ⟨by norm_num,
    spdzIdAbort_identifiableAbort idCircuit5 idOwner5Three,
    (spdzIdAbort_secureWithAbort idCircuit5 idOwner5Three).1,
    fun t => spdzIdAbort_honest_complete_prob idCircuit5 idOwner5Three (I := ∅) (by simp) t,
    fun _ adv t => spdzIdAbort_noFalseAccusation_prob idCircuit5 idOwner5Three adv t⟩

/-- Checked non-vacuity witness (`0 < 1`): 3-party dishonest-majority (`k = 2`) coin flip with
identifiable abort achieves exact `IdentifiableAbort 2 0` and `SecureWithAbort .unanimous 2 0`. -/
theorem nonvacuity_dishonestMajority_coinFlip_idAbort :
    (0 : ℝ≥0) < 1 ∧
      IdentifiableAbort 2 0 (coinFlipWithIdAbortModel 3) (coinFlipFunctionality 3) ∧
      SecureWithAbort .unanimous 2 0
        (coinFlipWithIdAbortModel 3).toRealModel (coinFlipFunctionality 3) := by
  obtain ⟨hid, _⟩ := coinFlipWithIdAbort_identifiableAbort 3 2
  exact ⟨by norm_num, hid, hid.toUnanimousAbort⟩

/-- Checked non-vacuity witness (`0 < 1`): upgrading a `SecureWithAbort .unanimous 1 0` protocol
via a deterministic `0`-error `BlameAuditLayer` yields `IdentifiableAbort 1 0` with zero false
accusation. -/
theorem nonvacuity_hybridMaliciousUpgrade :
    let base : RealModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
      falseBlameAbortModel.toRealModel
    let audit : BlameAuditLayer (Fin 2) (fun _ => Bool) (fun _ => Bool) base :=
      { blameOnAbort := fun {C} _ _ =>
          if hC : C.Nonempty then PMF.pure (some (C.min' hC)) else PMF.pure none }
    IdentifiableAbort 1 (0 + 0) audit.upgrade twoPartyXorFunc := by
  intro base audit
  refine audit.hybridMaliciousUpgrade_identifiableAbort
    (hbase := exists_unanimousAbort_not_identifiableAbort.1) (haudit := ?_)
  intro C hC _ _
  simp only [audit, dite_eq_left hC]
  change ((PMF.pure (some (C.min' hC))).toOuterMeasure
    {b | ¬ ∃ c ∈ C, b = some c}).toReal ≤ 0
  rw [PMF.toOuterMeasure_pure_apply]
  have hmem : ∃ c ∈ C, some (C.min' hC) = some c := ⟨C.min' hC, Finset.min'_mem C hC, rfl⟩
  simp only [Set.mem_ofPred_eq, hmem, not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero, le_refl]

/-- Checked non-vacuity witness for the `OT`-completeness bridges: honest `maliciousGMWAuthProtocol`
completeness (`Pr[...] = 1`) and `authGMW2Protocol` both-honest distinguishing advantage
(`Game.advantage = 0 < 1`). -/
theorem nonvacuity_otCompleteness_bridges
    (C : Circuit Boolean.signature (2 * 1) (2 * 1))
    (x : Fin 2 → BitString 1) (target : Fin 2) (κ : ℕ) (z : List Bool)
    (cap : ℕ → ℕ)
    (Z : UC.Environment 2 (UC.AuthGMWInput 2) UC.AuthGMWOutput UC.AGMWRealQ UC.AGMWRealR) :
    Pr[UC.exec (UC.maliciousGMWAuthProtocol 2 1 1 C) (UC.dummyAdversary 2 _ _) ∅
        (UC.maliciousGMWAuthHonestEnv 2 1 1 C x target) κ z] = 1 ∧
      Game.advantage
        (ProbComp.eval (UC.exec (UC.authGMW2Protocol cap) (UC.dummyAdversary 2 _ _) ∅ Z κ z))
        (ProbComp.eval
          (UC.exec (UC.fAuthGMW 2 cap).toProtocol (UC.authGMW2Sim cap) ∅ Z κ z)) = 0 :=
  ⟨otCompleteness_gmw_honest_complete_prob 2 1 1 C x target κ z,
    otCompleteness_authGMW2_bothHonest_advantage_zero cap κ Z z⟩

/-- Checked witness confirming all four strict reverse separations in the malicious-MPC delivery
hierarchy. -/
theorem nonvacuity_hierarchy_strict_separations :
    (FairSecurity 1 0 earlyAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ GuaranteedOutputDelivery 1 ε earlyAbortModel twoPartyXorFunc) ∧
    (IdentifiableAbort 1 0 learnThenAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 / 2 →
        ¬ PlainFairSecurity 1 ε learnThenAbortModel.toRealModel twoPartyXorFunc ∧
        ¬ FairSecurity 1 ε learnThenAbortModel twoPartyXorFunc) ∧
    (SecureWithAbort .unanimous 1 0 falseBlameAbortModel.toRealModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ IdentifiableAbort 1 ε falseBlameAbortModel twoPartyXorFunc) ∧
    (SecureWithAbort .selective 1 0 selectiveSplitModel threePartyConstFunc ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ SecureWithAbort .unanimous 1 ε selectiveSplitModel threePartyConstFunc) :=
  ⟨exists_fair_not_god, exists_identifiableAbort_not_fair,
    exists_unanimousAbort_not_identifiableAbort, exists_selectiveAbort_not_unanimousAbort⟩

end CslibFrontierTests.Crypto.MPCFairnessAndAbort
