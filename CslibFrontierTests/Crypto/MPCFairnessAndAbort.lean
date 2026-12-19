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
3. **Negative attack witness 3 (`bias = 1 / 2` and `r = 2` XOR `bias = 1 / 4`) — Cleve non-aborting
   fairness barrier**:
   * A 1-message coin flip (`oneMsgCoinFlip`) has exact honest agreement (`disagreeProb = 0`) yet
     an initial-abort adversary achieves exact `Game.guessingAdvantage = 1 / 2`, refuting
     `GuaranteedOutputDelivery 1 ε` (for `ε < 1 / 6`), `PlainFairSecurity 1 ε`, and
     `DetectableFairSecurity 1 ε` (for `ε < 1 / 9`).
   * A 2-message sequential XOR coin flip (`twoMsgXorCoinFlip`) with uniform initial backups has
     exact honest agreement and uniform honest output, yet the rushing abort strategy
     `.condAbort 1 false` achieves exact `Game.guessingAdvantage = 1 / 4 ≥ 1 / (4 * 2 + 2)`,
     refuting `GuaranteedOutputDelivery 1 ε` (for `ε < 1 / 10`), `PlainFairSecurity 1 ε`, and
     `DetectableFairSecurity 1 ε` (for `ε < 1 / 15`).
4. **Non-vacuity witnesses (`< 1`)**:
   * 3-party dishonest-majority (`k = 2 = m - 1`) multiplication circuit `mulCircuit5` (`x * y`
     over `ZMod 5`, 1 multiplication gate) for BOTH standard SPDZ `spdzActiveRealModel`
     (`SecureWithAbort .unanimous 2 (2 / 5)` with `2 / 5 < 1`, honest completeness `Pr = 1`) and
     public-transcript per-party MAC `perPartyMacIdAbortRealModel`
     (`IdentifiableAbort 2 (1 / 5)` with `1 / 5 < 1`, honest completeness `Pr = 1`, zero false
     accusation `Pr = 0`).
   * 3-party dishonest-majority (`k = 2`) `F_Com`-hybrid commit-and-reveal coin flip achieving
     exact `IdentifiableAbort 2 0` (`0 < 1`) with purely public blame.
   * Genuine zero-oracle `PublicBlameAuditLayer.upgrade_identifiableAbort` instantiation on
     `fComCoinFlipTranscriptModel 3` + `fComPublicBlameLayer 3` (`0 + 0 < 1`).
   * `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid GMW unanimous abort
     (`gmwRabinOT_secureWithAbort_unanimous`), all four strict hierarchy separations, and live
     `grind` caller exercising the shipped `scoped grind_pattern` automation API.
-/

public section

namespace CslibFrontierTests.Crypto.MPCFairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.FairnessAndAbort
open Cslib.Probability
open scoped NNReal Cslib.Crypto.Protocols.MPC.FairnessAndAbort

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

/-- 2-input multiplication arithmetic circuit `x * y` over `ZMod 5` (1 multiplication gate). -/
def mulCircuit5 : Circuit (arithSignature (ZMod 5)) 2 1 where
  program :=
    let p0 : Program (arithSignature (ZMod 5)) 2 0 := .empty
    p0.gate ⟨.mul, ![.input 0, .input 1]⟩
  outputs := ![.gate 0]

/-- Evaluation check confirming `mulCircuit5` computes multiplication `x * y` over `ZMod 5`. -/
theorem mulCircuit5_eval (x y : ZMod 5) :
    mulCircuit5.eval (arithInterpretation (ZMod 5)) ![x, y] 0 = x * y := by
  revert x y
  decide

/-- Input owner assignment for 2-party evaluation of `idCircuit5` where honest party `1` owns wire
`0`, preventing corrupt party `0` from simulating a wire shift via input substitution. -/
def idOwner5Honest : Fin 1 → Fin 2 := fun _ => 1

/-- Input owner assignment for 3-party evaluation of `mulCircuit5` (party `0` owns wire `0`,
party `1` owns wire `1`). -/
def mulOwner5Three : Fin 2 → Fin 3 := ![0, 1]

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
`Game.guessingAdvantage = 1 / 2`, breaking `GuaranteedOutputDelivery 1 ε` for `ε < 1 / 6` and both
non-aborting `PlainFairSecurity 1 ε` and `DetectableFairSecurity 1 ε` for `ε < 1 / 9`. -/
theorem negative_witness_oneMsgCoinFlip_bias_half :
    Game.guessingAdvantage
        (oneMsgCoinFlip.jointCoins.map (oneMsgCoinFlip.abortOut (.abortInitial 0))) = 1 / 2 ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 6 →
        ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel oneMsgCoinFlip)
            (coinFlipFunctionality 2)) ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 9 →
        ¬ PlainFairSecurity 1 ε (twoPartyFailStopRealModel oneMsgCoinFlip).toRealModel
            (coinFlipFunctionality 2) ∧
        ¬ DetectableFairSecurity 1 ε (twoPartyFailStopRealModel oneMsgCoinFlip)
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
  · refine not_nonAbortingFair_twoPartyCoinFlip oneMsgCoinFlip ?_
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
`Game.guessingAdvantage = 1 / 4`, refuting `GuaranteedOutputDelivery 1 ε` for `ε < 1 / 10` and both
non-aborting `PlainFairSecurity 1 ε` and `DetectableFairSecurity 1 ε` for `ε < 1 / 15`. -/
theorem negative_witness_twoMsgXorCoinFlip_rushing_bias :
    Game.guessingAdvantage
        (twoMsgXorCoinFlip.jointCoins.map (twoMsgXorCoinFlip.abortOut (.condAbort 1 false))) =
        1 / 4 ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 10 →
        ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel twoMsgXorCoinFlip)
            (coinFlipFunctionality 2)) ∧
      (∀ ε : ℝ≥0, (ε : ℝ) < 1 / 15 →
        ¬ PlainFairSecurity 1 ε (twoPartyFailStopRealModel twoMsgXorCoinFlip).toRealModel
            (coinFlipFunctionality 2) ∧
        ¬ DetectableFairSecurity 1 ε (twoPartyFailStopRealModel twoMsgXorCoinFlip)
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
  · refine not_nonAbortingFair_twoPartyCoinFlip twoMsgXorCoinFlip ?_
    rw [twoMsgXorCoinFlip_disagreeProb_zero]
    linarith

/-! ### 4. Non-vacuity witnesses (`< 1`) on Multiplication Circuit, `F_Com`, and Public Audit -/

/-- Checked non-vacuity witness (`2 / 5 < 1` & `1 / 5 < 1`): on the 3-party multiplication circuit
`mulCircuit5` (`x * y` over `ZMod 5`, 1 multiplication gate) with dishonest majority
`k = 2 = 3 - 1`:
1. Standard SPDZ (`spdzActiveRealModel`) achieves `SecureWithAbort .unanimous 2 (2 / 5)` with
   honest completeness `Pr = 1`.
2. Public-transcript per-party MAC (`perPartyMacIdAbortRealModel`) achieves
   `IdentifiableAbort 2 (1 / 5)` with honest completeness `Pr = 1` and deterministic zero false
   accusation `Pr = 0`. -/
theorem nonvacuity_spdz_and_perPartyMac_mulCircuit5 :
    ((2 : ℝ≥0) / 5) < 1 ∧
      ((1 : ℝ≥0) / 5) < 1 ∧
      SecureWithAbort .unanimous 2 ((2 : ℝ≥0) / 5)
        (spdzActiveRealModel mulCircuit5 mulOwner5Three)
        (spdzCircuitFunctionality mulCircuit5 mulOwner5Three) ∧
      (∀ t : ∀ i, SPDZPartyInput 5 mulOwner5Three i,
        Pr[(spdzActiveRealModel mulCircuit5 mulOwner5Three).exec
            (spdzActiveHonestAdv mulCircuit5 mulOwner5Three ∅) t,
          {o | ∀ (i : Fin 3) (hi : i ∉ (∅ : Finset (Fin 3))),
            o.honestOut i hi =
              some (mulCircuit5.eval (arithInterpretation (ZMod 5))
                (assembleSPDZInputs mulOwner5Three t))}] = 1) ∧
      IdentifiableAbort 2 ((1 : ℝ≥0) / 5)
        (perPartyMacIdAbortRealModel mulCircuit5 mulOwner5Three)
        (spdzCircuitFunctionality mulCircuit5 mulOwner5Three) ∧
      (∀ t : ∀ i, SPDZPartyInput 5 mulOwner5Three i,
        Pr[(perPartyMacIdAbortRealModel mulCircuit5 mulOwner5Three).exec (C := ∅)
            (PerPartyMacAdversary.honest 5 3 1 ∅) t,
          {o | (∀ (i : Fin 3) (hi : i ∉ (∅ : Finset (Fin 3))),
              o.outcome.honestOut i hi =
                some (mulCircuit5.eval (arithInterpretation (ZMod 5))
                  (assembleSPDZInputs mulOwner5Three t))) ∧ o.blame = none}] = 1) ∧
      (∀ (I : Finset (Fin 3)) (adv : PerPartyMacAdversary 5 3 1 I)
          (t : ∀ i, SPDZPartyInput 5 mulOwner5Three i),
        Pr[(perPartyMacIdAbortRealModel mulCircuit5 mulOwner5Three).exec (C := I) adv t,
          {o | ¬ o.NoFalseAccusation}] = 0) :=
  ⟨by norm_num,
    by norm_num,
    (spdzActive_secureWithAbort_unanimous mulCircuit5 mulOwner5Three).1,
    fun t => spdzActive_honest_complete_prob mulCircuit5 mulOwner5Three (I := ∅) (by simp) t,
    (perPartyMacIdAbort_identifiableAbort mulCircuit5 mulOwner5Three).1,
    fun t => perPartyMacIdAbort_honest_complete_prob mulCircuit5 mulOwner5Three ∅ t,
    fun _ adv t => perPartyMacIdAbort_noFalseAccusation_prob mulCircuit5 mulOwner5Three adv t⟩

/-- Checked non-vacuity witness (`0 < 1`): 3-party dishonest-majority (`k = 2`) `F_Com`-hybrid
commit-and-reveal coin flip achieves exact `IdentifiableAbort 2 0`,
`SecureWithAbort .unanimous 2 0`, honest completeness `Pr = 1`, and zero false accusation
`Pr = 0`. -/
theorem nonvacuity_dishonestMajority_fComCoinFlip_idAbort :
    (0 : ℝ≥0) < 1 ∧
      IdentifiableAbort 2 0 (fComCoinFlipRealModel 3) (coinFlipFunctionality 3) ∧
      SecureWithAbort .unanimous 2 0
        (fComCoinFlipRealModel 3).toRealModel (coinFlipFunctionality 3) ∧
      Pr[(fComCoinFlipRealModel 3).exec (C := ∅) (FComCoinFlipAdversary.honest 3 ∅) (fun _ => ()),
        {o | o.Delivered}] = 1 :=
  ⟨by norm_num,
    (fComCoinFlip_identifiableAbort 3).1,
    (fComCoinFlip_identifiableAbort 3).2,
    fComCoinFlip_honest_complete_prob 3 ∅⟩

/-- Checked zero-oracle non-vacuity witness (`0 + 0 < 1`): instantiating
`PublicBlameAuditLayer.upgrade_identifiableAbort` on `fComCoinFlipTranscriptModel 3` with the
purely public `fComPublicBlameLayer 3` (reading *only* the broadcast reveals transcript) yields
`IdentifiableAbort 2 (0 + 0)` with zero false accusation. -/
theorem nonvacuity_publicBlameAuditUpgrade :
    ((0 : ℝ≥0) + 0) < 1 ∧
      IdentifiableAbort 2 (0 + 0)
        (fComPublicBlameLayer 3).upgrade (coinFlipFunctionality 3) :=
  ⟨by norm_num,
    (fComPublicBlameLayer 3).upgrade_identifiableAbort
      (fComCoinFlipTranscriptModel_unanimous 3) (fComPublicBlameLayer_sound 3)⟩

/-- Checked non-vacuity witness for the `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid GMW unanimous
abort bridge on a 2-party Boolean circuit. -/
theorem nonvacuity_gmwRabinOT_unanimous_bridge
    (C : Circuit Boolean.signature (2 * 1) (2 * 1)) (secParam : ℕ) :
    SecureWithAbort .unanimous 2 (MaliciousGMW.gmwRabinOTError 2 1 1 secParam C)
      (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol 2 1 1 secParam C) rabinOTWorld)
      (OptFunctionality.ofTotalFunctionality (fun _ => fun _ => false)
        (Functionality.ofDeterministic (circuitFunctionality 2 1 1 C))) :=
  (gmwRabinOT_secureWithAbort_unanimous 2 1 1 secParam C (fun _ _ => false)).1

/-- Live `grind` witness exercising the shipped `scoped grind_pattern` API
(`StatDistLe.prob_le_add`, `spdz_error_lt_one`, and `perPartyMac_error_lt_one`). -/
theorem nonvacuity_scoped_grind_patterns {α : Type} (μ ν : PMF α) (ε : ℝ≥0) (E : Set α)
    (h : StatDistLe μ ν ε) {q : ℕ} (hq : 5 ≤ q) :
    Pr[μ, E] ≤ Pr[ν, E] + (ε : ℝ) ∧ ((2 : ℝ≥0) / q) < 1 ∧ ((1 : ℝ≥0) / q) < 1 := by
  refine ⟨by grind, by grind, by grind⟩

/-- Checked witness confirming all four strict reverse separations in the malicious-MPC delivery
hierarchy (`GOD`, `DetectableFairSecurity`, `PlainFairSecurity`, `IdentifiableAbort`,
`SecureWithAbort .unanimous`, `SecureWithAbort .selective`). -/
theorem nonvacuity_hierarchy_strict_separations :
    (DetectableFairSecurity 1 0 earlyAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ GuaranteedOutputDelivery 1 ε earlyAbortModel twoPartyXorFunc) ∧
    (IdentifiableAbort 1 0 learnThenAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 / 2 →
        ¬ PlainFairSecurity 1 ε learnThenAbortModel.toRealModel twoPartyXorFunc ∧
        ¬ DetectableFairSecurity 1 ε learnThenAbortModel twoPartyXorFunc) ∧
    (SecureWithAbort .unanimous 1 0 falseBlameAbortModel.toRealModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ IdentifiableAbort 1 ε falseBlameAbortModel twoPartyXorFunc) ∧
    (SecureWithAbort .selective 1 0 selectiveSplitModel threePartyConstFunc ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ SecureWithAbort .unanimous 1 ε selectiveSplitModel threePartyConstFunc) :=
  ⟨exists_fair_not_god, exists_identifiableAbort_not_fair,
    exists_unanimousAbort_not_identifiableAbort, exists_selectiveAbort_not_unanimousAbort⟩

end CslibFrontierTests.Crypto.MPCFairnessAndAbort
