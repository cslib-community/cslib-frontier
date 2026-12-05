/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and runtime reductions for parity prediction

This module supplies resource-indexed (`Game.IndistinguishableWithin`, `Game.SuccWithin`,
`Game.WithinTimeUpTo`, `Cslib.Probability.ComputesInTimeOn`) security statements, concrete
step-schedule transfers, concrete-to-asymptotic bridges, and explicit parity-prediction attacks
complementing `CslibFrontier.Crypto.Computational.Encryption.ParityPrediction`.

## Main results

* `Cslib.Crypto.Encryption.succProbability_parityExperiment_le`,
  `Cslib.Crypto.Encryption.succProbability_parityWordExperiment_le`: relate Attack Game 2.3
  winning probability to `parityAdvantage` and `parityWordAdvantage`.
* `Cslib.Crypto.Encryption.parityAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.parity_succWithin_of_reduction_le`,
  `Cslib.Crypto.Encryption.parityWordAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.parityWord_succWithin_of_reduction_le`: conditional step helpers
  lifting concrete `1 / 2 * ε` semantic-security bounds via `parityReduction` and
  `parityWordToDEMAdversary`.
* `Cslib.Crypto.Encryption.exists_withinTime_parityWordToDEMAdversary`,
  `Cslib.Crypto.Encryption.negligible_parityWordAdvantage_of_withinTimeUpTo`: concrete halting
  schedule witnesses for `parityWordToDEMAdversary` and concrete-to-asymptotic lift from
  `Game.WithinTimeUpTo` to strict uniform PPT parity prediction.
* `Cslib.Crypto.Encryption.parityPredictor`,
  `Cslib.Crypto.Encryption.plaintextParityAdversary`,
  `Cslib.Crypto.Encryption.headParityAdversary`,
  `Cslib.Crypto.Encryption.not_succWithin_parityWord_of_predictor`,
  `Cslib.Crypto.Encryption.not_indistinguishableWithin_pure_false_parityWord_of_predictor`,
  `Cslib.Crypto.Encryption.not_demKeyIndistinguishableWithin_of_predictor`: explicit predictors
  attaining success probability `1` and advantage `1 / 2` on parity-leaking ciphers, refuting
  concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds over arbitrary `Within`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 2.2.3.2 (Attack Game 2.3, Definition 2.4, Theorem 2.8,
  pp. 20–22).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

section AdvantageAndStepHelpers

private theorem succProbability_le_guessingAdvantage_add_half (p : Game) :
    Game.succProbability p ≤ Game.guessingAdvantage p + (1 / 2 : ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, Game.guessingAdvantage, Game.coe_advantage]
  have hhalf : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.succProbability, ENNReal.toNNReal_ofNat]
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, hcast]
  linarith [le_abs_self ((Game.succProbability p : ℝ) - 1 / 2)]

/-- On `BitString L`, parity-prediction winning probability is at most
`parityAdvantage E sampleKey A + 1 / 2`. -/
theorem succProbability_parityExperiment_le {K C : Type} {L : ℕ}
    (E : Cipher K (BitString L) C) (sampleKey : ProbComp K) (A : C → ProbComp Bool) :
    Game.succProbability (ProbComp.eval (parityExperiment E sampleKey A)) ≤
      parityAdvantage E sampleKey A + (1 / 2 : ℝ≥0) :=
  succProbability_le_guessingAdvantage_add_half _

/-- On `{0, 1}^{msgLen n}`, word-level parity-prediction winning probability is at most
`parityWordAdvantage msgLen keyLen encryptSym A n + 1 / 2`. -/
theorem succProbability_parityWordExperiment_le (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A n)) ≤
      parityWordAdvantage msgLen keyLen encryptSym A n + (1 / 2 : ℝ≥0) :=
  succProbability_le_guessingAdvantage_add_half _

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on typed one-time
semantic security `E.oneTimeExperiment sampleKey valid` (`1 ≤ L`) to `parityAdvantage` with
factor `1 / 2` via `parityReduction`. -/
theorem parityAdvantage_le_of_reduction_le {K C : Type} {L : ℕ}
    {SourceResource TargetResource : Type*}
    (E : Cipher K (BitString L) C) (sampleKey : ProbComp K) (hL : 1 ≤ L)
    {valid : BitString L → BitString L → Bool}
    (hvalid : ∀ m₀ : BitString L, valid m₀ (flipLastBitString hL m₀) = true)
    {SourceWithin : ℕ → SourceResource →
      TwoStage Unit (MessagePair (BitString L)) C Bool Bool → Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp Bool) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r)
        (parityReduction (ProbComp.uniform (BitString L)) (flipLastBitString hL) (parity L) A))
    {n : ℕ} {r : TargetResource} {A : C → ProbComp Bool} (hA : TargetWithin n r A) :
    parityAdvantage E sampleKey A ≤ (1 / 2 : ℝ≥0) * ε n (mapRes n r) := by
  apply NNReal.coe_le_coe.mp
  rw [parityAdvantage_eq_half_mul_advantage_parityReduction E sampleKey hL hvalid A, NNReal.coe_mul]
  have hle : (Game.advantage
      (ProbComp.eval (E.oneTimeExperiment sampleKey valid
        (parityReduction (ProbComp.uniform (BitString L)) (flipLastBitString hL) (parity L) A)
        false))
      (ProbComp.eval (E.oneTimeExperiment sampleKey valid
        (parityReduction (ProbComp.uniform (BitString L)) (flipLastBitString hL) (parity L) A)
        true)) : ℝ) ≤ ε n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hsec n (mapRes n r) _ (hwithin n r A hA))
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Step helper: transfer concrete typed one-time semantic security to a concrete
`Game.SuccWithin` bound `1 / 2 * ε + 1 / 2` on `parityExperiment`. -/
theorem parity_succWithin_of_reduction_le {K C : Type} {L : ℕ}
    {SourceResource TargetResource : Type*}
    (E : Cipher K (BitString L) C) (sampleKey : ProbComp K) (hL : 1 ≤ L)
    {valid : BitString L → BitString L → Bool}
    (hvalid : ∀ m₀ : BitString L, valid m₀ (flipLastBitString hL m₀) = true)
    {SourceWithin : ℕ → SourceResource →
      TwoStage Unit (MessagePair (BitString L)) C Bool Bool → Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp Bool) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r)
        (parityReduction (ProbComp.uniform (BitString L)) (flipLastBitString hL) (parity L) A)) :
    Game.SuccWithin
      (fun A _ => ProbComp.eval (parityExperiment E sampleKey A))
      TargetWithin (fun n r => (1 / 2 : ℝ≥0) * ε n (mapRes n r) + (1 / 2 : ℝ≥0)) :=
  fun _ _ _ hA => (succProbability_parityExperiment_le E sampleKey _).trans
    (add_le_add
      (parityAdvantage_le_of_reduction_le E sampleKey hL hvalid hsec mapRes hwithin hA) le_rfl)

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on `demKeyGameOn`
(for `msgLen n`-bit message pairs with `1 ≤ msgLen n`) to `parityWordAdvantage` with factor
`1 / 2` via `parityWordToDEMAdversary`. -/
theorem parityWordAdvantage_le_of_reduction_le
    {SourceResource TargetResource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {SourceWithin : ℕ → SourceResource → WordAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (parityWordToDEMAdversary msgLen A))
    {n : ℕ} (hn : 1 ≤ msgLen n) {r : TargetResource}
    {A : ℕ → List Bool → ProbComp Bool} (hA : TargetWithin n r A) :
    parityWordAdvantage msgLen keyLen encryptSym A n ≤ (1 / 2 : ℝ≥0) * ε n (mapRes n r) := by
  apply NNReal.coe_le_coe.mp
  rw [parityWordAdvantage_eq_half_mul_demKeyGameOn msgLen keyLen encryptSym A hn, NNReal.coe_mul]
  have hle : (Game.advantage
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (parityWordToDEMAdversary msgLen A) false n))
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (parityWordToDEMAdversary msgLen A) true n)) : ℝ) ≤
      ε n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hsec n (mapRes n r) _ (hwithin n r A hA))
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Step helper: transfer concrete semantic security on `demKeyGameOn` (`∀ n, 1 ≤ msgLen n`) to
a concrete `Game.SuccWithin` bound `(1 / 2) * ε + 1 / 2` on `parityWordExperiment`. -/
theorem parityWord_succWithin_of_reduction_le
    {SourceResource TargetResource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (hpos : ∀ n, 1 ≤ msgLen n)
    {SourceWithin : ℕ → SourceResource → WordAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (parityWordToDEMAdversary msgLen A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A n))
      TargetWithin (fun n r => (1 / 2 : ℝ≥0) * ε n (mapRes n r) + (1 / 2 : ℝ≥0)) :=
  fun n _ _ hA => (succProbability_parityWordExperiment_le msgLen keyLen encryptSym _ _).trans
    (add_le_add
      (parityWordAdvantage_le_of_reduction_le msgLen keyLen encryptSym hsec mapRes hwithin
        (hpos n) hA) le_rfl)

end AdvantageAndStepHelpers

section RuntimeAndAsymptoticBridges

/-- Concrete `parityWordAdvantage` bounds coincide with `Game.IndistinguishableWithin` of
`parityWordExperiment` against a uniform fair-coin reference experiment. -/
theorem indistinguishableWithin_fairCoin_iff_parityWordAdvantage_le
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A n))
      (fun _ _ => PMF.uniformOfFintype Bool) Within ε ↔
      ∀ n r A, Within n r A → parityWordAdvantage msgLen keyLen encryptSym A n ≤ ε n r :=
  Iff.rfl

/-- When `msgLen` is polynomial-time computable in unary and `guessLen` is polynomially bounded,
any uniform strict PPT parity predictor `A` induces polynomially bounded halting schedules
`(B₁, B₂)` realizing both stages of `parityWordToDEMAdversary msgLen A`. -/
theorem exists_withinTime_parityWordToDEMAdversary {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (guessLen : ℕ → ℕ) (hguessLen : PolynomiallyBounded guessLen)
    {A : ℕ → List Bool → ProbComp Bool}
    (hA : IsPPTOn (encProd encUnary encBits) encBool (fun ⟨n, ct⟩ => A n ct)) :
    ∃ B₁ B₂ : ℕ → ℕ, PolynomiallyBounded B₁ ∧ PolynomiallyBounded B₂ ∧
      ∀ n,
        Game.WithinTime (encChoiceOut encBits) n (B₁ n)
          (parityWordToDEMAdversary msgLen A).choose ∧
        ∃ T₂ : ℕ × List Bool × List Bool → ℕ,
          (∀ st ct, (encGuessInput (n, st, ct)).length ≤ guessLen n → T₂ (n, st, ct) ≤ B₂ n) ∧
          ComputesInTimeOn encGuessInput encBool T₂
            (fun ⟨n, st, ct⟩ => (parityWordToDEMAdversary msgLen A).guess n st ct) := by
  have hdem := isPPT_parityWordToDEMAdversary hmsgLen hA
  obtain ⟨T₁, hT₁Poly, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hdem.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁Poly.exists_le
  obtain ⟨T₂, hT₂Poly, hT₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdem.guess
  obtain ⟨c₂, d₂, hc₂⟩ := hT₂Poly.exists_le
  refine ⟨fun n => c₁ * (n + 1) ^ d₁, fun n => c₂ * (guessLen n + 1) ^ d₂,
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
    (PolynomiallyBounded.const c₂).mul ((hguessLen.add (.const 1)).pow d₂), fun n =>
      ⟨Game.withinTime_iff.mpr ⟨T₁, by simpa using hc₁ (n, 0), hT₁⟩, T₂, fun st ct hlen =>
        (hc₂ (n, st, ct)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)),
        hT₂⟩⟩

/-- Concrete `(t, ε)` parity-prediction security against `Game.WithinTimeUpTo encBool ctLen`
adversaries (with polynomially bounded `ctLen` and negligible `n ↦ ε n (T n)`) lifts to asymptotic
security against every uniform strict PPT parity predictor. -/
theorem negligible_parityWordAdvantage_of_withinTimeUpTo (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (ctLen : ℕ → ℕ) (hctLen : PolynomiallyBounded ctLen) (ε : ℕ → ℕ → ℝ≥0)
    (hconc : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool ctLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {A : ℕ → List Bool → ProbComp Bool}
    (hA : IsPPTOn (encProd encUnary encBits) encBool (fun ⟨n, ct⟩ => A n ct)) :
    Negligible (parityWordAdvantage msgLen keyLen encryptSym A) := by
  have hdist := Game.Indistinguishable.of_timeBounded_upTo ctLen hctLen ε hconc hneg
  exact hdist A (IsPPTOn.isPPT hA)

end RuntimeAndAsymptoticBridges

section AttacksAndRefutations

/-- Deterministic parity predictor built from `pred : ℕ → List Bool → Bool`. -/
@[expose] def parityPredictor (pred : ℕ → List Bool → Bool) :
    ℕ → List Bool → ProbComp Bool :=
  fun n ct => pure (pred n ct)

/-- Parity predictor computing `BitString.wordParity ct` directly from the ciphertext. -/
@[expose] def plaintextParityAdversary : ℕ → List Bool → ProbComp Bool :=
  parityPredictor (fun _ ct => BitString.wordParity ct)

/-- Parity predictor reading only the leading ciphertext bit `ct.headD false`. -/
@[expose] def headParityAdversary : ℕ → List Bool → ProbComp Bool :=
  parityPredictor (fun _ ct => ct.headD false)

/-- Any polynomial-time Boolean predictor yields a uniform strict PPT `parityPredictor`. -/
theorem isPPTOn_parityPredictor {pred : ℕ → List Bool → Bool}
    (hpred : ComputableInPolyTime (fun p : ℕ × List Bool => pred p.1 p.2)
      (encProd encUnary encBits) encBool) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p => parityPredictor pred p.1 p.2) :=
  hpred.isPPTOn

/-- `plaintextParityAdversary` is uniform strict PPT. -/
theorem isPPTOn_plaintextParityAdversary :
    IsPPTOn (encProd encUnary encBits) encBool
      (fun p => plaintextParityAdversary p.1 p.2) := by
  refine isPPTOn_parityPredictor ?_
  simpa only [BitString.wordParity, List.foldr_eq_foldl] using
    ComputableInPolyTime.bitsFoldlWithInput Bool.xor (ComputableInPolyTime.snd _ _) (.const false)

/-- `headParityAdversary` is uniform strict PPT and satisfies `Game.WithinTimeUpTo` along any
polynomially bounded ciphertext-length bound. -/
theorem isPPTOn_headParityAdversary :
    IsPPTOn (encProd encUnary encBits) encBool (fun p => headParityAdversary p.1 p.2) :=
  isPPTOn_parityPredictor
    ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd _ _))

/-- `exists_withinTimeUpTo_headParityAdversary`: polynomial halting runtime witness for
`headParityAdversary` against `Game.WithinTimeUpTo encBool ctLen`. -/
theorem exists_withinTimeUpTo_headParityAdversary (ctLen : ℕ → ℕ)
    (hctLen : PolynomiallyBounded ctLen) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, Game.WithinTimeUpTo encBool ctLen n (B n) headParityAdversary := by
  obtain ⟨T, hTPoly, hcomp⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp (IsPPTOn.isPPT isPPTOn_headParityAdversary)
  obtain ⟨c, d, hle⟩ := hTPoly.exists_le
  let B : ℕ → ℕ := fun n => c * (n + ctLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hctLen).add (.const 1)).pow d)
  exact ⟨B, hB, fun n => ⟨T, fun m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)), hcomp⟩⟩

private theorem eval_parityWordExperiment_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym
      (parityPredictor pred) n) = PMF.pure true := by
  simp only [parityWordExperiment, parityPredictor, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = msgLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm)
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp [hpar k hk m hmLen ct hct]

/-- Exact winning probability `1` for `parityPredictor pred` whenever `pred n` predicts the
message parity on all supported ciphertexts of `msgLen n`-bit messages. -/
theorem succProbability_parityWordExperiment_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    Game.succProbability (ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym
      (parityPredictor pred) n)) = 1 := by
  rw [eval_parityWordExperiment_parityPredictor msgLen keyLen encryptSym pred hpar]
  simp [Game.succProbability]

/-- Exact parity-prediction advantage `1 / 2` for `parityPredictor pred` whenever `pred n`
predicts message parity on supported ciphertexts. -/
theorem parityWordAdvantage_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    parityWordAdvantage msgLen keyLen encryptSym (parityPredictor pred) n = (1 / 2 : ℝ≥0) := by
  apply NNReal.eq
  rw [parityWordAdvantage, Game.coe_guessingAdvantage,
    succProbability_parityWordExperiment_parityPredictor msgLen keyLen encryptSym pred hpar]
  norm_num

/-- **Concrete `Game.SuccWithin` refutation**: for ANY resource predicate `Within` admitting
`parityPredictor pred` at `(n, r)` with `ε n r < 1`, any parity-leaking cipher at `n` violates
`Game.SuccWithin` in `parityWordExperiment`. -/
theorem not_succWithin_parityWord_of_predictor
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m)
    (hA : Within n r (parityPredictor pred)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A m))
      Within ε := by
  intro hsucc
  have hle := hsucc n r _ hA
  rw [succProbability_parityWordExperiment_parityPredictor msgLen keyLen encryptSym pred hpar]
    at hle
  exact not_lt_of_ge hle hlt

/-- **Concrete `PMF.pure false` indistinguishability refutation**: under any `Within` admitting
`parityPredictor pred` with `ε n r < 1`, `parityWordExperiment` is not `ε`-indistinguishable
from `PMF.pure false`. -/
theorem not_indistinguishableWithin_pure_false_parityWord_of_predictor
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m)
    (hA : Within n r (parityPredictor pred)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A m))
      (fun _ _ => PMF.pure false) Within ε := by
  rw [Game.indistinguishableWithin_pure_false_iff]
  exact not_succWithin_parityWord_of_predictor msgLen keyLen encryptSym pred Within ε r hpar hA hlt

/-- **Concrete guessing-advantage refutation**: for ANY `Within` admitting `parityPredictor pred`
with `ε n r < 1 / 2`, a parity-leaking cipher fails `ε`-indistinguishability from a fair coin. -/
theorem not_indistinguishableWithin_fairCoin_parityWord_of_predictor
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m)
    (hA : Within n r (parityPredictor pred)) (hlt : ε n r < (1 / 2 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A m))
      (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  intro hind
  have hle : parityWordAdvantage msgLen keyLen encryptSym (parityPredictor pred) n ≤ ε n r :=
    hind n r _ hA
  rw [parityWordAdvantage_parityPredictor msgLen keyLen encryptSym pred hpar] at hle
  exact not_lt_of_ge hle hlt

/-- **Concrete semantic-security refutation from parity prediction**: at any parameter `n` with
`1 ≤ msgLen n`, if `Within n r` admits `parityWordToDEMAdversary msgLen (parityPredictor pred)`
with `ε n r < 1`, then `demKeyGameOn` violates `Game.IndistinguishableWithin`. -/
theorem not_demKeyIndistinguishableWithin_of_predictor
    {Resource : Type*} (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → WordAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (hn : 1 ≤ msgLen n) (r : Resource)
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m)
    (hB : Within n r (parityWordToDEMAdversary msgLen (parityPredictor pred)))
    (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == msgLen m && m₁.length == msgLen m)
        keyLen encryptSym B false m))
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == msgLen m && m₁.length == msgLen m)
        keyLen encryptSym B true m))
      Within ε := by
  intro hind
  have hadv := parityWordAdvantage_parityPredictor msgLen keyLen encryptSym pred hpar
  have hhalf := parityWordAdvantage_eq_half_mul_demKeyGameOn msgLen keyLen encryptSym
    (parityPredictor pred) hn
  have hle : (Game.advantage
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (parityWordToDEMAdversary msgLen (parityPredictor pred)) false n))
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (parityWordToDEMAdversary msgLen (parityPredictor pred)) true n)) : ℝ) ≤
      ε n r :=
    NNReal.coe_le_coe.mpr (hind n r _ hB)
  have hdem : (1 / 2 : ℝ) = (parityWordAdvantage msgLen keyLen encryptSym
      (parityPredictor pred) n : ℝ) := by
    rw [hadv]
    norm_num
  have h1 : ((1 : ℝ≥0) : ℝ) ≤ ε n r := by
    rw [NNReal.coe_one]
    linarith
  exact not_lt_of_ge (NNReal.coe_le_coe.mp h1) hlt

end AttacksAndRefutations

end Cslib.Crypto.Encryption
