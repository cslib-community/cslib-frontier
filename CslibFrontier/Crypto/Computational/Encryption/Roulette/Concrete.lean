/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Roulette
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and spin-recovery attacks for Internet roulette

This module supplies resource-indexed (`Game.IndistinguishableWithin`, `Game.SuccWithin`,
`Game.WithinTimeUpTo`, `Cslib.Probability.ComputesInTimeOn`) reductions, concrete-to-asymptotic
bridges to `DEMOneTimeKeyINDCPAOf` and `rouletteDEMAdvantage`, and an explicit concrete
`18 / 37`-advantage attack when ciphertexts expose the wheel spin complementing
`CslibFrontier.Crypto.Computational.Encryption.Roulette`.

## Main results

* `Cslib.Crypto.Encryption.succProbability_rouletteExperiment_le`,
  `Cslib.Crypto.Encryption.succProbability_rouletteDEMExperiment_le`: relate roulette winning
  probability to `rouletteAdvantage` and `rouletteDEMAdvantage`.
* `Cslib.Crypto.Encryption.rouletteAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.roulette_succWithin_of_reduction_le`,
  `Cslib.Crypto.Encryption.rouletteDEMAdvantage_le_of_reduction_le`,
  `Cslib.Crypto.Encryption.rouletteDEM_succWithin_of_reduction_le`: conditional step helpers
  lifting concrete semantic-security bounds (with `(74 : ℝ≥0) / 2 ^ width n` statistical loss in
  the DEM reduction) via `rouletteReduction` and `rouletteToDEMAdversary`.
* `Cslib.Crypto.Encryption.exists_withinTime_rouletteToDEMAdversary`,
  `Cslib.Crypto.Encryption.demOneTimeKeyINDCPAOf_of_withinTimeUpTo`,
  `Cslib.Crypto.Encryption.negligible_rouletteDEMAdvantage_of_withinTimeUpTo`: runtime schedule
  witnesses for `rouletteToDEMAdversary` and concrete-to-asymptotic lifts to
  `DEMOneTimeKeyINDCPAOf` and PPT `rouletteDEMAdvantage`.
* `Cslib.Crypto.Encryption.winningRouletteBet`,
  `Cslib.Crypto.Encryption.spinBetAdversary`,
  `Cslib.Crypto.Encryption.succProbability_rouletteDEMExperiment_spinBetAdversary`,
  `Cslib.Crypto.Encryption.rouletteDEMAdvantage_spinBetAdversary`,
  `Cslib.Crypto.Encryption.not_succWithin_rouletteDEM_of_spinRecovery`,
  `Cslib.Crypto.Encryption.not_demKeyIndistinguishableWithin_of_spinRecovery`: explicit concrete
  attack winning `36 / 37` spins (`18 / 37` advantage) when ciphertexts leak the wheel outcome,
  refuting concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds over arbitrary
  `Within` predicates.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 2.2.4 (pp. 22–25), Theorem 2.9 (p. 23).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

section AdvantageAndStepHelpers

private theorem succProbability_roulette_le_nndist_add {p : Game} :
    Game.succProbability p ≤ nndist (Game.succProbability p) (18 / 37 : ℝ≥0) + (18 / 37 : ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, coe_nndist, NNReal.dist_eq]
  linarith [le_abs_self ((Game.succProbability p : ℝ) - ((18 / 37 : ℝ≥0) : ℝ))]

/-- Concrete roulette winning probability is at most `rouletteAdvantage E sampleKey A + 18 / 37`. -/
theorem succProbability_rouletteExperiment_le {K C : Type}
    (E : Cipher K (Fin 37) C) (sampleKey : ProbComp K) (A : C → ProbComp RouletteBet) :
    Game.succProbability (ProbComp.eval (rouletteExperiment E sampleKey A)) ≤
      rouletteAdvantage E sampleKey A + (18 / 37 : ℝ≥0) := by
  have hEq : nndist (Game.succProbability (ProbComp.eval (rouletteExperiment E sampleKey A)))
      (18 / 37 : ℝ≥0) = rouletteAdvantage E sampleKey A := by
    apply NNReal.eq
    rw [rouletteAdvantage, coe_nndist, coe_nndist, Real.dist_eq, NNReal.dist_eq,
      Game.coe_succProbability]
    norm_num
  exact succProbability_roulette_le_nndist_add.trans_eq (congrArg (· + (18 / 37 : ℝ≥0)) hEq)

/-- Concrete DEM roulette winning probability is at most
`rouletteDEMAdvantage keyLen encryptSym A n + 18 / 37`. -/
theorem succProbability_rouletteDEMExperiment_le (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp RouletteBet) (n : ℕ) :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment keyLen encryptSym A n)) ≤
      rouletteDEMAdvantage keyLen encryptSym A n + (18 / 37 : ℝ≥0) := by
  have hEq : nndist (Game.succProbability
      (ProbComp.eval (rouletteDEMExperiment keyLen encryptSym A n))) (18 / 37 : ℝ≥0) =
      rouletteDEMAdvantage keyLen encryptSym A n := by
    apply NNReal.eq
    rw [rouletteDEMAdvantage, coe_nndist, coe_nndist, Real.dist_eq, NNReal.dist_eq,
      Game.coe_succProbability]
    norm_num
  exact succProbability_roulette_le_nndist_add.trans_eq (congrArg (· + (18 / 37 : ℝ≥0)) hEq)

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on typed one-time
semantic security `E.oneTimeExperiment sampleKey valid` (`∀ r : Fin 37, valid r 0 = true`) to
`rouletteAdvantage E sampleKey A` via `rouletteReduction (ProbComp.uniform (Fin 37))`. -/
theorem rouletteAdvantage_le_of_reduction_le {K C : Type}
    {SourceResource TargetResource : Type*}
    (E : Cipher K (Fin 37) C) (sampleKey : ProbComp K) {valid : Fin 37 → Fin 37 → Bool}
    (hvalid : ∀ r : Fin 37, valid r 0 = true)
    {SourceWithin : ℕ → SourceResource → TwoStage Unit (MessagePair (Fin 37)) C Bool (Fin 37) →
      Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp RouletteBet) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (rouletteReduction (ProbComp.uniform (Fin 37)) A))
    {n : ℕ} {r : TargetResource} {A : C → ProbComp RouletteBet} (hA : TargetWithin n r A) :
    rouletteAdvantage E sampleKey A ≤ ε n (mapRes n r) := by
  rw [rouletteAdvantage_eq_advantage_rouletteReduction E sampleKey hvalid A]
  exact hsec n (mapRes n r) _ (hwithin n r A hA)

/-- Step helper: transfer concrete typed one-time semantic security to a concrete
`Game.SuccWithin` bound `ε n (mapRes n r) + 18 / 37` on `rouletteExperiment`. -/
theorem roulette_succWithin_of_reduction_le {K C : Type}
    {SourceResource TargetResource : Type*}
    (E : Cipher K (Fin 37) C) (sampleKey : ProbComp K) {valid : Fin 37 → Fin 37 → Bool}
    (hvalid : ∀ r : Fin 37, valid r 0 = true)
    {SourceWithin : ℕ → SourceResource → TwoStage Unit (MessagePair (Fin 37)) C Bool (Fin 37) →
      Prop}
    {TargetWithin : ℕ → TargetResource → (C → ProbComp RouletteBet) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B false))
      (fun B _ => ProbComp.eval (E.oneTimeExperiment sampleKey valid B true))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (rouletteReduction (ProbComp.uniform (Fin 37)) A)) :
    Game.SuccWithin
      (fun A _ => ProbComp.eval (rouletteExperiment E sampleKey A))
      TargetWithin (fun n r => ε n (mapRes n r) + (18 / 37 : ℝ≥0)) :=
  fun _ _ _ hA => (succProbability_rouletteExperiment_le E sampleKey _).trans
    (add_le_add (rouletteAdvantage_le_of_reduction_le E sampleKey hvalid hsec mapRes hwithin hA)
      le_rfl)

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on `demKeyGame` over
`Fin 37` to `rouletteDEMAdvantage`, accumulating the `(74 : ℝ≥0) / 2 ^ width n` statistical loss
of `rouletteToDEMAdversary width A`. -/
theorem rouletteDEMAdvantage_le_of_reduction_le
    {SourceResource TargetResource : Type*} (width keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    {SourceWithin : ℕ → SourceResource → AdversaryOf (Fin 37) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp RouletteBet) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (rouletteToDEMAdversary width A))
    {n : ℕ} {r : TargetResource} {A : ℕ → List Bool → ProbComp RouletteBet}
    (hA : TargetWithin n r A) :
    rouletteDEMAdvantage keyLen encryptSym A n ≤ ε n (mapRes n r) + (74 : ℝ≥0) / 2 ^ width n :=
  (rouletteDEMAdvantage_le_demKeyGame_add width keyLen encryptSym A n).trans
    (add_le_add (hsec n (mapRes n r) _ (hwithin n r A hA)) le_rfl)

/-- Step helper: transfer concrete `demKeyGame` semantic security to a concrete
`Game.SuccWithin` bound `ε n (mapRes n r) + 74 / 2 ^ width n + 18 / 37` on
`rouletteDEMExperiment`. -/
theorem rouletteDEM_succWithin_of_reduction_le
    {SourceResource TargetResource : Type*} (width keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    {SourceWithin : ℕ → SourceResource → AdversaryOf (Fin 37) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → ProbComp RouletteBet) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (rouletteToDEMAdversary width A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (rouletteDEMExperiment keyLen encryptSym A n))
      TargetWithin (fun n r => ε n (mapRes n r) + (74 : ℝ≥0) / 2 ^ width n + (18 / 37 : ℝ≥0)) :=
  fun _ _ _ hA => (succProbability_rouletteDEMExperiment_le keyLen encryptSym _ _).trans
    (add_le_add
      (rouletteDEMAdvantage_le_of_reduction_le width keyLen encryptSym hsec mapRes hwithin hA)
      le_rfl)

end AdvantageAndStepHelpers

section RuntimeAndAsymptoticBridges

/-- When `width` is polynomial-time computable in unary and `guessLen` is polynomially bounded,
any uniform strict PPT bettor `A` yields polynomially bounded halting schedules `(B₁, B₂)` realizing
both stages of `rouletteToDEMAdversary width A`. -/
theorem exists_withinTime_rouletteToDEMAdversary
    {encIndex : Fin 37 ↪ List Bool} {encBet : RouletteBet ↪ List Bool}
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (guessLen : ℕ → ℕ) (hguessLen : PolynomiallyBounded guessLen)
    {A : ℕ → List Bool → ProbComp RouletteBet} (hA : Probability.IsPPT encBet A) :
    ∃ B₁ B₂ : ℕ → ℕ, PolynomiallyBounded B₁ ∧ PolynomiallyBounded B₂ ∧
      ∀ n,
        Game.WithinTime (encChoiceOut encIndex) n (B₁ n)
          (rouletteToDEMAdversary width A).choose ∧
        ∃ T₂ : ℕ × List Bool × List Bool → ℕ,
          (∀ st ct, (encGuessInput (n, st, ct)).length ≤ guessLen n → T₂ (n, st, ct) ≤ B₂ n) ∧
          ComputesInTimeOn encGuessInput encBool T₂
            (fun ⟨n, st, ct⟩ => (rouletteToDEMAdversary width A).guess n st ct) := by
  have hdem := isPPT_rouletteToDEMAdversary (encIndex := encIndex) hwidth hA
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

/-- **Concrete-to-asymptotic `DEMOneTimeKeyINDCPAOf` bridge**: concrete semantic security of
`demKeyGame` over `Fin 37` against all two-stage adversaries halting within `(t₁, t₂)` on guessing
inputs up to polynomial length `guessLen n` implies asymptotic `DEMOneTimeKeyINDCPAOf`. -/
theorem demOneTimeKeyINDCPAOf_of_withinTimeUpTo
    {encIndex : Fin 37 ↪ List Bool} (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (guessLen : ℕ → ℕ) (hguessLen : PolynomiallyBounded guessLen) (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hconc : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B false n))
      (fun B n => ProbComp.eval (demKeyGame keyLen encryptSym B true n))
      (fun n r (B : AdversaryOf (Fin 37)) =>
        Game.WithinTime (encChoiceOut encIndex) n r.1 B.choose ∧
        ∃ T₂ : ℕ × List Bool × List Bool → ℕ,
          (∀ st ct, (encGuessInput (n, st, ct)).length ≤ guessLen n → T₂ (n, st, ct) ≤ r.2) ∧
          ComputesInTimeOn encGuessInput encBool T₂ (fun ⟨n, st, ct⟩ => B.guess n st ct))
      ε)
    (hneg : ∀ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => ε n (T₁ n, T₂ n))) :
    DEMOneTimeKeyINDCPAOf encIndex keyLen encryptSym := by
  refine Game.IndistinguishableWithin.indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    hconc (fun B hB => ?_) (fun r ⟨hT₁, hT₂⟩ => hneg _ _ hT₁ hT₂)
  obtain ⟨T₁, hT₁Poly, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hB.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁Poly.exists_le
  obtain ⟨T₂, hT₂Poly, hT₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hB.guess
  obtain ⟨c₂, d₂, hc₂⟩ := hT₂Poly.exists_le
  exact ⟨fun n => (c₁ * (n + 1) ^ d₁, c₂ * (guessLen n + 1) ^ d₂),
    ⟨(PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
     (PolynomiallyBounded.const c₂).mul ((hguessLen.add (.const 1)).pow d₂)⟩, fun n =>
      ⟨Game.withinTime_iff.mpr ⟨T₁, by simpa using hc₁ (n, 0), hT₁⟩, T₂, fun st ct hlen =>
        (hc₂ (n, st, ct)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)),
        hT₂⟩⟩

/-- Concrete `(t, ε)` roulette advantage bounds against `Game.WithinTimeUpTo encBet ctLen`
adversaries (with polynomially bounded `ctLen` and negligible `n ↦ ε n (T n)`) lift to asymptotic
negligible `rouletteDEMAdvantage` for every uniform strict PPT player. -/
theorem negligible_rouletteDEMAdvantage_of_withinTimeUpTo {encBet : RouletteBet ↪ List Bool}
    (keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (ctLen : ℕ → ℕ) (hctLen : PolynomiallyBounded ctLen) (ε : ℕ → ℕ → ℝ≥0)
    (hconc : ∀ n t A, Game.WithinTimeUpTo encBet ctLen n t A →
      rouletteDEMAdvantage keyLen encryptSym A n ≤ ε n t)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    {A : ℕ → List Bool → ProbComp RouletteBet} (hA : Probability.IsPPT encBet A) :
    Negligible (rouletteDEMAdvantage keyLen encryptSym A) := by
  obtain ⟨T₀, hT₀, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hA
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let B : ℕ → ℕ := fun n => c * (n + ctLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hctLen).add (.const 1)).pow d)
  refine negligible_of_le (hneg B hB) fun n => hconc n (B n) A ?_
  exact ⟨T₀, fun m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)), hcomp⟩

end RuntimeAndAsymptoticBridges

section SpinRecoveryAttackAndRefutations

/-- Deterministic winning bet against a known roulette outcome `r : Fin 37`: bets `.low` on
`r ≤ 18` and `.high` on `19 ≤ r`, winning on all `36` nonzero pockets and losing only on `0`. -/
@[expose] def winningRouletteBet (r : Fin 37) : RouletteBet :=
  if r.val ≤ 18 then .low else .high

/-- `winningRouletteBet r` wins `rouletteWin r` for every nonzero outcome `r ≠ 0`. -/
theorem rouletteWin_winningRouletteBet (r : Fin 37) :
    rouletteWin r (winningRouletteBet r) = decide (r ≠ 0) := by
  revert r
  decide

/-- Uniform `Fin 37` probability of `r ≠ 0` is `36 / 37`. -/
theorem succProbability_uniform_ne_zero :
    (Game.succProbability ((PMF.uniformOfFintype (Fin 37)).map fun r => decide (r ≠ 0)) : ℝ) =
      36 / 37 := by
  change (((PMF.uniformOfFintype (Fin 37)).map fun r : Fin 37 => decide (r ≠ 0)) true).toReal =
    36 / 37
  rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, Finset.dens_eq_card_div_card]
  have hcard : ({r : Fin 37 | decide (r ≠ 0) = true} : Finset (Fin 37)).card = 36 := by decide
  rw [hcard, Fintype.card_fin]
  norm_num

/-- Deterministic roulette player choosing `winningRouletteBet (spinDec n ct)` from the
ciphertext. -/
@[expose] def spinBetAdversary (spinDec : ℕ → List Bool → Fin 37) :
    ℕ → List Bool → ProbComp RouletteBet :=
  fun n ct => pure (winningRouletteBet (spinDec n ct))

/-- Any polynomial-time wheel-spin decoder induces a uniform strict PPT `spinBetAdversary`. -/
theorem isPPT_spinBetAdversary {encIndex : Fin 37 ↪ List Bool} {encBet : RouletteBet ↪ List Bool}
    {spinDec : ℕ → List Bool → Fin 37}
    (hspin : ComputableInPolyTime (fun p : ℕ × List Bool => spinDec p.1 p.2)
      (encProd encUnary encBits) encIndex) :
    Probability.IsPPT encBet (spinBetAdversary spinDec) :=
  IsPPTOn.isPPT ((ComputableInPolyTime.of_finite winningRouletteBet).comp hspin).isPPTOn

private theorem eval_rouletteDEMExperiment_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    ProbComp.eval (rouletteDEMExperiment keyLen encryptSym (spinBetAdversary spinDec) n) =
      (PMF.uniformOfFintype (Fin 37)).map fun r => decide (r ≠ 0) := by
  simp only [rouletteDEMExperiment, rouletteExperiment, wordCipher, spinBetAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  simp only [Function.comp_def]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp only [PMF.pure_bind]
  rw [hspin k hk r ct hct, rouletteWin_winningRouletteBet]

/-- Exact winning probability `36 / 37` for `spinBetAdversary spinDec` whenever `spinDec n`
recovers the wheel spin `r` from supported ciphertexts. -/
theorem succProbability_rouletteDEMExperiment_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    Game.succProbability (ProbComp.eval
      (rouletteDEMExperiment keyLen encryptSym (spinBetAdversary spinDec) n)) =
      (36 / 37 : ℝ≥0) := by
  apply NNReal.coe_injective
  rw [Game.coe_succProbability,
    eval_rouletteDEMExperiment_spinBetAdversary keyLen encryptSym spinDec hspin,
    ← Game.coe_succProbability, succProbability_uniform_ne_zero]
  norm_num

/-- Exact Internet roulette advantage `18 / 37` for `spinBetAdversary spinDec` whenever
`spinDec n` recovers the wheel spin from supported ciphertexts. -/
theorem rouletteDEMAdvantage_spinBetAdversary (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37) {n : ℕ}
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k r)).support, spinDec n ct = r) :
    rouletteDEMAdvantage keyLen encryptSym (spinBetAdversary spinDec) n = (18 / 37 : ℝ≥0) := by
  apply NNReal.eq
  rw [rouletteDEMAdvantage, coe_nndist, Real.dist_eq, ← Game.coe_succProbability,
    succProbability_rouletteDEMExperiment_spinBetAdversary keyLen encryptSym spinDec hspin]
  norm_num

/-- **Concrete `Game.SuccWithin` refutation**: for ANY resource predicate `Within` admitting
`spinBetAdversary spinDec` at `(n, r)` with `ε n r < 36 / 37`, a spin-leaking cipher violates
`Game.SuccWithin` in `rouletteDEMExperiment`. -/
theorem not_succWithin_rouletteDEM_of_spinRecovery
    {Resource : Type*} (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp RouletteBet) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ s : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k s)).support, spinDec n ct = s)
    (hA : Within n r (spinBetAdversary spinDec)) (hlt : ε n r < (36 / 37 : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (rouletteDEMExperiment keyLen encryptSym A m)) Within ε := by
  intro hsucc
  have hle := hsucc n r _ hA
  rw [succProbability_rouletteDEMExperiment_spinBetAdversary keyLen encryptSym spinDec hspin]
    at hle
  exact not_lt_of_ge hle hlt

/-- **Concrete semantic-security refutation from spin recovery**: if `Within n r` admits
`rouletteToDEMAdversary width (spinBetAdversary spinDec)` with
`ε n r + 74 / 2 ^ width n < 18 / 37`, then `demKeyGame` violates `Game.IndistinguishableWithin`. -/
theorem not_demKeyIndistinguishableWithin_of_spinRecovery
    {Resource : Type*} (width keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool))
    (spinDec : ℕ → List Bool → Fin 37)
    (Within : ℕ → Resource → AdversaryOf (Fin 37) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ s : Fin 37, ∀ ct ∈ (ProbComp.eval (encryptSym n k s)).support, spinDec n ct = s)
    (hB : Within n r (rouletteToDEMAdversary width (spinBetAdversary spinDec)))
    (hlt : ε n r + (74 : ℝ≥0) / 2 ^ width n < (18 / 37 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGame keyLen encryptSym B false m))
      (fun B m => ProbComp.eval (demKeyGame keyLen encryptSym B true m))
      Within ε := by
  intro hind
  have hadv := rouletteDEMAdvantage_spinBetAdversary keyLen encryptSym spinDec hspin
  have hup := rouletteDEMAdvantage_le_demKeyGame_add width keyLen encryptSym
    (spinBetAdversary spinDec) n
  have hle : Game.advantage
      (ProbComp.eval (demKeyGame keyLen encryptSym
        (rouletteToDEMAdversary width (spinBetAdversary spinDec)) false n))
      (ProbComp.eval (demKeyGame keyLen encryptSym
        (rouletteToDEMAdversary width (spinBetAdversary spinDec)) true n)) +
      (74 : ℝ≥0) / 2 ^ width n ≤ ε n r + (74 : ℝ≥0) / 2 ^ width n :=
    add_le_add (hind n r _ hB) le_rfl
  rw [hadv] at hup
  exact not_lt_of_ge (hup.trans hle) hlt

end SpinRecoveryAttackAndRefutations

end Cslib.Crypto.Encryption
