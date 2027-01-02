/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Predictable sign flips and a centered change of measure

A sign is positive for `true` and negative for `false`. Flipping signs using only
earlier observations preserves the uniform law on sign vectors. Then we change
the probability of a positive sign to `1 - p`. The log density is a constant plus
the terminal value of a centered walk.

## Main results

* `expect_predictableFlip` proves that the flipped vector is uniform.
* `expect_eq_sum_signMass_mul_exp` expresses any uniform expectation as an explicit
  sum against the biased product law.
* `expect_exp_neg_eq_biased` pulls the deterministic exponential out of the sum and
  leaves the terminal score to cancel against the cost of the path.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open scoped BigOperators

variable {n : ℕ}

/-- A flip at position `i` can depend only on signs strictly before `i`. -/
@[expose] def IsPredictableFlip (π : (Fin n → Bool) → Fin n → Bool) : Prop :=
  ∀ (s t : Fin n → Bool) (i : Fin n), (∀ j < i, s j = t j) → π s i = π t i

/-- Recover the original signs in increasing order from their flipped values. -/
theorem IsPredictableFlip.bijective {π : (Fin n → Bool) → Fin n → Bool}
    (hπ : IsPredictableFlip π) :
    Function.Bijective (fun s i => π s i ^^ s i) := by
  apply Finite.injective_iff_bijective.mp
  intro s t h
  funext i
  induction i using Fin.strong_induction_on with
  | ind i ih =>
    have hi : (π s i ^^ s i) = (π t i ^^ t i) := congrFun h i
    rw [hπ s t i ih] at hi
    exact Bool.xor_right_inj.mp hi

/-- Predictable sign flips preserve the expectation of every function of the path. -/
theorem expect_predictableFlip {π : (Fin n → Bool) → Fin n → Bool}
    (hπ : IsPredictableFlip π) (f : (Fin n → Bool) → ℝ) :
    (𝔼 s, f (fun i => π s i ^^ s i)) = 𝔼 s, f s :=
  Fintype.expect_bijective _ hπ.bijective _ f fun _ => rfl

noncomputable section

/-- Product law for independent signs, each negative with probability `p`. -/
@[expose] def signMass (p : ℝ) (s : Fin n → Bool) : ℝ :=
  ∏ i, if s i then 1 - p else p

/-- Every path has positive mass for a nondegenerate coin. -/
theorem signMass_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (s : Fin n → Bool) :
    0 < signMass p s :=
  Finset.prod_pos fun _ _ => ite_pos (sub_pos.mpr hp') hp

/-- The product law has total mass one, including on the empty path. -/
theorem sum_signMass (p : ℝ) (n : ℕ) : ∑ s : Fin n → Bool, signMass p s = 1 := by
  unfold signMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (e : Bool) => if e then 1 - p else p)]
  simp

/-- Half of the log ratio of negative to positive sign probabilities. -/
@[expose] def halfLogOdds (p : ℝ) : ℝ := Real.log (p / (1 - p)) / 2

/-- Negative log affinity of a biased coin and its reflection. -/
@[expose] def coinCost (p : ℝ) : ℝ := -Real.log (2 * Real.sqrt (p * (1 - p)))

/-- Drift that centers a signed step of size `halfLogOdds p` under the biased law. -/
@[expose] def centeringDrift (p : ℝ) : ℝ := (p - (1 - p)) * halfLogOdds p

/-- A centered increment, including both its deterministic drift and its sign. -/
@[expose] def centeredStep (p : ℝ) (e : Bool) : ℝ :=
  centeringDrift p + if e then halfLogOdds p else -halfLogOdds p

/-- A single step has zero mean under the biased law. -/
theorem centeredStep_mean (p : ℝ) :
    (1 - p) * centeredStep p true + p * centeredStep p false = 0 := by
  simp only [centeredStep, centeringDrift, ite_true, Bool.false_eq_true, ite_false]
  ring

private theorem one_step_density {p : ℝ} (hp : 0 < p) (hp' : p < 1) (e : Bool) :
    (if e then 1 - p else p) *
      Real.exp (coinCost p - centeringDrift p + centeredStep p e) = 2⁻¹ := by
  have hq := sub_pos.mpr hp'
  have h := mul_pos hp hq
  have he : 0 < (if e then 1 - p else p) := ite_pos hq hp
  rw [← Real.exp_log he, ← Real.exp_add, ← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹),
    Real.log_inv]
  apply congrArg Real.exp
  unfold coinCost centeredStep halfLogOdds
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos_of_pos h).ne', Real.log_sqrt h.le,
    Real.log_mul hp.ne' hq.ne', Real.log_div hp.ne' hq.ne']
  cases e <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- Reweighting the biased path by its exponential density gives each of the `2^n`
sign vectors exactly the same mass. -/
theorem signMass_mul_exp {p : ℝ} (hp : 0 < p) (hp' : p < 1) (s : Fin n → Bool) :
    signMass p s * Real.exp ((coinCost p - centeringDrift p) * n +
      ∑ i, centeredStep p (s i)) = (2 ^ n : ℝ)⁻¹ := by
  have h : (coinCost p - centeringDrift p) * n + ∑ i, centeredStep p (s i) =
      ∑ i, (coinCost p - centeringDrift p + centeredStep p (s i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [h, Real.exp_sum, signMass, ← Finset.prod_mul_distrib]
  simp only [one_step_density hp hp', Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

/-- The expectation over fair signs equals the tilted sum under independent signs
with probability `1 - p` of a positive sign. The payoff can be signed. -/
theorem expect_eq_sum_signMass_mul_exp {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (f : (Fin n → Bool) → ℝ) :
    (𝔼 s, f s) = ∑ s, signMass p s * Real.exp ((coinCost p - centeringDrift p) * n +
      ∑ i, centeredStep p (s i)) * f s := by
  simp only [signMass_mul_exp hp hp', ← Finset.mul_sum, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul]

/-- For an exponential path cost, the terminal sum enters with positive sign. -/
theorem expect_exp_neg_eq_biased {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (cost : (Fin n → Bool) → ℝ) :
    (𝔼 s, Real.exp (-cost s)) = Real.exp ((coinCost p - centeringDrift p) * n) *
      ∑ s, signMass p s * Real.exp ((∑ i, centeredStep p (s i)) - cost s) := by
  rw [expect_eq_sum_signMass_mul_exp hp hp', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Real.exp_add, sub_eq_add_neg _ (cost s), Real.exp_add]
  ring

-- Under a predictable flip, the terminal sum still cancels against an additive path cost.
private example {π : (Fin n → Bool) → Fin n → Bool} (hπ : IsPredictableFlip π)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (r : (Fin n → Bool) → ℝ) :
    let cost := fun s : Fin n → Bool => (∑ i, centeredStep p (s i)) + r s
    (𝔼 s, Real.exp (-cost (fun i => π s i ^^ s i))) =
      Real.exp ((coinCost p - centeringDrift p) * n) * ∑ s, signMass p s * Real.exp (-r s) := by
  intro cost
  rw [expect_predictableFlip hπ (fun s => Real.exp (-cost s)),
    expect_exp_neg_eq_biased hp hp']
  simp [cost]

end

end Cslib.Probability.InteractiveTesting
