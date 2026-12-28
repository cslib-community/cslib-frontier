/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
import CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Majority coefficients and the small-noise bound for linear thresholds

The largest Fourier coefficient of odd majority is a singleton coefficient. Its square is
the level-one weight divided by the dimension, giving the asymptotic by Wallis's product.

The same central binomial coefficients control total influence of unate functions and the
Peres bound for linear threshold functions. Keeping track of the two roundings gives an
explicit error of order `δ √δ` in the small-noise regime, uniformly in the dimension.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Remark 5.36 and Exercise 5.21][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Asymptotics Filter Finset Real Topology
open scoped BigOperators

/-- The largest Fourier coefficient of majority satisfies `Maĵₙ({i}) ∼ √(2/π) / √n` along
odd dimensions `n = 2m + 1` [O'Donnell, Exercise 5.21][ODonnell2014]. -/
theorem fourierCoeff_signVal_majority_singleton_isEquivalent (i : ∀ m : ℕ, Fin (2 * m + 1)) :
    (fun m : ℕ => fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) {i m}) ~[atTop]
      fun m : ℕ => √(2 / π) / √((2 * m + 1 : ℕ) : ℝ) := by
  have hlim : Tendsto (fun m : ℕ =>
      levelWeight 1 (fun x => signVal (majority (2 * m + 1) x))) atTop (𝓝 (2 / π)) := by
    simpa using tendsto_levelWeight_signVal_majority 0
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun m => by positivity)]
  have h := hlim.sqrt.div_const √(2 / π)
  rw [div_self (by positivity : √(2 / π) ≠ 0)] at h
  refine h.congr fun m => ?_
  simp only [Pi.div_apply, levelWeight_one, fourierCoeff_signVal_majority_singleton,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity), div_div_eq_mul_div, mul_comm]

private theorem one_le_mul_sq_of_sub_le {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 1 - t ≤ x) : 1 ≤ x * (1 + t) ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  nlinarith [sq_nonneg t]

/-- The original floor bound lies within `δ √δ` of `√δ` for every `0 < δ ≤ 1/2`
[O'Donnell, Remark 5.36][ODonnell2014]. -/
theorem inv_sqrt_floor_inv_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    √δ ≤ 1 / √(⌊δ⁻¹⌋₊ : ℝ) ∧ 1 / √(⌊δ⁻¹⌋₊ : ℝ) ≤ √δ * (1 + δ) := by
  have hle := Nat.floor_le (inv_nonneg.mpr hδ.le)
  have hlt := Nat.lt_floor_add_one δ⁻¹
  have hl : 1 - δ ≤ δ * ⌊δ⁻¹⌋₊ := by
    linarith [(inv_lt_iff_one_lt_mul₀ hδ).mp hlt]
  have hp : 0 < (⌊δ⁻¹⌋₊ : ℝ) := pos_of_mul_pos_right (by linarith : 0 < δ * ⌊δ⁻¹⌋₊) hδ.le
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · rw [← sqrt_mul hδ.le, sqrt_le_one]
    exact (mul_le_mul_of_nonneg_left hle hδ.le).trans_eq (mul_inv_cancel₀ hδ.ne')
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_pow, mul_pow, mul_pow, sq_sqrt hδ.le, sq_sqrt hp.le]
    linarith [one_le_mul_sq_of_sub_le hδ.le hδ' hl]

-- Rounding the number of blocks down and then taking half loses less than two blocks.
private theorem centralBinom_le_of_block_size {k : ℕ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hk : 1 - t ≤ 2 * δ * k) :
    ((2 * k).choose k : ℝ) / 4 ^ k ≤ √(2 / π) * √δ * (1 + t) := by
  have hk' : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.cast_zero, mul_zero] at hk
    linarith
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose]
  refine le_of_sq_le_sq ((sq_centralBinom_div_four_pow_le hk').trans ?_) (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hδ.le]
  field_simp
  linarith [one_le_mul_sq_of_sub_le ht ht' hk]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}

/-- A unate function on `m ≥ 2` bits has total influence at most `√(2/π) √m (1 + 1/m)`
[O'Donnell, Remark 5.36][ODonnell2014]. -/
theorem IsUnate.totalInfluence_le_sqrt_two_div_pi_mul (hf : IsUnate f)
    (hm : 2 ≤ Fintype.card ι) :
    totalInfluence (fun x => signVal (f x)) ≤
      √(2 / π) * √(Fintype.card ι : ℝ) * (1 + (Fintype.card ι : ℝ)⁻¹) := by
  let m := Fintype.card ι
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have h : 1 - (m : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ * (m / 2 : ℕ) := by
    have hcast : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
    field_simp
    linarith
  refine hf.totalInfluence_le_card_mul_centralBinom.trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (centralBinom_le_of_block_size (inv_pos.mpr hp)
    (inv_nonneg.mpr hp.le) (by rw [one_div]; exact inv_anti₀ two_pos hm') h) hp.le).trans_eq ?_
  rw [sqrt_inv, ← mul_assoc, ← mul_assoc, mul_comm (m : ℝ),
    mul_assoc _ (m : ℝ) (√(m : ℝ))⁻¹, ← div_eq_mul_inv, div_sqrt]

/-- The small-noise refinement of the Peres bound, with absolute error at most
`2 √(2/π) δ √δ` in the upper bound [O'Donnell, Remark 5.36][ODonnell2014]. -/
theorem IsPTF.noiseSensitivity_le_sqrt_two_div_pi_mul (hf : IsPTF 1 f)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    noiseSensitivity δ f ≤ √(2 / π) * √δ * (1 + 2 * δ) := by
  refine (hf.noiseSensitivity_le_centralBinom_floor hδ (by linarith)).trans ?_
  refine centralBinom_le_of_block_size hδ (by positivity) (by linarith) ?_
  have hj : (⌊δ⁻¹⌋₊ : ℝ) ≤ 2 * ((⌊δ⁻¹⌋₊ / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : ⌊δ⁻¹⌋₊ ≤ 2 * (⌊δ⁻¹⌋₊ / 2) + 1)
  have hlt : δ⁻¹ < 2 * ((⌊δ⁻¹⌋₊ / 2 : ℕ) : ℝ) + 2 := by
    linarith [Nat.lt_floor_add_one δ⁻¹]
  linarith [(inv_lt_iff_one_lt_mul₀ hδ).mp hlt]

end Cslib.BitString
