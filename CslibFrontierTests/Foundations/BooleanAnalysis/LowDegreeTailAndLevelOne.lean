/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tight Low-Degree Tail, Sharp `[-1, 1]` Level-1, and Non-Vacuity Threshold Tests

Client checks exercising every public theorem of
`CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne` on concrete finite Boolean
cube witnesses without `import all`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Direct Bonami–Markov tail and tight `(q - 1)` tail at `t = e ^ (1 / 2)` (strictly below the
`√(2 e)` threshold of `LowDegreeMoments`) on a dictator `x ↦ signVal (x 0)`. -/
example :
    (dens ({x : Fin 4 → Bool |
        Real.exp (1 / 2 : ℝ) * lpNorm 2 (fun y : Fin 4 → Bool => signVal (y 0)) ≤
          |signVal (x 0)|} : Finset (Fin 4 → Bool)) : ℝ) ≤
      (√((2 : ℝ) - 1) ^ 1 / Real.exp (1 / 2 : ℝ)) ^ (2 : ℝ) ∧
    (dens ({x : Fin 4 → Bool |
        Real.exp (1 / 2 : ℝ) * lpNorm 2 (fun y : Fin 4 → Bool => signVal (y 0)) ≤
          |signVal (x 0)|} : Finset (Fin 4 → Bool)) : ℝ) ≤
      Real.exp (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (2 * Real.exp 1) * Real.exp (1 / 2 : ℝ) ^ (2 / 1 : ℝ))) := by
  have hchi : (fun y : Fin 4 → Bool => signVal (y 0)) = chi ℝ ({0} : Finset (Fin 4)) :=
    funext fun y => (chi_singleton 0 y).symm
  have hdeg : (fun y : Fin 4 → Bool => signVal (y 0)) ∈ lowDegree ℝ (Fin 4) 1 := by
    rw [hchi]
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 4))
  have hpos : 0 < lpNorm 2 (fun y : Fin 4 → Bool => signVal (y 0)) := by
    rw [lpNorm_two]
    have hsq : ∀ y : Fin 4 → Bool, signVal (y 0) ^ 2 = 1 := fun y => by
      cases y 0 <;> norm_num [signVal]
    simp only [hsq, Fintype.expect_const, Real.sqrt_one, zero_lt_one]
  refine ⟨dens_le_rpow_of_lowDegree hdeg hpos le_rfl (Real.exp_pos _), ?_⟩
  simpa only [Nat.cast_one] using
    dens_le_exp_neg_half_mul_exp_neg_mul_rpow hdeg hpos (t := Real.exp (1 / 2 : ℝ)) (by simp)

/-- Bonami–Markov beats Chebyshev on `k = 2, t = √66` (`66 > e ^ 4`), while it cannot beat
Chebyshev at `k = 2, t = 7` (`7 < e ^ 2`). -/
example :
    (∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ 2 / √66) ^ q < (√66) ^ (-2 : ℝ)) ∧
    ¬ ∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ 2 / 7) ^ q < (7 : ℝ) ^ (-2 : ℝ) := by
  have he_lt := Real.exp_one_lt_d9
  have he_gt := Real.exp_one_gt_d9
  have he_pos := Real.exp_pos 1
  constructor
  · refine (exists_bonami_tail_lt_chebyshev_iff (k := 2) two_pos
      (Real.sqrt_pos.2 (by norm_num))).2 ?_
    have hpow : (√66 : ℝ) ^ (2 / (2 : ℕ) : ℝ) = √66 := by norm_num
    rw [hpow, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h66 : (8 : ℝ) < √66 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  · rw [exists_bonami_tail_lt_chebyshev_iff (k := 2) two_pos (by norm_num), not_lt]
    have hpow : (7 : ℝ) ^ (2 / (2 : ℕ) : ℝ) = 7 := by norm_num
    rw [hpow, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith

/-- Concrete `[-1, 1]` Small-Set Expansion, Level-`k`, `[0, 1]` Level-1, sharp `[-1, 1]` Level-1,
variance-guarded Level-1, and the `Fin 3 → Bool` refutation witness. -/
example :
    let f : (Fin 1 → Bool) → ℝ := fun x => (1 / 10 : ℝ) * signVal (x 0)
    noiseStability (1 / 2) f ≤ (𝔼 x, |f x|) ^ (2 / (1 + (1 / 2 : ℝ))) ∧
    ∑ S with #S ≤ 1, fourierCoeff f S ^ 2 ≤
      (2 * Real.exp 1 / 1 * Real.log (𝔼 x, |f x|)⁻¹) ^ 1 * (𝔼 x, |f x|) ^ 2 ∧
    levelWeight 1 (fun x : Fin 1 → Bool => if x 0 then (1 / 2 : ℝ) else 0) ≤
      2 * (𝔼 x : Fin 1 → Bool, if x 0 then (1 / 2 : ℝ) else 0) ^ 2 *
        Real.log (𝔼 x : Fin 1 → Bool, if x 0 then (1 / 2 : ℝ) else 0)⁻¹ ∧
    levelWeight 1 f ≤ 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) ∧
    levelWeight 1 f ≤
      min (𝔼 x, (f x - 𝔼 y, f y) ^ 2) (2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|)) ∧
    (𝔼 x, (f x - 𝔼 y, f y) ^ 2) < 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) := by
  intro f
  have hf : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    cases x 0 <;> norm_num [signVal]
  have habs : (𝔼 x, |f x|) = 1 / 10 := by
    have hpt : ∀ x : Fin 1 → Bool, |f x| = 1 / 10 := fun x => by
      dsimp only [f]
      cases x 0 <;> norm_num [signVal]
    simp_rw [hpt, Fintype.expect_const]
  have hlog10 : (1 : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹ := by
    rw [habs, show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]
    have he : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at h
    linarith
  have hmean : (𝔼 y, f y) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
    have hsum : (∑ y : Fin 1 → Bool, f y) = 0 := by
      have hu : (univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by decide
      rw [hu, sum_pair (fun h => Bool.false_ne_true (congrFun h 0))]
      norm_num [f, signVal]
    rw [hcard, hsum]
    norm_num
  have hvar : (𝔼 x, (f x - 𝔼 y, f y) ^ 2) = 1 / 100 := by
    rw [hmean]
    simp only [sub_zero, f, mul_pow]
    have hsq : ∀ x : Fin 1 → Bool, signVal (x 0) ^ 2 = 1 := fun x => by
      cases x 0 <;> norm_num [signVal]
    simp_rw [hsq, mul_one, Fintype.expect_const]
    norm_num
  refine ⟨noiseStability_le_expect_abs_rpow_of_abs_le_one (by norm_num) (by norm_num) hf,
    by simpa only [Nat.cast_one] using
      sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one one_pos hf
        (by simpa only [Nat.cast_one] using hlog10),
    levelWeight_one_le_of_mem_Icc (fun x => by split_ifs <;> norm_num)
      (fun x => by split_ifs <;> norm_num),
    levelWeight_one_le_two_mul_sq_mul_log_two_div hf,
    levelWeight_one_le_min_variance_and_imr14 hf, ?_⟩
  rw [hvar, habs, show (2 : ℝ) / (1 / 10 : ℝ) = 20 by norm_num]
  have hlog20 : 1 < Real.log 20 := by
    have he : Real.exp 1 < 20 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  nlinarith

/-- The `Fin 3 → Bool` refutation witness is directly usable as an opaque public theorem. -/
example :
    ∃ f : (Fin 3 → Bool) → ℝ, (∀ x, |f x| ≤ 1) ∧
      (𝔼 x, |f x|) = 1 / 4 ∧
      2 * (𝔼 x, |f x|) ^ 2 * Real.log (𝔼 x, |f x|)⁻¹ < levelWeight 1 f :=
  exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3

/-- Optimal-`ρ` Level-1 beats Parseval at `α = 1/8` (`1/8 < e ^ (-2)`), while `α = 79/4096`
(`k = 2`) is vacuous for every `ρ ∈ (0, 1]`. -/
example :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (1 / 8 : ℝ) ^ (2 / (1 + ρ)) / ρ ^ 1 < 1 / 8) ∧
    ¬ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (79 / 4096 : ℝ) ^ (2 / (1 + ρ)) / ρ ^ 2 < 79 / 4096 := by
  have he_lt := Real.exp_one_lt_d9
  have he_gt := Real.exp_one_gt_d9
  have he_pos := Real.exp_pos 1
  constructor
  · refine (exists_levelK_rpow_lt_self_iff (k := 1) one_pos (by norm_num) (by norm_num)).2 ?_
    rw [Nat.cast_one, mul_one, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  · rw [exists_levelK_rpow_lt_self_iff (k := 2) two_pos (by norm_num) (by norm_num), not_lt]
    rw [show -(2 * ((2 : ℕ) : ℝ)) = -4 by norm_num, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos 4), show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num,
      Real.exp_add, Real.exp_add]
    have h2 : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
