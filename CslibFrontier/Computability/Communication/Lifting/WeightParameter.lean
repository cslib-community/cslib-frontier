/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# A uniform parameter for weighted indexing

At address length `k ≥ 4`, the square of the weight after character expansion is at most
a fixed exponentially small fraction of the number of other addresses. After squaring
the desired inequality the numerator is at most `(7/2)^k`, whereas the denominator is
at least `(15/4)^k`.
-/

public section

namespace Cslib.Communication.Lifting

/-- A uniform noise parameter strictly below one for all address lengths at least four. -/
theorem weighted_index_parameters :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ, 4 ≤ k →
      (1 + 2 * (5 / 4 : ℝ) ^ ((k : ℝ) / 4)) ^ 2 / ((2 : ℝ) ^ k - 1) ≤ θ ^ (2 * k) := by
  refine ⟨99 / 100, by norm_num, ?_⟩
  intro k hk
  let r := (5 / 4 : ℝ) ^ ((k : ℝ) / 4)
  have hr : 5 / 4 ≤ r := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hr4 : r ^ 4 = (5 / 4 : ℝ) ^ k := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hn : (1 + 2 * r) ^ 4 ≤ (7 / 2 : ℝ) ^ k := by
    calc
      _ ≤ (14 / 5 * r) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (14 / 5) ^ 4 * (5 / 4 : ℝ) ^ k := by rw [mul_pow, hr4]
      _ ≤ (14 / 5) ^ k * (5 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have h2 : 16 ≤ (2 : ℝ) ^ k :=
    (show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hd : (15 / 4 : ℝ) ^ k ≤ (2 ^ k - 1 : ℝ) ^ 2 := by
    calc
      _ = (15 / 16) ^ k * ((2 : ℝ) ^ k) ^ 2 := by
        rw [pow_right_comm (2 : ℝ), ← mul_pow]
        norm_num
      _ ≤ (15 / 16) ^ 2 * ((2 : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      _ = (15 / 16 * (2 : ℝ) ^ k) ^ 2 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hpos : 0 < (2 : ℝ) ^ k - 1 := by linarith
  refine (div_le_iff₀ hpos).mpr (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * k * 2 = 4 * k by omega,
    pow_mul (99 / 100 : ℝ)]
  exact hn.trans ((pow_le_pow_left₀ (by norm_num)
    (show (7 / 2 : ℝ) ≤ (99 / 100) ^ 4 * (15 / 4) by norm_num) k).trans
      ((mul_pow ..).le.trans (mul_le_mul_of_nonneg_left hd (by positivity))))

end Cslib.Communication.Lifting
