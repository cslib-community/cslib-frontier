/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parameters for comparison simulation under a promise

At comparison depth `c`, the family of tests has size at most `4 ^ (384 * c)`.
The following bounds control the accumulated error, the probability of hitting
a rectangle, and the number of bits needed to select an assignment.
-/

public section

namespace Cslib.Communication.Lifting

private theorem test_count_le {c m : ℕ} (hm : m ≤ 4 ^ (384 * c)) :
    (m : ℝ) ≤ 2 ^ (768 * c) := by
  have h : (m : ℝ) ≤ 4 ^ (384 * c) := by exact_mod_cast hm
  rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Nat.mul_assoc] at h

private theorem private_fraction_sq (c : ℕ) :
    ((2 : ℝ) ^ (778 * c))⁻¹ ≤ ((31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c) ^ 2 := by
  rw [show 778 * c = (384 * c + 5 * c) * 2 by omega, pow_mul, ← inv_pow, pow_add,
    mul_inv, ← inv_pow, pow_mul (2 : ℝ) 5 c, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- The contribution of the small influences uses at most the squared private fraction. -/
theorem promise_seed_budget {c m : ℕ} (hc : 1 ≤ c) (hm : m ≤ 4 ^ (384 * c)) :
    4 * (2 : ℝ) ^ (3000 * c) * (m : ℝ) * 16 *
        (((2 : ℝ) ^ (7000 * c))⁻¹ ^ 3) ^ (1 / 3 : ℝ) ≤
      ((31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c) ^ 2 := by
  have he : ∀ x : ℝ, 0 ≤ x → (x ^ 3) ^ (1 / 3 : ℝ) = x := by
    intro x hx
    simpa only [Nat.cast_ofNat, one_div] using Real.pow_rpow_inv_natCast hx (n := 3) (by decide)
  rw [he _ (by positivity)]
  refine le_trans ?_ (private_fraction_sq c)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (test_count_le hm) (by positivity)) (by norm_num))
    (by positivity)) ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
    ← pow_add, ← pow_add, ← pow_add, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The product reveal error fits within the product of the two fourth powers. -/
theorem promise_hit_budget {c : ℕ} (hc : 1 ≤ c) :
    (2 : ℝ) ^ 256 * (((31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c) ^ 2 /
        (2 : ℝ) ^ (3000 * c)) ≤
      ((31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 := by
  let u := (31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c
  calc
    _ = u ^ 2 * ((2 : ℝ) ^ 256 / 2 ^ (3000 * c)) := by
      rw [← mul_div_assoc, mul_comm _ (u ^ 2), mul_div_assoc]
    _ ≤ u ^ 2 * (((2 : ℝ) ^ (778 * c))⁻¹ * (((2 : ℝ) ^ c)⁻¹) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add, div_le_iff₀ (by positivity),
        inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ u ^ 2 * (u ^ 2 * (((2 : ℝ) ^ c)⁻¹) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (private_fraction_sq c) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- A selector among `4 * d + 1` choices costs at most `22000 * c` bits. -/
theorem promise_list_budget {c d m : ℕ} (hc : 1 ≤ c) (hm : m ≤ 4 ^ (384 * c))
    (hd : (d : ℝ) * (((2 : ℝ) ^ (7000 * c))⁻¹) ^ 3 ≤ 4 * (m : ℝ)) :
    Nat.clog 2 (d * 4 + 1) ≤ 22000 * c := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  change d * 4 < 2 ^ (22000 * c)
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hd
  have h : (d : ℝ) * 4 < 2 ^ (22000 * c) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd (by norm_num)) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (test_count_le hm) (by norm_num)) (by positivity))
      (by norm_num)) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast h

end Cslib.Communication.Lifting
