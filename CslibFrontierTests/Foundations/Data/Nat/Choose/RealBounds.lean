/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Nat.Choose.RealBounds

/-! # Unit tests for `Cslib.Choose.RealBounds`

Concrete numerical and boundary instantiations for all 14 public theorems in
`CslibFrontier.Foundations.Data.Nat.Choose.RealBounds`, together with standard-axiom guards.
-/

namespace CslibFrontierTests.Foundations.Data.Nat.Choose.RealBounds

open Finset Cslib.Choose.RealBounds

-- 1. `sum_choose_le_exp_mul_pow`: interior, `e = 0`, and `e > q` boundaries.
example : (∑ j ∈ range 3, (Nat.choose 5 j : ℝ)) ≤ Real.exp (5 / 2) * (2 : ℝ) ^ 2 :=
  sum_choose_le_exp_mul_pow 5 2 2 (by norm_num)

example : (∑ j ∈ range 1, (Nat.choose 4 j : ℝ)) ≤ Real.exp (4 / 1) * (1 : ℝ) ^ 0 :=
  sum_choose_le_exp_mul_pow 4 0 1 le_rfl

example : (∑ j ∈ range 6, (Nat.choose 2 j : ℝ)) ≤ Real.exp (2 / 3) * (3 : ℝ) ^ 5 :=
  sum_choose_le_exp_mul_pow 2 5 3 (by norm_num)

-- 2. `sum_choose_le_exp_one_mul_div_pow`: interior and `e = 0` boundary.
example : (∑ j ∈ range 3, (Nat.choose 6 j : ℝ)) ≤ (Real.exp 1 * 6 / 2) ^ 2 :=
  sum_choose_le_exp_one_mul_div_pow (q := 6) (e := 2) (by decide)

example : (∑ j ∈ range 1, (Nat.choose 0 j : ℝ)) ≤ (Real.exp 1 * 0 / 0) ^ 0 :=
  sum_choose_le_exp_one_mul_div_pow (q := 0) (e := 0) le_rfl

-- 3. `choose_le_exp_mul_div_pow`: interior, `k = 0`, and `k > n` boundaries.
example : (Nat.choose 6 2 : ℝ) ≤ (Real.exp 1 * (6 : ℝ) / (2 : ℝ)) ^ 2 :=
  choose_le_exp_mul_div_pow 6 2

example : (Nat.choose 5 0 : ℝ) ≤ (Real.exp 1 * (5 : ℝ) / (0 : ℝ)) ^ 0 :=
  choose_le_exp_mul_div_pow 5 0

example : (Nat.choose 3 5 : ℝ) ≤ (Real.exp 1 * (3 : ℝ) / (5 : ℝ)) ^ 5 :=
  choose_le_exp_mul_div_pow 3 5

-- 4. `sum_choose_le_two_pow_div_add_one`: concrete budget `C = 4, Γ = 4, M = 64, B = 1`.
example : ∑ j ∈ range (4 * 16 / 64 + 1), (4 * 16).choose j ≤ 2 ^ (16 / 1 + 1) :=
  sum_choose_le_two_pow_div_add_one (C := 4) (Γ := 4) (M := 64) (B := 1)
    le_rfl le_rfl (by decide) le_rfl (by decide) 16

example : ∑ j ∈ range (4 * 0 / 64 + 1), (4 * 0).choose j ≤ 2 ^ (0 / 1 + 1) :=
  sum_choose_le_two_pow_div_add_one (C := 4) (Γ := 4) (M := 64) (B := 1)
    le_rfl le_rfl (by decide) le_rfl (by decide) 0

-- 5 & 6. `le_mul_logb_of_two_pow_le_sum_choose_sq` and `mul_rpow_le_of_two_pow_le_sum_choose_sq`.
example : (6 : ℝ) / 2 ≤ 2 * Real.logb 2 (Real.exp 1 * 5 / 2) :=
  le_mul_logb_of_two_pow_le_sum_choose_sq (m := 6) (q := 5) (e := 2) (by decide) (by decide)

example : (0 : ℝ) / 2 ≤ 0 * Real.logb 2 (Real.exp 1 * 3 / 0) := by
  have h := le_mul_logb_of_two_pow_le_sum_choose_sq (m := 0) (q := 3) (e := 0)
    (by decide) (by decide)
  simp only [Nat.cast_zero] at h
  exact h

example : (2 : ℝ) / Real.exp 1 * (2 : ℝ) ^ ((6 : ℝ) / (2 * 2)) ≤ 5 :=
  mul_rpow_le_of_two_pow_le_sum_choose_sq (m := 6) (q := 5) (e := 2) (by decide) (by decide)

example : (0 : ℝ) / Real.exp 1 * (2 : ℝ) ^ ((0 : ℝ) / (2 * 0)) ≤ 3 := by
  have h := mul_rpow_le_of_two_pow_le_sum_choose_sq (m := 0) (q := 3) (e := 0)
    (by decide) (by decide)
  simp only [Nat.cast_zero] at h
  exact h

-- 7, 8, 9. Two-sided power and base-2 logarithmic bounds on `Nat.choose`.
example : ((6 : ℝ) / (2 : ℝ)) ^ 2 ≤ (Nat.choose 6 2 : ℝ) :=
  div_pow_le_choose (N := 6) (k := 2) (by decide)

example : ((5 : ℝ) / (0 : ℝ)) ^ 0 ≤ (Nat.choose 5 0 : ℝ) :=
  div_pow_le_choose (N := 5) (k := 0) (by decide)

example : (2 : ℝ) * Real.logb 2 ((6 : ℝ) / (2 : ℝ)) ≤ Real.logb 2 (Nat.choose 6 2) :=
  mul_logb_div_le_logb_choose (N := 6) (k := 2) (by decide) (by decide)

example : Real.logb 2 (Nat.choose 6 2) ≤ (2 : ℝ) * Real.logb 2 (Real.exp 1 * (6 : ℝ) / (2 : ℝ)) :=
  logb_choose_le_mul_logb_exp_mul_div (N := 6) (k := 2) (by decide)

example :
    Real.logb 2 (Nat.choose 5 0) ≤ (0 : ℝ) * Real.logb 2 (Real.exp 1 * (5 : ℝ) / (0 : ℝ)) := by
  have h := logb_choose_le_mul_logb_exp_mul_div (N := 5) (k := 0) (by decide)
  simp only [Nat.cast_zero] at h
  exact h

-- 10 & 11. `logb_add_choose_le` and `log_add_choose_le_two_mul_sqrt`.
example : Real.logb 2 ((6 + 2).choose 2) ≤
    3 * (2 : ℝ) + (2 : ℝ) * Real.logb 2 ((6 : ℝ) / (2 : ℝ)) :=
  logb_add_choose_le (n := 6) (m := 2) (by decide) (by decide)

example : Real.log ((4 + 3).choose 3) ≤ 2 * √((4 : ℝ) * (3 : ℝ)) :=
  log_add_choose_le_two_mul_sqrt 4 3

example : Real.log ((0 + 5).choose 5) ≤ 2 * √((0 : ℝ) * (5 : ℝ)) := by
  have h := log_add_choose_le_two_mul_sqrt 0 5
  simp only [Nat.cast_zero] at h
  exact h

-- 12 & 13. Shrinking ground set / subset size bounds.
example : Real.logb 2 (Nat.choose 10 3) - Real.logb 2 ((10 - 2).choose 3) ≤ (3 : ℝ) :=
  logb_choose_sub_logb_choose_sub_le (U := 10) (d := 2) (k := 3) (by decide) (by decide)

example : Real.logb 2 (Nat.choose 12 4) - Real.logb 2 ((12 - 3 * 2).choose (4 - 2)) ≤
    (2 : ℝ) * Real.logb 2 ((12 : ℝ) / (4 : ℝ)) + 5 * (2 : ℝ) :=
  logb_choose_sub_logb_sub_three_mul_choose_sub_le (U := 12) (n := 4) (m := 2)
    (by decide) (by decide) (by decide)

-- 14. `exists_one_le_and_mul_pow_le_pow`: positive and nonpositive `C`.
example : ∃ α : ℕ, 1 ≤ α ∧ (10 : ℝ) * (α : ℝ) ^ 3 ≤ (2 : ℝ) ^ α :=
  exists_one_le_and_mul_pow_le_pow 10 3 (by norm_num)

example : ∃ α : ℕ, 1 ≤ α ∧ (-5 : ℝ) * (α : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ α :=
  exists_one_le_and_mul_pow_le_pow (-5) 2 (by norm_num)

/-! ### Standard-axiom guards -/

/--
info: 'Cslib.Choose.RealBounds.sum_choose_le_exp_mul_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_le_exp_mul_pow

/--
info: 'Cslib.Choose.RealBounds.sum_choose_le_exp_one_mul_div_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_le_exp_one_mul_div_pow

/--
info: 'Cslib.Choose.RealBounds.choose_le_exp_mul_div_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms choose_le_exp_mul_div_pow

/--
info: 'Cslib.Choose.RealBounds.sum_choose_le_two_pow_div_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_le_two_pow_div_add_one

/--
info: 'Cslib.Choose.RealBounds.le_mul_logb_of_two_pow_le_sum_choose_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_mul_logb_of_two_pow_le_sum_choose_sq

/--
info: 'Cslib.Choose.RealBounds.mul_rpow_le_of_two_pow_le_sum_choose_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_rpow_le_of_two_pow_le_sum_choose_sq

/--
info: 'Cslib.Choose.RealBounds.div_pow_le_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_pow_le_choose

/--
info: 'Cslib.Choose.RealBounds.mul_logb_div_le_logb_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_logb_div_le_logb_choose

/--
info: 'Cslib.Choose.RealBounds.logb_choose_le_mul_logb_exp_mul_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logb_choose_le_mul_logb_exp_mul_div

/--
info: 'Cslib.Choose.RealBounds.logb_add_choose_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logb_add_choose_le

/--
info: 'Cslib.Choose.RealBounds.log_add_choose_le_two_mul_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms log_add_choose_le_two_mul_sqrt

/--
info: 'Cslib.Choose.RealBounds.logb_choose_sub_logb_choose_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logb_choose_sub_logb_choose_sub_le

/--
info: 'Cslib.Choose.RealBounds.logb_choose_sub_logb_sub_three_mul_choose_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logb_choose_sub_logb_sub_three_mul_choose_sub_le

/--
info: 'Cslib.Choose.RealBounds.exists_one_le_and_mul_pow_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_one_le_and_mul_pow_le_pow

end CslibFrontierTests.Foundations.Data.Nat.Choose.RealBounds
