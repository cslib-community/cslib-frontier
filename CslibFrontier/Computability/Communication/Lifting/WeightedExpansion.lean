/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Weighted expansion of parity characters in Boolean monomials

Converting a parity expansion to a multilinear polynomial on zero-one inputs sends
each sign to `1 - 2 * x`. At radius `r ≥ 0` the absolute weights of the monomials
contributed by a single parity on `S` sum to `(1 + 2 * r) ^ S.card`. Applying this
to the Fourier expansion of a weighted pair of inputs gives a polynomial for the
mass assigned to each output of a gadget.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Fourier inversion on the cube projects the weighted pairs onto a single gadget fiber.
The normalization factor is the number of possible bit strings. -/
theorem sum_expect_mul_chi {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (b : Y → ℝ) (g : X → Y → ι → Bool) (z : ι → Bool) :
    (∑ S, (𝔼 x, 𝔼 y, f x * b y * chi ℝ S (g x y)) * chi ℝ S z) =
      𝔼 x, 𝔼 y, if g x y = z then 2 ^ Fintype.card ι * f x * b y else 0 := by
  simp only [expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero]
  rw [← mul_assoc, mul_comm (f x * b y)]

/-- Convert a character expansion into squarefree coefficients. The triangle inequality
on each coefficient bounds the weighted norm at every nonnegative radius. -/
theorem exists_weighted_expansion [DecidableEq ι] (c : Finset ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : Finset ι → ℝ, (∀ z : ι → Bool, evalMultilinear d z = ∑ S, c S * chi ℝ S z) ∧
      ∑ S, |d S| * r ^ #S ≤ ∑ S, |c S| * (1 + 2 * r) ^ #S := by
  let D (S T : Finset ι) := if T ∈ S.powerset then c S * (-2) ^ #T else 0
  refine ⟨fun T => ∑ S, D S T, ?_, ?_⟩
  · intro z
    simp only [evalMultilinear, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    simp only [D, ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_assoc, ← mul_sum]
    have h (i : ι) : signVal (z i) = 1 + (-2) * (if z i then 1 else 0) := by
      cases z i <;> norm_num
    rw [chi_eq_prod_signVal, prod_congr rfl fun i _ => h i, prod_one_add]
    simp only [prod_mul_distrib, prod_const]
  · calc
      _ ≤ ∑ T, (∑ S, |D S T|) * r ^ #T :=
        sum_le_sum fun T _ =>
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hr _)
      _ = _ := by
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        simp only [D, apply_ite abs, abs_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter,
          abs_mul, abs_pow, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc,
          ← mul_pow, ← mul_sum]
        rw [← prod_const, prod_one_add]
        simp only [prod_const]

end Cslib.Communication.Lifting
