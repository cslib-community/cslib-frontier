/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Digit sums over a prime base

## Main results

* `Nat.Prime.sum_digits_sum_le` bounds the digit sum of a sum by the sum of the
  individual digit sums.
* `Nat.sum_digits_mul_pow` removes trailing zero digits.
-/

public section

namespace Nat

open Finset

variable {p : ℕ}

/-- Multiplying by a power of the base does not affect the digit sum. -/
theorem sum_digits_mul_pow (hp : 1 < p) (x j : ℕ) :
    (digits p (x * p ^ j)).sum = (digits p x).sum := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [mul_comm, digits_base_pow_mul hp (pos_of_ne_zero hx)]
  simp

/-- Carrying in a sum can only decrease the digit sum. In prime base this follows from
Legendre's formula, since the product of the factorials divides the factorial of the sum. -/
theorem Prime.sum_digits_sum_le {ι : Type*} (hp : p.Prime) (S : Finset ι) (f : ι → ℕ) :
    (digits p (∑ i ∈ S, f i)).sum ≤ ∑ i ∈ S, (digits p (f i)).sum := by
  have hd := prod_factorial_dvd_factorial_sum S f
  have hv := (factorization_le_iff_dvd (prod_factorial_pos S f).ne'
    (factorial_ne_zero _)).mpr hd p
  rw [factorization_prod_apply (g := fun i => (f i).factorial)
    (fun _ _ => factorial_ne_zero _)] at hv
  have he (i : ι) :
      (p - 1) * (f i).factorial.factorization p + (digits p (f i)).sum = f i := by
    rw [sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (digit_sum_le p _)]
  have hs : (∑ i ∈ S, ((p - 1) * (f i).factorial.factorization p + (digits p (f i)).sum)) =
      ∑ i ∈ S, f i := sum_congr rfl fun i _ => he i
  rw [sum_add_distrib, ← mul_sum] at hs
  have hle := Nat.mul_le_mul_left (p - 1) hv
  rw [sub_one_mul_factorization_factorial hp] at hle
  have := digit_sum_le p (∑ i ∈ S, f i)
  omega

end Nat
