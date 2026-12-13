/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Expect.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Variance and covariance of uniform averages

Over a finite type, the covariance `𝔼 (f - 𝔼 f) (g - 𝔼 g)` of two real functions under the
uniform distribution is `𝔼 f g - 𝔼 f 𝔼 g` (`Fintype.expect_sub_expect_mul_sub_expect`), and so the
variance `𝔼 (f - 𝔼 f) ^ 2` is `𝔼 f ^ 2 - (𝔼 f) ^ 2` (`Fintype.expect_sub_expect_sq`)
[O'Donnell, Propositions 1.13 and 1.16][ODonnell2014]. Like the rest of the library, these write
the variance and covariance inline rather than through a named definition.

## Main results

* `Fintype.expect_sub_expect_mul_sub_expect`: the covariance is `𝔼 f g - 𝔼 f 𝔼 g`.
* `Fintype.expect_sub_expect_sq`: the variance is `𝔼 f ^ 2 - (𝔼 f) ^ 2`.
* `Fintype.expect_expect_sq_sub_eq`: the mean squared difference of two independent uniform
  samples is twice the variance.
* `Fintype.sum_boole_mem_sub_card_div_card`, `Fintype.sum_sq_boole_mem_sub_card_div_card`,
  `Fintype.sum_sq_boole_mem_sub_card_div_card_le`: sum, exact squared `ℓ²` norm, and `|α| / 4`
  upper bound for centered subset indicators `1_S - |S| / |α|`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Fintype

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- **The covariance of uniform averages** is the average of the product minus the product of the
averages [O'Donnell, Proposition 1.16][ODonnell2014]. -/
theorem expect_sub_expect_mul_sub_expect (f g : α → ℝ) :
    𝔼 x, (f x - 𝔼 y, f y) * (g x - 𝔼 y, g y) = 𝔼 x, f x * g x - (𝔼 x, f x) * 𝔼 x, g x := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · simp only [sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect,
      Fintype.expect_const]
    ring

/-- **The variance of a uniform average** is the average of the square minus the square of the
average [O'Donnell, Proposition 1.13][ODonnell2014]. -/
theorem expect_sub_expect_sq (f : α → ℝ) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 = 𝔼 x, f x ^ 2 - (𝔼 x, f x) ^ 2 := by
  simpa only [sq] using expect_sub_expect_mul_sub_expect f f

/-- The mean squared difference of two independent uniform samples is twice the variance. -/
theorem expect_expect_sq_sub_eq (f : α → ℝ) :
    (𝔼 x, 𝔼 y, (f x - f y) ^ 2) = 2 * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · rw [expect_sub_expect_sq]
    simp only [sub_sq', expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, ← expect_mul]
    ring

/-- The centered indicator `1_S - |S| / |α|` of a subset `S : Finset α` sums to zero. -/
theorem sum_boole_mem_sub_card_div_card [DecidableEq α] [Nonempty α] (S : Finset α) :
    ∑ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / Fintype.card α) = 0 := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sum_sub_distrib, sum_boole, Finset.filter_univ_mem, sum_const, card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hne, sub_self]

/-- The centered indicator `1_S - |S| / |α|` has squared `ℓ²` norm `|S| - |S|² / |α|`. -/
theorem sum_sq_boole_mem_sub_card_div_card [DecidableEq α] [Nonempty α] (S : Finset α) :
    ∑ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / Fintype.card α) ^ 2 =
      (#S : ℝ) - (#S : ℝ) ^ 2 / Fintype.card α := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : (𝔼 y : α, if y ∈ S then (1 : ℝ) else 0) = (#S : ℝ) / Fintype.card α := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Finset.filter_univ_mem]
  have hsq : (𝔼 x : α, (if x ∈ S then (1 : ℝ) else 0) ^ 2) = (#S : ℝ) / Fintype.card α := by
    simp_rw [ite_pow, one_pow, zero_pow two_ne_zero]
    exact havg
  have hvar := expect_sub_expect_sq (fun x : α => if x ∈ S then (1 : ℝ) else 0)
  rw [havg, hsq, Fintype.expect_eq_sum_div_card, div_eq_iff hne] at hvar
  rw [hvar, sub_mul, div_pow, div_mul_cancel₀ _ hne, sq (Fintype.card α : ℝ), ← div_div,
    div_mul_cancel₀ _ hne]

/-- The centered indicator `1_S - |S| / |α|` has squared `ℓ²` norm at most `|α| / 4`. -/
theorem sum_sq_boole_mem_sub_card_div_card_le [DecidableEq α] [Nonempty α] (S : Finset α) :
    ∑ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / Fintype.card α) ^ 2 ≤
      (Fintype.card α : ℝ) / 4 := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_sq_boole_mem_sub_card_div_card S]
  refine sub_nonneg.mp ?_
  have hid : (Fintype.card α : ℝ) / 4 - ((#S : ℝ) - (#S : ℝ) ^ 2 / Fintype.card α) =
      ((#S : ℝ) - (Fintype.card α : ℝ) / 2) ^ 2 / Fintype.card α := by
    rw [eq_div_iff hpos.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [hid]
  exact div_nonneg (sq_nonneg _) hpos.le

end Fintype
