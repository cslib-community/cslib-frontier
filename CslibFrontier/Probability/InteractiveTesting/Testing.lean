/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite testing with a moment budget

A randomized test assigns an acceptance weight to each observation. The real and
ideal rows can be unnormalized, for instance after restricting to part of a tree.
The proof prices ideal acceptance at an arbitrary exponential scale and uses Young's
inequality on the common support. The choice of scale balances the two budgets.

## Main results

* `weighted_test_le` uses only the moment on accepted mass and accounts explicitly
  for points outside the ideal support.
* `acceptance_le_exp_of_moment` gives the finite strong converse upper bound at a
  fixed order greater than one, assuming the moment and ideal acceptance bounds.

## References

Original finite-array formulation for interactive testing. For a probability measure
and an event, the related probability preservation theorem is
`Cslib.Probability.toReal_toOuterMeasure_le_exp_renyiDiv_mul`.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset
open scoped NNReal

private theorem young_cost {α p q : ℝ} (hα : 1 < α) (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    α * p ≤ Real.exp ((1 - α) * s) * (p ^ α * q ^ (1 - α)) +
      (α - 1) * Real.exp s * q := by
  let z := Real.log p - Real.log q - s
  have he (w : ℝ) : p * Real.exp w = Real.exp (Real.log p + w) := by
    rw [Real.exp_add, Real.exp_log hp]
  have left : Real.exp ((1 - α) * s) * (p ^ α * q ^ (1 - α)) =
      p * Real.exp ((α - 1) * z) := by
    rw [he, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold z
    ring
  have right : Real.exp s * q = p * Real.exp (-z) := by
    have hlog : Real.log p + -z = s + Real.log q := by
      unfold z
      ring
    rw [he, hlog, Real.exp_add, Real.exp_log hq]
  have bound : α ≤ Real.exp ((α - 1) * z) + (α - 1) * Real.exp (-z) := by
    linarith only [Real.add_one_le_exp ((α - 1) * z),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (sub_nonneg.mpr hα.le)]
  rw [left, mul_assoc (α - 1), right]
  linarith only [mul_le_mul_of_nonneg_left bound hp.le]

variable {X : Type*} [Fintype X] {α : ℝ}

/-- For any log scale `s`, bound the accepted real mass on the ideal support by
a weighted moment and the ideal accepted mass. The weights need only be nonnegative.
The omitted real mass at `Q x = 0` must be counted separately. -/
theorem weighted_test_le (hα : 1 < α) (P Q : X → ℝ≥0) (φ : X → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) (s : ℝ) :
    α * (∑ x, if Q x = 0 then 0 else φ x * (P x : ℝ)) ≤
      Real.exp ((1 - α) * s) * (∑ x, φ x * ((P x : ℝ) ^ α * (Q x : ℝ) ^ (1 - α))) +
        (α - 1) * Real.exp s * ∑ x, φ x * (Q x : ℝ) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx := hφ x
  have ha := sub_pos.mpr hα
  by_cases hq : Q x = 0
  · rw [ite_eq_left hq, mul_zero]
    positivity
  rw [ite_eq_right hq]
  by_cases hp : P x = 0
  · rw [hp, NNReal.coe_zero, mul_zero, mul_zero]
    positivity
  have h := young_cost hα (NNReal.coe_pos.mpr (pos_of_ne_zero hp))
    (NNReal.coe_pos.mpr (pos_of_ne_zero hq)) s
  linarith only [mul_le_mul_of_nonneg_left h hx]

/-- If the order-`α` moment grows at most as `exp ((α - 1) n d)` and ideal acceptance
is at most `exp (-n r)`, the real acceptance probability decays exponentially for
`r > d`. The support condition excludes acceptance of positive real mass at an
ideal zero. No independence of observations or normalization of the rows is needed. -/
theorem acceptance_le_exp_of_moment (hα : 1 < α) (n : ℕ) (r d : ℝ)
    (P Q : X → ℝ≥0) (φ : X → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : ∀ x, Q x = 0 → φ x * (P x : ℝ) = 0)
    (hmom : (∑ x, (P x : ℝ) ^ α * (Q x : ℝ) ^ (1 - α)) ≤
      Real.exp ((α - 1) * n * d))
    (hbudget : (∑ x, φ x * (Q x : ℝ)) ≤ Real.exp (-(n : ℝ) * r)) :
    (∑ x, φ x * (P x : ℝ)) ≤ Real.exp (-(n : ℝ) * (1 - 1 / α) * (r - d)) := by
  have ha : 0 < α := zero_lt_one.trans hα
  let s := (n : ℝ) * ((1 - 1 / α) * d + r / α)
  let e := -(n : ℝ) * (1 - 1 / α) * (r - d)
  have scale₁ : (1 - α) * s + (α - 1) * n * d = e := by
    unfold s e
    field_simp
    ring
  have scale₂ : s + -(n : ℝ) * r = e := by
    unfold s e
    ring
  have full (x : X) : (if Q x = 0 then 0 else φ x * (P x : ℝ)) = φ x * (P x : ℝ) := by
    by_cases hq : Q x = 0
    · exact (ite_eq_left hq).trans (hsupp x hq).symm
    · exact ite_eq_right hq
  have bound := weighted_test_le hα P Q φ (fun x => (hφ x).1) s
  simp only [full] at bound
  have hm : (∑ x, φ x * ((P x : ℝ) ^ α * (Q x : ℝ) ^ (1 - α))) ≤
      Real.exp ((α - 1) * n * d) :=
    (sum_le_sum fun x _ => mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg (P x).coe_nonneg α)
        (Real.rpow_nonneg (Q x).coe_nonneg (1 - α))) (hφ x).2).trans hmom
  apply (mul_le_mul_iff_right₀ ha).mp
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hbudget
      (mul_nonneg (sub_nonneg.mpr hα.le) (Real.exp_pos _).le))).trans ?_)
  rw [← Real.exp_add, scale₁, mul_assoc (α - 1), ← Real.exp_add, scale₂]
  change Real.exp e + (α - 1) * Real.exp e ≤ α * Real.exp e
  linarith

-- A randomized test with an impossible reply, ideal budget 1/4 and bound 1/2.
private example :
    let P := fun b : Bool => if b then (1 : ℝ≥0) else 0
    (∑ b, (1 / 4 : ℝ) * (P b : ℝ)) ≤ 1 / 2 := by
  intro P
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have hbudget : (∑ b, (1 / 4 : ℝ) * (P b : ℝ)) ≤ Real.exp (-(↑(2 : ℕ) : ℝ) * Real.log 2) := by
    have he : -(↑(2 : ℕ) : ℝ) * Real.log 2 = -(Real.log 2 + Real.log 2) := by
      push_cast
      ring
    rw [he, Real.exp_neg, Real.exp_add, Real.exp_log h₂]
    norm_num [P]
  have h := acceptance_le_exp_of_moment (by norm_num : (1 : ℝ) < 2) 2 (Real.log 2) 0
    P P (fun _ => 1 / 4) (by norm_num [Set.mem_Icc])
    (by simp) (by norm_num [P]) hbudget
  norm_num [Real.exp_neg, Real.exp_log h₂] at h ⊢
  exact h

end Cslib.Probability.InteractiveTesting
