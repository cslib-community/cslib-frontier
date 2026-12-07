/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Threshold signs determined by finite moments

A nowhere-zero real function `p` exposes its sign pattern among all Boolean functions on a
finite domain: the sign pattern is the unique maximizer of correlation with `p`. Consequently,
a Boolean pattern represented by the sign of a degree-`d` univariate polynomial is determined,
among all Boolean patterns on the same sample points, by its moments of orders `0` through `d`.
The competing pattern need not itself have a polynomial threshold representation.

This is the finite-domain correlation argument behind Chow's theorem, used in the Boolean-cube
setting in [O'Donnell, Theorems 5.1 and 5.8][ODonnell2014]. Here the sample domain and its real
coordinates are arbitrary; no injectivity or spacing assumption is needed. The strict sign
condition is essential: zeros of the representing function cannot determine the bits there.

## Main results

* `Cslib.BitString.eq_of_sum_signVal_mul_eq`: a strict sign pattern is determined by its maximal
  correlation with the representing function on an arbitrary finite domain.
* `Cslib.BitString.eq_of_moments_eq_of_sign`: a strict polynomial sign pattern of degree at most
  `d` is determined by the first `d + 1` moments of its `0`/`1` values.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Polynomial

variable {α : Type*}

/-- Where a Boolean sign times a real function is nonnegative, it equals the absolute value. -/
theorem signVal_mul_eq_abs {f : α → Bool} {p : α → ℝ}
    (hp : ∀ x, 0 ≤ signVal (f x) * p x) (x : α) : signVal (f x) * p x = |p x| := by
  rw [← abs_of_nonneg (hp x), abs_mul, abs_signVal, one_mul]

/-- A strict sign pattern uniquely maximizes correlation with its representing real function
on a finite domain. This is the finite-sum argument used in Chow's theorem. -/
theorem eq_of_sum_signVal_mul_eq [Fintype α] {f g : α → Bool} {p : α → ℝ}
    (hp : ∀ x, 0 < signVal (f x) * p x)
    (hfg : ∑ x, signVal (g x) * p x = ∑ x, signVal (f x) * p x) : g = f := by
  have hle (x : α) : signVal (g x) * p x ≤ signVal (f x) * p x := by
    rw [signVal_mul_eq_abs (fun x => (hp x).le)]
    exact signVal_mul_le_abs _ _
  funext x
  by_contra hx
  refine (sum_lt_sum (fun y _ => hle y) ⟨x, mem_univ x, ?_⟩).ne hfg
  simpa only [Bool.eq_not_of_ne hx, signVal_not, neg_mul] using neg_lt_self (hp x)

/-- A Boolean pattern represented by the strict sign of a degree-`d` polynomial is determined
among all Boolean patterns by its `0`/`1` moments of orders `0` through `d`. The sample points
may repeat, and the competing pattern `x` has no degree or sign-representation restriction. -/
theorem eq_of_moments_eq_of_sign [Fintype α] {d : ℕ}
    (x y : α → Bool) (t : α → ℝ) (p : ℝ[X]) (hdeg : p.natDegree ≤ d)
    (hp : ∀ i, 0 < signVal (y i) * p.eval (t i))
    (hmom : ∀ j ≤ d, ∑ i, bitVal ℝ (x i) * t i ^ j =
      ∑ i, bitVal ℝ (y i) * t i ^ j) : x = y := by
  apply eq_of_sum_signVal_mul_eq hp
  have heval : ∑ i, bitVal ℝ (x i) * p.eval (t i) =
      ∑ i, bitVal ℝ (y i) * p.eval (t i) := by
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), mul_sum]
    simp_rw [sum_comm (s := univ) (t := range (d + 1))]
    refine sum_congr rfl fun j hj => ?_
    have h := hmom j (Nat.le_of_lt_succ (mem_range.mp hj))
    calc
      ∑ i, bitVal ℝ (x i) * (p.coeff j * t i ^ j) =
          p.coeff j * ∑ i, bitVal ℝ (x i) * t i ^ j := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = p.coeff j * ∑ i, bitVal ℝ (y i) * t i ^ j := by rw [h]
      _ = ∑ i, bitVal ℝ (y i) * (p.coeff j * t i ^ j) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => (mul_left_comm _ _ _).symm
  simp_rw [signVal_eq_one_sub_two_mul_bitVal, sub_mul, one_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum]
  rw [heval]

end Cslib.BitString
