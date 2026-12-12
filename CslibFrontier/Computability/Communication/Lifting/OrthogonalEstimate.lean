/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A weighted estimate for orthogonal kernels

For each coordinate set, correlate a kernel against a rectangle with row weights `f` and
column weights `b`. Sign each kernel by its correlation before taking the weighted sum.
Cauchy–Schwarz in the column variable and orthogonality between distinct coordinate sets then
bound the square of the sum by a quadratic form in the row weights.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

/-- A bound on the weighted sum of absolute correlations. Kernels with distinct coordinate
sets must be orthogonal in the column variable even for different choices of rows. -/
theorem sq_weighted_sum_le_of_orthogonal {X Y ι : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (H : Finset ι → X → Y → ℝ) (K : Finset ι → X → X → ℝ)
    (h : ∀ S T x x', (𝔼 y, H S x y * H T x' y) = if S = T then K S x x' else 0)
    (f : X → ℝ) (b : Y → ℝ) (w : ℝ) :
    (∑ S : Finset ι, |𝔼 x, 𝔼 y, f x * b y * H S x y| * w ^ S.card) ^ 2 ≤
      (𝔼 y, b y ^ 2) * ∑ S : Finset ι, (w ^ 2) ^ S.card *
        (𝔼 x, 𝔼 x', f x * f x' * K S x x') := by
  let p (S : Finset ι) := 𝔼 x, 𝔼 y, f x * b y * H S x y
  let c (S : Finset ι) := if p S < 0 then -(w ^ S.card) else w ^ S.card
  let g (S : Finset ι) (y : Y) := 𝔼 x, f x * H S x y
  let u (y : Y) := ∑ S, c S * g S y
  have hc (S) : c S * c S = (w ^ 2) ^ S.card := by
    unfold c
    split <;> simp only [← sq, neg_sq, pow_right_comm w S.card 2]
  have hp (S) : (𝔼 y, b y * (c S * g S y)) = |p S| * w ^ S.card := by
    have hcorr : (𝔼 y, b y * (c S * g S y)) = c S * p S := by
      unfold p g
      rw [expect_comm (univ : Finset X), mul_expect]
      refine expect_congr rfl fun y _ => ?_
      rw [mul_left_comm, ← mul_assoc, mul_expect, mul_expect]
      exact expect_congr rfl fun x _ => by ac_rfl
    rw [hcorr, mul_comm]
    unfold c
    split
    · rename_i hneg
      rw [abs_of_neg hneg, mul_neg, neg_mul]
    · rename_i hpos
      rw [abs_of_nonneg (not_lt.mp hpos)]
  have hcross (S T) : (𝔼 y, c S * g S y * (c T * g T y)) =
      c S * c T * (if S = T then 𝔼 x, 𝔼 x', f x * f x' * K S x x' else 0) := by
    have hg : (𝔼 y, g S y * g T y) =
        𝔼 x, 𝔼 x', f x * f x' * (𝔼 y, H S x y * H T x' y) := by
      simp only [g, expect_mul_expect]
      rw [expect_comm]
      refine expect_congr rfl fun x _ => ?_
      rw [expect_comm]
      refine expect_congr rfl fun x' _ => ?_
      rw [mul_expect]
      exact expect_congr rfl fun y _ => mul_mul_mul_comm ..
    have he : (𝔼 y, c S * g S y * (c T * g T y)) = c S * c T * (𝔼 y, g S y * g T y) := by
      rw [mul_expect]
      exact expect_congr rfl fun y _ => mul_mul_mul_comm ..
    rw [he, hg]
    by_cases hST : S = T <;> simp [h, hST]
  have hu : (𝔼 y, u y ^ 2) =
      ∑ S : Finset ι, (w ^ 2) ^ S.card * (𝔼 x, 𝔼 x', f x * f x' * K S x x') := by
    simp only [u, sq, sum_mul_sum, expect_sum_comm, hcross, mul_ite_zero, Fintype.sum_ite_eq, hc]
  have hcs := expect_mul_sq_le_sq_mul_sq univ b u
  rw [hu] at hcs
  simpa only [u, mul_sum, expect_sum_comm, hp] using hcs

end Cslib.Communication.Lifting
