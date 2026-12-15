/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Cauchy–Schwarz with signed weights

`Finset.sq_sum_mul_mul_le`: for real `c`, `a`, `b`,
`(∑ c a b)² ≤ (∑ |c| a²) (∑ |c| b²)`. Mathlib's `Finset.sum_mul_sq_le_sq_mul_sq` is the
unweighted form; this one applies it to `√|c| |a|` and `√|c| |b|` after the triangle inequality.
It bounds a sum against a signed measure (for instance the difference of two laws) by the
second moments under its total variation.
-/

public section

namespace Finset

/-- **Weighted Cauchy–Schwarz** with signed weights: `(∑ c a b)² ≤ (∑ |c| a²) (∑ |c| b²)`. -/
theorem sq_sum_mul_mul_le {κ : Type*} (s : Finset κ) (c a b : κ → ℝ) :
    (∑ k ∈ s, c k * (a k * b k)) ^ 2 ≤ (∑ k ∈ s, |c k| * a k ^ 2) * ∑ k ∈ s, |c k| * b k ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun k => √|c k| * |a k|) fun k => √|c k| * |b k|
  have h2 (k : κ) (x : ℝ) : (√|c k| * |x|) ^ 2 = |c k| * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have h3 (k : κ) : √|c k| * |a k| * (√|c k| * |b k|) = |c k * (a k * b k)| := by
    rw [show √|c k| * |a k| * (√|c k| * |b k|) = (√|c k| * √|c k|) * (|a k| * |b k|) by ring,
      Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_mul]
  simp only [h2, h3] at hcs
  calc (∑ k ∈ s, c k * (a k * b k)) ^ 2 = |∑ k ∈ s, c k * (a k * b k)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k ∈ s, |c k * (a k * b k)|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2
    _ ≤ _ := hcs

end Finset
