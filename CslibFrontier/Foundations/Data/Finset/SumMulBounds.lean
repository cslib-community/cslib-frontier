/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multiplicatively Scaled and Weighted Sum Bounds for Finsets

Inequalities combining `Finset.sum_le_sum` with `Finset.mul_sum` / `Finset.sum_mul` to factor
a scalar multiplier out of a finset sum bound, in both pointwise-scaled form (requiring no
nonnegativity) and weighted-product form (bounding one factor of `f x * g x` by a constant when
the other factor is nonnegative).

## Main results

* `Finset.sum_le_mul_sum`, `Finset.mul_sum_le_sum`, `Finset.sum_le_sum_mul`,
  `Finset.sum_mul_le_sum`: pointwise bounds `f x ≤ c * g x`, `c * g x ≤ f x`, `f x ≤ g x * c`,
  and `g x * c ≤ f x` summed over `s`.
* `Finset.sum_mul_le_mul_sum`, `Finset.mul_sum_le_sum_mul`, `Finset.sum_mul_le_sum_mul_const`,
  `Finset.sum_mul_const_le_sum_mul`: weighted-product bounds factoring a constant upper or lower
  bound on one factor out of `∑ x ∈ s, f x * g x`.
-/

public section

namespace Finset

/-- If `f x ≤ c * g x` for every `x ∈ s`, then `∑ x ∈ s, f x ≤ c * ∑ x ∈ s, g x`. -/
theorem sum_le_mul_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f g : ι → R} {c : R} (h : ∀ x ∈ s, f x ≤ c * g x) :
    ∑ x ∈ s, f x ≤ c * ∑ x ∈ s, g x :=
  (sum_le_sum h).trans_eq (mul_sum ..).symm

/-- If `c * g x ≤ f x` for every `x ∈ s`, then `c * ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x`. -/
theorem mul_sum_le_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f g : ι → R} {c : R} (h : ∀ x ∈ s, c * g x ≤ f x) :
    c * ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x :=
  (mul_sum ..).trans_le (sum_le_sum h)

/-- If `f x ≤ g x * c` for every `x ∈ s`, then `∑ x ∈ s, f x ≤ (∑ x ∈ s, g x) * c`. -/
theorem sum_le_sum_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f g : ι → R} {c : R} (h : ∀ x ∈ s, f x ≤ g x * c) :
    ∑ x ∈ s, f x ≤ (∑ x ∈ s, g x) * c :=
  (sum_le_sum h).trans_eq (sum_mul ..).symm

/-- If `g x * c ≤ f x` for every `x ∈ s`, then `(∑ x ∈ s, g x) * c ≤ ∑ x ∈ s, f x`. -/
theorem sum_mul_le_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f g : ι → R} {c : R} (h : ∀ x ∈ s, g x * c ≤ f x) :
    (∑ x ∈ s, g x) * c ≤ ∑ x ∈ s, f x :=
  (sum_mul ..).trans_le (sum_le_sum h)

/-- If `f x ≤ c` and `0 ≤ g x` for every `x ∈ s`, then
`∑ x ∈ s, f x * g x ≤ c * ∑ x ∈ s, g x`. -/
theorem sum_mul_le_mul_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R]
    [AddLeftMono R] [MulPosMono R]
    {s : Finset ι} {f g : ι → R} {c : R}
    (hf : ∀ x ∈ s, f x ≤ c) (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∑ x ∈ s, f x * g x ≤ c * ∑ x ∈ s, g x :=
  sum_le_mul_sum fun x hx => mul_le_mul_of_nonneg_right (hf x hx) (hg x hx)

/-- If `c ≤ f x` and `0 ≤ g x` for every `x ∈ s`, then
`c * ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x * g x`. -/
theorem mul_sum_le_sum_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R]
    [AddLeftMono R] [MulPosMono R]
    {s : Finset ι} {f g : ι → R} {c : R}
    (hf : ∀ x ∈ s, c ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    c * ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x * g x :=
  mul_sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hf x hx) (hg x hx)

/-- If `0 ≤ f x` and `g x ≤ c` for every `x ∈ s`, then
`∑ x ∈ s, f x * g x ≤ (∑ x ∈ s, f x) * c`. -/
theorem sum_mul_le_sum_mul_const {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R]
    [AddLeftMono R] [PosMulMono R]
    {s : Finset ι} {f g : ι → R} {c : R}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, g x ≤ c) :
    ∑ x ∈ s, f x * g x ≤ (∑ x ∈ s, f x) * c :=
  sum_le_sum_mul fun x hx => mul_le_mul_of_nonneg_left (hg x hx) (hf x hx)

/-- If `0 ≤ f x` and `c ≤ g x` for every `x ∈ s`, then
`(∑ x ∈ s, f x) * c ≤ ∑ x ∈ s, f x * g x`. -/
theorem sum_mul_const_le_sum_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R]
    [AddLeftMono R] [PosMulMono R]
    {s : Finset ι} {f g : ι → R} {c : R}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, c ≤ g x) :
    (∑ x ∈ s, f x) * c ≤ ∑ x ∈ s, f x * g x :=
  sum_mul_le_sum fun x hx => mul_le_mul_of_nonneg_left (hg x hx) (hf x hx)

end Finset
