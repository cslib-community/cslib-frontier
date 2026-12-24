/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Multiples of the points of an interval

In an ordered ring, a multiple `k * x` of a point of `[a, b]` lies between `k * a` and `k * b`, for
`k` of either sign. For a field this is part of `Set.image_const_mul_uIcc`.

## Main results

* `Cslib.ForMathlib.mul_mem_uIcc`.
-/

public section

open Set

namespace Cslib.ForMathlib

/-- A multiple of a point of `[a, b]` lies between the multiples of `a` and `b`. -/
theorem mul_mem_uIcc {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {a b x : R}
    (k : R) (h : x ∈ Icc a b) : k * x ∈ uIcc (k * a) (k * b) := by
  rcases le_total 0 k with hk | hk
  · exact Icc_subset_uIcc ⟨mul_le_mul_of_nonneg_left h.1 hk, mul_le_mul_of_nonneg_left h.2 hk⟩
  · exact Icc_subset_uIcc' ⟨mul_le_mul_of_nonpos_left h.2 hk, mul_le_mul_of_nonpos_left h.1 hk⟩

end Cslib.ForMathlib
