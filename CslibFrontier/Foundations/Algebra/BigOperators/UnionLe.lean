/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Union

/-!
# Union bounds for finite sums of nonnegative functions

Subadditivity of finite sums of nonnegative functions over binary unions
(`Finset.sum_union_le_of_nonneg`) and finite indexed unions (`Finset.sum_biUnion_le_of_nonneg`).

## Main results

* `Finset.sum_union_le_of_nonneg`:
  `∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x` when `0 ≤ f x` for all `x`.
* `Finset.sum_biUnion_le_of_nonneg`:
  `∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x` when `0 ≤ f x` for all `x`.
-/

public section

namespace Finset

/-- Binary union bound for finite sums of a nonnegative function. -/
theorem sum_union_le_of_nonneg {α M : Type*} [DecidableEq α]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {s t : Finset α} {f : α → M} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => hf x) _

/-- Finite indexed union bound for sums of a nonnegative function. -/
theorem sum_biUnion_le_of_nonneg {ι α M : Type*} [DecidableEq α]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (s : Finset ι) (t : ι → Finset α) {f : α → M} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  rw [← sup_eq_biUnion]
  exact apply_sup_le_sum (f := fun u => ∑ x ∈ u, f x) sum_empty
    (fun {_ _} => sum_union_le_of_nonneg hf) s

end Finset
