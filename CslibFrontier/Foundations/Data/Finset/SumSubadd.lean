/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Algebra.Order.BigOperators.Group.Finset`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

/-!
# Subadditivity of nonnegative finite sums over unions

For any preordered commutative additive monoid `M` with `[AddLeftMono M]` and function `f : α → M`
that is nonnegative on the relevant elements, summing `f` over a binary union `s ∪ t` or an indexed
`s.biUnion t` is bounded above by the sum over the pieces.

## Main results

* `Finset.sum_union_le_of_nonneg`: `∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x`.
* `Finset.sum_biUnion_le_of_nonneg`: `∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x`.
-/

public section

namespace Finset

/-- Subadditivity of nonnegative finite sums over a binary union. -/
theorem sum_union_le_of_nonneg {α M : Type*} [DecidableEq α]
    [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {s t : Finset α} {f : α → M} (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  have hle : ∑ x ∈ t \ s, f x ≤ ∑ x ∈ t, f x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun x hxt hxns =>
      hf x (mem_inter.mpr ⟨by_contra fun hxs => hxns (mem_sdiff.mpr ⟨hxt, hxs⟩), hxt⟩)
  exact add_le_add_right hle _

/-- Subadditivity of nonnegative finite sums over a `biUnion`. -/
theorem sum_biUnion_le_of_nonneg {ι α M : Type*} [DecidableEq α]
    [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (s : Finset ι) (t : ι → Finset α) {f : α → M} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
      sum_union_le_of_nonneg fun x hx =>
        hf x (by rw [biUnion_insert]; exact mem_union_left _ (mem_inter.mp hx).1)
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x :=
      ih fun x hx => hf x (by rw [biUnion_insert]; exact mem_union_right _ hx)
    exact h1.trans (add_le_add_right h2 _)

end Finset
