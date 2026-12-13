/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib.Algebra.BigOperators.Ring.Finset)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Sym.Card

/-!
# Products of sums over the off-diagonal

The product of two finite sums over the same index set is the sum of the products at equal indices
plus the sum of the products over the ordered pairs of distinct indices
(`Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag`); in particular the square of a finite sum is the
sum of the squares plus the sum over the off-diagonal
(`Cslib.ForMathlib.Finset.sq_sum_eq_sum_sq_add_sum_offDiag`).
This is how second and fourth moments of sums of pairwise or four-wise independent terms are
computed.

## Main results

* `Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag`: `(∑ x ∈ s, f x) * ∑ x ∈ s, g x =
  ∑ x ∈ s, f x * g x + ∑ p ∈ s.offDiag, f p.1 * g p.2`.
* `Cslib.ForMathlib.Finset.sq_sum_eq_sum_sq_add_sum_offDiag`: `(∑ x ∈ s, g x) ^ 2 =
  ∑ x ∈ s, g x ^ 2 + ∑ p ∈ s.offDiag, g p.1 * g p.2`.
* `Finset.card_offDiag_filter_lt`: `(s.offDiag.filter fun p => f p.1 < f p.2).card` equals
  `s.card.choose 2` when `f` is injective on `s`.
-/

public section

open Finset

/-- The product of two finite sums over the same index set is the sum of the products at equal
indices plus the products over the ordered pairs of distinct indices. -/
theorem Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag {α R : Type*} [CommSemiring R]
    (s : Finset α) (f g : α → R) :
    (∑ x ∈ s, f x) * ∑ x ∈ s, g x = ∑ x ∈ s, f x * g x + ∑ p ∈ s.offDiag, f p.1 * g p.2 := by
  classical
  rw [Finset.sum_mul_sum, ← sum_product' (f := fun x y => f x * g y), ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag s), sum_diag]

namespace Cslib.ForMathlib.Finset

/-- The square of a finite sum is the sum of the squares plus the products over the ordered pairs
of distinct indices. -/
theorem sq_sum_eq_sum_sq_add_sum_offDiag {α R : Type*} [CommSemiring R]
    (s : Finset α) (g : α → R) :
    (∑ x ∈ s, g x) ^ 2 = ∑ x ∈ s, g x ^ 2 + ∑ p ∈ s.offDiag, g p.1 * g p.2 := by
  rw [sq, sum_mul_sum_eq_sum_mul_add_sum_offDiag]
  simp only [sq]

end Cslib.ForMathlib.Finset

/-- The number of pairs in `s.offDiag` strictly ordered by an injective map `f` equals
`s.card.choose 2`. -/
theorem Finset.card_offDiag_filter_lt {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (hinj : Set.InjOn f s) :
    (s.offDiag.filter fun p => f p.1 < f p.2).card = s.card.choose 2 := by
  classical
  let T := s.offDiag.filter fun p => f p.1 < f p.2
  have hinjSym : Set.InjOn (Sym2.mk.uncurry : α × α → Sym2 α) T := by
    intro p hp q hq heq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [← h1, ← h2] at hq'
      exact (lt_asymm hp' hq').elim
  have himg : T.image Sym2.mk.uncurry = s.offDiag.image Sym2.mk.uncurry := by
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    rcases lt_or_gt_of_ne (fun h => hne (hinj hp1 hp2 h)) with hlt | hgt
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, hgt⟩,
          Sym2.eq_swap⟩
  rw [← Finset.card_image_of_injOn hinjSym, himg, Sym2.card_image_offDiag]
