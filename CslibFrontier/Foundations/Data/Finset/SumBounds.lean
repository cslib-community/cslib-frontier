/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Basic

/-!
# Constant-Bound Sums and Uniform-Size Cardinalities for Finsets

Multiplicative constant-bound sum and cardinality lemmas over `Finset`, complementing Mathlib's
`•`-based `Finset.sum_eq_card_nsmul`, `Finset.sum_le_card_nsmul`, and `Finset.card_nsmul_le_sum`
as well as its one-sided `Finset.card_biUnion_le_card_mul` and
`Finset.card_le_mul_card_image_of_maps_to`:

## Main results

* `Finset.sum_eq_card_mul`: `∑ x ∈ s, f x = (#s : R) * c` when `f x = c` on `s`.
* `Finset.sum_le_card_mul`: `∑ x ∈ s, f x ≤ (#s : R) * c` when `f x ≤ c` on `s`.
* `Finset.card_mul_le_sum`: `(#s : R) * c ≤ ∑ x ∈ s, f x` when `c ≤ f x` on `s`.
* `Finset.card_biUnion_eq_card_mul`: `#(s.biUnion f) = #s * n` for pairwise disjoint pieces of
  size `n`.
* `Finset.card_mul_le_card_biUnion`: `#s * n ≤ #(s.biUnion f)` for pairwise disjoint pieces of
  size at least `n`.
* `Finset.card_eq_card_mul_of_mapsTo`: `#s = #t * n` when `f` maps `s` into `t` with uniform
  fiber size `n`.
-/

public section

namespace Finset

/-- If `f x = c` for every `x ∈ s`, then `∑ x ∈ s, f x = (#s : R) * c`. -/
theorem sum_eq_card_mul {ι R : Type*} [NonAssocSemiring R]
    {s : Finset ι} {f : ι → R} {c : R} (h : ∀ x ∈ s, f x = c) :
    ∑ x ∈ s, f x = (#s : R) * c :=
  (sum_eq_card_nsmul h).trans (nsmul_eq_mul _ _)

/-- If `f x ≤ c` for every `x ∈ s`, then `∑ x ∈ s, f x ≤ (#s : R) * c`. -/
theorem sum_le_card_mul {ι R : Type*} [NonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f : ι → R} {c : R} (h : ∀ x ∈ s, f x ≤ c) :
    ∑ x ∈ s, f x ≤ (#s : R) * c :=
  (sum_le_card_nsmul s f c h).trans_eq (nsmul_eq_mul _ _)

/-- If `c ≤ f x` for every `x ∈ s`, then `(#s : R) * c ≤ ∑ x ∈ s, f x`. -/
theorem card_mul_le_sum {ι R : Type*} [NonAssocSemiring R] [Preorder R] [AddLeftMono R]
    {s : Finset ι} {f : ι → R} {c : R} (h : ∀ x ∈ s, c ≤ f x) :
    (#s : R) * c ≤ ∑ x ∈ s, f x :=
  (nsmul_eq_mul _ _).symm.trans_le (card_nsmul_le_sum s f c h)

/-- The cardinality of a pairwise disjoint `biUnion` whose pieces all have size `n` is
`#s * n`. -/
theorem card_biUnion_eq_card_mul {ι β : Type*} [DecidableEq β]
    {s : Finset ι} {f : ι → Finset β} {n : ℕ}
    (hs : (s : Set ι).PairwiseDisjoint f) (h : ∀ a ∈ s, #(f a) = n) :
    #(s.biUnion f) = #s * n :=
  (card_biUnion hs).trans (sum_const_nat h)

/-- If pairwise disjoint finsets `f a` for `a ∈ s` each have size at least `n`, then
`#s * n ≤ #(s.biUnion f)`. -/
theorem card_mul_le_card_biUnion {ι β : Type*} [DecidableEq β]
    {s : Finset ι} {f : ι → Finset β} {n : ℕ}
    (hs : (s : Set ι).PairwiseDisjoint f) (h : ∀ a ∈ s, n ≤ #(f a)) :
    #s * n ≤ #(s.biUnion f) :=
  (card_nsmul_le_sum s _ n h).trans_eq (card_biUnion hs).symm

/-- If `f` maps `s` into `t` and every fiber over `t` has size `n`, then `#s = #t * n`. -/
theorem card_eq_card_mul_of_mapsTo {α β : Type*} [DecidableEq β]
    {f : α → β} {s : Finset α} {t : Finset β} {n : ℕ}
    (hf : ∀ a ∈ s, f a ∈ t) (hn : ∀ b ∈ t, #{a ∈ s | f a = b} = n) :
    #s = #t * n :=
  (card_eq_sum_card_fiberwise hf).trans (sum_const_nat hn)

end Finset
