/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Enumerative/DoubleCounting.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Filter-form and product-slice double counting

Direct `Finset.filter` companions to Mathlib's `Mathlib.Combinatorics.Enumerative.DoubleCounting`
bipartite identities, avoiding manual `Finset.card_filter` / `Finset.sum_comm` expansions and
`Finset.bipartiteAbove` unfolding:

## Main results

* `Finset.card_filter_product`, `Finset.card_filter_product_right`: count filtered pairs in a
  product finset `s ×ˢ t` by slicing along the first or second coordinate.
* `Finset.sum_card_filter_mem_eq_sum_card_inter`, `Finset.sum_card_filter_mem_eq_sum_card`:
  double counting over a family of finite subsets `f : α → Finset β`.
* `Finset.sum_natCast_card_filter_comm`: cast double counting over any `AddCommMonoidWithOne`.
* `Finset.sum_card_filter_eq_card_mul`, `Finset.sum_card_filter_le_card_mul`: one-sided regular
  and bounded-degree double counting.
-/

public section

namespace Finset

variable {α β : Type*}

/-- Count pairs in `s ×ˢ t` satisfying `p` by slicing along the first coordinate. -/
theorem card_filter_product (s : Finset α) (t : Finset β)
    (p : α × β → Prop) [DecidablePred p] :
    #{x ∈ s ×ˢ t | p x} = ∑ a ∈ s, #{b ∈ t | p (a, b)} := by
  simp_rw [card_filter, sum_product]

/-- Count pairs in `s ×ˢ t` satisfying `p` by slicing along the second coordinate. -/
theorem card_filter_product_right (s : Finset α) (t : Finset β)
    (p : α × β → Prop) [DecidablePred p] :
    #{x ∈ s ×ˢ t | p x} = ∑ b ∈ t, #{a ∈ s | p (a, b)} := by
  simp_rw [card_filter, sum_product_right]

/-- Double counting over a family of finite subsets `f : α → Finset β`: summing the number of
indices `a ∈ s` with `b ∈ f a` over `b ∈ t` equals summing `#(t ∩ f a)` over `a ∈ s`. -/
theorem sum_card_filter_mem_eq_sum_card_inter [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → Finset β) :
    ∑ b ∈ t, #{a ∈ s | b ∈ f a} = ∑ a ∈ s, #(t ∩ f a) := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t)
      fun a b => b ∈ f a).symm

/-- Double counting over a family of finite subsets `f : α → Finset β` contained in `t`: summing
the number of sets containing each `b ∈ t` equals summing their cardinalities over `s`. -/
theorem sum_card_filter_mem_eq_sum_card [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → Finset β} (h : ∀ a ∈ s, f a ⊆ t) :
    ∑ b ∈ t, #{a ∈ s | b ∈ f a} = ∑ a ∈ s, #(f a) :=
  (sum_card_filter_mem_eq_sum_card_inter s t f).trans <|
    sum_congr rfl fun a ha => congrArg card (inter_eq_right.mpr (h a ha))

/-- Cast double counting over any `AddCommMonoidWithOne` (`ℝ`, `ℚ`, `ℤ`, `ℝ≥0`, `ℝ≥0∞`, `ℕ`, …):
swapping the outer sum and inner filter cardinality for a relation `r`. -/
theorem sum_natCast_card_filter_comm {R : Type*} [AddCommMonoidWithOne R]
    (s : Finset α) (t : Finset β) (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (#{b ∈ t | r a b} : R) = ∑ b ∈ t, (#{a ∈ s | r a b} : R) := by
  simp_rw [← Nat.cast_sum]
  exact congrArg Nat.cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r)

/-- One-sided regular double counting: if every `b ∈ t` is related to exactly `k` elements of `s`,
then summing `#{b ∈ t | r a b}` over `a ∈ s` equals `#t * k`. -/
theorem sum_card_filter_eq_card_mul {s : Finset α} {t : Finset β}
    {r : α → β → Prop} [∀ a b, Decidable (r a b)] {k : ℕ}
    (h : ∀ b ∈ t, #{a ∈ s | r a b} = k) :
    ∑ a ∈ s, #{b ∈ t | r a b} = #t * k :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).trans (sum_const_nat h)

/-- One-sided bounded-degree double counting: if every `b ∈ t` is related to at most `k` elements
of `s`, then summing `#{b ∈ t | r a b}` over `a ∈ s` is at most `#t * k`. -/
theorem sum_card_filter_le_card_mul {s : Finset α} {t : Finset β}
    {r : α → β → Prop} [∀ a b, Decidable (r a b)] {k : ℕ}
    (h : ∀ b ∈ t, #{a ∈ s | r a b} ≤ k) :
    ∑ a ∈ s, #{b ∈ t | r a b} ≤ #t * k :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).trans_le <|
    (sum_le_sum h).trans_eq (sum_const_nat fun _ _ => rfl)

end Finset
