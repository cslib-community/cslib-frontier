/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Algebra/Order/BigOperators/Group/Finset.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cardinality Bounds for Covered and Filtered Finsets

Elementary cardinality upper bounds derived directly from pointwise covering or predicate
implication hypotheses, avoiding manual `Finset.mem_filter` / `Finset.mem_union` /
`Finset.mem_biUnion` subset plumbing and unnecessary `[DecidableEq α]` requirements.

## Main results

* `Finset.card_filter_le_card_filter`: pointwise predicate implication on `s` implies
  `#{x ∈ s | p x} ≤ #{x ∈ s | q x}`.
* `Finset.card_le_card_add_card`: a binary cover `∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂` implies
  `#s ≤ #t₁ + #t₂`.
* `Finset.card_le_sum_card`: an indexed cover `∀ x ∈ s, ∃ i ∈ t, x ∈ f i` implies
  `#s ≤ ∑ i ∈ t, #(f i)`.
* `Finset.card_le_sum_of_forall_exists`: an indexed cover with pointwise size bounds
  `#(f i) ≤ g i` implies `#s ≤ ∑ i ∈ t, g i`.
* `Finset.card_le_card_mul_of_forall_exists`: an indexed cover with uniform size bound
  `#(f i) ≤ n` implies `#s ≤ #t * n`.
-/

public section

namespace Finset

/-- If `p x → q x` for every `x ∈ s`, then `#{x ∈ s | p x} ≤ #{x ∈ s | q x}`. -/
theorem card_filter_le_card_filter {α : Type*} {s : Finset α} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    #{x ∈ s | p x} ≤ #{x ∈ s | q x} :=
  card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

/-- If every `x ∈ s` belongs to `t₁` or `t₂`, then `#s ≤ #t₁ + #t₂`. -/
theorem card_le_card_add_card {α : Type*} {s t₁ t₂ : Finset α}
    (h : ∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂) : #s ≤ #t₁ + #t₂ := by
  classical exact (card_le_card fun x hx => mem_union.mpr (h x hx)).trans (card_union_le t₁ t₂)

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t`, then `#s ≤ ∑ i ∈ t, #(f i)`. -/
theorem card_le_sum_card {α ι : Type*} {s : Finset α} {t : Finset ι} {f : ι → Finset α}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) : #s ≤ ∑ i ∈ t, #(f i) := by
  classical exact (card_le_card fun x hx => mem_biUnion.mpr (h x hx)).trans card_biUnion_le

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t` and each `#(f i) ≤ g i`, then
`#s ≤ ∑ i ∈ t, g i`. -/
theorem card_le_sum_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {g : ι → ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hg : ∀ i ∈ t, #(f i) ≤ g i) : #s ≤ ∑ i ∈ t, g i :=
  (card_le_sum_card h).trans (sum_le_sum hg)

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t` and each `#(f i) ≤ n`, then
`#s ≤ #t * n`. -/
theorem card_le_card_mul_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {n : ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hn : ∀ i ∈ t, #(f i) ≤ n) : #s ≤ #t * n :=
  (card_le_sum_of_forall_exists f h hn).trans_eq (sum_const_nat fun _ _ => rfl)

end Finset
