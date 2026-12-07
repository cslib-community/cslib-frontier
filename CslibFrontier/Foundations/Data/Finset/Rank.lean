/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

/-!
# Predecessor-count rank on finite linearly ordered sets

This module extracts `Finset.orderedRank s x`, the number of elements in `s : Finset α` strictly
preceding `x`, together with strict monotonicity on `s` and the image identity
`s.image (orderedRank s) = Finset.range s.card` from `CslibFrontier.Foundations.Data.Finset.Lowest`.

## Main definitions

* `Finset.orderedRank`: number of elements in `s` strictly less than `x`.

## Main results

* `Finset.orderedRank_mono`, `Finset.orderedRank_le_card`: monotonicity and cardinality bound for
  `orderedRank`.
* `Finset.orderedRank_strictMonoOn`: `orderedRank s` is strictly monotone on `s`.
* `Finset.orderedRank_eq_iff_disjoint_Ico`: equality of `orderedRank` values characterizes
  disjointness from `Set.Ico x y`.
* `Finset.image_orderedRank`: the image of `s` under `orderedRank s` is `Finset.range s.card`.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Number of elements in `s` strictly preceding `x`. -/
@[expose] def orderedRank (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card

/-- `orderedRank s` is monotone. -/
theorem orderedRank_mono (s : Finset α) : Monotone (orderedRank s) := fun _ _ hxy =>
  card_le_card fun _ hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩

/-- `orderedRank s x` is at most the cardinality of `s`. -/
theorem orderedRank_le_card (s : Finset α) (x : α) : orderedRank s x ≤ s.card :=
  card_filter_le _ _

/-- `orderedRank s` is strictly monotone on `s`. -/
theorem orderedRank_strictMonoOn (s : Finset α) : StrictMonoOn (orderedRank s) s := by
  intro x hx y _ hxy
  exact card_lt_card
    ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans hxy⟩,
     fun hsub => lt_irrefl x (mem_filter.1 (hsub (mem_filter.2 ⟨hx, hxy⟩))).2⟩

private theorem orderedRank_lt_card {s : Finset α} {x : α} (hx : x ∈ s) :
    orderedRank s x < s.card :=
  card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl x (mem_filter.1 (hsub hx)).2⟩

/-- Two elements have the same `orderedRank` in `s` iff `s` has no elements in `[x, y)`. -/
theorem orderedRank_eq_iff_disjoint_Ico {s : Finset α} {x y : α} (hxy : x ≤ y) :
    orderedRank s x = orderedRank s y ↔ Disjoint (s : Set α) (Set.Ico x y) := by
  have hsub : s.filter (· < x) ⊆ s.filter (· < y) := fun z hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩
  rw [Set.disjoint_left]
  constructor
  · intro hcard z hzs hzx
    have heq : s.filter (· < x) = s.filter (· < y) := eq_of_subset_of_card_le hsub hcard.ge
    have hzleft : z ∈ s.filter (· < x) := heq ▸ mem_filter.2 ⟨hzs, hzx.2⟩
    exact (not_lt_of_ge hzx.1) (mem_filter.1 hzleft).2
  · intro hdisj
    apply congrArg Finset.card
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hzs, hzx⟩ => ⟨hzs, lt_of_lt_of_le hzx hxy⟩, fun ⟨hzs, hzy⟩ =>
      ⟨hzs, by_contra fun hnot => hdisj hzs ⟨le_of_not_gt hnot, hzy⟩⟩⟩

/-- The image of `s` under `orderedRank s` equals `Finset.range s.card`. -/
theorem image_orderedRank (s : Finset α) : s.image (orderedRank s) = range s.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (orderedRank_lt_card hx)
  · rw [card_image_of_injOn (orderedRank_strictMonoOn s).injOn, card_range]

end Finset
