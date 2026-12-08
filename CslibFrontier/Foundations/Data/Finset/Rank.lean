/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

/-!
# Predecessor-count rank on finite linearly ordered sets

This module extracts `Finset.orderedRank s x`, the number of elements in `s : Finset α` strictly
preceding `x`, together with strict monotonicity on `s` and the image identity
`s.image (orderedRank s) = Finset.range s.card` from `CslibFrontier.Foundations.Data.Finset.Lowest`.

## Main definitions

* `Finset.orderedRank`: number of elements in `s` strictly less than `x`.

## Main results

* `Finset.orderedRank_strictMonoOn`: `orderedRank s` is strictly monotone on `s`.
* `Finset.image_orderedRank`: the image of `s` under `orderedRank s` is `Finset.range s.card`.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Number of elements in `s` strictly preceding `x`. -/
@[expose] def orderedRank (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card

/-- `orderedRank s` is strictly monotone on `s`. -/
theorem orderedRank_strictMonoOn (s : Finset α) : StrictMonoOn (orderedRank s) s := by
  intro x hx y _ hxy
  exact card_lt_card
    ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans hxy⟩,
     fun hsub => lt_irrefl x (mem_filter.1 (hsub (mem_filter.2 ⟨hx, hxy⟩))).2⟩

private theorem orderedRank_lt_card {s : Finset α} {x : α} (hx : x ∈ s) :
    orderedRank s x < s.card :=
  card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl x (mem_filter.1 (hsub hx)).2⟩

/-- The image of `s` under `orderedRank s` equals `Finset.range s.card`. -/
theorem image_orderedRank (s : Finset α) : s.image (orderedRank s) = range s.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (orderedRank_lt_card hx)
  · rw [card_image_of_injOn (orderedRank_strictMonoOn s).injOn, card_range]

end Finset
