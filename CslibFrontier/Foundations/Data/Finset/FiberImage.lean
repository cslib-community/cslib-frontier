/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Double counting for image fibres

This module provides a finite double-counting identity relating sums of second-label image
cardinalities over first-label fibres to the pair-image cardinality.

## Main results

* `Finset.sum_card_image_filter_eq_card_image_prod`: summing second-label image cardinalities across
  first-label fibres equals the cardinality of the pair image.
-/

public section

namespace Finset

/-- Sum the number of distinct second labels in each first-label fibre. This counts the distinct
ordered pairs of labels, even when several source elements carry the same pair. -/
theorem sum_card_image_filter_eq_card_image_prod {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ) :
    (∑ b ∈ S.image f, ((S.filter fun x => f x = b).image g).card) =
      (S.image fun x => (f x, g x)).card := by
  classical
  let P := S.image fun x => (f x, g x)
  have hproj : P.image Prod.fst = S.image f := by
    simp only [P, image_image, Function.comp_def]
  have hfibre (b : β) : ((S.filter fun x => f x = b).image g).card =
      (P.filter fun p => p.1 = b).card := by
    apply card_bij (fun y _ => (b, y))
    · intro y hy
      obtain ⟨x, hx, hgx⟩ := mem_image.mp hy
      obtain ⟨hxS, hfx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, Prod.ext hfx hgx⟩, rfl⟩
    · intro y _ z _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      obtain ⟨hpP, hpb⟩ := mem_filter.mp hp
      obtain ⟨x, hxS, hxp⟩ := mem_image.mp hpP
      have hfx : f x = b := (congrArg Prod.fst hxp).trans hpb
      have hgx : g x = p.2 := congrArg Prod.snd hxp
      exact ⟨p.2, mem_image.mpr ⟨x, mem_filter.mpr ⟨hxS, hfx⟩, hgx⟩, Prod.ext hpb.symm rfl⟩
  calc
    _ = ∑ b ∈ P.image Prod.fst, (P.filter fun p => p.1 = b).card := by
      rw [hproj]
      exact sum_congr rfl fun b _ => hfibre b
    _ = P.card := (card_eq_sum_card_image Prod.fst P).symm

end Finset
