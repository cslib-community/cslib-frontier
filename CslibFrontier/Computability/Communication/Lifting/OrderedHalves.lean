/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Splitting a public row set at a comparison

A comparison orders the rows by score. The split must assign each row to exactly one half,
including rows tied at the median. Keeping the two halves disjoint makes the counts of private
representatives add for every possible private set.

## Main results

* `Cslib.Communication.Lifting.exists_ordered_halves`: an exact split for every even row count.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

/-- Split into two equally large sets ordered by score. The same split accounts for every
private set `S`, even if every public row has the same score. -/
theorem exists_ordered_halves {X Y : Type*} [DecidableEq X] [LinearOrder Y] (U : Finset X)
    (hU : 2 ∣ U.card) (score : X → Y) :
    ∃ U₀ U₁ : Finset X, U₀ ∪ U₁ = U ∧
      (∀ S : Finset X, (S ∩ U₀).card + (S ∩ U₁).card = (S ∩ U).card) ∧
      2 * U₀.card = U.card ∧ 2 * U₁.card = U.card ∧
      ∀ a ∈ U₀, ∀ b ∈ U₁, score a ≤ score b := by
  have cut (k : ℕ) (s : Finset X) (hk : k ≤ s.card) :
      ∃ l r : Finset X, l ∪ r = s ∧ Disjoint l r ∧ l.card = k ∧
        ∀ a ∈ l, ∀ b ∈ r, score a ≤ score b := by
    induction k generalizing s with
    | zero => exact ⟨∅, s, empty_union s, disjoint_empty_left s, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨x, hx, hmin⟩ := s.exists_min_image score (card_pos.mp (by omega))
      have herase : k ≤ (s.erase x).card := by
        rw [card_erase_of_mem hx]
        omega
      obtain ⟨l, r, hu, hd, hc, ho⟩ := ih (s.erase x) herase
      have hsub : l ∪ r ⊆ s.erase x := hu.subset
      have hl : x ∉ l := fun h => notMem_erase _ _ (union_subset_left hsub h)
      have hr : x ∉ r := fun h => notMem_erase _ _ (union_subset_right hsub h)
      refine ⟨insert x l, r, ?_, disjoint_insert_left.mpr ⟨hr, hd⟩, ?_, ?_⟩
      · rw [insert_union, hu, insert_erase hx]
      · rw [card_insert_of_notMem hl, hc]
      · intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha
        · exact hmin b (mem_of_mem_erase (union_subset_right hsub hb))
        · exact ho a ha b hb
  obtain ⟨k, hk⟩ := hU
  obtain ⟨l, r, hu, hd, hc, ho⟩ := cut k U (by omega)
  have hcard := card_union_of_disjoint hd
  rw [hu] at hcard
  refine ⟨l, r, hu, ?_, by omega, by omega, ho⟩
  intro S
  rw [← hu, inter_union_distrib_left, card_union_of_disjoint]
  exact hd.mono inter_subset_right inter_subset_right

end Cslib.Communication.Lifting
