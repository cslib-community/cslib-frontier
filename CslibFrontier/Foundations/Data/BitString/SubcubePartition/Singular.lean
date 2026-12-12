/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeBound
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Eliminating a singular coordinate

Suppose only one cell fixes coordinate `i` to `b`. On the opposite face, all other cells
survive. Every coordinate fixed by the deleted cell, apart from `i`, has degree strictly
larger than that of `i` before deletion. Thus the minimum degree cannot decrease.

## Main results

* `Cslib.BitString.SubcubePartition.remove_singular` removes a coordinate and a cell while
  preserving tightness and any common lower bound on variable degrees.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment Function

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {ρ : PartialAssignment ι}
    {i j : ι} {b c : Bool}

/-- Changing the answer at `i` to `b` in any cell fixing `i` lands in the unique cell
with that answer. All those cells therefore inherit its other fixed bits. -/
private theorem fixed_of_singular (h : IsPartition P)
    (hu : ∀ τ ∈ P, τ i = some b → τ = ρ) (hji : j ≠ i) (hj : ρ j = some c)
    {σ : PartialAssignment ι} (hσ : σ ∈ P) (hi : σ i ≠ none) : σ j = some c := by
  classical
  let x := σ.fill fun _ => !c
  let y := update x i b
  obtain ⟨τ, hτ, hy⟩ := (h y).exists
  have hfix : τ i ≠ none := by
    intro he
    have hx : τ.Agrees x := by
      intro k a hk
      have hki : k ≠ i := by
        rintro rfl
        simp [he] at hk
      exact (update_of_ne hki ..).symm.trans (hy _ _ hk)
    exact hi ((h x).unique ⟨hσ, σ.agrees_fill _⟩ ⟨hτ, hx⟩ ▸ he)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hfix
  have he : τ = ρ := hu _ hτ (ha.trans (congrArg some ((hy _ _ ha).symm.trans (update_self ..))))
  have hxc : x j = c := (update_of_ne hji ..).symm.trans (hy _ _ (by rw [he, hj]))
  cases hs : σ j with
  | none => simp [x, fill_of_eq_none hs] at hxc
  | some d => exact congrArg some ((σ.agrees_fill _ j d hs).symm.trans hxc)

/-- The occurrences of a bit shared by the singular cell include all occurrences of
`i` and at least one more, with the opposite sign. -/
private theorem degree_erase_singular [Fintype ι] (h : IsPartition P) (hρ : ρ ∈ P)
    (hu : ∀ τ ∈ P, τ i = some b → τ = ρ) (hji : j ≠ i) :
    min (degree P i) (degree P j) ≤ degree (P.erase ρ) j := by
  rw [degree, degree, degree, filter_erase]
  by_cases hj : ρ j = none
  · rw [erase_eq_of_notMem (by simp [hj])]
    exact min_le_right _ _
  have hmem : ρ ∈ P.filter (fun σ => σ j ≠ none) := mem_filter.mpr ⟨hρ, hj⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
  have hs : (P.filter fun σ => σ i ≠ none) ⊂ (P.filter fun σ => σ j ≠ none) := by
    constructor
    · intro σ hσ
      obtain ⟨hp, hi⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨hp, by simp [fixed_of_singular h hu hji hc hp hi]⟩
    · intro hsub
      have hjpos : 0 < degree P j := card_pos.mpr ⟨ρ, hmem⟩
      obtain ⟨σ, hσ⟩ := card_pos.mp (h.isMinimalCover.both_signs rfl hjpos (!c))
      obtain ⟨hp, he⟩ := mem_filter.mp hσ
      have hi := (mem_filter.mp (hsub (mem_filter.mpr ⟨hp, by simp [he]⟩))).2
      simp [fixed_of_singular h hu hji hc hp hi] at he
  have := card_lt_card hs
  have := card_erase_add_one hmem
  omega

/-- A tight singular partition has a restriction with one fewer coordinate and one
fewer cell, still tight and with the same lower bound on all degrees. -/
theorem remove_singular {n d : ℕ} {P : Finset (PartialAssignment (Fin (n + 1)))}
    (h : IsPartition P) (ht : Tight P) (hs : ¬Nonsingular P) (hd : ∀ i, d ≤ degree P i) :
    ∃ Q : Finset (PartialAssignment (Fin n)), IsPartition Q ∧ Tight Q ∧
      Q.card + 1 = P.card ∧ ∀ i, d ≤ degree Q i := by
  unfold Nonsingular at hs
  push Not at hs
  obtain ⟨i, b, hs⟩ := hs
  have hp := tight_iff_degree_pos.mp ht
  have he := h.isMinimalCover.both_signs rfl (hp i) b
  have hone : (P.filter fun ρ => ρ i = some b).card = 1 := by omega
  obtain ⟨ρ, hr, hu⟩ := card_eq_one_iff_existsUnique.mp hone
  obtain ⟨hρ, hi⟩ := mem_filter.mp hr
  have unique (τ) (hτ : τ ∈ P) (hb : τ i = some b) : τ = ρ :=
    hu _ (mem_filter.mpr ⟨hτ, hb⟩)
  let proj (σ : PartialAssignment (Fin (n + 1))) : PartialAssignment (Fin n) := σ ∘ i.succAbove
  let lift (x : Fin n → Bool) := Fin.insertNth (α := fun _ => Bool) i (!b) x
  have face (σ) (hσ : σ ∈ P.erase ρ) (x) : σ.Agrees (lift x) ↔ (proj σ).Agrees x := by
    obtain ⟨hne, hσ⟩ := mem_erase.mp hσ
    simp only [Agrees, Fin.forall_iff_succAbove i, lift, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, proj, comp_apply]
    refine and_iff_right (fun c hc => Bool.not_eq_iff.mpr fun hbc => ?_)
    exact hne (unique _ hσ (hbc ▸ hc))
  have inj : Set.InjOn proj ↑(P.erase ρ) := by
    intro σ hσ τ hτ eq
    let x := (proj σ).fill fun _ => false
    have hx : (proj σ).Agrees x := agrees_fill _ _
    exact (h (lift x)).unique
      ⟨mem_of_mem_erase hσ, (face _ hσ _).mpr hx⟩
      ⟨mem_of_mem_erase hτ, (face _ hτ _).mpr (eq ▸ hx)⟩
  let Q := (P.erase ρ).image proj
  have bound (j : Fin n) : min (degree P i) (degree P (i.succAbove j)) ≤ degree Q j := by
    unfold Q degree
    rw [filter_image, card_image_of_injOn (inj.mono (filter_subset _ _))]
    exact degree_erase_singular h hρ unique (i.succAbove_ne j)
  refine ⟨Q, ?_, tight_iff_degree_pos.mpr fun j => (lt_min (hp _) (hp _)).trans_le (bound j),
    by rw [show Q.card = (P.erase ρ).card from card_image_of_injOn inj, card_erase_add_one hρ],
    fun j => (le_min (hd _) (hd _)).trans (bound j)⟩
  intro x
  obtain ⟨σ, ⟨hσ, hx⟩, hs⟩ := h (lift x)
  have hm : σ ∈ P.erase ρ := by
    refine mem_erase.mpr ⟨?_, hσ⟩
    rintro rfl
    simpa [lift] using hx i b hi
  refine ⟨proj σ, ⟨mem_image_of_mem _ hm, (face _ hm _).mp hx⟩, ?_⟩
  rintro τ ⟨hτ, ht⟩
  obtain ⟨τ, hmτ, rfl⟩ := mem_image.mp hτ
  exact congrArg proj (hs _ ⟨mem_of_mem_erase hmτ, (face _ hmτ _).mpr ht⟩)

end Cslib.BitString.SubcubePartition
