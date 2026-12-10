/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.TraceFrontier.IR

/-!
# Tests for trace covers by embedded rectangles

Concrete `Fin 3 → Bool` and `Fin 2 → Bool` checks for `EmbeddedRectCover`, `toBalancedRectangle`,
`ofBalancedRectangles`, and `MultipartyTraceCover.toEmbeddedRectCover`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.TraceFrontier.IR

open Cslib.BranchingPrograms Cslib.BranchingPrograms.TraceFrontier Cslib.Circuits.Frontier Set

/-- Concrete 1-class cover on `Fin 3 → Bool` fixing `0 ↦ true`, `1 ↦ false`, `2 ↦ true`. -/
noncomputable def sampleCover : EmbeddedRectCover (Fin 3) Bool (Fin 1) 1 where
  fixed _ := {0}
  slice _ _ := true
  cut _ := {j | j.val = 1}
  sideA _ := {fun _ => false}
  sideB _ := {fun _ => true}
  le_ncard_cut _ := by
    have h : ({j : ↥(({(0 : Fin 3)} : Set (Fin 3))ᶜ) | j.val = 1} : Set _) =
        {⟨1, by decide⟩} := by
      ext ⟨j, hj⟩; simp [Fin.ext_iff]
    rw [h, ncard_singleton]
  le_ncard_compl_cut _ := by
    have h : ({j : ↥(({(0 : Fin 3)} : Set (Fin 3))ᶜ) | j.val = 1} : Set _)ᶜ =
        {⟨2, by decide⟩} := by
      ext ⟨j, hj⟩
      fin_cases j
      · exact False.elim (hj rfl)
      · simp
      · simp
    rw [h, ncard_singleton]

theorem sampleCover_accepted_and_card :
    let x : Fin 3 → Bool := ![true, false, true]
    x ∈ sampleCover.accepted ∧ x ∈ (sampleCover.toBalancedRectangle 0).toSet ∧
      (sampleCover.classSet 0).ncard = 1 := by
  intro x
  have hx : x ∈ sampleCover.classSet 0 := by
    refine ⟨funext fun ⟨j, hj⟩ => ?_, funext fun ⟨⟨j, hj₀⟩, hj⟩ => ?_,
      funext fun ⟨⟨j, hj₀⟩, hj⟩ => ?_⟩
    · simp only [sampleCover, mem_singleton_iff] at hj
      subst hj; rfl
    · have hj' : j = 1 := hj
      simp only [domRestrict_apply, hj', x]; rfl
    · simp only [sampleCover, mem_compl_iff, mem_singleton_iff] at hj₀ hj
      fin_cases j
      · exact False.elim (hj₀ rfl)
      · exact False.elim (hj rfl)
      · rfl
  refine ⟨mem_iUnion.2 ⟨0, hx⟩, ?_, ?_⟩
  · rwa [sampleCover.toBalancedRectangle_toSet 0]
  · rw [sampleCover.ncard_classSet 0]
    simp [sampleCover]

/-- Concrete `BalancedRectangle 2 Bool 1` compiled via `ofBalancedRectangles`. -/
def unitRect : Fin 1 → BalancedRectangle 2 Bool 1 := fun _ =>
  { left := {0}
    right := {1}
    disjoint := by decide
    card_left := by decide
    card_right := by decide
    predLeft x := x 0 = true
    predRight x := x 1 = false
    indepLeft _ _ h := by simp [h 0 (by decide)]
    indepRight _ _ h := by simp [h 1 (by decide)] }

theorem ofBalancedRectangles_sample :
    ![true, false] ∈ (EmbeddedRectCover.ofBalancedRectangles unitRect).accepted ∧
      ![false, false] ∉ (EmbeddedRectCover.ofBalancedRectangles unitRect).accepted := by
  rw [EmbeddedRectCover.accepted_ofBalancedRectangles]
  simp [unitRect, BalancedRectangle.toSet]

/-- Concrete 3-party NIH cover on `Fin 3 → Bool` reduced to a 2-block cover. -/
noncomputable def sampleMultiparty : MultipartyTraceCover (Fin 3) Bool (Fin 1) 3 1 where
  fixed _ := ∅
  slice _ j := False.elim j.property
  party _ j := j.val
  side _ k := {fun _ => decide (k = 0)}
  le_ncard_party _ k := by
    have h : ((fun j : ↥(∅ : Set (Fin 3))ᶜ => j.val) ⁻¹' {k}) = {⟨k, by simp⟩} := by
      ext ⟨j, hj⟩; simp
    rw [h, ncard_singleton]

theorem multiparty_toEmbedded_sample :
    let x : Fin 3 → Bool := ![true, false, false]
    x ∈ (sampleMultiparty.toEmbeddedRectCover (k₀ := 0) (k₁ := 1) (by decide)).accepted := by
  intro x
  rw [sampleMultiparty.accepted_toEmbeddedRectCover (k₀ := 0) (k₁ := 1) (by decide)]
  refine mem_iUnion.2
    ⟨0, funext fun j => False.elim j.property, fun k => funext fun ⟨⟨j, hj⟩, hjk⟩ => ?_⟩
  simp only [Set.domRestrict_apply, Set.mem_preimage, Set.mem_singleton_iff] at hjk ⊢
  subst hjk
  fin_cases j <;> simp [sampleMultiparty, x]

end CslibFrontierTests.Computability.BranchingProgram.TraceFrontier.IR
