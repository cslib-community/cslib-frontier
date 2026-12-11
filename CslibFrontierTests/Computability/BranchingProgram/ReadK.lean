/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.ReadK
import CslibFrontier.Computability.BranchingProgram.TraceFrontier.IR
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for syntactic read-`k` branching programs and trace-frontier embedded rectangle covers
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.BranchingProgram.ReadK

open Cslib.BranchingPrograms Matrix

/-- A 2-node `NBP` reading coordinate `0` once is `IsReadK 1` and `IsReadOnce`. -/
theorem nbp_readOnce_example :
    let P : NBP (Fin 2) Bool 2 := .node .target [{ head := 0, label := some (0, true) }]
    P.IsReadK 1 ∧ P.IsReadOnce := by
  intro P
  refine ⟨by decide, ?_⟩
  exact (NBP.isReadK_one_iff_isReadOnce P).mp (by decide)

/-- An `NBP` testing coordinate `0` twice on a single path is `IsReadK 2` but not `IsReadK 1`. -/
theorem nbp_readTwo_not_readOne :
    let P : NBP (Fin 2) Bool 3 :=
      .node (.node .target [{ head := 0, label := some (0, true) }])
        [{ head := 1, label := some (0, false) }]
    P.IsReadK 2 ∧ ¬ P.IsReadK 1 := by
  intro P
  exact ⟨by decide, by decide⟩

/-- A deterministic `BranchingProgram` reading coordinate `0` and then `1` is `IsReadK 1`, as are
its complement and its translation to `NBP`. -/
theorem bp_readOne_compl_toNBP :
    let nodes : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node (.node (.node (.node .empty (.sink false)) (.sink true))
        (.branch 1 (fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
        (.branch 0 (fun b => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩))
    let P : BranchingProgram (Fin 2) Bool := { nodes := nodes, start := ⟨3, by decide⟩ }
    P.IsReadK 1 ∧ P.compl.IsReadK 1 ∧ P.toNBP.IsReadK 1 := by
  intro nodes P
  have hP : P.IsReadK 1 := by decide
  have hcompl : P.compl.IsReadK 1 := (BranchingProgram.isReadK_compl_iff 1 P).mpr hP
  exact ⟨hP, hcompl, hP.toNBP⟩

/-- Concrete `BalancedRectangle` witness on `Fin 2 → Bool` with `s = 1`. -/
def concreteBalancedRectangle : BalancedRectangle 2 Bool 1 where
  left := {0}
  right := {1}
  disjoint := by decide
  card_left := by decide
  card_right := by decide
  predLeft x := x 0 = true
  predRight x := x 1 = false
  indepLeft x y h := by simp [h 0 (by decide)]
  indepRight x y h := by simp [h 1 (by decide)]

theorem mem_concreteBalancedRectangle :
    (fun i : Fin 2 => if i = 0 then true else false) ∈ concreteBalancedRectangle.toSet := by
  simp [BalancedRectangle.toSet, concreteBalancedRectangle]

/-- Concrete membership and cardinality check for `reedSolomonCode 3 2 1`. -/
theorem reedSolomonCode_concrete :
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    (fun _ : Fin 2 => (1 : ZMod 3)) ∈ reedSolomonCode 3 2 1 ∧
      (reedSolomonCode 3 2 1).ncard = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [mem_reedSolomonCode_iff]
    exact ⟨Polynomial.C 1, by simp, fun _ => by simp⟩
  · simpa using card_reedSolomonCode (p := 3) (m := 2) (K := 1) (by decide) (by decide)

end CslibFrontierTests.Computability.BranchingProgram.ReadK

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

theorem ofBalancedRectangles_sample :
    ![true, false] ∈
      (EmbeddedRectCover.ofBalancedRectangles
        (fun _ : Fin 1 => ReadK.concreteBalancedRectangle)).accepted ∧
      ![false, false] ∉
        (EmbeddedRectCover.ofBalancedRectangles
          (fun _ : Fin 1 => ReadK.concreteBalancedRectangle)).accepted := by
  rw [EmbeddedRectCover.accepted_ofBalancedRectangles]
  simp [ReadK.concreteBalancedRectangle, BalancedRectangle.toSet]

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
