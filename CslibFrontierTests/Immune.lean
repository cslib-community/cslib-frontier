/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.PolySpaceCore
import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore
import CslibFrontier.Computability.Complexity.Classes.Space.Countable
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontierTests.Halting

/-! Immunity and polynomial-space complexity-core boundary witnesses on small classes,
`even_length` in `P ⊆ PSPACE`, `TQBF`, `EXPSPACE \ PSPACE`, `haltingProblem`, and
`BiImmune.language`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Immune

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

example {A : Set ℕ} (hA : A.Infinite) (C : Set (Set ℕ)) :
    IsImmune {B | B.Finite} A ∧
    ¬ IsImmune C ∅ ∧
    ¬ IsImmune ({Set.univ} : Set (Set ℕ)) Set.univ ∧
    ¬ IsBiImmune C Set.univ ∧
    ¬ IsImmune (P encBits) (Set.univ : Set (List Bool)) :=
  ⟨isImmune_iff.mpr ⟨hA, fun _ hB _ => hB⟩,
   fun h => h.infinite Set.finite_empty,
   fun h => h.notMem rfl,
   fun h => h.isImmune_compl.infinite (by simp),
   fun h => h.notMem univ_mem_P⟩

theorem even_length_mem_P : {w : List Bool | w.length % 2 = 0} ∈ P encBits :=
  ⟨fun w => decide (w.length % 2 = 0), by fun_prop, fun _ => by simp⟩

theorem even_length_infinite : {w : List Bool | w.length % 2 = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate (2 * n) false)
    (fun m n h => by simpa using congrArg List.length h) fun n => by simp

/-- The empty word, at stage `0`, lies outside `BiImmune.language`. -/
example : [] ∉ BiImmune.language := by
  have h0 : Ladner.index [] = 0 := by decide
  rw [BiImmune.mem_language_iff, h0]
  have := BiImmune.act_le 0
  omega

/-- `BiImmune.language` meets both the infinite `P`-language `even_length` and its complement. -/
example : ∃ w ∈ BiImmune.language, w.length % 2 = 0 ∧
    ∃ w' ∉ BiImmune.language, w'.length % 2 = 0 := by
  obtain ⟨⟨w, hw, hwL⟩, ⟨w', hw', hw'L⟩⟩ :=
    isBiImmune_P_iff.mp BiImmune.isBiImmune_language _ even_length_mem_P even_length_infinite
  exact ⟨w, hwL, hw, w', hw'L, hw'⟩

/-- `PSPACE` boundary witnesses: `PSPACE` is countable, `even_length` is a decidable member of
`PSPACE` with only finite `PSPACE`-cores, and `Set.univ` is not `PSPACE`-bi-immune. -/
theorem pspace_core_finite_boundaries (X : Set (List Bool))
    (hX : IsPolySpaceCore encBits {w : List Bool | w.length % 2 = 0} X) :
    (PSPACE encBits).Countable ∧
    IsDecidable {w : List Bool | w.length % 2 = 0} encBits ∧
    X.Finite ∧ ¬ IsBiImmune (PSPACE encBits) Set.univ := by
  have hevenPS : {w : List Bool | w.length % 2 = 0} ∈ PSPACE encBits :=
    P_subset_PSPACE even_length_mem_P
  refine ⟨countable_PSPACE encBits, isDecidable_of_mem_PSPACE hevenPS,
    hX.finite_of_mem_PSPACE hevenPS, fun hbi => ?_⟩
  exact (isBiImmune_iff.mp hbi).1.notMem (P_subset_PSPACE univ_mem_P)

/-- No machine decides the halting problem, so every set is vacuously a machine-level
polynomial-space core of it. -/
theorem haltingProblem_isPolySpaceCore (X : Set (List Bool × List Bool)) :
    IsPolySpaceCore (encProd encBits encBits) haltingProblem X := by
  refine isPolySpaceCore_iff.mpr fun k State _ tm htm => ?_
  exact absurd (isDecidable_iff_isComputable_indicator.mpr
    (isComputable_iff.mpr ⟨k, State, inferInstance, tm, htm⟩)) not_isDecidable_haltingProblem

/-- The description of a machine that halts at once on every input, with output `[true]`. -/
noncomputable def answerDesc : List Bool :=
  Universal.eDesc (Universal.desc Halting.unitNum Universal.eBit (Halting.answer true))

/-- The instances pairing `answerDesc` with every input. -/
def answerInstances : Set (List Bool × List Bool) := {p | p.1 = answerDesc}

/-- **Decidability is essential in `isPolySpaceCore_iff_isComplexityCore`**: `answerInstances` is
an infinite `PSPACE` subset of the halting problem, so it is a machine-level polynomial-space core
of the halting problem but not a complexity core of it for `PSPACE`. -/
theorem answerInstances_isPolySpaceCore_not_isComplexityCore :
    answerInstances ⊆ haltingProblem ∧ answerInstances.Infinite ∧
    answerInstances ∈ PSPACE (encProd encBits encBits) ∧
    IsPolySpaceCore (encProd encBits encBits) haltingProblem answerInstances ∧
    ¬ IsComplexityCore (PSPACE (encProd encBits encBits)) haltingProblem answerInstances := by
  have hsub : answerInstances ⊆ haltingProblem := by
    rintro ⟨_, x⟩ rfl
    exact (desc_mem_haltingProblem_iff Halting.unitNum (Halting.answer true) x).mpr
      (Halting.answer_computes true x).halts
  have hinf : answerInstances.Infinite :=
    Set.infinite_of_injective_forall_mem (Prod.mk_right_injective _) fun _ => rfl
  have hPS : answerInstances ∈ PSPACE (encProd encBits encBits) :=
    P_subset_PSPACE
      ⟨fun p => decide (p.1 = answerDesc), by fun_prop, fun _ => by simp [answerInstances]⟩
  refine ⟨hsub, hinf, hPS, haltingProblem_isPolySpaceCore _, fun h => hinf ?_⟩
  simpa using isComplexityCore_iff.mp h _ hPS (.inl hsub)

/-- Unconditional `EXPSPACE \ PSPACE` core witness, and both sides of `TQBF`: its
polynomial-space cores are finite, and under `P ≠ PSPACE` it has an infinite polynomial-time
core. -/
theorem expspace_and_tqbf_core_witnesses :
    (∃ A ∈ EXPSPACE encBits, ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧
      IsPolySpaceCore encBits A X ∧ IsComplexityCore (PSPACE encBits) A X ∧
      IsPolyTimeCore encBits A X) ∧
    (∀ Y, IsPolySpaceCore encQBF TQBF Y → Y.Finite) ∧
    (P encBits ≠ PSPACE encBits → ∃ Y ⊆ TQBF, Y.Infinite ∧ IsPolyTimeCore encQBF TQBF Y) := by
  obtain ⟨A, hA, X, hXA, hinf, hdec, hcore⟩ :=
    exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore
  exact ⟨⟨A, hA, X, hXA, hinf, hdec, hcore,
    hcore.isComplexityCore (isDecidable_of_mem_EXPSPACE hA), hcore.isPolyTimeCore⟩,
    fun _ hY => hY.finite_of_mem_PSPACE TQBF_pspaceComplete.1,
    fun hne => TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne⟩

/-- Concrete requirement and core checks and external `module`-mode client exercise of the
`RecursiveSpaceCore` and `RecursiveCore` interfaces. -/
theorem recursiveSpaceCore_and_recursiveCore_client
    (d : Universal.Desc)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool d w t = some (indicator Set.univ w))
    {A : Set (List Bool)} (hdecA : IsDecidable A encBits) (hnotPS : A ∉ PSPACE encBits)
    (dA : Universal.Desc)
    (hcA : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool dA w t = some (indicator A w)) :
    RecursiveSpaceCore.requirement 0 ∈ PSPACE encBits ∧
    (∃ e, RecursiveSpaceCore.requirement e = {w : List Bool | w.length % 2 = 0}) ∧
    RecursiveSpaceCore.selected d ∈ EXPSPACE encBits ∧
    IsDecidable (RecursiveSpaceCore.selected d) encBits ∧
    (RecursiveSpaceCore.core d Set.univ).Finite ∧
    (RecursiveSpaceCore.core dA A ⊆ A ∧ (RecursiveSpaceCore.core dA A).Infinite ∧
      IsDecidable (RecursiveSpaceCore.core dA A) encBits ∧
      IsComplexityCore (PSPACE encBits) A (RecursiveSpaceCore.core dA A)) ∧
    RecursiveCore.selected d ∈ E encBits := by
  obtain ⟨e, -, he⟩ := RecursiveSpaceCore.exists_requirement_eq
    (P_subset_PSPACE even_length_mem_P) 0
  have hfin : (RecursiveSpaceCore.core d Set.univ).Finite :=
    (RecursiveSpaceCore.isComplexityCore_core hc).finite_of_mem
      (P_subset_PSPACE univ_mem_P) (P_subset_PSPACE (compl_mem_P univ_mem_P))
  have hcoreA : RecursiveSpaceCore.core dA A ⊆ A ∧ (RecursiveSpaceCore.core dA A).Infinite ∧
      IsDecidable (RecursiveSpaceCore.core dA A) encBits ∧
      IsComplexityCore (PSPACE encBits) A (RecursiveSpaceCore.core dA A) :=
    ⟨RecursiveSpaceCore.core_subset dA A, RecursiveSpaceCore.infinite_core hcA hnotPS,
      RecursiveSpaceCore.isDecidable_core dA hdecA, RecursiveSpaceCore.isComplexityCore_core hcA⟩
  exact ⟨RecursiveSpaceCore.requirement_mem_PSPACE 0, ⟨e, he⟩,
    RecursiveSpaceCore.selected_mem_EXPSPACE d, RecursiveSpaceCore.isDecidable_selected d,
    hfin, hcoreA, RecursiveCore.selected_mem_E d⟩

/-- Remaining public `IsPolySpaceCore` equivalence, bi-immunity, and hardness API checks in
external `module` mode. -/
theorem polySpaceCore_equivalences_and_hardness
    {β : Type} {enc : β ↪ List Bool} {B : Set β} (hB : IsDecidable B enc)
    {C : Set (List Bool)} (hCdec : IsDecidable C encBits)
    (hCbi : IsBiImmune (PSPACE encBits) C)
    (hEXP : PolyTimeHard @EXPSPACE enc B) (hPS : PSPACEHard enc B) :
    (∀ X, IsPolySpaceCore enc B X ↔ IsComplexityCore (PSPACE enc) B X) ∧
    (C ∉ PSPACE encBits ∧ IsPolySpaceCore encBits C Set.univ ∧ C.Infinite ∧ Cᶜ.Infinite) ∧
    (B ∉ PSPACE enc ↔ ∃ X ⊆ B, X.Infinite ∧ IsPolySpaceCore enc B X) ∧
    (B ∉ PSPACE enc ↔ ∃ X ⊆ B, X.Infinite ∧ IsComplexityCore (PSPACE enc) B X) ∧
    (∃ X ⊆ B, X.Infinite ∧ IsPolySpaceCore enc B X) ∧
    (P encBits ≠ PSPACE encBits → ∃ X ⊆ B, X.Infinite ∧ IsPolyTimeCore enc B X) ∧
    (C ∉ PSPACE encBits ↔
      ∃ X ⊆ C, X.Infinite ∧ IsDecidable X encBits ∧ IsPolySpaceCore encBits C X) := by
  have hnotPS : C ∉ PSPACE encBits := hCbi.isImmune.notMem
  have hbi := (isBiImmune_PSPACE_iff_isPolySpaceCore_univ hCdec).mp hCbi
  exact ⟨fun _ => isPolySpaceCore_iff_isComplexityCore hB,
    ⟨hnotPS, hbi.2.2, hbi.1, hbi.2.1⟩,
    notMem_PSPACE_iff_exists_infinite_isPolySpaceCore,
    notMem_PSPACE_iff_exists_infinite_isComplexityCore,
    hEXP.exists_infinite_isPolySpaceCore_EXPSPACE,
    fun hne => hPS.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne,
    notMem_PSPACE_iff_exists_infinite_isDecidable_isPolySpaceCore hCdec⟩

end CslibFrontierTests.Immune
