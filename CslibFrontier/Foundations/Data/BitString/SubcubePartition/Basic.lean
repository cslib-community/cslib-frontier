/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.BitString.Agree

/-!
# Partitions of the Boolean cube by partial assignments

Each partial assignment specifies the inputs agreeing with all its fixed bits. A partition
contains exactly one such assignment for every input. Interpreting a row as the falsifying
pattern of a clause gives the geometric form of an unsatisfiable hitting clause-set.

## Main definitions

* `Cslib.BitString.SubcubePartition.IsPartition` expresses exact coverage of the cube.
* `Cslib.BitString.SubcubePartition.Tight` requires each coordinate to occur.
* `Cslib.BitString.SubcubePartition.Nonsingular` requires two occurrences of each polarity.
* `Cslib.BitString.SubcubePartition.pointCount` counts cells fixing every coordinate.

## Main results

* `Cslib.BitString.SubcubePartition.card_filter_agrees` counts the inputs in a cell.
* `Cslib.BitString.SubcubePartition.IsPartition.volume` sums their volumes.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P : Finset (PartialAssignment ι)}

/-- Each word lies in exactly one cell of the family. -/
@[expose] def IsPartition (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ x : ι → Bool, ∃! ρ, ρ ∈ P ∧ ρ.Agrees x

/-- Each coordinate is fixed somewhere. -/
@[expose] def Tight (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ i, ∃ ρ ∈ P, ρ i ≠ none

/-- Each of the two bits at each coordinate occurs in at least two cells. -/
@[expose] def Nonsingular (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ i b, 2 ≤ (P.filter fun ρ => ρ i = some b).card

/-- Nonsingularity ensures the coordinate set has no unused variables. -/
theorem Nonsingular.tight (h : Nonsingular P) : Tight P := by
  intro i
  obtain ⟨ρ, hρ⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h i false))
  obtain ⟨hp, he⟩ := mem_filter.mp hρ
  exact ⟨ρ, hp, by simp [he]⟩

/-- Distinct cells in an exact partition give inconsistent answers at a common coordinate. -/
theorem IsPartition.conflict (h : IsPartition P) {ρ σ : PartialAssignment ι}
    (hr : ρ ∈ P) (hs : σ ∈ P) (hne : ρ ≠ σ) :
    ∃ i, ρ i ≠ none ∧ σ i ≠ none ∧ ρ i ≠ σ i := by
  by_contra! hno
  let x := ρ.fill (σ.fill fun _ => false)
  apply hne
  apply (h x).unique ⟨hr, ρ.agrees_fill _⟩
  refine ⟨hs, fun i b hi => ?_⟩
  by_cases hf : ρ i = none
  · exact (PartialAssignment.fill_of_eq_none hf _).trans (σ.agrees_fill _ i b hi)
  exact PartialAssignment.fill_of_eq_some ((hno i hf (by simp [hi])).trans hi) _

variable [Fintype ι]

/-- Exact coverage can be checked by counting the rows containing each input. -/
theorem isPartition_iff_card_filter :
    IsPartition P ↔ ∀ x : ι → Bool, (P.filter fun ρ => ρ.Agrees x).card = 1 := by
  simp only [IsPartition, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter]

/-- The number of singleton cells, equivalently the number of full clauses. -/
@[expose] def pointCount [DecidableEq ι] (P : Finset (PartialAssignment ι)) : ℕ :=
  (P.filter fun ρ => ρ.free = ∅).card

variable [DecidableEq ι]

/-- Any singleton cell fixes every coordinate, so a positive point count implies tightness. -/
theorem tight_of_pointCount_pos (hp : 0 < pointCount P) : Tight P := by
  obtain ⟨ρ, hρ⟩ := card_pos.mp hp
  obtain ⟨hP, hf⟩ := mem_filter.mp hρ
  exact fun i => ⟨ρ, hP, fun hi => by
    have := PartialAssignment.mem_free.mpr hi
    simp [hf] at this⟩

/-- Precisely the free bits can be chosen independently in a cell. -/
theorem card_filter_agrees (ρ : PartialAssignment ι) :
    (univ.filter ρ.Agrees).card = 2 ^ ρ.free.card := by
  let a := ρ.fill (fun _ => false)
  rw [← card_filter_forall_notMem_eq ρ.free a]
  refine congrArg card (filter_congr fun x _ => ⟨fun h i hi => ?_, fun h i b hi => ?_⟩)
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt PartialAssignment.mem_free.mpr hi)
    exact (h i b hb).trans (ρ.agrees_fill _ i b hb).symm
  · exact (h i (by simp [hi])).trans (ρ.agrees_fill _ i b hi)

omit [DecidableEq ι] in
/-- The cell sizes of a partition sum to the size of the cube. -/
theorem IsPartition.volume (h : IsPartition P) :
    ∑ ρ ∈ P, 2 ^ ρ.free.card = (2 : ℕ) ^ Fintype.card ι := by
  classical
  simp only [← card_filter_agrees, Finset.card_filter]
  rw [sum_comm]
  have one := isPartition_iff_card_filter.mp h
  simp only [Finset.card_filter] at one
  simp [one]

end Cslib.BitString.SubcubePartition
