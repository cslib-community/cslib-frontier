/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import CslibFrontier.Foundations.Combinatorics.IntervalBundling
import Mathlib.Data.Fin.VecNotation
import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Combinatorics.ConflictDeletion
import CslibFrontier.Foundations.Combinatorics.PermutationPattern.SlabCapture

/-!
# Tests for interval bundling, conflict deletion, slab capture, and snapshot counting

Concrete computed witnesses (`decide`) for `IntervalBundling`, `markersInColour`,
`conflictsInColour`, `conflictSurvivors`, `columnPatternInflation`,
`ColumnPatternSlabCaptureOrConflict`, `sevenColumnPattern`, `localChildBand`, `SameEmptyGap`,
`uniformGapSlots`, `representativesInKeyBand`, `IsCoarseRightwardFamily`,
`IsParentFilteredFamily`, `sourceCell`, and `representativesInSourceCell`.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib
open Cslib.ConflictDeletion
open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry

/-- Sample concrete `IntervalBundling` witness on `(0, 3]`, `(1, 4]`, and `(3, 5]` with
two disjoint selected representatives `{0, 2}`. -/
private def sampleIntervalBundling :
    IntervalBundling ({0, 1, 2} : Finset (Fin 3)) ![0, 1, 3] ![3, 4, 5] where
  representatives := {0, 2}
  representatives_subset := by decide
  assign := ![0, 0, 2]
  assign_mem := by decide
  contains_assigned := by decide
  representatives_disjoint := by decide

example :
    (∀ x ∈ ({0, 1, 2} : Finset (Fin 3)),
      sampleIntervalBundling.assign x ∈ sampleIntervalBundling.representatives ∧
      ![0, 1, 3] x < ![3, 4, 5] (sampleIntervalBundling.assign x) ∧
      ![3, 4, 5] (sampleIntervalBundling.assign x) ≤ ![3, 4, 5] x) ∧
    (∀ p ∈ sampleIntervalBundling.representatives,
      ∀ q ∈ sampleIntervalBundling.representatives,
        p ≠ q → ![3, 4, 5] p ≤ ![0, 1, 3] q ∨ ![3, 4, 5] q ≤ ![0, 1, 3] p) :=
  ⟨fun x hx => ⟨sampleIntervalBundling.assign_mem x hx,
      sampleIntervalBundling.contains_assigned x hx⟩,
    sampleIntervalBundling.representatives_disjoint⟩

/-- Concrete `Finset` evaluations of `markersInColour`, `conflictsInColour`, and
`conflictSurvivors` on a 3-marker, 2-colour instance with one monochromatic and one bichromatic
conflict. -/
example :
    let row : Fin 3 → Fin 3 := ![0, 1, 2]
    let colour : Fin 3 → Fin 2 := ![0, 0, 1]
    let edge : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (1, 2)]
    let head : Fin 2 → Fin 3 := ![0, 1]
    markersInColour row colour 0 = {0, 1} ∧
    conflictsInColour edge colour 0 = {0} ∧
    conflictSurvivors row edge head colour 0 = {1} ∧
    conflictSurvivors row edge head colour 1 = {2} := by
  decide

/-- Concrete `columnPatternInflation` evaluation for the non-self-inverse 3-cycle `π = pattern231`
(`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`, so `π.symm` is `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`) and `Q = ![0, 1]`, distinguishing the
inverse column-to-row-block convention `j ↦ π.symm j` from `j ↦ π j`. -/
example :
    let f := columnPatternInflation pattern231 (![0, 1] : Fin 2 → Fin 2)
    f 0 = 4 ∧ f 1 = 5 ∧ f 2 = 0 ∧ f 3 = 1 ∧ f 4 = 2 ∧ f 5 = 3 := by
  decide

/-- Concrete `ColumnPatternSlabCaptureOrConflict` witness with an empty conflict graph
(`I := Empty`) that genuinely exercises half-open slab capture
`(bandEnd (rows 0), bandEnd (rows 1)] = (1, 2]`, together with a negative check showing `1` fails
the strict lower endpoint. -/
example :
    ColumnPatternSlabCaptureOrConflict (α := Fin 2) (β := Fin 3) (V := Fin 2)
      (M := Fin 2) (I := Empty) (![0, 1] : Fin 2 → Fin 2) id (![1, 2] : Fin 2 → Fin 3)
      {(0, 2)} ![0, 1] ![0, 1] Empty.elim Empty.elim ∧
    ¬ ColumnPatternSlabCaptureOrConflict (α := Fin 2) (β := Fin 3) (V := Fin 2)
      (M := Fin 2) (I := Empty) (![0, 1] : Fin 2 → Fin 2) id (![1, 2] : Fin 2 → Fin 3)
      {(0, 1)} ![0, 1] ![0, 1] Empty.elim Empty.elim := by
  constructor
  · intro rows cols hrows hcols _
    have hr0 : rows ⊥ = 0 := by
      have := hrows (by decide : (0 : Fin 2) < 1)
      change rows 0 = 0
      omega
    have hr1 : rows ⊤ = 1 := by
      have := hrows (by decide : (0 : Fin 2) < 1)
      change rows 1 = 1
      omega
    have hc0 : cols ⊥ = 0 := by
      have := hcols (by decide : (0 : Fin 2) < 1)
      change cols 0 = 0
      omega
    have hc1 : cols ⊤ = 1 := by
      have := hcols (by decide : (0 : Fin 2) < 1)
      change cols 1 = 1
      omega
    refine Or.inl ⟨(0, 2), by decide, ?_, ?_, ?_, ?_⟩
    · rw [hc0]; decide
    · rw [hc1]; decide
    · rw [hr0]; decide
    · rw [hr1]; decide
  · intro h
    rcases h id id strictMono_id strictMono_id
        (fun j => match j with | 0 => by decide | 1 => by decide) with
      ⟨p, hp, _, _, hlo, _⟩ | ⟨i, _⟩
    · simp only [Finset.mem_singleton] at hp
      subst hp
      change ![1, 2] (0 : Fin 2) < 1 at hlo
      revert hlo
      decide
    · exact Empty.elim i

/-- Shape and values of `sevenColumnPattern : Fin 7 → Fin 2`. -/
example :
    sevenColumnPattern 0 = 0 ∧ sevenColumnPattern 1 = 0 ∧
    sevenColumnPattern 2 = 1 ∧ sevenColumnPattern 3 = 1 ∧
    sevenColumnPattern 4 = 1 ∧ sevenColumnPattern 5 = 0 ∧
    sevenColumnPattern 6 = 0 := by
  decide

/-- Concrete `localChildBand`, `SameEmptyGap`, `uniformGapSlots`, and `representativesInKeyBand`
evaluations. -/
example :
    localChildBand 2 3 1 (9 : Fin 10) = (1 : Fin 3) ∧
    SameEmptyGap ({(1, 0)} : Finset (ℕ × ℕ)) 0 2 3 ∧
    ¬ SameEmptyGap ({(1, 0)} : Finset (ℕ × ℕ)) 0 0 2 ∧
    uniformGapSlots ({(0, 0)} : Finset (ℕ × ℕ)) 2 = {(0, 0), (0, 1), (1, 0)} ∧
    representativesInKeyBand 2 ({((0 : Fin 4), 1), ((1 : Fin 4), 2), ((2 : Fin 4), 3)} :
      Finset (Point 4)) 1 = {((2 : Fin 4), 3)} := by
  dsimp only [SameEmptyGap]
  decide

/-- Concrete non-empty witness satisfying both `IsCoarseRightwardFamily` (with shared child
`sourceVertex` and disjoint rightward rays) and `IsParentFilteredFamily`. -/
example :
    let X : List (Fin 8) := [0, 4, 0, 4]
    let G : History 8 := {(2, 1), (6, 1), (2, 3), (6, 4)}
    let E : Finset (Point 8) := {(2, 3), (6, 4)}
    IsCoarseRightwardFamily X 1 G E ∧
    IsParentFilteredFamily X 1 2 G E ∧
    sourceVertex X 1 G (2, 3) = sourceVertex X 1 G (6, 4) := by
  intro X G E
  refine ⟨⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide⟩
  · intro p hp
    rw [mem_strictlyVisible]
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨by decide, 2, by decide, rfl, by decide, by decide, fun y hy hne => ?_⟩
      have hy' : y = 0 ∨ y = 1 := by decide +revert
      rcases hy' with rfl | rfl <;> decide
    · refine ⟨by decide, 3, by decide, rfl, by decide, by decide, fun y hy hne => ?_⟩
      have hy' : y = 4 ∨ y = 5 := by decide +revert
      rcases hy' with rfl | rfl <;> decide
  · intro p hp q hq hpq _
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact (hpq rfl).elim

/-- Concrete `sourceCell` and `representativesInSourceCell` evaluations on a non-empty history. -/
example :
    let G : History 4 := {((0 : Fin 4), 4)}
    let E : Finset (Point 4) := {((0 : Fin 4), 5), ((3 : Fin 4), 5)}
    sourceCell G 2 ((0 : Fin 4), 5) = (0, 1) ∧
    representativesInSourceCell G 2 E (0, 1) = {((0 : Fin 4), 5)} := by
  decide

end Cslib.DataStructure.SplayTree.Geometry.Tests
