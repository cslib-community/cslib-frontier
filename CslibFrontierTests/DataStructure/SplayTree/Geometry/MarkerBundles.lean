/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Combinatorics.ConflictDeletion
import CslibFrontier.Foundations.Combinatorics.IntervalBundling
import CslibFrontier.Foundations.Combinatorics.PermutationPattern.SlabCapture
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for interval bundling, conflict deletion, slab capture, and snapshot counting

Concrete computed witnesses (`decide`) for `IntervalBundling`, `markersInColour`,
`conflictsInColour`, `conflictSurvivors`, `columnPatternInflation`, `sevenColumnPattern`,
`localChildBand`, `SameEmptyGap`, `uniformGapSlots`, `representativesInKeyBand`, `sourceCell`,
and `representativesInSourceCell`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib
open Cslib.ConflictDeletion
open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry

/-- Explicit concrete `IntervalBundling` witness on `(0, 3]`, `(1, 4]`, and `(3, 5]` with
two disjoint selected representatives `{0, 2}`. -/
example :
    let B : IntervalBundling ({0, 1, 2} : Finset (Fin 3)) ![0, 1, 3] ![3, 4, 5] :=
      { representatives := {0, 2}
        representatives_subset := by decide
        assign := ![0, 0, 2]
        assign_mem := by decide
        contains_assigned := by decide
        representative_fixed := by decide
        representatives_disjoint := by decide }
    B.representatives.card = 2 := by
  decide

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

/-- Concrete `columnPatternInflation` evaluation for `π = Equiv.swap 0 1` and `Q = ![0, 1]`
across all four columns of `Fin (2 * 2)`. -/
example :
    let f := columnPatternInflation (Equiv.swap (0 : Fin 2) 1) (![0, 1] : Fin 2 → Fin 2)
    f 0 = 2 ∧ f 1 = 3 ∧ f 2 = 0 ∧ f 3 = 1 := by
  decide

/-- Shape and values of `sevenColumnPattern : Fin 7 → Fin 2`. -/
theorem sevenColumnPattern_shape :
    sevenColumnPattern 0 = 0 ∧ sevenColumnPattern 1 = 0 ∧
    sevenColumnPattern 2 = 1 ∧ sevenColumnPattern 3 = 1 ∧
    sevenColumnPattern 4 = 1 ∧ sevenColumnPattern 5 = 0 ∧
    sevenColumnPattern 6 = 0 := by
  decide

/-- Concrete `localChildBand`, `SameEmptyGap`, `uniformGapSlots`, and `representativesInKeyBand`
evaluations. -/
example :
    localChildBand 2 3 1 (by decide) (9 : Fin 10) = (1 : Fin 3) ∧
    SameEmptyGap ({(1, 0)} : Finset (ℕ × ℕ)) 0 2 3 ∧
    ¬ SameEmptyGap ({(1, 0)} : Finset (ℕ × ℕ)) 0 0 2 ∧
    uniformGapSlots ({(0, 0)} : Finset (ℕ × ℕ)) 2 = {(0, 0), (0, 1), (1, 0)} ∧
    representativesInKeyBand 2 ({((0 : Fin 4), 1), ((1 : Fin 4), 2), ((2 : Fin 4), 3)} :
      Finset (Point 4)) 1 = {((2 : Fin 4), 3)} := by
  dsimp only [SameEmptyGap]
  decide

/-- Concrete `sourceCell` and `representativesInSourceCell` evaluations on a non-empty history. -/
example :
    let G : History 4 := {((0 : Fin 4), 4)}
    let E : Finset (Point 4) := {((0 : Fin 4), 5), ((3 : Fin 4), 5)}
    sourceCell G 2 ((0 : Fin 4), 5) = (0, 1) ∧
    representativesInSourceCell G 2 E (0, 1) = {((0 : Fin 4), 5)} := by
  decide

end Cslib.DataStructure.SplayTree.Geometry.Tests
