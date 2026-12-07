/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Geometry.Traversal
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for weakly visible linear bounds and pattern-avoiding Greedy BST

Checked witnesses for `pattern231`, `containsPermutation_initialGrid_iff`,
`avoidsPermutation231_preorder`, `WeaklyVisible` / `strictlyVisible` (including repeated keys),
and concrete `positiveRowCostFrom` / `positiveRowCost` evaluations.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.DataStructure.SearchTree
open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 3-node ordered path BST on `Fin 3` (`0 → 2 → 1`). -/
private def samplePathTree : BinaryTree (Fin 3) :=
  .node 0 .nil (.node 2 (.node 1 .nil .nil) .nil)

private theorem samplePathTree_ordered : Ordered samplePathTree := by
  simp [samplePathTree, Ordered, elements]

/-- Concrete `pattern231` coordinates: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`. -/
example : pattern231 0 = 1 ∧ pattern231 1 = 2 ∧ pattern231 2 = 0 := by
  decide

/-- Positive `ContainsListPattern ↔ ContainsPermutation (initialGrid X)` witness on `[1, 2, 0]`. -/
example : ContainsPermutation pattern231 (initialGrid ([1, 2, 0] : List (Fin 3))) := by
  rw [containsPermutation_initialGrid_iff]
  refine ⟨Fin.val, id, Fin.val_strictMono, strictMono_id, fun i => ?_⟩
  fin_cases i <;> rfl

/-- Negative `ContainsListPattern ↔ ContainsPermutation (initialGrid X)` witness on `[1, 0, 2]`. -/
example : AvoidsPermutation pattern231 (initialGrid ([1, 0, 2] : List (Fin 3))) := by
  rw [avoidsPermutation_initialGrid_iff]
  rintro ⟨time, key, htime, hkey, hmem⟩
  have h01 := htime (by decide : (0 : Fin 3) < 1)
  have h12 := htime (by decide : (1 : Fin 3) < 2)
  have ht2 : time 2 < 3 := by
    have := List.getElem?_eq_some_iff.mp (hmem 2)
    simpa using this.1
  have ht0 : time 0 = 0 := by omega
  have ht1 : time 1 = 1 := by omega
  have ht2' : time 2 = 2 := by omega
  have h0 := hmem 0
  have h1 := hmem 1
  simp only [ht0, show pattern231 0 = 1 from by decide] at h0
  simp only [ht1, show pattern231 1 = 2 from by decide] at h1
  have hk0 : key 1 = 1 := by simpa using h0.symm
  have hk1 : key 2 = 0 := by simpa using h1.symm
  exact (not_lt_of_gt (hkey (by decide : (1 : Fin 3) < 2))) (by simp [hk0, hk1])

/-- Preorder traversal of `samplePathTree` avoids `pattern231` on `initialGrid`. -/
example : AvoidsPermutation pattern231 (initialGrid (preorder samplePathTree)) :=
  avoidsPermutation231_preorder samplePathTree_ordered

/-- Concrete `WeaklyVisible` and `strictlyVisible` witness. -/
example : WeaklyVisible ([0, 2] : List (Fin 3)) ({(0, 1), (0, 2), (2, 2)} : History 3) ∧
    ((0 : Fin 3), (2 : ℤ)) ∈
      strictlyVisible ([0, 2] : List (Fin 3)) ({(0, 1), (0, 2), (2, 2)} : History 3) := by
  constructor
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl, fun hne => (hne rfl).elim⟩
    · refine ⟨1, by decide, rfl, fun _ y hy => ?_⟩
      have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hy' with rfl | rfl | rfl <;> decide
    · exact ⟨1, by decide, rfl, fun hne => (hne rfl).elim⟩
  · rw [mem_strictlyVisible]
    refine ⟨by decide, 1, by decide, rfl, by decide, by decide, fun y _ hne => ?_⟩
    have hy : y = 1 ∨ y = 2 := by
      have : y.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    rcases hy with rfl | rfl <;> decide

/-- Concrete `positiveRowCostFrom` evaluation on `(initialHeights samplePathTree,
preorder samplePathTree)`. -/
example : positiveRowCostFrom (initialHeights samplePathTree) (preorder samplePathTree) = 6 := by
  decide

/-- Concrete `WeaklyVisible`, `strictlyVisible`, and `positiveRowCost` witnesses on a list with
repeated keys (`X = [0, 2, 0]`, `X.length = 3`). -/
example :
    ([0, 2, 0] : List (Fin 3)).length = 3 ∧
    positiveRowCost ([0, 2, 0] : List (Fin 3)) = 4 ∧
    WeaklyVisible ([0, 2, 0] : List (Fin 3)) ({(0, 1), (0, 2), (2, 2), (0, 3)} : History 3) ∧
    ((0 : Fin 3), (2 : ℤ)) ∈
      strictlyVisible ([0, 2, 0] : List (Fin 3))
        ({(0, 1), (0, 2), (2, 2), (0, 3)} : History 3) := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl, fun hne => (hne rfl).elim⟩
    · refine ⟨1, by decide, rfl, fun _ y hy => ?_⟩
      fin_cases y <;> revert hy <;> decide
    · exact ⟨1, by decide, rfl, fun hne => (hne rfl).elim⟩
    · exact ⟨2, by decide, rfl, fun hne => (hne rfl).elim⟩
  · rw [mem_strictlyVisible]
    refine ⟨by decide, 1, by decide, rfl, by decide, by decide, fun y _ hne => ?_⟩
    have hy : y = 1 ∨ y = 2 := by
      have : y.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    rcases hy with rfl | rfl <;> decide

end Cslib.DataStructure.SplayTree.Geometry.Tests
