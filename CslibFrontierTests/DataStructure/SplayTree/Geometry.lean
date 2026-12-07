/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
import Mathlib.Data.Finset.Card

/-!
# Tests for `SearchTree.Traversal` and `SplayTree.Geometry`

Checked witnesses for BST inorder/preorder traversals, `Ordered.avoids231_preorder`, `Avoids231`
negative instances, zero-based `depth`, Greedy BST outward-record vs empty-rectangle equivalence,
`initialStack` representation, and `WeaklyVisible` / `IsStrictlyVisible` boundaries.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.DataStructure.SearchTree
open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 3-node ordered BST on `Fin 3` rooted at `1` with children `0` and `2`. -/
@[expose] def sampleTree : BinaryTree (Fin 3) :=
  .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)

theorem sampleTree_ordered : Ordered sampleTree := by
  simp [sampleTree, Ordered, elements]

theorem sampleTree_elements : elements sampleTree = Finset.univ := by
  ext x
  simp only [sampleTree, elements, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
    or_false, Finset.mem_univ, iff_true]
  omega

/-- Preorder traversal of `sampleTree` is `[1, 0, 2]` and avoids `231`. -/
theorem sampleTree_preorder_eq : preorder sampleTree = [1, 0, 2] := rfl

theorem sampleTree_preorder_avoids231 : Avoids231 (preorder sampleTree) :=
  sampleTree_ordered.avoids231_preorder

/-- Negative witness: `[1, 2, 0]` contains the pattern `231` at indices `(0, 1, 2)`. -/
theorem not_avoids231_example : ¬ Avoids231 ([1, 2, 0] : List (Fin 3)) := fun h =>
  h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Depth checks on `sampleTree`: root `1` has depth `0`, leaves `0` and `2` have depth `1`. -/
example : depth sampleTree 1 = 0 := rfl
example : depth sampleTree 0 = 1 := rfl
example : depth sampleTree 2 = 1 := rfl
example : maxDepth sampleTree = 1 := by decide

/-- Initial stack representation check on `sampleTree`. -/
example : heightsOf (initialStack sampleTree) = initialHeights sampleTree :=
  heightsOf_initialStack sampleTree

/-- Concrete Greedy execution from `emptyHeights 3` on `[0, 2, 1]`:
row 1 touches `{0}`, row 2 touches `{0, 2}`, row 3 touches `{0, 1, 2}` (total cost `6`). -/
example : positiveRowCost ([0, 2, 1] : List (Fin 3)) = 6 := by decide

/-- Exact positive-row cardinality matches `positiveRowCostFrom` on `sampleTree`. -/
example :
    ((accumulatedHistoryFrom (initialStack sampleTree) (initialHeights sampleTree) 1
        ([0, 2, 1] : List (Fin 3))).filter fun p => 0 < p.2).card =
      positiveRowCostFrom (initialHeights sampleTree) ([0, 2, 1] : List (Fin 3)) :=
  card_positive_accumulatedHistoryFrom_one _ (initialStack_historyBelow_one sampleTree)

/-- Empty-rectangle witness on row 2 after touching `(0, 1)`: accessing `2` touches `0`. -/
example : historyGeometricTouched ({(0, 1)} : History 3) 2 2 0 := by
  have hrep : Represents ({(0, 1)} : History 3) (heightsOf {(0, 1)}) :=
    represents_heightsOf _
  have hbelow : HistoryBelow ({(0, 1)} : History 3) 2 := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    omega
  exact (mem_touchSet_iff_historyGeometricTouched hrep hbelow).mp (by decide)

/-- Nonpositive rows fall outside `1..X.length`, so `accessColAt` defaults to `p.1`. -/
example : accessColAt ([0] : List (Fin 2)) (1, 0) = 1 := by decide

/-- Visibility witnesses: on `X = [0, 2]`, adding `(0, 2)` is strictly visible. -/
example :
    IsStrictlyVisible ([0, 2] : List (Fin 3)) ({(0, 1), (0, 2), (2, 2)} : History 3) (0, 2) := by
  refine ⟨1, by decide, rfl, by decide, by decide, ?_⟩
  intro y _ hne
  have hy : y = 1 ∨ y = 2 := by
    have : y.val ≠ 0 := fun h => hne (Fin.ext h)
    match y with
    | 0 => exact (this rfl).elim
    | 1 => exact .inl rfl
    | 2 => exact .inr rfl
  rcases hy with rfl | rfl <;> decide

/-- Negative visibility witness: an out-of-range row breaks `WeaklyVisible`. -/
example : ¬ WeaklyVisible ([0] : List (Fin 2)) ({(0, 2)} : History 2) := by
  intro h
  obtain ⟨i, hi, hrow, _⟩ := h (0, 2) (Finset.mem_singleton_self _)
  simp at hi hrow
  omega

end Cslib.DataStructure.SplayTree.Geometry.Tests
