/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Traversal
import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree

/-!
# Tests for `SearchTree.Traversal` and `SplayTree.Geometry`

Checked witnesses for BST inorder/preorder traversals, `AvoidsListPattern pattern231` negative
instances, zero-based `depth`, Greedy BST outward-record vs empty-rectangle equivalence,
`initialHeights` execution, and `WeaklyVisible` / `IsStrictlyVisible` boundaries.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.DataStructure.SearchTree
open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 3-node ordered BST on `Fin 3` rooted at `1` with children `0` and `2`. -/
@[expose] def sampleTree : BinaryTree (Fin 3) :=
  .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)

example : Ordered sampleTree := by
  simp [sampleTree, Ordered, elements]

/-- Preorder traversal of `sampleTree` is `[1, 0, 2]`. -/
theorem sampleTree_preorder_eq : preorder sampleTree = [1, 0, 2] := rfl

/-- Negative witness: `[1, 2, 0]` contains the pattern `231` at indices `(0, 1, 2)`. -/
theorem not_avoids231_example :
    ¬ AvoidsListPattern pattern231 ([1, 2, 0] : List (Fin 3)) := fun h =>
  h ⟨Fin.val, id, Fin.val_strictMono, strictMono_id, fun i => by
    match i with | 0 => rfl | 1 => rfl | 2 => rfl⟩

/-- Repeated-key boundary witness: `[1, 1, 0]` avoids `pattern231` because distinct positions with
tied values cannot realize `StrictMono key`. -/
example : AvoidsListPattern pattern231 ([1, 1, 0] : List (Fin 3)) := by
  rintro ⟨t, key, htime, hkey, hmem⟩
  obtain ⟨h0, hk0⟩ := List.getElem?_eq_some_iff.mp (hmem 0)
  obtain ⟨h1, hk1⟩ := List.getElem?_eq_some_iff.mp (hmem 1)
  obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp (hmem 2)
  have ht01 : t 0 < t 1 := htime (by decide)
  have ht12 : t 1 < t 2 := htime (by decide)
  have ht0 : t 0 = 0 := by simp at h2; omega
  have ht1 : t 1 = 1 := by simp at h2; omega
  have hlt : key (pattern231 0) < key (pattern231 1) := hkey (by decide)
  rw [← hk0, ← hk1] at hlt
  simp [ht0, ht1] at hlt

/-- Depth checks on `sampleTree`: root `1` has depth `0`, leaves `0` and `2` have depth `1`. -/
example : depth sampleTree 1 = 0 := rfl
example : depth sampleTree 0 = 1 := rfl
example : depth sampleTree 2 = 1 := rfl
example : maxDepth sampleTree = 1 := by decide

/-- Concrete Greedy execution from `emptyHeights 3` on `[0, 2, 1]`:
row 1 touches `{0}`, row 2 touches `{0, 2}`, row 3 touches `{0, 1, 2}` (total cost `6`). -/
example : positiveRowCost ([0, 2, 1] : List (Fin 3)) = 6 := by decide

/-- Concrete Greedy execution from `initialHeights sampleTree` on `[0, 2, 1]`:
row 1 touches `{0, 1}`, row 2 touches `{1, 2}`, row 3 touches `{1}` (total cost `5`). -/
example : positiveRowCostFrom (initialHeights sampleTree) ([0, 2, 1] : List (Fin 3)) = 5 := by
  decide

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

/-- Negative visibility witness: an intervening column strictly higher than `colHeightBelow`
breaks `WeaklyVisible` even when all rows are in `1..X.length`. -/
example : ¬ WeaklyVisible ([0, 1, 2] : List (Fin 3))
    ({(0, 1), (1, 2), (2, 3), (0, 3)} : History 3) := by
  intro h
  obtain ⟨i, hi, hrow, hdom⟩ := h (0, 3) (by decide)
  change (3 : ℤ) = ((i + 1 : ℕ) : ℤ) at hrow
  have hi2 : i = 2 := by omega
  subst hi2
  have hle := hdom (by decide +revert) 1 (by decide +revert)
  change colHeightBelow ({(0, 1), (1, 2), (2, 3), (0, 3)} : History 3) 1 3 ≤
    colHeightBelow ({(0, 1), (1, 2), (2, 3), (0, 3)} : History 3) 0 3 at hle
  have h1 : (2 : ℤ) ≤ colHeightBelow ({(0, 1), (1, 2), (2, 3), (0, 3)} : History 3) 1 3 :=
    le_colHeightBelow_of_mem (by decide) (by decide)
  have h0 : colHeightBelow ({(0, 1), (1, 2), (2, 3), (0, 3)} : History 3) 0 3 < 2 := by
    rw [colHeightBelow, Finset.fold_max_lt]
    decide
  omega

end Cslib.DataStructure.SplayTree.Geometry.Tests
