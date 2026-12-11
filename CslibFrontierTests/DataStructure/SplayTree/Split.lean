/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Split.Greedy
import CslibFrontier.DataStructure.SplayTree.Split.Splay

/-!
# Concrete witnesses for Splay and Geometric Greedy splitting

This test module provides concrete computed witnesses verifying:
* `splitDelete` deletes the splayed pivot `x` and partitions remaining keys into `< x` and `> x`,
  contrasting directly with `SplayTree.split` which retains `x` in `left`;
* `splitCost` and `splitRotations` evaluate concretely and satisfy
  `splitCost = splitRotations + xs.length` on duplicate-free pivot sequences, while repeated
  pivots incur `0` extra cost;
* `splitCost` and `splitRotations` commute concretely with an `OrderEmbedding : Fin 5 ↪o ℕ`;
* `greedySplitCost (initialHeights t) xs` evaluates concretely on `Fin 5`.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Split.Tests

open Cslib.DataStructure.SearchTree
open Cslib.DataStructure.SplayTree
open Cslib.DataStructure.SplayTree.Geometry

/-- Right-skewed `5`-node ordered tree on `Fin 5` (`0 → 1 → 2 → 3 → 4`). -/
private def sampleTree : BinaryTree (Fin 5) :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil (.node 3 .nil (.node 4 .nil .nil))))

/-- Duplicate-free pivot sequence splitting `sampleTree`. -/
private def samplePivots : List (Fin 5) := [2, 0, 4, 1, 3]

/-- Concrete `OrderEmbedding : Fin 5 ↪o ℕ` mapping `i ↦ 2 * i + 1`. -/
private def doubleOddEmb : Fin 5 ↪o ℕ where
  toFun i := 2 * i.val + 1
  inj' a b h := Fin.ext (by simp only at h; omega)
  map_rel_iff' := by
    intro a b
    change 2 * a.val + 1 ≤ 2 * b.val + 1 ↔ a.val ≤ b.val
    omega

/-! ### `splitDelete` vs `SplayTree.split` contrast -/

example :
    (splitDelete (2 : Fin 5) sampleTree).left =
      .node 1 (.node 0 .nil .nil) .nil ∧
    (splitDelete (2 : Fin 5) sampleTree).right =
      .node 3 .nil (.node 4 .nil .nil) ∧
    (splitDelete (2 : Fin 5) sampleTree).rotations = 2 ∧
    (SplayTree.split (2 : Fin 5) sampleTree).left =
      .node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil ∧
    (splitDelete (2 : Fin 5) sampleTree).left ≠
      (SplayTree.split (2 : Fin 5) sampleTree).left := by
  decide

example :
    (2 : Fin 5) ∈ elements (SplayTree.split (2 : Fin 5) sampleTree).left ∧
    (2 : Fin 5) ∉ elements (splitDelete (2 : Fin 5) sampleTree).left ∧
    (2 : Fin 5) ∉ elements (splitDelete (2 : Fin 5) sampleTree).right := by
  decide

/-! ### Concrete `splitCost`, `splitRotations`, and repeated-pivot idempotence -/

example :
    splitRotations samplePivots sampleTree = 4 ∧
    splitCost samplePivots sampleTree = 9 ∧
    splitCost samplePivots sampleTree =
      splitRotations samplePivots sampleTree + samplePivots.length := by
  exact ⟨rfl, rfl, rfl⟩

example :
    splitCost [2, 2, 0] sampleTree = splitCost [2, 0] sampleTree ∧
    splitRotations [2, 2, 0] sampleTree = splitRotations [2, 0] sampleTree := by
  exact ⟨rfl, rfl⟩

/-! ### Concrete order-embedding commutation -/

example :
    splitCost (samplePivots.map doubleOddEmb) (sampleTree.map doubleOddEmb) =
      splitCost samplePivots sampleTree ∧
    splitRotations (samplePivots.map doubleOddEmb) (sampleTree.map doubleOddEmb) =
      splitRotations samplePivots sampleTree := by
  exact ⟨rfl, rfl⟩

/-! ### Concrete Geometric Greedy split cost witness -/

example :
    (greedySplitRows (initialHeights sampleTree) ∅ 1 samplePivots).map MarkedRow.request =
      samplePivots ∧
    greedySplitCost (initialHeights sampleTree) samplePivots = 8 ∧
    greedySplitCost (initialHeights sampleTree) [2, 2, 0] =
      greedySplitCost (initialHeights sampleTree) [2, 0] := by
  decide

end Cslib.DataStructure.SplayTree.Split.Tests
