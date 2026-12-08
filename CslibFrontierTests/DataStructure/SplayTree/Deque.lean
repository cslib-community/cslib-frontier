/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
import CslibFrontier.DataStructure.SplayTree.Deque.SplayExecution
import CslibFrontier.DataStructure.SplayTree.Deque.Greedy

/-!
# Concrete witnesses for Splay and Geometric Greedy deque bounds

This test module provides concrete computed witnesses verifying:
* `pattern24315` evaluation by `decide`;
* `dequeStep` agreement with `SplayTree.splayMin` and `SplayTree.splayMax` on concrete trees;
* `Legal` push/pop sequence `dequeCost` and `dequeRotations` (and keyed variants) by `rfl`;
* concrete `Physical.Legal` and computable `Greedy.dequeCost` through `Greedy.treeHistory` on a
  right-chain BST (`0 → 1 → 2`) with deletion and reinsertion blocking an empty rectangle via
  `¬ Physical.Survives`.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Deque.Tests

open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 5-node right-skewed shape tree for deque execution tests. -/
private def sampleShape : BinaryTree Unit :=
  .node () .nil (.node () .nil (.node () .nil (.node () .nil (.node () .nil .nil))))

/-- Concrete 5-node ordered tree on `ℕ` (`0 < 1 < 2 < 3 < 4`) leaning left for `splayMin`. -/
private def sampleLeftTree : BinaryTree ℕ :=
  .node 4 (.node 3 (.node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil) .nil) .nil

/-- Concrete 5-node ordered tree on `ℕ` leaning right for `splayMax`. -/
private def sampleRightTree : BinaryTree ℕ :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil (.node 3 .nil (.node 4 .nil .nil))))

/-- Concrete legal `DequeOp` sequence mixing pushes and pops at both ends. -/
private def sampleOps : List DequeOp :=
  [.pushMin, .popMin, .pushMax, .popMax, .popMin, .popMax, .pushMin, .popMin]

/-- Concrete full initial key set `Finset.univ : Finset (Fin 3)` for Greedy deque tests. -/
private def sampleInitSet : Finset (Fin 3) := Finset.univ

/-- Concrete full right-chain BST `0 → 1 → 2` on `Fin 3`. -/
private def sampleInitTree : BinaryTree (Fin 3) :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil .nil))

/-- Concrete keyed deque sequence popping both extremes and reinserting key `0`. -/
private def sampleGreedyOps : List (Greedy.KeyedOp 3) :=
  [ (.popMin, 0)
  , (.popMax, 2)
  , (.pushMin, 0)
  ]

private theorem sampleTreeHistory_eq :
    Greedy.treeHistory sampleInitSet sampleInitTree = initialStack sampleInitTree := by
  let f := sampleInitSet.orderEmbOfFin rfl
  let g (i : ℕ) (hi : i < 3) : Fin 3 := f ⟨i, by simpa [sampleInitSet] using hi⟩
  have h01 : (g 0 (by omega) : ℕ) < (g 1 (by omega) : ℕ) :=
    f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : (g 1 (by omega) : ℕ) < (g 2 (by omega) : ℕ) :=
    f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h2 : (g 2 (by omega) : ℕ) < 3 := (g 2 (by omega)).isLt
  have hord : ∀ x : Fin sampleInitSet.card, f x = x := by
    intro ⟨i, hi⟩
    have hi3 : i < 3 := hi
    ext
    match i with
    | 0 => change (g 0 (by omega) : ℕ) = 0; omega
    | 1 => change (g 1 (by omega) : ℕ) = 1; omega
    | 2 => change (g 2 (by omega) : ℕ) = 2; omega
  simp only [Greedy.treeHistory, f, hord]
  exact Finset.image_id

private instance instDecidableAllowedFin {n : ℕ} (s : Finset (Fin n)) (o : DequeOp × Fin n) :
    Decidable (Physical.Allowed s o) :=
  decidable_of_iff
    ((o.2 ∈ s ↔ o.1.isPush = false) ∧
      (o.1.isMin = true → ∀ z ∈ Physical.live s o, o.2 ≤ z) ∧
      (o.1.isMin = false → ∀ z ∈ Physical.live s o, z ≤ o.2))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private def decidableLegalFin {n : ℕ} :
    ∀ (s : Finset (Fin n)) (ops : List (DequeOp × Fin n)), Decidable (Physical.Legal s ops)
  | _, [] => isTrue trivial
  | s, o :: ops =>
    let _ := decidableLegalFin (Physical.next s o) ops
    inferInstanceAs (Decidable (Physical.Allowed s o ∧ Physical.Legal (Physical.next s o) ops))

private instance instDecidableLegalFin {n : ℕ} (s : Finset (Fin n))
    (ops : List (DequeOp × Fin n)) : Decidable (Physical.Legal s ops) :=
  decidableLegalFin s ops

/-! ### `pattern24315` concrete evaluation -/

example : [0, 1, 2, 3, 4].map pattern24315 = [1, 3, 2, 0, 4] := by
  decide

/-! ### `dequeStep` rotation counts and resulting tree shapes -/

example :
    dequeStep .popMin 0 sampleLeftTree =
      (4, .node 3 (.node 1 .nil (.node 2 .nil .nil)) (.node 4 .nil .nil)) ∧
    dequeStep .popMax 0 sampleRightTree =
      (4, .node 1 (.node 0 .nil .nil) (.node 3 (.node 2 .nil .nil) .nil)) :=
  ⟨rfl, rfl⟩

/-! ### Concrete `Legal`, `dequeCost`, and `dequeRotations` -/

example : Legal sampleShape.numNodes sampleOps := by
  simp [sampleShape, sampleOps, Legal, DequeOp.isPush, DequeOp.nextCount]

example :
    dequeRotations sampleShape sampleOps = 3 ∧
    dequeCost sampleShape sampleOps = 11 ∧
    dequeRotations sampleShape sampleOps = rotations sampleShape sampleOps ∧
    dequeCost sampleShape sampleOps = cost sampleShape sampleOps ∧
    keyedDequeRotations sampleRightTree (sampleOps.map fun op => (op, 99)) = 3 ∧
    keyedDequeCost sampleRightTree (sampleOps.map fun op => (op, 99)) = 11 ∧
    keyedDequeRotations sampleLeftTree (sampleOps.map fun op => (op, 99)) = 5 ∧
    keyedDequeCost sampleLeftTree (sampleOps.map fun op => (op, 99)) = 13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Concrete keyed Greedy deque through `Greedy.treeHistory` -/

example :
    initialStack sampleInitTree =
      {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (2, -2)} := by
  decide

example : Physical.Legal sampleInitSet sampleGreedyOps := by
  decide

example :
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨0, by decide⟩ = {0} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨1, by decide⟩ = {1, 2} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨2, by decide⟩ = {0} ∧
    Greedy.dequeCost sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps = 4 := by
  rw [sampleTreeHistory_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    historyRectangleEmpty (Greedy.past sampleInitSet (initialStack sampleInitTree)
      sampleGreedyOps 2) 3 0 1 2 ∧
    ¬ Physical.Survives sampleInitSet sampleGreedyOps 0 2 2 := by
  decide

end Cslib.DataStructure.SplayTree.Deque.Tests
