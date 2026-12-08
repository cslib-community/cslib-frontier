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
* concrete `Physical.Legal` and computable `Greedy.dequeCost` on a keyed sequence with deletion
  and reinsertion of the same physical key.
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

/-- Concrete initial physical key set `{1, 2} ⊆ Fin 4` for Greedy deque tests. -/
private def sampleInitSet : Finset (Fin 4) := {1, 2}

/-- Concrete nonpositive initial history placing `1` at row `-1` and `2` at row `0`. -/
private def sampleInitHistory : History 4 := {(1, -1), (2, 0)}

/-- Concrete keyed deque sequence including deletion and reinsertion of key `1`. -/
private def sampleGreedyOps : List (Greedy.KeyedOp 4) :=
  [ (.pushMin, 0)
  , (.popMin, 0)
  , (.popMin, 1)
  , (.pushMin, 1)
  , (.pushMax, 3)
  , (.popMax, 3)
  , (.popMax, 2)
  , (.popMin, 1)
  ]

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

/-! ### `dequeStep` vs `SplayTree.splayMin` and `SplayTree.splayMax` -/

example :
    let resMin := SplayTree.splayMin sampleLeftTree
    dequeStep .popMin 0 sampleLeftTree =
      (resMin.rotations, match resMin.tree with | .nil => .nil | .node _ _ r => r) :=
  rfl

example :
    let resMax := SplayTree.splayMax sampleRightTree
    dequeStep .popMax 0 sampleRightTree =
      (resMax.rotations, match resMax.tree with | .nil => .nil | .node _ l _ => l) :=
  rfl

example :
    (dequeStep .popMin 0 sampleLeftTree).1 = 4 ∧
    (dequeStep .popMax 0 sampleRightTree).1 = 4 :=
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

/-! ### Concrete keyed Greedy deque with deletion and reinsertion -/

example : Physical.Legal sampleInitSet sampleGreedyOps := by
  decide

example :
    Greedy.touches sampleInitSet sampleInitHistory sampleGreedyOps ⟨0, by decide⟩ = {0} ∧
    Greedy.touches sampleInitSet sampleInitHistory sampleGreedyOps ⟨2, by decide⟩ = {1, 2} ∧
    Greedy.touches sampleInitSet sampleInitHistory sampleGreedyOps ⟨6, by decide⟩ = {1, 2} ∧
    Greedy.dequeCost sampleInitSet sampleInitHistory sampleGreedyOps = 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Cslib.DataStructure.SplayTree.Deque.Tests
