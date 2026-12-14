/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.AffineScore
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Computability.DecisionTree.FreeM.OracleComp

/-! Concrete executable and boundary tests for decision-tree paths, pruning, substitution,
unreachable paths, and `FreeM` cost bounds. -/

set_option linter.privateModule false

namespace CslibFrontierTests.DecisionTree

open Cslib Cslib.BitString Cslib.DecisionTree Finset

/-! ### Structural paths and pruning repeated/fixed queries -/

private def sampleTree : DecisionTree (Fin 2) Bool :=
  .node 0 (.leaf false) (.node 1 (.leaf false) (.leaf true))

example : sampleTree.paths = [[false], [true, false], [true, true]] := rfl

private def repeatedQueryExample : DecisionTree Unit ℕ :=
  .node () (.leaf 12) (.node () (.leaf 999) (.leaf 37))

example : (repeatedQueryExample.prune PartialAssignment.empty).depth = 1 := rfl
example : repeatedQueryExample.weightedCost (fun _ => 5) (fun _ => true) = 10 := rfl
example : (repeatedQueryExample.prune PartialAssignment.empty).weightedCost
    (fun _ => 5) (fun _ => true) = 5 := rfl
example : (repeatedQueryExample.prune PartialAssignment.empty).weightedCost
    (fun _ => 0) (fun _ => true) = 0 := rfl
example : (repeatedQueryExample.prune (fun _ => some true)).eval (fun _ => true) = 37 := rfl
example : (repeatedQueryExample.prune (fun _ => some false)).eval (fun _ => false) = 12 := rfl
example : (repeatedQueryExample.prune (fun _ => some true)).depth = 0 := rfl
example : ((DecisionTree.leaf 7 : DecisionTree Empty ℕ).prune PartialAssignment.empty).depth = 0 :=
  rfl

/-! ### Heterogeneous substitution, shared queries, and unreachable structural paths -/

private def query (i : Fin 5) : DecisionTree (Fin 5) Bool :=
  .node i (.leaf false) (.leaf true)

private def selector : DecisionTree (Fin 3) Bool :=
  .node 0 (.node 1 (.leaf false) (.leaf true)) (.node 2 (.leaf false) (.leaf true))

private def subroutine : Fin 3 → DecisionTree (Fin 5) Bool
  | 0 => query 0
  | 1 => query 1
  | 2 => .node 2 (.leaf false) (.node 3 (.leaf false) (query 4))

example : ∀ x : Fin 5 → Bool, (selector.substitute subroutine).eval x =
    if x 0 then x 2 && x 3 && x 4 else x 1 := by decide

example : (selector.substitute subroutine).cost (fun _ => false) = 2 := by decide
example : (selector.substitute subroutine).cost (fun _ => true) = 4 := by decide
example : (selector.substitute subroutine).cost
    (Function.update (fun _ => true) 2 false) = 2 := by decide
example : (selector.substitute (fun _ => .leaf false : Fin 3 → DecisionTree (Fin 5) Bool)).depth =
    0 := by decide

private def xorTree : DecisionTree Bool Bool :=
  .node false (.node true (.leaf false) (.leaf true))
    (.node true (.leaf true) (.leaf false))

private def sharedQuery (_ : Bool) : DecisionTree Unit Bool :=
  .node () (.leaf false) (.leaf true)

-- Substituting the same query into both XOR inputs yields a constant function that still executes
-- two queries, distinguishing substitution from memoization.
example : ∀ x : Unit → Bool,
    (xorTree.substitute sharedQuery).eval x = false ∧
      (xorTree.substitute sharedQuery).cost x = 2 := by decide

private def unreachable : DecisionTree Unit Bool :=
  .node () (.leaf false)
    (.node () (.node () (.leaf false) (.leaf true)) (.leaf true))

example : unreachable.depth = 3 ∧ ∀ x : Unit → Bool, unreachable.cost x ≤ 2 := by decide

example : OracleComp.IsCostBounded (fun _ => 1) unreachable.toFreeM 3 :=
  (weightedDepth_le_iff_isCostBounded _ _ _).mp (by decide)

example : ¬ OracleComp.IsCostBounded (fun _ => 1) unreachable.toFreeM 2 := by
  rw [← weightedDepth_le_iff_isCostBounded]
  decide

private def readCode : (PFunctor.monomial Unit Bool).FreeM Nat := do
  let b ← PFunctor.FreeM.lift ()
  if b then pure 7 else pure 91

example : equivFreeM.symm readCode = node () (leaf 91) (leaf 7) := by
  simp [readCode]

private def typeQuery : DecisionTree Unit Type := node () (leaf ℕ) (leaf Bool)

example :
    OracleComp.IsCostBounded (fun _ => 1) (PFunctor.FreeM.map (fun _ => ()) typeQuery.toFreeM) 1 ∧
    ¬ OracleComp.IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.map (fun _ => ()) typeQuery.toFreeM) 0 := by
  simp only [← weightedDepth_le_iff_isCostBounded_map_unit]
  decide

end CslibFrontierTests.DecisionTree
