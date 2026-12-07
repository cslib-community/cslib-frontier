/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.QueryDecisionTree

/-!
# Query decision tree client tests

Concrete witnesses for `Cslib.Complexity.QueryDecisionTree`: adaptive branching over a
non-Boolean finite answer alphabet (`Fin 3`), depth computation, `map`, and sequential
composition `bind`.
-/

namespace CslibFrontierTests.Computability.DecisionTree.QueryDecisionTree

open Cslib.Complexity

example :
    let t : QueryDecisionTree ℕ (Fin 3) ℕ :=
      .branch 0 fun
        | 0 => .leaf 10
        | 1 => .branch 1 fun r => .leaf (100 + r.val)
        | 2 => .leaf 20
    t.eval (fun _ => 0) = 10 ∧
      t.eval (fun q => if q = 0 then 1 else 2) = 102 ∧
      t.eval (fun _ => 2) = 20 := ⟨rfl, rfl, rfl⟩

example :
    let t : QueryDecisionTree ℕ (Fin 3) ℕ :=
      .branch 0 fun
        | 0 => .leaf 10
        | 1 => .branch 1 fun r => .leaf (100 + r.val)
        | 2 => .leaf 20
    t.depth = 2 := by
  decide

example :
    let t : QueryDecisionTree ℕ (Fin 3) ℕ :=
      .branch 0 fun
        | 0 => .leaf 10
        | 1 => .branch 1 fun r => .leaf (100 + r.val)
        | 2 => .leaf 20
    (t.map (· + 1)).eval (fun q => if q = 0 then 1 else 2) = 103 ∧
      (t.map (· + 1)).depth = 2 := by
  refine ⟨?_, ?_⟩
  · simp only [QueryDecisionTree.eval_map]
    rfl
  · rw [QueryDecisionTree.depth_map]
    decide

example :
    let t : QueryDecisionTree ℕ (Fin 3) ℕ :=
      .branch 0 fun
        | 0 => .leaf 10
        | 1 => .branch 1 fun r => .leaf (100 + r.val)
        | 2 => .leaf 20
    let k : ℕ → QueryDecisionTree ℕ (Fin 3) Bool := fun n =>
      if n = 10 then .branch 2 fun r => .leaf (r == 2) else .leaf (n % 2 == 0)
    (t.bind k).eval (fun q => if q = 0 then 0 else 2) = true ∧
      (t.bind k).eval (fun q => if q = 0 then 1 else 1) = false ∧
      (t.bind k).depth = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [QueryDecisionTree.eval_bind]
    rfl
  · simp only [QueryDecisionTree.eval_bind]
    rfl
  · decide

example :
    let t : QueryDecisionTree ℕ (Fin 3) ℕ :=
      .branch 0 fun
        | 0 => .leaf 10
        | 1 => .branch 1 fun r => .leaf (100 + r.val)
        | 2 => .leaf 20
    let k : ℕ → QueryDecisionTree ℕ (Fin 3) Bool := fun n =>
      if n = 10 then .branch 2 fun r => .leaf (r == 2) else .leaf (n % 2 == 0)
    (t.bind k).depth ≤ t.depth + 1 := by
  intro t k
  exact QueryDecisionTree.depth_bind_le t k fun n => by
    by_cases h : n = 10
    · simp only [k, h, ↓reduceIte]
      exact QueryDecisionTree.depth_branch_le fun _ => by simp
    · simp [k, h]

example :
    let next : Fin 3 → QueryDecisionTree ℕ (Fin 3) ℕ
      | 0 => .leaf 10
      | 1 => .branch 1 fun r => .leaf (100 + r.val)
      | 2 => .leaf 20
    (next 0).depth + 1 ≤ (QueryDecisionTree.branch 0 next).depth ∧
      (QueryDecisionTree.branch 0 next).depth ≤ 2 := by
  intro next
  refine ⟨QueryDecisionTree.depth_next_lt 0 next 0, ?_⟩
  refine QueryDecisionTree.depth_branch_le fun r => ?_
  rcases r with ⟨_ | _ | _ | _, hr⟩
  · simp [next]
  · exact QueryDecisionTree.depth_branch_le fun _ => by simp
  · simp [next]
  · omega

end CslibFrontierTests.Computability.DecisionTree.QueryDecisionTree
