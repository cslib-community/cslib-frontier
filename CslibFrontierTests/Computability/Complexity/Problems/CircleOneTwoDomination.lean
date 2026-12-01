/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Proofs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet

/-!
# Tests for Circle-Graph `[1, 2]`-Domination Gadget Correctness

Representative `module` client and concrete checked examples for `IsOneTwoDominatingSet` and the
`CircleOneTwoDomination` reduction gadget:

* On the claw `K_{1,3}`, `{0}` is a `[1, 2]`-dominating set, `{1, 2, 3}` is an ordinary dominating
  set of the induced graph yet is rejected by `IsOneTwoDominatingSet` because vertex `0` has three
  selected neighbors (violating the upper bound `≤ 2`), `{1, 2}` is rejected because leaf `3` has
  zero selected neighbors (violating the lower bound `1 ≤`), `{0, 1, 2, 3}` is accepted, and an
  undeclared vertex `{0, 99}` is rejected.
* Adding a self-loop, a reversed/duplicate edge, and an edge to an undeclared vertex does not
  inflate the neighbor count above `2`.
* A concrete 2-clause `CNF.IsExactThreeDistinct` formula with one repeated variable instantiates
  `reductionGraph_isCircleChordGraph`, `sat_imp_dom`, `dom_imp_sat`, and `reductionBound`.
-/

set_option linter.privateModule false

namespace Cslib.Complexity.CircleOneTwoDominationTests

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CircleOneTwoDomination

/-! ### `[1, 2]`-domination upper- and lower-bound witnesses on the claw `K_{1,3}` -/

/-- The claw graph `K_{1,3}` with center `0` and leaves `1, 2, 3`. -/
private def claw : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

-- Choosing the center `{0}` gives every leaf exactly one selected neighbor.
example : IsOneTwoDominatingSet claw {0} := by decide

-- Choosing all three leaves `{1, 2, 3}` dominates every vertex in `claw`, yet fails
-- `IsOneTwoDominatingSet` because the unselected center `0` has 3 selected neighbors (> 2).
example : claw.induced.IsDominatingSet ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} :
    Finset {v // v ∈ claw.vertices}) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
  rcases hv' with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨⟨1, by decide⟩, by simp, by simp [claw, Graph.toSimpleGraph_adj]⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

example : ¬ IsOneTwoDominatingSet claw {1, 2, 3} := by decide

-- Choosing `{1, 2}` leaves vertex `3` with zero selected neighbors (lower bound `1 ≤` fails).
example : ¬ IsOneTwoDominatingSet claw {1, 2} := by decide

-- The full vertex set is vacuously `[1, 2]`-dominating.
example : IsOneTwoDominatingSet claw {0, 1, 2, 3} := by decide

-- Selecting an undeclared vertex is rejected.
example : ¬ IsOneTwoDominatingSet claw {0, 99} := by decide

/-! ### Encoding boundary witness: self-loops, duplicate/reversed edges, undeclared endpoints -/

/-- `K_{1,2}` on `{0, 1, 2}` polluted with a self-loop `(0, 0)`, a duplicate reversed edge `(1, 0)`,
a repeated vertex entry `0`, and an edge `(0, 99)` to an undeclared vertex. -/
private def noisyPath : Graph :=
  ⟨[0, 0, 1, 2], [(0, 1), (1, 0), (0, 2), (0, 0), (0, 99)]⟩

-- Vertex `0` still has exactly two neighbors in `{1, 2}` despite the self-loop and duplicate edge.
example : IsOneTwoDominatingSet noisyPath {1, 2} := by decide

/-! ### Non-vacuous reduction witness on an `IsExactThreeDistinct` formula with repetition -/

/-- `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ x₃ ∨ x₄)`: two exact-three distinct clauses, one repetition. -/
private def sampleFormula : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, false), (3, true), (4, true)]]

private theorem sampleFormula_exact : sampleFormula.IsExactThreeDistinct := by
  intro c hc
  simp only [sampleFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem sampleFormula_sat : sampleFormula.Satisfiable :=
  ⟨fun v ↦ v = 0 ∨ v = 3, by decide⟩

-- `repetitionCount = 1`, so `reductionBound = 7 * 2 + 2 * 1 = 16`.
example : repetitionCount sampleFormula = 1 := by decide
example : reductionBound sampleFormula = 16 := by decide

-- Non-vacuous circle-graph and gadget correctness instantiation.
example : IsCircleChordGraph (reductionGraph sampleFormula).induced :=
  reductionGraph_isCircleChordGraph sampleFormula_exact

example : ∃ D : Finset ℕ, IsOneTwoDominatingSet (reductionGraph sampleFormula) D ∧ D.card = 16 :=
  sat_imp_dom sampleFormula_exact sampleFormula_sat

example : ∀ D : Finset ℕ, IsOneTwoDominatingSet (reductionGraph sampleFormula) D →
    D.card ≤ 16 → sampleFormula.Satisfiable :=
  fun _ hD hcard ↦ dom_imp_sat sampleFormula_exact hD hcard

end Cslib.Complexity.CircleOneTwoDominationTests
