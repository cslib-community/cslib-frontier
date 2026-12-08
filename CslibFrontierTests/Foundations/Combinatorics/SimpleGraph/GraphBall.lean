/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall`

Concrete witnesses on `SimpleGraph.pathGraph 4` exercising `SimpleGraph.graphBall`,
`SimpleGraph.setEdist`, `SimpleGraph.disjoint_graphBall_of_lt_setEdist`, and
`SimpleGraph.card_graphBall_le`.
-/

public section

open _root_.SimpleGraph Finset

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.GraphBall

/-- On `pathGraph 4`, `{0}` and `{3}` have extended distance `3 > 1 + 1`, so their closed
radius-`1` balls are disjoint, `graphBall {0} 0 = {0}`, and `card_graphBall_le` holds. -/
example :
    (pathGraph 4).graphBall {(0 : Fin 4)} 0 = {0} ∧
    ((2 : ℕ) : ℕ∞) < (pathGraph 4).setEdist {0} {3} ∧
    Disjoint ((pathGraph 4).graphBall {0} 1) ((pathGraph 4).graphBall {3} 1) ∧
    ((pathGraph 4).graphBall {0} 1).card ≤ ({(0 : Fin 4)} : Finset (Fin 4)).card * (2 + 1) ^ 1 := by
  have hlt : ((1 + 1 : ℕ) : ℕ∞) < (pathGraph 4).setEdist {0} {3} := by
    rw [lt_setEdist_iff]
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, edist_pathGraph]
    decide
  have hdeg : ∀ v : Fin 4, (pathGraph 4).degree v ≤ 2 := fun v => by
    fin_cases v <;> decide
  exact ⟨graphBall_zero _ _, hlt, disjoint_graphBall_of_lt_setEdist _ hlt,
    card_graphBall_le _ hdeg _ 1⟩

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.GraphBall
