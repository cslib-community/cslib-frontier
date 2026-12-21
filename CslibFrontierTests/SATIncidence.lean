/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.FineGrained.Schoening
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalLayout
import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# Concrete SAT incidence, verifier, and Schöning random-walk boundary tests

Covers parallel/empty/isolated incidence graphs, canonical orthogonal layout ports,
`SAT.verifier` boundary cases (empty, contradictory, huge sparse variable IDs), and
concrete satisfiable 3-CNF / 4-CNF success-probability witnesses for Schöning's walk.
-/

namespace CslibFrontierTests.SATIncidence

open Cslib.Complexity Cslib.Logic.PL

-- Incidence graphs: parallel literals, isolated empty clauses, empty CNF, finite variable types.
example : SAT.incidenceGraph
    ([[(17, true), (17, false)], [], [(100000000000000000000, false)]] : CNF ℕ) =
    ⟨[0, 1, 2, 3, 4], [(0, 2), (0, 2), (1, 4)]⟩ := by decide
example : SAT.incidenceGraph ([[], []] : CNF ℕ) = ⟨[0, 1], []⟩ ∧
    SAT.incidenceGraph ([] : CNF ℕ) = ⟨[], []⟩ ∧
    SAT.incidenceGraph ([[(true, false)], [(false, true)]] : CNF Bool) =
      ⟨[0, 1, 2, 3], [(0, 2), (1, 3)]⟩ := by decide

private def boundedFormula : CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (1, true), (2, true)], [(0, true), (2, false)]]
private def boundedGraph : Graph := SAT.incidenceGraph boundedFormula

example : boundedGraph =
      ⟨[0, 1, 2, 3, 4, 5], [(0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (0, 5), (2, 5)]⟩ ∧
    boundedGraph.canonicalPorts =
      [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (1, 1)] ∧
    (boundedGraph.orthogonalRoutes boundedGraph.canonicalPorts).getD 0 [] =
      [(4, 4), (2, 4), (2, 50), (26, 50), (26, 28), (28, 28)] := by decide

-- `SAT.verifier`: empty, empty clause, contradiction, sparse huge variables, short/long witness.
example : SAT.verifier ([], []) = true ∧ SAT.verifier ([[]], []) = false ∧
    SAT.verifier ([[(7, true)], [(7, false)]], [true, false]) = false ∧
    SAT.verifier ([[(5, true)], [(9, false)]], [true]) = true := by decide
example : SAT.verifier ([[(2 ^ 100, true)]], [true]) = true ∧
    SAT.verifier ([[(2 ^ 100, true)]], []) = false ∧
    SAT.verifier ([[(2 ^ 100, true)]], [true, false, false]) = true := by decide

namespace Schoening

open Cslib.Complexity.Schoening

private def φ : CNF (Fin 3) := [[(0, true), (1, true)], [(0, false), (1, true), (2, true)]]
private def ψ : CNF (Fin 4) := [[(0, true), (1, true), (2, true), (3, true)]]

-- Concrete satisfiable 3-CNF / 4-CNF witnesses for Schöning's random walk and biased hit formula.
example : (3 / 4 : ℝ) ^ 3 / (3 * 3 + 1) ≤ succeedProb φ (trial φ) := by
  simpa using trial_success (⟨fun _ => true, by decide⟩ : φ.Satisfiable) (by decide)

example : succeedProb φ (walk φ 0 fun _ => true) = 1 := by
  rw [walk, succeedProb_pure, ite_eq_left (by decide)]

example : hit 3 3 1 = 1 / 3 + 2 / 3 * (1 / 3 * (1 / 3)) := by
  simp only [hit_succ_succ, hit_zero_right, hit_zero_succ]
  norm_num

example : (3 / 4 : ℝ) * (2 / 3) ^ 4 / 13 ≤ succeedProb ψ (trial ψ) := by
  have h := trial_success_of_length_le (k := 4) (by norm_num) (φ := ψ)
    ⟨fun _ => true, by decide⟩ (by decide)
  norm_num at h ⊢
  linarith

end Schoening

end CslibFrontierTests.SATIncidence
