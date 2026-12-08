/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.TreeKEval

/-!
# Client tests for `Cslib.Logic.PL.CNF.IsProof.dmFrege` in `Frege/TreeKEval.lean`

Exercises the quantitative depth-`1`, linear-line (`L.length ≤ 4 * ls.length`) Resolution-to-
`PHP.DMFrege` simulation from a strict `module` client on a concrete two-premise resolvent
refutation.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.TreeKEval

open Cslib.Logic.PL

/-- Checked two-premise resolvent witness for `CNF.IsProof.dmFrege`: the 3-line Resolution
refutation of `[[(0, true)], [(0, false)]]` translates into a depth-`1` `PHP.DMFrege` proof of
length at most `4 * 3 = 12` preserving all three translated lines (including `.or []`). -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    let ls : List (Clause (Fin 1)) := [[], [(0, false)], [(0, true)]]
    ∃ L, PHP.DMFrege.IsProof (φ.map PHP.DMFormula.ofClause) L ∧
      (∀ c ∈ ls, PHP.DMFormula.ofClause c ∈ L) ∧
      PHP.DMFormula.or [] ∈ L ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 12 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hres : φ.IsProof [[], [(0, false)], [(0, true)]] := by
    have h1 : φ.IsProof [[(0, true)]] := CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[(0, false)], [(0, true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [Clause.resolvent] using h2.resolvent 0
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := hres.dmFrege
  exact ⟨L, hL, hmem, hmem [] List.mem_cons_self, hdep, by simpa using hlen⟩

end CslibFrontierTests.Logics.Propositional.Frege.TreeKEval
