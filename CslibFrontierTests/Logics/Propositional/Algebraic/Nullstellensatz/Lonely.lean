/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Client tests for algebraic `Lonely` Nullstellensatz degree bounds

Exercises the public definitions and theorems of
`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely` from a strict `module`
client:

* Edge constructors, symmetry, incidence, matchings, and uncovered vertices on $K_3$ (`m = 1`).
* Unsatisfiability of `lonelyConstraints 1 ℤ` over Boolean assignments.
* Concrete Nullstellensatz degree upper and exact tight bounds for `m = 1` over `ℚ` and `m = 2`
  over `ℤ`.
-/

namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Lonely

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Concrete edge symmetry, incidence, and 1-edge matching on $K_3$ (`m = 1`). -/
example :
    let e01 : LonelyVar 1 := lonelyEdge (0 : Fin 3) 1 (by decide)
    e01 = lonelyEdge 1 0 (by decide) ∧
      e01 ∈ incidentEdges 1 0 ∧
      IsMatching ({e01} : Finset (LonelyVar 1)) ∧
      (coveredVerts ({e01} : Finset (LonelyVar 1))).card = 2 ∧
      (2 : Fin 3) ∉ coveredVerts ({e01} : Finset (LonelyVar 1)) := by
  intro e01
  have hm : IsMatching ({e01} : Finset (LonelyVar 1)) := by
    intro a ha b hb _ _ _
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  refine ⟨lonelyEdge_comm (by decide), lonelyEdge_mem_incidentEdges (by decide), hm,
    by simpa using card_coveredVerts_of_isMatching hm, ?_⟩
  rw [mem_coveredVerts]
  rintro ⟨e, he, hmem⟩
  rw [Finset.mem_singleton] at he
  subst he
  exact absurd hmem (by decide)

/-- Two edges sharing vertex `0` in $K_3$ fail `IsMatching`, and `lonelyConstraints 1 ℤ` has no
Boolean solution. -/
example (x : LonelyVar 1 → Bool) :
    ¬ IsMatching ({lonelyEdge (0 : Fin 3) 1 (by decide),
        lonelyEdge (0 : Fin 3) 2 (by decide)} : Finset (LonelyVar 1)) ∧
      ¬ IsBoolSolution (lonelyConstraints 1 ℤ) x := by
  refine ⟨?_, not_isBoolSolution_lonelyConstraints x⟩
  intro hm
  have heq := hm _ (Finset.mem_insert_self _ _) _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (0 : Fin 3)
    (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges (by decide)))
    (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges (by decide)))
  exact absurd heq (by decide)

/-- Tight Nullstellensatz degree bounds for `m = 1` over `ℚ` and `m = 2` over `ℤ`. -/
example :
    NS.RefutableInDegree (lonelyPolys 1 ℚ) 2 ∧
      ¬ NS.RefutableInDegree (lonelyPolys 1 ℚ) 1 ∧
      NS.RefutableInDegree (lonelyPolys 2 ℤ) 3 ∧
      ¬ NS.RefutableInDegree (lonelyPolys 2 ℤ) 2 := by
  have h1 : ((2 ^ 1 * (1 : ℕ).factorial : ℕ) : ℚ) ≠ 0 := by norm_num
  have h2 : ((2 ^ 2 * (2 : ℕ).factorial : ℕ) : ℤ) ≠ 0 := by norm_num
  refine ⟨(NS.refutableInDegree_lonelyPolys_iff (m := 1) (d := 2) (R := ℚ) le_rfl h1).mpr le_rfl,
    ?_, (NS.refutableInDegree_lonelyPolys_iff (m := 2) (d := 3) (R := ℤ) (by omega) h2).mpr le_rfl,
    ?_⟩
  · rw [NS.refutableInDegree_lonelyPolys_iff (m := 1) (d := 1) (R := ℚ) le_rfl h1]
    omega
  · rw [NS.refutableInDegree_lonelyPolys_iff (m := 2) (d := 2) (R := ℤ) (by omega) h2]
    omega

end CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
