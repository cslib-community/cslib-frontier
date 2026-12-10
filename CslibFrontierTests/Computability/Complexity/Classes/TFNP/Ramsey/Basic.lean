/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TFNP.Ramsey.Basic

/-!
# Boundary and threshold tests for `TFNP.Ramsey.Basic`

Exercises both sides of the Ramsey satisfiability threshold (`N = 5` satisfiable vs `N = 6`
unsatisfiable/total at `(k, l) = (3, 3)`), edge symmetry/looplessness, witness-to-clause
falsification, and the exact threshold `R(4, 4) = 18`.
-/

namespace CslibFrontierTests.TFNP.Ramsey

open Cslib.Complexity.Ramsey

/-- `RAMSEY_{5, 3, 3}` is satisfiable (`5 < R(3, 3) = 6`), while `RAMSEY_{6, 3, 3}` is not. -/
example : (ramseyFormula 5 3 3).Satisfiable ∧ ¬ (ramseyFormula 6 3 3).Satisfiable := by
  rw [ramseyFormula_satisfiable_iff, ramseyFormula_satisfiable_iff, ramseyNumber_three_three]
  decide

/-- `RAMSEY_{17, 4, 4}` is satisfiable (`17 < R(4, 4) = 18`), while `RAMSEY_{18, 4, 4}` is not. -/
example : (ramseyFormula 17 4 4).Satisfiable ∧ ¬ (ramseyFormula 18 4 4).Satisfiable := by
  rw [ramseyFormula_satisfiable_iff, ramseyFormula_satisfiable_iff, ramseyNumber_four_four]
  decide

/-- `RAMSEY(6, 3, 3)` is total and every coloring yields a falsified clause of `ramseyFormula`. -/
example (x : RamseyEdge 6 → Bool) :
    ∃ cl ∈ ramseyFormula 6 3 3, cl.eval x = false := by
  obtain ⟨w, hw⟩ := exists_ramseyQueryProblem (ramseyNumber_three_three.le) x
  exact ⟨_, ramseyQueryProblem_falsifies_clause hw⟩

/-- Edge symmetry and looplessness boundary on `Fin 3`. -/
example :
    mkEdge (0 : Fin 3) 2 (by decide) = mkEdge (2 : Fin 3) 0 (by decide) ∧
      Fintype.card (RamseyEdge 3) = 3 ∧
      ¬ (graphOfColoring (fun _ : RamseyEdge 3 => true)).Adj 0 0 := by
  refine ⟨mkEdge_comm _, ?_, fun h => h.1 rfl⟩
  rw [card_ramseyEdge]
  decide

/-- Failing witness boundary: on the all-red `K_3`, `{0, 1, 2}` is a red `3`-clique (`isRed = true`)
and NOT a blue `3`-independent set (`isRed = false`). -/
example :
    let x : RamseyEdge 3 → Bool := fun _ => true
    ramseyQueryProblem 3 3 3 x ⟨Finset.univ, true⟩ ∧
      ¬ ramseyQueryProblem 3 3 3 x ⟨Finset.univ, false⟩ := by
  refine ⟨Or.inl ⟨rfl, ?_, by decide⟩, ?_⟩
  · intro u _ v _ hne
    exact ⟨hne, rfl⟩
  · rintro (⟨h, _⟩ | ⟨_, hind⟩)
    · cases h
    · exact hind.isIndepSet (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ 1)
        (by decide) ⟨by decide, rfl⟩

end CslibFrontierTests.TFNP.Ramsey
