/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.ProofSystem.KrajicekPudlak

/-!
# Tests for Krajíček–Pudlák (1989) optimal and p-optimal proof system sufficiency

Strict `module` client checks exercising `exists_isOptimal_UNSAT_of_NE_eq_coNE` and
`exists_isPOptimal_UNSAT_of_E_eq_NE`, together with concrete `UNSAT` / `encCNF` witnesses showing
the returned optimal and p-optimal proof systems prove the empty-clause CNF `[[]]`.
-/

public section

namespace CslibFrontierTests.KrajicekPudlak

open Cslib.Logic.PL Turing.MultiTapeTM
open Cslib.Complexity Cslib.Complexity.ProofSystem

private theorem empty_clause_mem_UNSAT_test : ([[]] : CNF ℕ) ∈ UNSAT := by
  rintro ⟨α, hsat⟩
  simp [CNF.eval, Clause.eval] at hsat

/-- Under `NE = coNE`, `exists_isOptimal_UNSAT_of_NE_eq_coNE` yields an optimal `UNSAT` proof system
that in particular admits a proof of the concrete unsatisfiable CNF `[[]]`. -/
theorem optimal_proves_empty_clause
    (h : ∀ A : Set (List Bool), A ∈ NE encBits → Aᶜ ∈ NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal ∧ ∃ π : List Bool, P π = [[]] := by
  obtain ⟨P, hP⟩ := exists_isOptimal_UNSAT_of_NE_eq_coNE h
  exact ⟨P, hP, P.exists_eq empty_clause_mem_UNSAT_test⟩

/-- Under `E = NE`, `exists_isPOptimal_UNSAT_of_E_eq_NE` yields a p-optimal `UNSAT` proof system
that in particular admits a proof of `[[]]`. -/
theorem pOptimal_proves_empty_clause (h : E encBits = NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal ∧ ∃ π : List Bool, P π = [[]] := by
  obtain ⟨P, hP⟩ := exists_isPOptimal_UNSAT_of_E_eq_NE h
  exact ⟨P, hP, P.exists_eq empty_clause_mem_UNSAT_test⟩

end CslibFrontierTests.KrajicekPudlak
