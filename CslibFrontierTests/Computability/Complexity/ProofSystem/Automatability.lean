/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Automatability

/-!
# Tests for proof-complexity automatability and Pudlák's theorem

Exercises `IsAutomatable`, `IsWeaklyAutomatable`, `unsatExhaustive`,
`isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP`, `ofDecider_isAutomatable`, and
`PolynomiallyBounded.SAT_mem_P_of_isWeaklyAutomatable`.
-/

namespace CslibFrontierTests.ProofSystemAutomatability

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Concrete unsatisfiable formula `(x₀) ∧ (¬x₀)` is not in `SAT`, and `empty_clause_mem_UNSAT`
witnesses `[[]] ∈ UNSAT`. -/
example : ([[(0, true)], [(0, false)]] : CNF ℕ) ∈ UNSAT ∧ ([[]] : CNF ℕ) ∈ UNSAT := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_, empty_clause_mem_UNSAT⟩
  cases h0 : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h0] at hσ

/-- Unconditional automatability, weak automatability, polynomial proof-length bound, and
`PromiseP` membership of `unsatExhaustive.canonicalPair`. -/
example :
    ProofSystem.unsatExhaustive.IsAutomatable ∧
    ProofSystem.unsatExhaustive.IsWeaklyAutomatable ∧
    ProofSystem.unsatExhaustive.canonicalPair ∈ PromiseP encCanonicalPairUnary := by
  have hauto := ProofSystem.unsatExhaustive_isAutomatable
  exact ⟨hauto, hauto.isWeaklyAutomatable, hauto.canonicalPair_mem_PromiseP⟩

/-- Extracting an explicit polynomial proof-length bound from `unsatExhaustive_isAutomatable`. -/
example :
    ∃ A : CanonicalPairInstance → List Bool,
      ComputableInPolyTime A encCanonicalPairUnary encBits ∧
        ∃ p : Polynomial ℕ, ∀ x ∈ ProofSystem.unsatExhaustive.canonicalPair.yes,
          ProofSystem.unsatExhaustive (A x) = x.formula ∧
            (A x).length ≤ p.eval ((encCNF x.formula).length + x.bound) := by
  simpa using ProofSystem.unsatExhaustive_isAutomatable.exists_poly_length_le

/-- Concrete simulation and Pudlák equivalence client: any refutation system simulated by
`unsatExhaustive` has its canonical pair in `PromiseP`, and any weakly automatable
polynomially bounded system puts `SAT ∈ P`. -/
example {S : ProofSystem encCNF UNSAT} (hsim : ProofSystem.unsatExhaustive.Simulates S) :
    S.IsWeaklyAutomatable ∧ S.canonicalPair ∈ PromiseP encCanonicalPairUnary := by
  have hwa : S.IsWeaklyAutomatable :=
    ProofSystem.unsatExhaustive_isAutomatable.isWeaklyAutomatable.of_simulates hsim
  exact ⟨hwa, ProofSystem.isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.1 hwa⟩

example {S : ProofSystem encCNF UNSAT} (hpb : S.PolynomiallyBounded)
    (hsep : S.canonicalPair ∈ PromiseP encCanonicalPairUnary) :
    SAT ∈ Cslib.Complexity.P encCNF := by
  have hwa : S.IsWeaklyAutomatable :=
    ProofSystem.isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.2 hsep
  exact hpb.SAT_mem_P_of_isWeaklyAutomatable hwa

/-- Conditional `ofDecider` automatability witness for `UNSAT`. -/
example {d : CNF ℕ → Bool} (hd : ComputableInPolyTime d encCNF encBool)
    (hL : ∀ φ, φ ∈ UNSAT ↔ d φ = true) :
    (ProofSystem.ofDecider cnfDecoder hd hL empty_clause_mem_UNSAT).IsAutomatable ∧
    (ProofSystem.ofDecider cnfDecoder hd hL
      empty_clause_mem_UNSAT).canonicalPair ∈ PromiseP encCanonicalPairUnary := by
  have hauto := ProofSystem.ofDecider_isAutomatable hd hL empty_clause_mem_UNSAT
  exact ⟨hauto, hauto.canonicalPair_mem_PromiseP⟩

end CslibFrontierTests.ProofSystemAutomatability
