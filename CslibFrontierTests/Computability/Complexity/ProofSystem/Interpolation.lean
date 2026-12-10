/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation

/-!
# Tests for feasible interpolation, restriction closure, and weak automatability

Boundary witnesses exercising `SplitCNFInstance.SharedBounded` (positive and negative) and
`SplitCNFInstance.toCNF` satisfiability/unsatisfiability.
-/

namespace CslibFrontierTests.ProofSystemInterpolation

open Cslib.Complexity Cslib.Logic.PL

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).SharedBounded := by
  simp [SplitCNFInstance.SharedBounded]

example :
    ¬ ({ shared := 0
         left := [[(.inl 0, true)]]
         right := [] } : SplitCNFInstance).SharedBounded := by
  rintro ⟨hleft, -⟩
  exact Nat.not_lt_zero 0 (hleft [(.inl 0, true)] List.mem_cons_self 0 true List.mem_cons_self)

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).toCNF ∈ UNSAT := by
  intro hsat
  obtain ⟨σ, hσ⟩ := (SplitCNFInstance.toCNF_mem_SAT_iff _).1 hsat
  simp only [CNF.appendShared, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hσ
  cases hx : σ (.inl 0) <;> cases hy : σ (.inr (.inl 0)) <;>
    simp [CNF.eval, Clause.eval, Literal.eval, hx, hy] at hσ

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)]]
       right := [[(.inl 0, false), (.inr 0, true)]] } : SplitCNFInstance).toCNF ∈ SAT := by
  refine (SplitCNFInstance.toCNF_mem_SAT_iff _).2 ⟨fun _ => true, ?_⟩
  simp only [CNF.appendShared, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
  exact ⟨by decide, by decide⟩

end CslibFrontierTests.ProofSystemInterpolation
