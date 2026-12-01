/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Concrete client checking that no cubic translation maps Frege AST refutation size on
`PHP^{n+1}_n` to resolution line count. -/

namespace CslibFrontierTests.ProofComplexity.FregePigeonhole

open Cslib.Logic.PL

/-- No concrete cubic translation `s ↦ s ^ 3 + 10` maps Frege AST refutation size on `PHP^{n+1}_n`
to resolution line count. -/
example :
    ¬ ∀ n s,
      (∃ L, Frege.IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
        (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧ Frege.proofSize L ≤ s) →
      (CNF.pigeonhole (n + 1) n).RefutableInSize (s ^ 3 + 10) :=
  fun h => CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole
    ⟨fun s => s ^ 3 + 10, by fun_prop, h⟩

end CslibFrontierTests.ProofComplexity.FregePigeonhole
