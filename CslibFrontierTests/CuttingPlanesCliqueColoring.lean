/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Completeness

/-!
# Concrete checks for cutting planes lower bounds on clique–colouring formulas

Verified witnesses via strict `module` import:
* Non-vacuity: `(CNF.cliqueColoring 2 2 1).toIneqs` is unsatisfiable and admits an actual cutting
  planes refutation (via cutting planes completeness), certifying that `IsProof` and `Ineq.contra`
  on `(CNF.cliqueColoring n k r).toIneqs` are non-vacuous.
* Concrete instantiations of Krajíček's `2 ^ Ω(n^{1/4})` exponential lower bound at `n = 2 ^ 76`,
  the asymptotic polynomial-size/polynomial-weight exclusion at `C = 10, D = 10`, and
  `not_exists_polynomiallyBounded_weight_refutation_cliqueColoring`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CuttingPlanesCliqueColoring

open Cslib.BitString.Graph Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-! ### 1. Non-vacuity: `(CNF.cliqueColoring 2 2 1).toIneqs` has a cutting planes refutation -/

/-- `(CNF.cliqueColoring 2 2 1).toIneqs` is unsatisfiable and therefore admits a finite cutting
planes refutation, confirming that the refutation hypothesis is non-vacuous. -/
example :
    ∃ s, CuttingPlanes.RefutableInSize (CNF.cliqueColoring 2 2 1).toIneqs s := by
  refine CuttingPlanes.exists_refutableInSize_of_not_exists_holds ?_
  rintro ⟨σ, hσ⟩
  exact CNF.not_satisfiable_cliqueColoring (n := 2) (by decide)
    ⟨σ, (CNF.holds_toIneqs_iff σ (CNF.cliqueColoring 2 2 1)).1 hσ⟩

/-! ### 2. Concrete instantiations of Krajíček Corollary 7.3(2) -/

/-- At `n = 2 ^ 76` (`⌊n^{1/4}⌋ = 2 ^ 19 = 524288`), every cutting planes refutation of
`Clique_{n, 2^38+1} ∧ Color_{n, 2^38}` with clique-variable coefficients bounded by `2 ^ 32768`
has strictly more than `2 ^ 65536` lines. -/
example {ls : List (Ineq (Fin (edgeCount (2 ^ 76)) ⊕
    (Fin ((2 ^ 76 : ℕ).sqrt + 1) × Fin (2 ^ 76) ⊕
      Fin (2 ^ 76) × Fin (((2 ^ 76 : ℕ).sqrt + 1) - 1))))}
    (h : IsProof (CNF.cliqueColoring (2 ^ 76) ((2 ^ 76 : ℕ).sqrt + 1)
      (((2 ^ 76 : ℕ).sqrt + 1) - 1)).toIneqs ls)
    (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (2 ^ ((2 ^ 76 : ℕ).sqrt.sqrt / 16) : ℕ)) :
    2 ^ ((2 ^ 76 : ℕ).sqrt.sqrt / 8) < ls.length :=
  two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le le_rfl (Nat.lt_succ_self _)
    (by omega) h hc hM

/-- No `O(n ^ 10)`-line, `O(n ^ 10)`-weight cutting planes refutations exist eventually. -/
example :
    ∀ᶠ n in Filter.atTop,
      ¬ ∃ ls, IsProof (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt).toIneqs ls ∧
        Ineq.contra ∈ ls ∧
        ls.length ≤ n ^ 10 ∧
        ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (n ^ 10 : ℕ) :=
  eventually_not_exists_poly_polyWeight_refutation_cliqueColoring 10 10

/-- No polynomially bounded line and coefficient budgets refute `CliqueColoring`. -/
example :
    ¬ ∃ (f g : ℕ → ℕ), Cslib.PolynomiallyBounded f ∧ Cslib.PolynomiallyBounded g ∧
      ∀ n, ∃ ls, IsProof (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt).toIneqs ls ∧
        Ineq.contra ∈ ls ∧
        ls.length ≤ f n ∧
        ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (g n : ℕ) :=
  not_exists_polynomiallyBounded_weight_refutation_cliqueColoring

end CslibFrontierTests.CuttingPlanesCliqueColoring
