/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring

/-! # Exponential bounded-weight cutting planes lower bounds for clique–colouring formulas -/

register_result "krajicek-cutting-planes-clique-coloring" where
  title := "Krajíček: exponential lower bound for bounded-weight cutting planes on clique–colouring"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997,
      theorem := "Theorem 6.4, Corollary 7.3(2)",
      locator := "Author preprint interpol.ps: §6 Theorem 6.4 (pp. 20–22); §7 Def. 7.1, \
        Thm. 7.2, Cor. 7.3(2) (pp. 23–25); JSL 62(2) unverified" }
  ]
  theorems := [
    Cslib.Logic.PL.CuttingPlanes.exists_separates_of_isProof_cliqueColoring,
    Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring,
    Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring_sqrt,
    Cslib.Logic.PL.CuttingPlanes.two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le,
    Cslib.Logic.PL.CuttingPlanes.eventually_not_exists_poly_polyWeight_refutation_cliqueColoring,
    Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_weight_refutation_cliqueColoring
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    Krajicek1997 preprint interpol.ps (SHA-256 ea0d64ff); JSL 62(2) and AlonBoppana1987 \
    paywalled/unverified; not human review."
  scope := "Bounded-weight cutting planes refutations of the CNF translation \
    (CNF.cliqueColoring n k r).toIneqs (Clique_{n,k} ∧ Color_{n,r}). Combines Krajíček's monotone \
    feasible interpolation for cutting planes with the Alon–Boppana monotone circuit lower bound \
    (AlonBoppana1987) to prove that for every n ≥ 2 ^ 76 and ⌊√n⌋ < k ≤ ⌊√n⌋ + 2, any refutation \
    whose private clique-variable coefficients have magnitude at most 2 ^ (⌊n^{1/4}⌋ / 16) has \
    strictly more than 2 ^ (⌊n^{1/4}⌋ / 8) lines, ruling out polynomial-size, polynomial-weight \
    cutting planes refutations. Unrestricted-weight and semantic cutting planes (Pudlák 1997) \
    are not covered; JSL 62(2) pagination and AlonBoppana1987 locators remain unverified \
    (paywalled)."
