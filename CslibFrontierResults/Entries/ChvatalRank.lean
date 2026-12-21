/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank

/-!
# Exact Chvátal–Gomory rank `n` on the half-cube corner system
-/

register_result "chvatal-cook-hartmann-cg-rank-exact-n" where
  title := "Exact Chvátal–Gomory rank n for the half-cube corner system"
  topic := "proof complexity"
  sources := [
    { paper := ChvatalCookHartmann1989,
      theorem := "Lemma 7.2 (half-cube corner lower bound 1/2 e ∈ S^{(k-1)}; paired with ≤ n \
        upper derivation)",
      locator := "Section 7, Lemma 7.2, pp. 482--483 (eq. (7.5); also Section 1 pp. 456--457 \
        and Section 6 pp. 477--478; open Waterloo scan cpproofs.pdf, SHA-256 8a738927)" }
  ]
  theorems := [Cslib.Logic.PL.CuttingPlanes.cch_cg_rank_exact_n]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c (not human review) \
    against W. Cook's open Waterloo author scan PDF of ChvatalCookHartmann1989 \
    (https://www.math.uwaterloo.ca/~bico/papers/cpproofs.pdf, LAA 114/115:455--499, SHA-256 \
    8a738927; Section 1 pp. 456--457, Section 6 pp. 477--478, Section 7 Lemma 7.2 pp. 482--483). \
    Chvatal1973 (Discrete Math. 4(4):305--337) is paywalled/unverified and credited only as \
    historical background. Non-vacuity tests verified in \
    CslibFrontierTests/Logics/Propositional/CuttingPlanes/ChvatalRank.lean."
  scope := "For every n : ℕ, halfCubeCornerSys n is the 2× integer scaling of the 2^n half-cube \
    corner inequalities S of ChvatalCookHartmann1989 (Section 7, Lemma 7.2, pp. 482--483; \
    building on the Chvátal–Gomory closure hierarchy of Chvatal1973, historical background, \
    paywalled/unverified), formulated in ≥ orientation over Cslib.Logic.PL.Ineq (Fin n) with \
    inductive Chvátal–Gomory rounds InCGRound. The theorem cch_cg_rank_exact_n proves 0-1 \
    unsatisfiability, the ≥ n lower bound matching Lemma 7.2 (1/2 e ∈ S^{(n-1)} for n ≥ 1), and \
    the ≤ n syntactic upper derivation InCGRound (halfCubeCornerSys n) n Ineq.contra alongside \
    it (with edge case n = 0 hitting Ineq.contra = 0 ≥ 1 at round 0)."
