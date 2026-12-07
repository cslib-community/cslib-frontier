/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.KinserSubspaceInequality

/-! # Collected results: Kinser's infinite family of subspace-rank inequalities -/

open Cslib.Probability.PMF in
register_result "kinser-subspace-inequalities" where
  title := "Kinser's infinite family of n-subspace rank inequalities, strict separation from \
    the Ingleton cone, and independence from all inequalities on fewer than n subspaces"
  topic := "probability"
  sources := [
    { paper := Kinser2011,
      theorem := "Theorem 1 eq. (2) (n-subspace rank inequality I_n over arbitrary division rings \
        for all n ≥ 4), §3.1 (telescoping proof of validity), and §3.2 Proposition 3 \
        (almost-realizable polymatroid T_n and independence of I_n from all < n-subspace \
        inequalities)",
      locator := "arXiv:0905.1519v3 (SHA-256 ccad4442), Theorem 1 eq. (2) p. 2, §3.1 pp. 4–5, \
        and §3.2 Proposition 3 pp. 5–6" }
  ]
  theorems := [
    kinserExpr_four_eq_ingleton,
    kinser_ineq_of_subspace_rank,
    kinser_ineq_subspaceRankCone,
    subspaceRankCone_subset_ingletonCone,
    kinserWitness_isPolymatroid,
    kinserExpr_kinserWitness,
    ingleton_ineq_kinserWitness,
    subspaceRankCone_ssubset_ingletonCone,
    kinserExpr_not_pullback_of_lt
  ]
  corollaries := [
    kinserWitness_not_mem_subspaceRankCone,
    kinserWitness_mem_ingletonCone
  ]
  review := .recorded
  scope := "Finite-dimensional subspaces over arbitrary division rings for Kinser's infinite \
    family of n-subspace inequalities I_n (n ≥ 4) and finite-field subspace-rank cones \
    SubspaceRankCone n versus IngletonCone n over Cslib.Probability.PMF. Proves that I_4 \
    recovers Ingleton's inequality, that every arrangement of n ≥ 4 subspaces over any division \
    ring satisfies 0 ≤ kinserExpr hn, that Kinser's polymatroid T_n lies in \
    IngletonCone n \\ SubspaceRankCone n for every n ≥ 5 (giving SubspaceRankCone n ⊂ \
    IngletonCone n), and that for every n ≥ 5 and k < n, I_n does not follow from pulling back \
    any linear inequality valid on SubspaceRankCone k along any union-preserving map \
    S ↦ S.biUnion f (via an explicit F₂ subspace realization of the pullback of T_n). The \
    facet/irreducibility assertion of Theorem 1 (§3.3) is outside the scope of this PR."
