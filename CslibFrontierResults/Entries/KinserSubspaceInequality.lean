/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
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
    kinserWitness_isPolymatroid,
    kinserExpr_kinserWitness,
    ingleton_ineq_kinserWitness,
    subspaceRankCone_ssubset_ingletonCone,
    kinserWitness_pullback_mem_subspaceRankCone_of_lt,
    kinserExpr_not_conical_comb_of_lt
  ]
  corollaries := [
    kinserWitness_not_mem_subspaceRankCone,
    kinserWitness_mem_ingletonCone,
    kinserExpr_not_pullback_of_lt
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Kinser2011 arXiv:0905.1519v3 PDF (SHA-256 ccad4442, Theorem 1 \
    eq. (2) p. 2, §3.1 pp. 4–5, §3.2 Proposition 3 pp. 5–6) and all 9 registered theorems and \
    3 corollaries; facet/irreducibility (§3.3) is explicitly excluded in scope."
  scope := "Finite-dimensional subspaces over arbitrary division rings for Kinser's infinite \
    family of n-subspace inequalities I_n (n ≥ 4) and finite-field subspace-rank cones \
    SubspaceRankCone n versus IngletonCone n over Cslib.Probability.PMF. Proves that I_4 \
    recovers Ingleton's inequality, that every arrangement of n ≥ 4 subspaces over any division \
    ring satisfies 0 ≤ kinserExpr hn, that Kinser's polymatroid T_n lies in \
    IngletonCone n \\ SubspaceRankCone n for every n ≥ 5 (giving SubspaceRankCone n ⊂ \
    IngletonCone n), that for every n ≥ 5, k < n, and arbitrary map f : Fin k → Finset (Fin n) \
    the pullback S ↦ T_n(S.biUnion f) lies in SubspaceRankCone k (realized explicitly over F₂ \
    via either the diagonal or a cycle-split diagonal subspace), and consequently that I_n does \
    not lie in (and cannot be bounded below on IsPolymatroid by) the nonnegative cone generated \
    by all pullbacks of linear inequalities valid on SubspaceRankCone k for k < n \
    (kinserExpr_not_conical_comb_of_lt, with single-pullback corollary \
    kinserExpr_not_pullback_of_lt). The facet/irreducibility assertion of Theorem 1 (§3.3) is \
    outside the scope of this entry."
