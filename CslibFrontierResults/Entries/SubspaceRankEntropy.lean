/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SubspaceRankEntropy

/-! # Collected results: Subspace-rank cones, group-characterizable entropy, and S₅ violation -/

open Cslib.Probability.PMF in
register_result "subspace-rank-group-entropy" where
  title := "Ingleton's inequality for subspace arrangements, Chan–Yeung group-characterizable \
    entropy embeddings, and the S₅ subgroup-lattice Ingleton violation"
  topic := "probability"
  sources := [
    { paper := Kinser2011,
      theorem := "Section 1.2 eq. (1) (Ingleton's inequality) and Section 2 Lemma 2 \
        (pullback closure of realizable polymatroids)",
      locator := "arXiv:0905.1519v3 (SHA-256 ccad4442), §1.2 eq. (1) p. 2 and §2 Lemma 2 pp. 3–4" },
    { paper := MaoHassibi2009,
      theorem := "Section I-A (group-characterizable vectors in Γ*_n), Section I-B eq. (3) \
        (finite-group Ingleton inequality), and Section IV (S₅ four-subgroup Ingleton violation)",
      locator := "arXiv:0910.1335v1 (SHA-256 34ed62d6), §I-A pp. 2–3, §I-B eq. (3) p. 4, \
        and §IV p. 8" },
    { paper := Ingleton1971, theorem := unverified, locator := unverified },
    { paper := ChanYeung2002, theorem := unverified, locator := unverified }
  ]
  theorems := [
    ingleton_ineq_of_subspace_rank,
    ingleton_ineq_subspaceRankVec,
    ingleton_ineq_subspaceRankCone,
    linearEntropic_subset_groupCharacterizable,
    groupCharacterizable_subset_entropic,
    subspaceRankCone_subset_almostEntropic,
    ingletonExpr_s5GroupEntVec,
    linearEntropic_ssubset_groupCharacterizable,
    subspaceRankCone_ssubset_almostEntropic
  ]
  corollaries := [
    subspaceRankVec_isPolymatroid,
    linearEntropic_subset_subspaceRankCone,
    subspaceRankCone_pullback,
    subspaceRankCone_pullback_map,
    groupEntVec_eq_logb_card_div,
    s5GroupEntVec_mem_groupCharacterizable,
    s5GroupEntVec_violates_ingleton,
    s5GroupEntVec_not_mem_subspaceRankCone
  ]
  review := .recorded
  scope := "Finite-dimensional subspaces over arbitrary division rings for Ingleton's inequality \
    (ingleton_ineq_of_subspace_rank, ingleton_ineq_subspaceRankVec), finite-field subspace-rank \
    cones SubspaceRankCone n and finite-group subgroup lattices GroupCharacterizableRegion n \
    over Cslib.Probability.PMF. Proves the inclusion chain LinearEntropicRegion n ⊆ \
    GroupCharacterizableRegion n ⊆ EntropicRegion n and SubspaceRankCone n ⊆ AlmostEntropicCone n, \
    the explicit S₅ four-subgroup witness giving □(C, D; A, B) = log₂(15/16) < 0, and strict \
    separations LinearEntropicRegion n ⊂ GroupCharacterizableRegion n and SubspaceRankCone n ⊂ \
    AlmostEntropicCone n for all n ≥ 4. The reverse density closure(cone Υ_n) = closure(Γ*_n), \
    Ingleton_4 = L_4, and Kinser's five-subspace inequality K₅ are deferred to follow-up PRs \
    under #11814."
