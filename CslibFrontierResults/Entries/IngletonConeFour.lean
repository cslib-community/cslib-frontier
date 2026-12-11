/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.IngletonConeFour

/-! # Collected results: Four-variable Ingleton characterization and strict entropic hierarchy -/

open Cslib.Probability.PMF in
register_result "ingleton-cone-four-eq-subspace-rank" where
  title := "Constructive four-variable Ingleton characterization SubspaceRankCone 4 = \
    IngletonCone 4"
  topic := "probability"
  sources := [
    { paper := Kinser2011,
      theorem := "Section 1.2 (complete description of the four-subspace realizable cone R₄ by \
        the basic polymatroid inequalities and all permutations of Ingleton's inequality, citing \
        Hammer–Romashchenko–Shen–Vereshchagin 2000, Theorem 5)",
      locator := "arXiv:0905.1519v3 (SHA-256 ccad4442), §1.2 p. 2" }
  ]
  theorems := [
    mem_subspaceRankCone_four_iff,
    subspaceRankCone_four_eq_ingletonCone
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against Kinser2011 (https://arxiv.org/pdf/0905.1519v3.pdf, 11 pp., \
    SHA-256 ccad4442, §1.2 p. 2, citing Hammer–Romashchenko–Shen–Vereshchagin 2000 Theorem 5). \
    Checked mem_subspaceRankCone_four_iff, subspaceRankCone_four_eq_ingletonCone, and opened \
    SubspaceRankCone, IngletonCone, and ingletonExpr; paywalled \
    HammerRomashchenkoShenVereshchagin2000 (JCSS) was not inspected and is retained as \
    historical credit in scope."
  scope := "Four-variable finite-field subspace-rank cone SubspaceRankCone 4 (L₄) and Ingleton \
    cone IngletonCone 4 over Cslib.Probability.PMF. Proves constructively via Möbius-inversion \
    I-measure coordinates and explicit F₂/F₃ realizations of all 25 non-rank-1 extreme rays (plus \
    the 15 rank-1 rays) that a four-variable vector lies in SubspaceRankCone 4 if and only if it \
    is a Shannon polymatroid satisfying all six singleton Ingleton inequalities, yielding \
    SubspaceRankCone 4 = IngletonCone 4 (contrasting with strict containment \
    SubspaceRankCone n ⊂ IngletonCone n for all n ≥ 5 in KinserSubspaceInequality.lean). The \
    paywalled HammerRomashchenkoShenVereshchagin2000 JCSS PDF was not inspected locally; the \
    four-variable characterization statement was consulted via Kinser2011 (§1.2, p. 2)."

open Cslib.Probability.PMF in
register_result "entropic-cone-strict-hierarchy" where
  title := "Strict entropic cone hierarchy for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1997, theorem := unverified, locator := unverified },
    { paper := ZhangYeung1998, theorem := unverified, locator := unverified },
    { paper := ChanYeung2002, theorem := unverified, locator := unverified }
  ]
  theorems := [
    entropic_cone_strict_hierarchy
  ]
  corollaries := [
    ingletonCone_four_subset_almostEntropic,
    almostEntropicCone_subset_polymatroids,
    almostEntropicCone_ssubset_polymatroids
  ]
  review := .recorded
  scope := "Combines the cone inclusions and strict separations across SubspaceRankEntropy, \
    EntropicConeNonClosure, NonShannon, and IngletonConeFour into entropic_cone_strict_hierarchy \
    for all n ≥ 4 (LinearEntropicRegion n ⊂ GroupCharacterizableRegion n ⊆ EntropicRegion n ⊂ \
    AlmostEntropicCone n ⊂ {h | IsPolymatroid h} and SubspaceRankCone n ⊂ AlmostEntropicCone n), \
    together with the n = 4 inclusion IngletonCone 4 ⊆ AlmostEntropicCone 4 and the n ≥ 4 \
    polymatroid strict-inclusion corollaries."
