/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePAC

/-!
# Collected results: generic private PAC learning via the exponential mechanism
-/

register_result "vadhan2016-private-pac" where
  title := "Generic proper private PAC learning via the exponential mechanism"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 8.1 Definition 8.2 and Theorem 8.3",
      locator := "August 9, 2016 tutorial manuscript, §8.1, printed pp. 67–68 (PDF pp. 68–69)" }
  ]
  theorems := [
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_fintype_vcDim
  ]
  corollaries := [
    Cslib.Privacy.pointwiseSensitivity_privateERMUtility,
    Cslib.Privacy.privateERM_support_subset,
    Cslib.Privacy.differentiallyPrivate_privateERM,
    Cslib.Privacy.privateERM_toOuterMeasure_gt_error_le_of_isRepresentative,
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_finite,
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_vcDim,
    Cslib.Privacy.card_le_add_one_pow_of_shatters
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check at \
    1e233b7a1901 (see PR description; not human review): SOURCE PASS against Vadhan2016 (August \
    9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §8.1 printed pp. 67–68 / \
    PDF pp. 68–69, Definition 8.2 and Theorem 8.3; §1.4 & §4.1 context cross-checked); 2017 \
    Springer chapter pagination and secondary references not directly inspected."
  scope := "Information-theoretic / semantic private PAC learning (Definition 8.2) via the \
    discrete PMF exponential-mechanism learner privateERM over a finite nonempty concept class H \
    under HammingAdjacent. Proves properness (support ⊆ H), exact (ε, 0)-DP over all worst-case \
    neighboring labeled samples (matching Dwork–Roth normalization at sensitivity 1, avoiding the \
    manuscript's 2ε factor), and agnostic (hence realizable) (α, β)-PAC accuracy over all \
    probability measures D via both finite-class uniform convergence and VC uniform convergence \
    with Perles–Sauer–Shelah (|H| ≤ (|α| + 1) ^ d). Computational efficiency and exact sampling \
    cost are not modelled."
