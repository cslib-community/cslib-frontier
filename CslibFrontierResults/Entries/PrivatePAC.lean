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
    Cslib.Privacy.privateERM_support_subset,
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_vcDim,
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_fintype_vcDim
  ]
  corollaries := [
    Cslib.Privacy.pointwiseSensitivity_privateERMUtility,
    Cslib.Privacy.differentiallyPrivate_privateERM,
    Cslib.Privacy.isPrivatePACLearner_privateERM_of_finite
  ]
  review := .recorded
  scope := "Information-theoretic / semantic private PAC learning (Definition 8.2) via the \
    discrete PMF exponential-mechanism learner privateERM over a finite nonempty concept class H \
    under HammingAdjacent. IsPrivatePACLearner is a Prop-valued structure bundling 0 ≤ α_err and \
    0 ≤ β_conf (so ENNReal.ofReal cannot silently clamp negative parameters to 0) alongside \
    DifferentiallyPrivate and the expected excess-error bound. Primary theorems establish \
    properness (privateERM_support_subset: support ⊆ H) together with exact (ε, 0)-DP over all \
    worst-case neighboring labeled samples and agnostic (hence realizable, where \
    optimalError D H = 0) (α, β)-PAC accuracy over all probability measures D for 0 ≤ α_err, \
    0 < β_conf, and 0 ≤ ε in both the log |H| VC-uniform-convergence form \
    (isPrivatePACLearner_privateERM_of_vcDim) and the finite-domain Perles-Sauer-Shelah \
    d · log (|α| + 1) form (isPrivatePACLearner_privateERM_of_fintype_vcDim, via \
    ncard_le_add_one_pow_of_shatters), plus the finite-class corollary \
    isPrivatePACLearner_privateERM_of_finite. Deviations from Vadhan2016 §8.1 Definitions \
    8.1-8.2 and Theorem 8.3: (1) IsPrivatePACLearner bounds expected hypothesis error \
    (error D h > optimalError D C + ENNReal.ofReal α_err) over S ∼ D^m and h ∼ L S (matching \
    Theorem 8.3's proof) rather than single-point challenge prediction h(x_{n+1}) = c(x_{n+1}); \
    (2) it describes a single learner at fixed parameters (m, α_err, β_conf, ε_dp, δ_dp) rather \
    than an asymptotic concept-class family C = (C_d) with n = poly(d), constant ε, and δ \
    negligible in n and d (with 0 ≤ α_err, 0 ≤ β_conf enforced in the predicate and 1 ≤ α_err \
    or 1 ≤ β_conf forming the separate trivial-accuracy regime); (3) Theorem 8.3's VC endpoints \
    start directly from a finite shattering bound (∀ W, SetShatters H ↑W → W.card ≤ d) with \
    explicit non-asymptotic sample bounds rather than assuming non-private PAC-learnability or \
    formalizing PAC-learnable ↔ VC(C) ≤ poly(d) and the asymptotic poly(d) corollary; \
    (4) exponentialMechanism uses Dwork-Roth 2Δ normalization at sensitivity 1, yielding exact \
    (ε, 0)-DP rather than Vadhan's 2ε-DP (factor 4 in hm_dp); (5) properness is proved separately \
    in privateERM_support_subset; (6) computational efficiency and exact sampling cost are not \
    modelled."
