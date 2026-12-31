/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ALPProjection
import CslibFrontier.Privacy.DifferentialPrivacy.ALPProjectionUtility
import CslibFrontier.Probability.PMF.RandomWalkLastNonneg

/-!
# Collected results: Approximate Laplace Projection (ALP) mechanism
-/

register_result "aumullerlebedapagh2021-alp-privacy" where
  title := "Approximate Laplace Projection (ALP) mechanism: random rounding error and pure \
    differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := AumullerLebedaPagh2021,
      theorem := "Algorithms 2–5, Lemmas 2.8, 4.1, 4.12",
      locator := "arXiv:2106.10068v2 (27 September 2021), §2 Lemma 2.8 p. 3, §4 Alg. 2 p. 4, \
        Lem. 4.1 pp. 5–6, Alg. 3 p. 6, Lem. 4.12 pp. 8–9, Algs. 4–5 p. 9" }
  ]
  theorems := [
    Cslib.Privacy.stochasticRound_expected_abs_err_le,
    Cslib.Privacy.differentiallyPrivate_alp1Projection,
    Cslib.Privacy.differentiallyPrivate_alpProjection
  ]
  corollaries := [
    Cslib.Privacy.stochasticRound_expected_abs_err,
    Cslib.Privacy.alp1Sketch_apply_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-alp-projection at commit \
    0f81ba5549e98b3ecca4894182e430a3d1f122f3 (meaning hash 0960940f12bcbb3c) against \
    AumullerLebedaPagh2021 (arXiv:2106.10068v2 [cs.CR], 27 September 2021, SHA-256 \
    d9a50dc5062a1174ff573e4a6135357b6b46297f609420c215979a0db88e440d: §2 Lemma 2.8 p. 3, \
    §4 Alg. 2 p. 4, Lem. 4.1 pp. 5–6, Alg. 3 p. 6, Lem. 4.12 pp. 8–9, Algs. 4–5 p. 9), \
    inspecting all opened definitions, registered theorems and corollaries, docstrings, scope, \
    axioms, and inline witnesses (6-point check PASS)."
  scope := "Exact discrete-PMF formalization of the Approximate Laplace Projection (ALP) mechanism \
    from [AumullerLebedaPagh2021, §2, §4] (corresponding to OpenDP's make_alp_queryable \
    primitive), packaged as OpenDP Measurement values (alpProjectionMeasurement, \
    alpQueryMeasurement, alpHistogramMeasurement). Proves random-rounding expected error ≤ 1/2 \
    (Lemma 2.8) and pure 1-DP and ε-DP under ℓ₁ adjacency for arbitrary grid sizes and hash \
    functions (Lemmas 4.1, 4.12). Formalizes Algorithms 3 and 5 directly without Section 2's \
    implicit [0, u] output clamping (which only decreases error and preserves DP by \
    post-processing). Does not model Word-RAM access time (Lemmas 4.3, 4.14 runtime, \
    Theorem 4.16), hash-seed bit-packing (Lemmas 4.2, 4.13), or Section 5 combined thresholding \
    (Algorithms 6–9, Theorems 5.10–5.11)."

register_result "aumullerlebedapagh2021-alp-utility" where
  title := "Approximate Laplace Projection (ALP) mechanism: expected per-entry error and \
    exponential tail bounds for sparse vectors"
  topic := "differential privacy"
  sources := [
    { paper := AumullerLebedaPagh2021,
      theorem := "Lemmas 4.4, 4.6–4.11, 4.14–4.15, Appendix A",
      locator := "arXiv:2106.10068v2 (27 September 2021), §4 pp. 6–9 (Lem. 4.4 pp. 6–7, \
        Lems. 4.6–4.7 p. 7, Lems. 4.8–4.11 p. 8, Lems. 4.14–4.15 p. 9), Appendix A p. 14" }
  ]
  theorems := [
    Cslib.Privacy.alp1IntegerEstimate_expected_err_le,
    Cslib.Privacy.alp1IntegerEstimate_tail_lt,
    Cslib.Privacy.alp1IntegerEstimate_high_prob,
    Cslib.Privacy.alp1Estimator_expected_err_le_add_integer,
    Cslib.Privacy.alp1Estimator_expected_err_le,
    Cslib.Privacy.alp1Estimator_tail_lt,
    Cslib.Privacy.alp1Estimator_high_prob,
    Cslib.Privacy.alpEstimator_expected_err_le,
    Cslib.Privacy.alpEstimator_tail_lt,
    Cslib.Privacy.alpEstimator_high_prob
  ]
  corollaries := [
    Cslib.Probability.PMF.hasSum_mul_centralBinom_mul_pow,
    Cslib.Probability.PMF.iid_coin_lastNonneg_expect_le,
    Cslib.Probability.PMF.iid_coin_lastNonneg_tail_lt,
    Cslib.Probability.PMF.piFin_coin_lastNonneg_expect_le,
    Cslib.Probability.PMF.piFin_coin_lastNonneg_tail_lt
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-alp-projection at commit \
    0f81ba5549e98b3ecca4894182e430a3d1f122f3 (meaning hash 6ad9b7263223a337) against \
    AumullerLebedaPagh2021 (arXiv:2106.10068v2 [cs.CR], 27 September 2021, SHA-256 \
    d9a50dc5062a1174ff573e4a6135357b6b46297f609420c215979a0db88e440d: §4 pp. 6–9, Lem. 4.4 \
    pp. 6–7, Lems. 4.6–4.7 p. 7, Lems. 4.8–4.11 p. 8, Lems. 4.14–4.15 p. 9, Appendix A p. 14), \
    inspecting all opened definitions, registered theorems and corollaries, docstrings, scope, \
    axioms, and inline witnesses (6-point check PASS)."
  scope := "Exact non-asymptotic utility analysis for ALP1 and ALP over arbitrary finite index \
    types ι, column counts m satisfying β ≤ m * α (resp. β * ε ≤ m * α), and independent \
    two-universal hash families (Cslib.Probability.IsTwoUniversal) with no [Fintype Seed] \
    assumption. Proves negatively drifted simple random walk expected and tail last-nonnegative \
    bounds (Lemmas 4.6, 4.9, Appendix A in RandomWalkLastNonneg.lean), expected per-entry error \
    max 0 (x i - β) + (1/2 + (4α + 4)/α² + (4γ + 4)/γ²) · (α/ε) for all nonnegative k-sparse \
    vectors with 2k < s (Lemmas 4.4, 4.7, 4.8, 4.14), and exponential tail and high-probability \
    quantile bounds for x i ≤ β (Lemmas 4.9, 4.10, 4.11, 4.15). Does not model Word-RAM runtime \
    or hash-seed bit-packing."
