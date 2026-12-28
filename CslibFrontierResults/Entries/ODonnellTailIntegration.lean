/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.Rademacher.TailIntegration

/-!
# Collected results: tail integration for regular linear forms
-/

register_result "odonnell-tail-integral-regular-linear-form" where
  title := "Integrating Berry–Esseen bounds for Rademacher first absolute moments"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.31(b–d)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 137, with Theorem 5.16 on p. 119" }
  ]
  theorems := [
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_integral_le,
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_log,
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_of_nonuniform
  ]
  review := .agentReviewed
  reviewNote := "Non-author AI source check by tai531_source (Codex) against O’Donnell, \
    https://arxiv.org/pdf/2105.10386v1#page=137, pp. 118–119 and 136–137, PDF SHA-256 \
    624b33577351086b7d8140d288af81ea9d60150ee1e56c5645060a45b4c9acb6. \
    Checked uniform signs, unit norm, the small-ε range, both tails and the linear \
    estimate conditional on the nonuniform CDF bound supplied in part (d)."
  scope := "For independent uniform signs with real weights of squared norm one and magnitudes \
    at most ε, the difference of first absolute moments from the standard Gaussian is at most \
    2(30εT + exp(−T²/2)) for T ≥ 1. This gives 2(30√2 + 1)ε√(log(1/ε)) for ε ≤ exp(−1). \
    Part (d) deduces error at most 8Cε assuming the given nonuniform CDF error bound \
    C Σ |aᵢ|³/(1 + |t|³) on t ≥ 0. The nonuniform theorem itself is not proved here. \
    An inline example checks both tails in (a) using existing concentration bounds."
