/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ExactDiscreteSamplers

/-!
# Collected results: exact Las Vegas discrete privacy samplers
-/

register_result "cks20-exact-las-vegas-samplers" where
  title := "Exact Las Vegas samplers for Bernoulli(exp(-γ)), discrete Laplace, and discrete \
    Gaussian"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 5: Theorem 32, Propositions 33–34, Fact 35, and Algorithms 1–3",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §5, pp. 30–34, 36" }
  ]
  theorems := [
    Cslib.Privacy.bernoulliExpUnit_eq_coin,
    Cslib.Privacy.bernoulliExpUnitState_tsum_iters,
    Cslib.Privacy.bernoulliExpSampler_eq_coin,
    Cslib.Privacy.bernoulliExpSamplerWithCalls_tsum_calls_le,
    Cslib.Privacy.discreteLaplaceSampler_eq_discreteLaplace,
    Cslib.Privacy.discreteLaplaceSampler_tsum_trials_lt,
    Cslib.Privacy.discreteGaussianSampler_eq_discreteGaussian,
    Cslib.Privacy.discreteGaussianSampler_tsum_trials_lt
  ]
  corollaries := [
    Cslib.Probability.PMF.geometric_map_div,
    Cslib.Probability.PMF.rejectionTrialLoop_eq_prod,
    Cslib.Probability.PMF.rejectionTrialLoop_tsum_trials,
    Cslib.Privacy.bernoulliExpUnitState_toOuterMeasure_ge,
    Cslib.Privacy.discreteLaplaceStep_acceptProb_ge,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteLaplaceSampler,
    Cslib.Privacy.discreteGaussianStep_acceptProb_gt,
    Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussianSampler,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussianSampler_exact
  ]
  review := .recorded
  reviewNote := "Pending separate-context 6-point primary-source check."
  scope := "Exact PMF-level Las Vegas loop semantics (via Cslib.Probability.PMF.loopExit and \
    rejectionSample) for Algorithms 1, 2, and 3 of CanonneKamathSteinke2020 §5: exact output \
    distributions (bernoulliExpSampler = coin (exp (-γ)) for real γ ≥ 0, discreteLaplaceSampler \
    = discreteLaplace (t / s) for positive integers s, t, discreteGaussianSampler = \
    discreteGaussian σ hσ 0 for real σ > 0), exact iteration/call counts (E[K*] = exp γ on \
    [0, 1], E[recursive calls] ≤ (1 - exp (-1))⁻¹, Algorithm 2 acceptance ≥ (1 - exp (-1)) / 2 \
    and E[outer trials] < 16 / 5, Algorithm 3 acceptance > 29 / 100 and E[outer trials] < \
    100 / 29), independence of rejection trial count and accepted output (footnote 13), quotient \
    closure of geometric laws (Fact 35, for p ∈ [0, 1), correcting the paper's p ∈ (0, 1] \
    endpoint typo), and zero-slack (ε, 0)-DP, zCDP, and CKS20 Theorem 7 exact (ε, δ)-DP \
    corollaries. Abstracts finite-precision uniform-bit Bernoulli(n/d) simulation, arbitrary-size \
    integer arithmetic, Word-RAM runtime, timing side-channels, and §5.4 Lemma 37 subexponential \
    iteration-count tail bounds. Also notes two additional printed proof slips in §5 (Prop 33 \
    product upper index and sign in the γ > 1 display on p. 31, and an invalid intermediate \
    lower bound at t = 1, σ < 1 / √(2 π) in the Theorem 32 proof on p. 34, bypassed directly \
    in discreteGaussianAcceptProb_gt)."
