/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.StatisticalQuery.NoisySimulation

/-!
# Collected results: simulating statistical query learners under random classification noise
-/

section
open Cslib.MachineLearning.StatisticalQuery

register_result "kearns-rcn-debiased-sq-estimator" where
  title := "Debiased estimator and known-rate simulation of statistical queries under random \
    classification noise"
  topic := "statistical learning"
  sources := [
    { paper := Kearns1998,
      theorem := "Lemma 2",
      locator := unverified }
  ]
  theorems := [
    expect_noisyLabelled_rcnEstimator,
    abs_expect_noisyLabelled_rcnEstimator_sub_le,
    Learns.toOuterMeasure_lt_disagreement_simulateNoisy_le
  ]
  review := .recorded
  reviewNote := "Awaits independent primary-source verification against the June 15, 1998 \
    manuscript of Kearns1998."
  scope := "Linear-channel debiased estimator rcnEstimator for [-1, 1]-valued statistical queries \
    (containing Kearns's {0, 1} predicates) under the AngluinLaird1988 random classification \
    noise model noisyLabelled: exact unbiasedness for η ∈ [0, 1] \\ {1 / 2}, misspecified-rate \
    bias at most 2 * |η' - η| / (1 - 2 * η') for η' < 1 / 2, and known-rate block-sample \
    simulation (simulateNoisy, using a fresh block of m > 0 noisy examples per query as in \
    Reyzin2020 Section 2.1 rather than Kearns's single-sample union bound). Model boundaries \
    relative to Kearns1998: (a) deterministic query-bounded semantic OracleComp learners with no \
    running-time bound, (b) fixed finite distribution D : PMF X ([Fintype X]) rather than \
    distribution-free PAC learning, and (c) finite-sample exponential failure-probability bound \
    2 * q * exp (-m * (1 - 2 * η)² * τ² / 2) in (q, m) rather than an asymptotic polynomial \
    sample-complexity or running-time theorem."

register_result "kearns-rcn-unknown-noise-sq-simulation" where
  title := "Simulating statistical query learners under unknown random classification noise"
  topic := "statistical learning"
  sources := [
    { paper := Kearns1998,
      theorem := "Theorem 3",
      locator := unverified }
  ]
  theorems := [
    Learns.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le
  ]
  review := .recorded
  reviewNote := "Awaits independent primary-source verification against the June 15, 1998 \
    manuscript of Kearns1998."
  scope := "Simulation of an SQ learner A satisfying Learns A D C τ (ε / 2) under an unknown \
    AngluinLaird1988 random classification noise rate η ∈ [0, η_b] (η_b < 1 / 2) by running \
    simulateNoisy across a uniform K-point midpoint grid noiseRateGrid on shared training blocks \
    of size m > 0 (when 2 * η_b ≤ K * (1 - 2 * η_b) * τ) and selecting a hypothesis minimizing \
    empirical miscount on an independent noisy validation sample of size m_test \
    (simulateUnknownNoise). Uses [-1, 1]-valued Query X and fresh per-query training blocks \
    (Reyzin2020 Section 2.1) rather than Kearns's single-sample union bound. Model boundaries \
    relative to Kearns1998 Theorem 3: (a) deterministic query-bounded semantic OracleComp \
    learners with no running-time bound (selectMinMiscount is noncomputable via \
    Function.argminOn), (b) fixed finite distribution D : PMF X ([Fintype X]) rather than \
    distribution-free PAC learning, and (c) finite-sample exponential failure-probability bound \
    in (m, m_test, K) rather than an asymptotic polynomial sample-complexity or running-time \
    theorem."

end
