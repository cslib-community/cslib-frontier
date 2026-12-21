/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.BernoulliSubset

/-! # Harris–FKG correlation inequality and uniform-overlap Janson lower-tail corollary -/

register_result "harris-fkg-bernoulli-subset" where
  title := "Harris–FKG correlation inequality for finite-subset Bernoulli product measures"
  topic := "combinatorics"
  sources := [
    { paper := AlonSpencer2016,
      theorem := "Theorem 6.2.1 and Theorem 6.3.2",
      locator := "4th ed. (2016), Theorem 6.2.1 and signed/decreasing variants pp. 93–94; \
        Theorem 6.3.2 p. 96" }
  ]
  theorems := [
    Cslib.Combinatorics.BernoulliSubset.harris_antitone_mul_le,
    Cslib.Combinatorics.BernoulliSubset.harris_monotone_mul_le,
    Cslib.Combinatorics.BernoulliSubset.bernProb_mul_le_of_monotone,
    Cslib.Combinatorics.BernoulliSubset.prod_le_bernProb_forall,
    Cslib.Combinatorics.BernoulliSubset.harris_bernoulli_avoid_ge
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by coordinator-codex-edemaine at \
    48d436f1987c10b0475019270209c6f078186e6b against Alon–Spencer (4th ed., 2016), \
    Theorem 6.2.1 pp. 93–94 and Theorem 6.3.2 p. 96: \
    https://github.com/cslib-community/cslib-frontier/pull/11420#pullrequestreview-6209579421"
  scope := "Finite-subset Bernoulli(p) product measure on s.powerset for any ambient Finset α \
    and equal coordinate probability 0 ≤ p ≤ 1 (historically Harris 1960; Alon–Spencer Theorem \
    6.3.2 allows coordinate-dependent probabilities). Proves positive correlation for antitone \
    and monotone real-valued functions via Mathlib's Finset.four_functions_theorem, monotone-event \
    correlation, and exponential upper-set avoidance for p ≤ 1/2."

register_result "janson-extended-lower-tail-bernoulli-subset" where
  title := "Uniform-overlap Janson lower-tail corollary for subset-containment counts"
  topic := "probability"
  sources := [
    { paper := AlonSpencer2016,
      theorem := "Theorem 8.7.2 (uniform-overlap corollary)",
      locator := "4th ed. (2016), Theorem 8.7.2 p. 143; model and ordered-pair Δ p. 128" }
  ]
  theorems := [
    Cslib.Combinatorics.BernoulliSubset.bernProb_card_filter_subset_le_half
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by coordinator-codex-edemaine at \
    48d436f1987c10b0475019270209c6f078186e6b against Alon–Spencer (4th ed., 2016), \
    Theorem 8.7.2 p. 143 and p. 128: \
    https://github.com/cslib-community/cslib-frontier/pull/11420#pullrequestreview-6209579421"
  scope := "Uniform-overlap corollary of Alon–Spencer's one-sided Janson lower-tail bound \
    (Theorem 8.7.2 p. 143, distinct from Theorem 8.1.2 on p. 129): specializes γ = 1/2 and \
    relaxes Δ ≤ μ * D to bound the probability that #(B.filter (· ⊆ G)) ≤ μ / 2 by \
    exp (-μ / (8 * (1 + D))) under Bern(p)^⊗s (giving trivial bound 1 at μ = 0)."
