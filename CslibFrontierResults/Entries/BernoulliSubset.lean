/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.BernoulliSubset

/-! # Harris–FKG correlation inequality and uniform-degree extended Janson lower tail -/

register_result "harris-fkg-bernoulli-subset" where
  title := "Harris–FKG correlation inequality for finite-subset Bernoulli product measures"
  topic := "combinatorics"
  sources := [
    { paper := Harris1960, theorem := unverified, locator := unverified },
    { paper := AlonSpencer2016, theorem := "Chapter 6", locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.BernoulliSubset.harris_antitone_mul_le,
    Cslib.Combinatorics.BernoulliSubset.harris_monotone_mul_le,
    Cslib.Combinatorics.BernoulliSubset.bernProb_mul_le_of_monotone,
    Cslib.Combinatorics.BernoulliSubset.prod_le_bernProb_forall,
    Cslib.Combinatorics.BernoulliSubset.harris_bernoulli_avoid_ge
  ]
  scope := "Finite-subset Bernoulli(p) product measure on s.powerset for any ambient Finset α \
    and 0 ≤ p ≤ 1. Proves positive correlation for antitone and monotone real-valued functions \
    via Mathlib's Finset.four_functions_theorem, monotone-event Harris inequality, and exponential \
    upper-set avoidance."

register_result "janson-extended-lower-tail-bernoulli-subset" where
  title := "Uniform-degree extended Janson lower-tail inequality for subset-containment counts"
  topic := "probability"
  sources := [
    { paper := AlonSpencer2016, theorem := "Chapter 8", locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.BernoulliSubset.bernProb_card_filter_subset_le_half
  ]
  scope := "Uniform-degree extended Janson lower tail bounding the probability that the count of \
    realized patterns P ∈ B inside a Bern(p)^⊗s random subset drops to at most μ / 2 by \
    exp (-μ / (8 * (1 + D))) under uniform pairwise overlap bound D."
