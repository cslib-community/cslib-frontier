/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Thinning

/-! # Collected results on stochastic domination after independent thinning -/

register_result "fang-wang-thinning" where
  title := "Stochastic domination after independent thinning"
  topic := "probability"
  sources := [
    { paper := FangWang2026, theorem := "Theorem 1.2 and Corollary 1.3",
      locator := "STOC 2027 submission 1278, PDF p. 2, including equation (1.4)" },
    { paper := Talagrand2010Small, theorem := "Conjecture 7.8",
      locator := "Author manuscript, p. 10, Definition 7.7 and equations (7.8)–(7.9)" }
  ]
  theorems := [
    Cslib.Probability.Thinning.exists_thinning_coupling,
    Cslib.Probability.Thinning.exists_thinning_coupling_explicit_density,
    Cslib.Probability.Thinning.exists_thinning_coupling_of_alpha,
    Cslib.Probability.Thinning.conjecture78At_of_alpha_sq_le
  ]
  scope := "Finite ground type including the empty type. The parent is a spread PMF, and the \
    retention mask is independent of it. The joint PMF has the thinned and Bernoulli laws as \
    marginals and is supported on containing pairs. The density inequality clears the source's \
    positive denominators and also permits zero thinning. The alpha threshold is expressed as \
    alpha squared at most one minus alpha, including the upper-event formulation \
    of Talagrand Conjecture 7.8."
  review := .agentReviewed
  reviewNote := "Independent Codex agent codex-review-14845-3336e4 checked the September 12, \
    2026 Fang–Wang submission and Talagrand's author manuscript at commit 3336e442f2. \
    https://github.com/cslib-community/cslib-frontier/pull/14845#issuecomment-7630352922"
