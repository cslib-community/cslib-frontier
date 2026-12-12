/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity

/-! # Marginal stability and fractional block sensitivity -/

register_result "marginal-stability-iff-fractional-block-sensitivity" where
  title := "A Boolean function is ρ-stable at a point iff its fractional block sensitivity there \
    is at most ρ"
  topic := "query complexity"
  sources := [
    { paper := BrownCohenIrvingPiliourasChenLiXun2026, theorem := "Observation A.7",
      locator := "arXiv:2506.13609v2, Appendix A.4; with Definition 5.3 (Section 5) and \
        Definition A.6 (Appendix A.4)" }
  ]
  theorems := [Cslib.QueryComplexity.isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine on 2026-12-01 at \
    b703cea98712 against arXiv:2506.13609v2, Definition 5.3, Definition A.6 and Observation A.7, \
    opening IsSensitiveBlock, flipBlock, IsFractionalBlockPacking, fractionalBlockSensitivityAt, \
    IsMarginallyClose and IsMarginallyStableAt, in \
    https://github.com/cslib-community/cslib-frontier/pull/9886#pullrequestreview-6131222779."
  scope := "Pointwise: one Boolean function f on bit strings of any finite length, one point z, \
    and ρ : ℝ≥0. IsMarginallyStableAt ρ f z says that for every ε : ℝ≥0∞ (0 and ⊤ included; the \
    source has real ε > 0) and every distribution on bit strings whose every coordinate differs \
    from z with probability at most ε, f changes value with probability at most ρ ε. \
    fractionalBlockSensitivityAt f z is a real supremum over packings whose weights are indexed \
    by all blocks and vanish off the sensitive ones (the source: the optimal value of a linear \
    program over sensitive blocks); no linear-programming duality is used. Not covered: fbs(f), \
    the maximum over inputs in Definition A.6; the second half of Definition 5.3, stability \
    along the nodes a prover can visit; anything about the protocol. The statement has no \
    adversary, sampler or time bound."
