/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.AGMIntegral

/-! # Gauss's integral for the arithmetic-geometric mean -/

register_result "gauss-agm-integral" where
  title := "Gauss's integral for the arithmetic-geometric mean"
  topic := "special functions"
  sources := [
    { paper := DLMF, theorem := "Eq. 19.8.4",
      locator := "Release 1.2.8 (2026-09-15), §19.8(i), Eq. 19.8.4" }
  ]
  theorems := [
    Real.agmIntegral_eq_pi_div_agm
  ]
  review := .agentReviewed
  reviewNote := "The non-author review reviewer-codex-edemaine-11363 independently checked \
    DLMF Eq. 19.8.4 against the statement at 83ea968a56 and found it equivalent on the positive \
    domain. \
    https://github.com/cslib-community/cslib-frontier/pull/11363#pullrequestreview-6207969228"
  scope := "For real a, b > 0 (as elements of ℝ≥0, with Mathlib's NNReal.agm), \
    Real.agmIntegral a b, the integral over the whole real line of \
    1 / sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)), equals π / agm a b. DLMF Eq. 19.8.4 states \
    that the reciprocal AGM is (2 / π) times the integral over [0, π/2] of \
    1 / sqrt (a ^ 2 cos ^ 2 θ + b ^ 2 sin ^ 2 θ), and also (1 / π) times the integral over \
    (0, ∞) of 1 / sqrt ((t + a ^ 2) (t + b ^ 2) t); the substitution t = s ^ 2 turns the latter \
    into twice the integral over positive s, which is the whole-line integral by evenness. The \
    statement assumes a, b > 0, the domain of Eq. 19.8.4; if a or b is 0 the integral diverges. \
    The elliptic-integral form K(κ) = π / (2 agm (1, κ')) (Eq. 19.8.5) and the \
    asymptotics of agm 1 y as y → 0 (NNReal.tendsto_agm_one_mul_log) are not part of this entry."
