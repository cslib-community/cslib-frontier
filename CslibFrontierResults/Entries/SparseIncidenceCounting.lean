/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparseIncidenceEndpoint

/-! # Counting sparse polynomial systems by contraction -/

register_result "sparse-polynomial-counting-by-contraction" where
  title := "Counting sparse polynomial systems by contraction"
  topic := "fine-grained complexity"
  sources := [
    { paper := OpenAI2026ETH, theorem := "Lemma D.2",
      locator := "Appendix D.3, pp. 54–57, manuscript revised 25 October 2026, openai/math at \
        7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a" }
  ]
  theorems := [Cslib.Complexity.SubexponentialSAT.IncidenceBranching.exists_sparsePolynomialCounter]
  review := agentReviewed
  reviewNote := "Independent source check by codex-sparse-source-d2-review on 2 December 2026, \
    https://github.com/cslib-community/cslib-frontier/pull/10245#issuecomment-7335559515."
  scope := "For each fixed degree k and sparsity exponent c, one deterministic multitape \
    machine counts all common Boolean zeros from the raw F₂ monomial lists on n declared \
    variables. There are at most cn equations and at most ⌈log₂ n⌉^c monomials of length at \
    most k per equation. Time is polynomial in n times 2^O(n log log n / √log n), and \
    workspace is polynomial in n. Repeated variables and cancelling monomials are allowed. An \
    exhaustive fallback extends the source's n ≥ 20 and k,c ≥ 1 to all natural sizes and \
    parameters."
