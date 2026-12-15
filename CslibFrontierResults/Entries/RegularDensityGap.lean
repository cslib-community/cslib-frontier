/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityStarChain

/-! # Collected results: no regular density between n^k and n^(k + 1) -/

register_result "regular-density-polynomial-gap" where
  title := "The density of a regular language is O(n^k) or, along an arithmetic progression of \
    lengths, at least (j + 1)^(k + 1)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.10",
      locator := "Vol. 1, Ch. 2, §3.5, p. 82" }
  ]
  theorems := [
    Language.IsRegular.density_le_or_pow_succ_le
  ]
  corollaries := [
    Language.not_density_le_and_pow_succ_le,
    Language.density_exactlyOnce,
    Language.isRegular_exactlyOnce
  ]
  scope := "Yu's Theorem 3.10 says that for each k ≥ 0 no regular language has a density \
    that is neither O(n^k) nor Ω(n^(k + 1)); Yu states it without proof. The theorem states, \
    for a regular language L over a finite alphabet and each k, that L.density n ≤ c (n + 1)^k \
    for all n and some c, or that (j + 1)^(k + 1) ≤ L.density (c + j m) for all j and some c \
    and m > 0. The lower bound is stated along an arithmetic progression of lengths because \
    Ω(n^(k + 1)) for all large n can fail: (aa)* (bb)* is not O(1) but has no word of odd \
    length. The two alternatives exclude each other. Exponential densities satisfy the second \
    alternative through Theorem 3.11. A polynomial density gives a finite union of star chains \
    with determined exponents (Theorem 3.6); if one of them has j ≥ k + 2 stars, choosing its \
    exponents as multiples of the lengths of the starred words gives at least (s + 1)^(j - 1) \
    words of each length c + s m. Every degree occurs: Language.exactlyOnce k, the words over \
    the subsets of Fin k in which each t lies in exactly one letter, is regular and has \
    exactly n^k words of length n, as Yu remarks after Theorem 3.11."
