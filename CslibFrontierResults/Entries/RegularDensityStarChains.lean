/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityStarChain

/-! # Collected results: regular languages of polynomial density -/

register_result "regular-polynomial-density-star-chains" where
  title := "A regular language has density O(n^k) iff it is a finite union of languages \
    x y₁* z₁ ⋯ yₘ* zₘ with m ≤ k + 1"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.6",
      locator := "Vol. 1, Ch. 2, §3.5, p. 80" }
  ]
  theorems := [
    Language.IsRegular.density_le_iff_exists_eq_sum_starChain
  ]
  corollaries := [
    Language.IsRegular.density_polynomial_iff_exists_eq_sum_starChain,
    DFA.exists_accepts_eq_sum_starChain,
    Language.density_sum_starChain_le,
    Language.density_starChain_le,
    DFA.loops_commute_of_density_le
  ]
  scope := "Language.starChain x [(y₁, z₁), …, (yₘ, zₘ)] is the language x y₁* z₁ ⋯ yₘ* zₘ. \
    Yu's Theorem 3.6 says a regular language has density O(n^k) iff it is a finite union of \
    such languages with k + 1 stars; Yu states it without proof and cites [120]. The theorem \
    states, for a regular language L over a finite alphabet and each k, that L.density n ≤ c \
    (n + 1)^k for all n and some c iff L is the sum of finitely many star chains with at most \
    k + 1 stars each (fewer stars can be padded with y = ε). For a DFA with m states, the \
    chains also have at most m stars. The 'if' part counts words: a chain with m stars has at \
    most (n + 1)^(m - 1) words of length n. The 'only if' part decomposes the language of a \
    DFA along the last visit to each state: polynomial density makes the loops at each useful \
    state commute, so each useful state has at most one first return, and the exponents of \
    each resulting chain are determined by its words. A chain with j stars and determined \
    exponents has (T + 1)^j words of length O(T), which bounds j by k + 1."
