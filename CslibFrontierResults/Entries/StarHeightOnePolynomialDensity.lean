/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StarHeightOne

/-! # Collected results: star height one and polynomial densities -/

register_result "star-height-one-polynomial-density" where
  title := "A language has star height at most one iff it is a finite-substitution image of a \
    regular language of polynomial density"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.9",
      locator := "Vol. 1, Ch. 2, §3.5, p. 82" }
  ]
  theorems := [
    Language.exists_starHeight_le_one_iff
  ]
  corollaries := [
    Cslib.Language.IsRegular.starHeight_le_one_iff,
    Language.starHeight_eq_one_and_not_density_polynomial
  ]
  scope := "Yu's Theorem 3.9 says a regular language is of star height one iff it is the \
    image of a regular language of polynomial density under a finite substitution. The theorem \
    states: L is denoted by a regular expression of star height at most one \
    (RegularExpression.starHeight, [Yu1997, §3.4]) iff there are a finite alphabet Δ, a \
    regular R ⊆ Δ* with R.density n ≤ c (n + 1)^k for all n, and π : Δ → Language α with every \
    π d finite such that Language.subst π R = L. The corollary restates it with \
    Cslib.Language.IsRegular.starHeight for a regular language over a finite alphabet. Yu's \
    'star height one' is read as 'at most one': a finite language, of star height zero, is the \
    image of a one-letter language. The 'if' part uses Theorem 3.6 (entry \
    regular-polynomial-density-star-chains) to write R as a finite union of star chains, whose \
    images are unions of products X Y₁* Z₁ ⋯ with finite X, Yᵢ, Zᵢ. The 'only if' part does \
    not introduce Yu's new letters for starred subexpressions; it shows by induction on the \
    expression that such images contain the finite languages and the stars of finite languages \
    (the subexpression under a star has star height zero) and are closed under union and \
    concatenation, using disjoint unions of alphabets. The finite substitution cannot be \
    dropped: for letters a ≠ b, (ab + b)* (a + ε) has star height one and at least 2^j words \
    of length 2 j, the example Yu gives on p. 82."
