/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ZetaFactorizationExample

/-!
# Collected results: a bi-infinite word with infinitely many factorizations
-/

register_result "zeta-factorizations-example-2-1" where
  title := "The bi-infinite word ⋯010010⋯ has infinitely many non-equivalent factorizations \
    over {010, 010010}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 2.1 and Fig. 2.3",
      locator := "Vol. 1, Ch. 8, §2, p. 521" }
  ]
  theorems := [
    Cslib.Language.exists_pairwise_inequiv_zetaFactorizations_zeroOneZero
  ]
  review := .recorded
  reviewNote := "Awaiting independent source check; not human review."
  scope := "Bi-infinite words are maps ℤ → Bool with 0 and 1 read as false and true; \
    factorizations are the members of zetaFactorizations (equal to the word up to a shift of \
    positions), and two factorizations are equivalent when they differ by a shift of the \
    indices, as in IsZetaCode. For each n the sequence with 010010 at the indices divisible by \
    n + 1 and 010 elsewhere is a factorization of ⋯010010⋯, and no two of these are \
    equivalent; n = 1 is the source's φ'. The family is an original choice; the source names \
    only φ'."
