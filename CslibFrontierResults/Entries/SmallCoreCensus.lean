/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Immune.SmallCoreCensus

/-!
# Collected results: Juedes–Lutz small-core census bounds
-/

register_result "juedes-lutz-small-core-census" where
  title := "Complete binary languages with small polynomial-time cores in NP, E, and EXP"
  topic := "structural complexity"
  sources := [
    { paper := JuedesLutz1995,
      theorem := "Theorem 4.11",
      locator := "Author typescript, p. 14 (https://jacklutz.com/=PAPERS/cdhp.pdf#page=14)" }
  ]
  theorems := [
    Cslib.Complexity.exists_npComplete_census_lt,
    Cslib.Complexity.exists_polyTimeComplete_E_census_lt,
    Cslib.Complexity.exists_polyTimeComplete_EXP_census_lt
  ]
  scope := "For each real ε > 0 and each class NP, E, or EXP (the source's E₂), there is a binary \
    language complete for that class under polynomial-time many-one reductions. Every \
    polynomial-time core of the language has cumulative census strictly below 2^(n^ε) for all \
    sufficiently large n, with a threshold that can depend on the core. The proof uses framed \
    padding and the equivalent P-set formulation of cores for decidable languages. Pagination \
    refers to the linked author typescript only."
  review := .agentReviewed
  reviewNote := "Non-author agent zoo-small-core-six-point checked Theorem 4.11 in the author \
    typescript (p. 14) against commit 1e9ede3ea7cab6f3548f3e6157097aab6f806f72. Source check: \
    https://github.com/cslib-community/cslib-frontier/pull/26345#issuecomment-8310253088"
