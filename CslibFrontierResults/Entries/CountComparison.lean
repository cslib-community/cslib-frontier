/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.CountComparison

/-!
# Collected results: comparing counts in constant depth

The comparison takes two nonempty rows of bits of the same length. The gate accepts a tie.
-/

register_result "tc0-count-comparison" where
  title := "Nonuniform TC⁰ by comparing two counts"
  topic := "circuit complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Definition 8.20",
      locator := "Author PDF fmt.pdf, printed p. 155 / PDF p. 167; Definitions 6.2–6.3, pp. 89–90" }
  ]
  theorems := [Cslib.Circuits.Boolean.mem_TC0_iff_countComparison]
  review := .agentReviewed
  reviewNote := "Non-author AI agent pt-balance-source-d91 checked the statement at \
    commit d91dccc27178 against Libkin (2004), author PDF of February 7, 2012: \
    https://github.com/cslib-community/cslib-frontier/pull/25806#issuecomment-8292024660"
  scope := "The comparison gate tests whether the first row has at least as many ones as \
    the second. We read k and n in the gate description as the same positive row length. \
    Count all vertices, including inputs; labels may repeat, but incoming suppliers at a \
    gate are distinct. Depth counts edges to the output. The equivalence with the library's \
    nonuniform TC⁰ for every bit language is a direct argument, not Theorem 8.21."
