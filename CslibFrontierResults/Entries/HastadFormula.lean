/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Formula.AndreevCubic
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage

/-!
# Håstad shrinkage and Andreev formula lower bounds

The locators use the [author's PDF](https://johanhastad.se/shrinkgeneral.pdf).
-/

register_result "hastad-quadratic-formula-shrinkage" where
  title := "Håstad's quadratic shrinkage of De Morgan formulas under random restrictions"
  topic := "circuit complexity"
  sources := [
    { paper := Hastad1998, theorem := "Theorem 7.1",
      locator := "§7, author's PDF p. 9; formula size and the R_p distribution are in §2, pp. 2–3" }
  ]
  theorems := [
    Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le
  ]
  scope := "For every finite Boolean input dimension, every native Boolean formula of leaf size L \
    and every real 0 < p ≤ 1, each coordinate independently survives with probability p and \
    is fixed to each Boolean value with probability (1-p)/2. The expected minimum formula leaf \
    size of the restricted function is bounded by 12000 p² L log₂(max(2,min(1/p,L)))^(3/2) \
    + 2 p √L. Constants are explicit and the max with 2 gives the source's additive 1 \
    inside the logarithmic factor up to absolute constants. The source counts literal \
    leaves in a De Morgan tree. Lean converts from the native Boolean signature via its \
    De Morgan representation without increasing leaf size and bounds the optimum by the \
    size of the resulting simplification."
  review := .agentReviewed
  reviewNote := "Independent agent source check of the author’s PDF, §2 and Theorem 7.1, in \
    cslib-frontier PR #10464, review comment 7360553330."

register_result "hastad-andreev-almost-cubic-formula-lower-bound" where
  title := "Andreev's almost cubic De Morgan formula lower bound via Håstad shrinkage"
  topic := "circuit complexity"
  sources := [
    { paper := Hastad1998,
      theorem := "Theorem 8.1",
      locator := "§8, author's PDF pp. 15–16 (function definition and theorem)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.andreev_almost_cubic_formulaSize_lower_bound
  ]
  corollaries := [
    Cslib.Circuits.Boolean.pow_three_sub_le_formulaSize_andreev
  ]
  scope := "For the native Andreev function with b parity blocks of length m = floor(2^b/b) \
    and a 2^b-bit lookup table, the total input count is N = 2^b + b*m. For every ε > 0, \
    all sufficiently large b give minimum De Morgan formula leaf size at least N^(3-ε). \
    The explicit bound is Ω(N³ / ((log₂ N)^(7/2) (log₂ log₂ N)^3)). \
    Direct counting of constant-free formulas in negation normal form supplies a hard lookup \
    table. \
    The source uses 2n inputs and assumes equal blocks of size n / log n. The native floor in the \
    block length gives N = Θ(n) and the same asymptotic denominator. Lean's formula model permits \
    constants and negations and counts input leaves."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet independent agent source check of the author's PDF, Theorem 8.1 \
    (pp. 15–16) and abstract/§1 (pp. 1–2), in cslib-frontier PR #10809, issue comment 7460624733 \
    (reusing unchanged points from PR #10464 comment 7414215289)."
