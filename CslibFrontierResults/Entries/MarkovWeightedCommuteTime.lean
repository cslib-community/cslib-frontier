/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontier.Probability.MarkovChain.WeightedCommuteTime
import CslibFrontierResults.Registry

/-!
# Collected results: weighted commute time and effective resistance
-/

register_result "levin-peres-weighted-commute-time-identity" where
  title := "Levin–Peres weighted commute-time identity"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Proposition 10.7 (Commute Time Identity), eq. (10.14)",
      locator := "2nd ed. mcmt2e.pdf (SHA-256 9ef39f94), §10.3 printed p. 132 / PDF p. 148; \
        irreducibility convention §1.3 p. 7 / PDF p. 23; \
        model §9.1 eq. (9.1), p. 116 / PDF p. 132; resistance §9.4 eq. (9.11), \
        p. 119 / PDF p. 135; commute convention §10.3 eqs. (10.9)–(10.10), \
        p. 131 / PDF p. 147" }
  ]
  theorems := [Cslib.Probability.MarkovChain.hittingTime_add_hittingTime_ofSymmetricWeights]
  review := .agentReviewed
  reviewNote := "weighted-commute-final-source (independent AI agent, not human review) \
    checked commit b591b15f9f36b6a5e5b7e389b3bb53012d3dcc9c against Levin–Peres, \
    Markov Chains and Mixing Times, 2nd ed. (2017), mcmt2e.pdf (461 pp., SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772), \
    §10.3 Proposition 10.7, eq. (10.14), printed p. 132 / PDF p. 148. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/25885#issuecomment-8295890722"
  scope := "For every pair of vertices in a finite symmetric nonnegative conductance matrix A \
    with connected positive support, the sum of opposite expected hitting times of the \
    row-normalized walk is ENNReal.ofReal (C * R(u,v)), where R is the unit-current voltage drop \
    and C = ∑ x, ∑ y, A x y (the source's c_G). Under §1.3's standing irreducibility convention, \
    the §9.1 walk must have connected positive support; a zero-weight bridge does not suffice \
    even in a connected underlying graph. The formula includes coincident endpoints. Lean \
    extends (9.1) to the zero-row singleton by staying put, with both sides zero. \
    A loop contributes once to C and adds holding \
    probability, but carries no current. Despite the reminder after (10.14), §9.1 gives \
    C = twice the sum of undirected edge weights only for loopless graphs."

register_result "levin-peres-effective-resistance-triangle" where
  title := "Levin–Peres triangle inequality for weighted effective resistance"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Corollary 10.8 (resistance triangle inequality), eq. (10.15)",
      locator := "2nd ed. mcmt2e.pdf (SHA-256 9ef39f94), §10.3 printed p. 132 / PDF p. 148; \
        irreducibility convention §1.3 p. 7 / PDF p. 23; \
        model §9.1 p. 116 / PDF p. 132; resistance §9.4 eq. (9.11), p. 119 / PDF p. 135" }
  ]
  theorems := [Cslib.Probability.MarkovChain.weightedEffectiveResistance_triangle]
  review := .agentReviewed
  reviewNote := "weighted-triangle-final-source (independent AI agent, not human review) \
    checked commit b591b15f9f36b6a5e5b7e389b3bb53012d3dcc9c against Levin–Peres, \
    Markov Chains and Mixing Times, 2nd ed. (2017), mcmt2e.pdf (461 pp., SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772), \
    §10.3 Corollary 10.8, eq. (10.15), printed p. 132 / PDF p. 148. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/25885#issuecomment-8295890722"
  scope := "For every three vertices a, b, c of a finite symmetric nonnegative conductance \
    matrix with connected positive support, the unit-current voltage drops satisfy \
    R(a,c) ≤ R(a,b) + R(b,c). The source derives this from Proposition 10.7 under the same \
    §1.3 standing irreducibility convention for the §9.1 walk: a zero-weight bridge does not \
    suffice even in a connected underlying graph. Diagonal weights and coincident vertices \
    are allowed. Lean extends (9.1) by the stay-put zero-row singleton, where all drops are zero."
