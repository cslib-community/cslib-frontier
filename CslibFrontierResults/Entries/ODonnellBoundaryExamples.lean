/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.BoundaryExamples
import CslibFrontier.Foundations.BooleanAnalysis.RecursiveMajority

/-!
# Recursive majority, hypercube boundary edges, and canonical influence examples
-/

register_result "odonnell-recursive-majority" where
  title := "General recursive majority functions and ternary majority tree bridge"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 2.6 and Example 2.9",
      locator := "arXiv:2105.10386v1, §2.1, printed pp. 44–45" }
  ]
  theorems := [
    Cslib.recursiveMajority_one,
    Cslib.monotone_recursiveMajority,
    Cslib.recursiveMajority_const,
    Cslib.recursiveMajority_not,
    Cslib.recursiveMajority_three_eq_majTree
  ]
  scope := "Defines the depth-d recursive majority Maj_n^{⊗d} on n^d bits for arbitrary arity n \
    (with depth-0 projection and depth-1 equal to majority n up to finCongr), proves monotonicity \
    for all n, unanimity for n ≥ 1, and oddness for odd n (Example 2.9), and proves exact \
    equality recursiveMajority 3 d = Cslib.majTree d."

register_result "odonnell-hypercube-boundary-influence" where
  title := "Influence and total influence as Hamming cube boundary-edge fractions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Fact 2.14 and Fact 2.29",
      locator := "arXiv:2105.10386v1, §§2.2–2.3, printed pp. 46 and 50" }
  ]
  theorems := [
    Cslib.BitString.hypercubeGraph_adj_iff,
    Cslib.BitString.card_dimEdges,
    Cslib.BitString.card_edgeFinset_hypercubeGraph,
    Cslib.BitString.influence_signVal_eq_card_dimBoundaryEdges_div,
    Cslib.BitString.card_boundaryEdges_div_eq_totalInfluence_div
  ]
  scope := "Constructs the undirected Hamming cube graph hypercubeGraph ι (hammingDist x y = 1) \
    and its partition into dimension-i edges dimEdges i (size 2^(|ι|-1)), and proves that \
    Inf_i[f] equals #(dimBoundaryEdges f i) / #(dimEdges i) (Fact 2.14) and the total boundary \
    edge fraction #(boundaryEdges f) / #(edgeFinset) equals I[f] / |ι| (Fact 2.29; at |ι| = 0 \
    both sides are 0 / 0 = 0)."

register_result "odonnell-canonical-influence-examples" where
  title := "Coordinate and total influences of constants, thresholds, OR, AND, and majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Example 2.15 and Example 2.30",
      locator := "arXiv:2105.10386v1, §§2.2–2.3, printed pp. 46–47 and 50" }
  ]
  theorems := [
    Cslib.BitString.influence_const,
    Cslib.BitString.influence_neg,
    Cslib.BitString.influence_signVal_threshold,
    Cslib.BitString.influence_signVal_threshold_one,
    Cslib.BitString.influence_signVal_threshold_self,
    Cslib.BitString.influence_signVal_majority_odd,
    Cslib.BitString.influence_signVal_majority_three,
    Cslib.BitString.totalInfluence_const,
    Cslib.BitString.totalInfluence_neg,
    Cslib.BitString.totalInfluence_signVal_threshold,
    Cslib.BitString.totalInfluence_signVal_threshold_one,
    Cslib.BitString.totalInfluence_signVal_threshold_self,
    Cslib.BitString.totalInfluence_signVal_le_card,
    Cslib.BitString.totalInfluence_signVal_eq_zero_iff,
    Cslib.BitString.totalInfluence_signVal_eq_card_iff
  ]
  scope := "Covers the exact coordinate and total influence computations of Examples 2.15 and 2.30 \
    for constants, negated functions (pairing with influence_chi/totalInfluence_chi for dictators \
    and parities), general thresholds Th^n_j (specializing to OR_n = threshold n 1, AND_n = \
    threshold n n, Maj_{2m+1}, and Maj_3), plus I[f] ≤ |ι| (pairing with totalInfluence_nonneg \
    in Influence.lean for 0 ≤ I[f] ≤ |ι|) with exact constant and full-parity extremizer \
    characterizations. Leading asymptotics Inf_i[Maj_n] ~ √(2/(πn)) and I[Maj_n] ~ √(2/π) √n are \
    in MajorityPeres.lean and MajorityInfluence.lean."
