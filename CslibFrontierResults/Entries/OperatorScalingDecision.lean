/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingDecision

/-!
# Operator scaling: exact Algorithm G soundness and the quantum `c`-to-1 rank-decrease reduction
-/

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-operator-scaling-quantum-reduction-and-soundness" where
  title := "Exact Algorithm G soundness and the quantum c-to-1 rank-decrease reduction"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Section 2.2, Theorem 2.12 (doubly-stochastic soundness, applied to Algorithm 1 \
        scaling iterates) and Appendix A.3, Lemma A.5 (quantum c-to-1 rank-decrease reduction)",
      locator := "arXiv:1511.03730v4, §2.2 pp. 22–23 & App. A.3 pp. 61–62" },
    { paper := Gurvits2004,
      theorem := "Section 2, Proposition 2.4 (almost doubly-stochastic operators are rank \
        non-decreasing, applied to Section 4 Definition 4.2 scaling iterates)",
      locator := "arXiv:quant-ph/0303055v1, §2 p. 5 & §4 p. 12" }
  ]
  theorems := [
    not_isRankDecreasing_of_exactIter_dsDist_lt,
    cpOp_barKraus,
    isRankDecreasing_barKraus_one_iff,
    maxRankDecreaseVia_eq
  ]
  corollaries := [
    isRankDecreasing_iff_le_maxRankDecrease
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against GargGurvitsOliveiraWigderson2020 \
    (https://arxiv.org/pdf/1511.03730v4, SHA-256 f840d941, §2.2 Thm. 2.12 & Alg. 1 pp. 22–23, \
    App. A.3 Lemma A.5 pp. 61–62) and Gurvits2004 (https://arxiv.org/pdf/quant-ph/0303055v1, \
    SHA-256 bb294d64, §2 Prop. 2.4 p. 5 & §4 Def. 4.2 p. 12) and Lean declarations exactIter, \
    dsDist, barKraus, not_isRankDecreasing_of_exactIter_dsDist_lt, cpOp_barKraus, \
    isRankDecreasing_barKraus_one_iff, maxRankDecreaseVia_eq, and \
    isRankDecreasing_iff_le_maxRankDecrease. Threshold dsDist < 1/n matches Gurvits Prop. 2.4 \
    (≤ 1/N) up to strictness and sharpens GGOW Thm. 2.12 (≤ 1/(n+1)); excluded completeness \
    theorems GGOW Thm. 2.14 and Gurvits Thm. 4.6 pp. 14–15 (open in #11594). FoCM 2020 and JCSS \
    2004 journal paginations were not inspected directly."
  scope := "Covers the unconditional parts of OperatorScalingDecision: exact Algorithm G \
    soundness for arbitrary real Kraus tuples (including singular normalizations collapsing to \
    0) whenever dsDist (exactIter A j) < 1 / n, the explicit block-matrix Kraus tuple \
    barKraus A k realizing GGOW Appendix A.3 Lemma A.5's quantum c-to-1 rank-decrease \
    reduction, and correctness of the oracle scan maxRankDecreaseVia. Conditional blow-up \
    completeness steps (exists_exactIter_dsDist_lt_of_blowup, \
    exists_exactIter_dsDist_lt_iff_of_blowup) are excluded from this entry; unconditional \
    capacity lower bounds and the unconditional exact-arithmetic Algorithm G stopping criterion \
    are now formalized in BlowUpWitness.lean (see ggow-unconditional-capacity-lower-bounds and \
    ggow-exact-algorithm-g-stopping-criterion), while finite-precision truncation \
    (OperatorScalingTruncation.lean) and polynomial-time runtime remain open under #11594."
