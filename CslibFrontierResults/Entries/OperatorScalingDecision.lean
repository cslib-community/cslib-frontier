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
      theorem := "Section 2.2 Theorem 2.12 (doubly-stochastic soundness), Theorem 2.14 \
        (Algorithm G), and Appendix A.3 Lemma A.5 (quantum c-to-1 rank-decrease reduction)",
      locator := "arXiv:1511.03730v4 (SHA-256 f840d941), §2.2 pp. 22–24 & App. A.3 pp. 61–62 \
        (FoCM 2020 journal pagination unverified)" },
    { paper := Gurvits2004,
      theorem := "Proposition 2.4 (almost doubly-stochastic operators are rank non-decreasing) \
        and Theorem 4.6 (Algorithm G)",
      locator := "arXiv:quant-ph/0303055 v1 (SHA-256 bb294d64), §2 p. 5 & §4 p. 15 \
        (JCSS 2004 unverified)" }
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
  review := .recorded
  reviewNote := "Primary open-access arXiv PDFs for GargGurvitsOliveiraWigderson2020 \
    (arXiv:1511.03730v4, SHA-256 f840d941, §2.2 pp. 22–24 & App. A.3 Lemma A.5 pp. 61–62) and \
    Gurvits2004 (arXiv:quant-ph/0303055 v1, SHA-256 bb294d64, §2 p. 5 & §4 p. 15) inspected by \
    author for locator recording; journal pagination unverified; awaits independent non-author \
    source check."
  scope := "Covers the unconditional parts of OperatorScalingDecision: exact Algorithm G \
    soundness for arbitrary real Kraus tuples (including singular normalizations collapsing to \
    0) whenever dsDist (exactIter A j) < 1 / n, the explicit block-matrix Kraus tuple \
    barKraus A k realizing GGOW Appendix A.3 Lemma A.5's quantum c-to-1 rank-decrease \
    reduction, and correctness of the oracle scan maxRankDecreaseVia. Conditional blow-up \
    completeness steps (exists_exactIter_dsDist_lt_of_blowup, \
    exists_exactIter_dsDist_lt_iff_of_blowup) are excluded from this entry; unconditional \
    capacity lower bounds remain open on #11594."
