/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser

/-!
# Folded-Wronskian lossless rank condensers across all characteristics
-/

register_result "folded-wronskian-lossless-rank-condenser" where
  title := "Folded-Wronskian lossless rank condensers across all characteristics"
  topic := "algebraic complexity"
  sources := [
    { paper := ForbesShpilka2012,
      theorem := "Section 4, Theorem 4.1 and Corollary 4.3 (rank-preserving matrix A_α with \
        entries (g^i α)^j)",
      locator := "arXiv:1111.0663v1 (2011-11-02, SHA-256 356409db), §4 printed pp. 15–16 \
        (PDF pp. 17–18)" },
    { paper := ForbesShpilka2013,
      theorem := "Section 3.1, Lemmas 3.3–3.4 (evaluation spans and rank-preserving matrix A_α)",
      locator := "arXiv:1209.2408v2 (2013-09-22, SHA-256 383b0564), §3.1 printed pp. 13–14 \
        (PDF pp. 14–15)" },
    { paper := ForbesGuruswami2015,
      theorem := "Section 6.1, Proposition 6.2 and Corollary 6.3 (folded Wronskian determinant \
        nonvanishing and lossless rank condensation; cf. Corollary 6.4 for finite-field \
        generators)",
      locator := "arXiv:1411.7455v1 (2014-11-27, SHA-256 210a98c2), §6.1 pp. 14–15" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.det_foldedWronskianPolyMatrix_ne_zero,
    Cslib.Circuits.Arithmetic.isLosslessRankCondenser_foldedWronskianMatrix,
    Cslib.Circuits.Arithmetic.span_eval_foldedWronskian_eq
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.injective_two_pow_of_charZero,
    Cslib.Circuits.Arithmetic.exists_injective_pow_of_finite
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against ForbesShpilka2012 arXiv:1111.0663v1 \
    (https://arxiv.org/pdf/1111.0663.pdf, 2011-11-02, 55 pp., SHA-256 356409db, §4 Theorem 4.1 \
    printed p. 15 / PDF p. 17 & Corollary 4.3 printed p. 16 / PDF p. 18), ForbesShpilka2013 \
    arXiv:1209.2408v2 (https://arxiv.org/pdf/1209.2408v2.pdf, 2013-09-22, 36 pp., SHA-256 \
    383b0564, §3.1 Lemmas 3.3–3.4 printed pp. 13–14 / PDF pp. 14–15; corrected from earlier \
    misattributed Theorem 3.22 ROABP PIT), and ForbesGuruswami2015 arXiv:1411.7455v1 \
    (https://arxiv.org/pdf/1411.7455.pdf, 2014-11-27, 46 pp., SHA-256 210a98c2, §6.1 Proposition \
    6.2 & Corollary 6.3 p. 14, Corollary 6.4 p. 15). Checked all three primary theorems, both \
    corollaries, IsLosslessRankCondenser, foldedWronskianMatrix, and foldedWronskianPolyMatrix; \
    STOC 2012 and LIPIcs RANDOM 2015 proceedings pagination were not inspected."
  scope := "Over any field F of arbitrary characteristic containing an element ω whose first N \
    powers are pairwise distinct (witnessed by ω = 2 in CharZero and a cyclic unit generator in \
    finite fields of size > N), proves nonvanishing of the folded Wronskian determinant for \
    linearly independent degree-< N polynomials, establishes that foldedWronskianMatrix ω r N \
    is a lossless rank condenser for all subspaces of dimension ≤ r, and proves span \
    preservation under transcendental folded-Wronskian evaluations."
