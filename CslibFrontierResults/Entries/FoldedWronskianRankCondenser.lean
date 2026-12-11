/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser

/-!
# Folded-Wronskian lossless rank condensers across all characteristics
-/

register_result "folded-wronskian-lossless-rank-condenser" where
  title := "Symbolic folded-Wronskian polynomial nonvanishing and transcendental span preservation \
    across all characteristics"
  topic := "algebraic complexity"
  sources := [
    { paper := ForbesShpilka2012,
      theorem := "Section 4, Theorem 4.1 and Corollary 4.3 (symbolic nonvanishing core of \
        rank-preserving matrix A_α)",
      locator := "arXiv:1111.0663v1 (2011-11-02, SHA-256 356409db), §4 printed pp. 15–16 \
        (PDF pp. 17–18)" },
    { paper := ForbesShpilka2013,
      theorem := "Section 3.1, Lemma 3.4 (rank-preserving matrix A_α nonvanishing core)",
      locator := "arXiv:1209.2408v2 (2013-09-22, SHA-256 383b0564), §3.1 printed p. 14 \
        (PDF p. 15)" },
    { paper := ForbesGuruswami2015,
      theorem := "Section 6.1, Proposition 6.2 (symbolic nonvanishing of the folded Wronskian \
        determinant)",
      locator := "arXiv:1411.7455v1 (2014-11-27, SHA-256 210a98c2), §6.1 p. 14" }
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
    (not human review) against the symbolic nonvanishing core in ForbesShpilka2012 \
    arXiv:1111.0663v1 (https://arxiv.org/pdf/1111.0663.pdf, 2011-11-02, 55 pp., SHA-256 \
    356409db, §4 Theorem 4.1 printed p. 15 / PDF p. 17 & Corollary 4.3 printed p. 16 / PDF \
    p. 18), ForbesShpilka2013 arXiv:1209.2408v2 (https://arxiv.org/pdf/1209.2408v2.pdf, \
    2013-09-22, 36 pp., SHA-256 383b0564, §3.1 Lemma 3.4 printed p. 14 / PDF p. 15), and \
    ForbesGuruswami2015 arXiv:1411.7455v1 (https://arxiv.org/pdf/1411.7455.pdf, 2014-11-27, \
    46 pp., SHA-256 210a98c2, §6.1 Proposition 6.2 p. 14). Checked all three primary theorems, \
    both corollaries, IsLosslessRankCondenser, foldedWronskianMatrix, and \
    foldedWronskianPolyMatrix; STOC 2012 and LIPIcs RANDOM 2015 proceedings pagination were not \
    inspected."
  scope := "Over any field F of arbitrary characteristic containing an element ω whose first N \
    powers are pairwise distinct, proves the symbolic polynomial nonvanishing core only: \
    det_foldedWronskianPolyMatrix_ne_zero proves det ≠ 0 in F[X] without proving a determinant \
    degree bound (such as ≤ r * (n - r) or ≤ n * r - r * (r + 1) / 2); IsLosslessRankCondenser \
    and isLosslessRankCondenser_foldedWronskianMatrix are symbolic over F[X] with no finite seed \
    set S, hitting-set size bound, or (r, L) list-condenser bound; span_eval_foldedWronskian_eq \
    holds only at a transcendental element t : K over an extension emb : F →+* K (not at \
    finite-field evaluation points); and injective_two_pow_of_charZero / \
    exists_injective_pow_of_finite prove only existence of ω (via ω = 2 in CharZero and \
    cyclic-group generator existence in finite fields of size > N)."
