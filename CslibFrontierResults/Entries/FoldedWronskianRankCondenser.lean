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
  title := "Folded-Wronskian lossless rank condensers across all characteristics"
  topic := "algebraic complexity"
  sources := [
    { paper := ForbesShpilka2012,
      theorem := "Section 4, Theorem 4.1 (rank-preserving matrix A_α with entries (g^i α)^j)",
      locator := "arXiv:1111.0663 (SHA-256 356409db), §4 p. 17 (STOC 2012 unverified)" },
    { paper := ForbesShpilka2013,
      theorem := "Section 3, Lemmas 3.2–3.3 and Theorem 3.22 (rank-preserving evaluation spans)",
      locator := "arXiv:1209.2408v2 (SHA-256 383b0564), §3 pp. 13–14, 20 (PDF pp. 14–15, 21)" },
    { paper := ForbesGuruswami2015,
      theorem := "Section 6.1, Proposition 6.2, Theorem 2.8, and Corollary 6.4 (folded Wronskian \
        lossless rank condenser)",
      locator := "arXiv:1411.7455 (SHA-256 210a98c2), §6.1 pp. 14–15 (LIPIcs RANDOM 2015 \
        unverified)" }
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
  review := .recorded
  reviewNote := "Primary open-access arXiv PDFs for ForbesShpilka2012 (arXiv:1111.0663, SHA-256 \
    356409db), ForbesShpilka2013 (arXiv:1209.2408v2, SHA-256 383b0564), and ForbesGuruswami2015 \
    (arXiv:1411.7455, SHA-256 210a98c2) inspected by author for locator recording; conference \
    proceedings pagination unverified; awaits independent non-author source check."
  scope := "Over any field F of arbitrary characteristic containing an element ω whose first N \
    powers are pairwise distinct (witnessed by ω = 2 in CharZero and a cyclic unit generator in \
    finite fields of size > N), proves nonvanishing of the folded Wronskian determinant for \
    linearly independent degree-< N polynomials, establishes that foldedWronskianMatrix ω r N \
    is a lossless rank condenser for all subspaces of dimension ≤ r, and proves span \
    preservation under transcendental folded-Wronskian evaluations."
