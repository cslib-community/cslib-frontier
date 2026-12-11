/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Rectifier.NormGraph

/-! # Projective norm graphs and `Ω(N^{2 - 1 / t})` monotone `OR`-circuit lower bounds -/

register_result "projective-norm-graph-or-circuit-lower-bound" where
  title := "Alon–Rónyai–Szabó projective norm graphs and explicit Ω(N^{2 - 1/t}) monotone \
    OR-circuit wire lower bounds"
  topic := "circuit complexity"
  sources := [
    { paper := AlonRonyaiSzabo1999,
      theorem := "Lemma 4, Theorem 5, and Corollary 6",
      locator := "§4, pp. 6–7 (author PDF norm7.pdf; published JCT-B pagination unverified)" },
    { paper := JuknaSergeev2013,
      theorem := "Theorem 3.9",
      locator := "§3.3, pp. 32–33 (authors' PDF linear.pdf)" },
    { paper := KollarRonyaiSzabo1996,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.card_prod_linear_system_le_factorial,
    Cslib.Circuits.card_norm_system_le_factorial,
    Cslib.Circuits.boolMatrixWeight_projectiveNormMatrix,
    Cslib.Circuits.not_exists_allTrue_submatrix_projectiveNormMatrix,
    Cslib.Circuits.isRectangleFreeMatrix_projectiveNormMatrix,
    Cslib.Circuits.weight_le_mul_orComplexity_projectiveNormMatrix,
    Cslib.Circuits.pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix,
    Cslib.Circuits.exists_gt_normGraph_orComplexity_lower_bound,
    Cslib.Circuits.exists_gt_normGraph_beats_five_thirds
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Alon–Rónyai–Szabó 1999 \
    (norm7.pdf) and Jukna–Sergeev 2013 (linear.pdf); Kollár–Rónyai–Szabó 1996 Combinatorica \
    PDF remains unverified; not human review."
  scope := "Gives a self-contained algebraic proof over AlgebraicClosure F of the \
    Kollár–Rónyai–Szabó s!-root bound for product-of-linear systems \
    (card_prod_linear_system_le_factorial) and finite-field norm equations over GaloisField p s \
    (card_norm_system_le_factorial), constructs the projective norm-graph adjacency matrix \
    projectiveNormMatrix p s on N = p^s * (p - 1) vertices over prime fields ZMod p (s = t - 1 \
    ≥ 1; general prime powers q = p^k are not instantiated), proves it has weight \
    p^s * (p - 1) * (p^s - 1) and contains no (s + 1) × (s! + 1) all-true submatrix, and \
    combines this with Jukna–Sergeev Theorem 3.9 to obtain explicit unbounded-depth monotone \
    OR-circuit lower bounds N^(2 s + 1) ≤ (2 s * s!)^(s + 1) * orComplexity^(s + 1) \
    (OR(A) = Ω_s(N^{2 - 1/(s+1)})), including explicit s = 3 matrices achieving OR(A) = Ω(N^{7/4}) \
    and beating Brown's Ω(N^{5/3}) barrier infinitely often."
