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
      theorem := "Section 4 Lemma 4 (quoting Kollár–Rónyai–Szabó s!-solution bound) and \
        Theorem 5 (projective norm graph H(q, t) is K_{t, (t-1)!+1}-free, prime-field case \
        q = p)",
      locator := "author PDF norm7.pdf (SHA-256 d338bc51), §4 pp. 6–7" },
    { paper := JuknaSergeev2013,
      theorem := "Section 3.3 Theorem 3.9 (asymmetric (k + 1, l + 1)-free OR-circuit bound) \
        and Section 3.4 norm-matrix consequence",
      locator := "authors' PDF linear.pdf (SHA-256 57d43bce), §3.3 printed pp. 32–33 (PDF \
        pp. 35–36) and §3.4 printed p. 34 (PDF p. 37)" }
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
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a (not human review). Checked all 9 theorems and NormVertex / \
    projectiveNormMatrix / orComplexity in NormGraph.lean against AlonRonyaiSzabo1999 author \
    PDF norm7.pdf (https://web.math.princeton.edu/~nalon/PDFS/norm7.pdf, 10 pp., SHA-256 \
    d338bc51, §4 Lemma 4 p. 6 & Thm. 5 p. 7; all-n Turán Corollary 6 is omitted as Lean \
    proves the prime-field q = p sequence N = p^s (p - 1)) and JuknaSergeev2013 authors' PDF \
    linear.pdf (https://igorssergeev.github.io/papers/linear.pdf, 127 pp., SHA-256 57d43bce, \
    §3.3 Thm. 3.9 pp. 32–33 / PDF pp. 35–36, §3.4 p. 34 / PDF p. 37). Published JCT-B \
    pagination and paywalled KollarRonyaiSzabo1996 (moved to scope) were not inspected."
  scope := "Gives a self-contained algebraic proof over AlgebraicClosure F of the \
    Kollár–Rónyai–Szabó s!-root bound for product-of-linear systems \
    (card_prod_linear_system_le_factorial) and finite-field norm equations over GaloisField p s \
    (card_norm_system_le_factorial), constructs the bipartite projective norm-graph adjacency \
    matrix projectiveNormMatrix p s on N = p^s * (p - 1) vertices over prime fields ZMod p \
    (s = t - 1 ≥ 1; general prime powers q = p^k are not instantiated, and diagonal entries \
    N(2A) = a² are included as bipartite edges vs simple-graph distinctness in norm7.pdf p. 6), \
    proves it has weight p^s * (p - 1) * (p^s - 1) and contains no (s + 1) × (s! + 1) all-true \
    submatrix, and combines this with Jukna–Sergeev Theorem 3.9 to obtain explicit \
    unbounded-depth monotone OR-circuit lower bounds N^(2 s + 1) ≤ (2 s * s!)^(s + 1) * \
    orComplexity^(s + 1) (OR(A) = Ω_s(N^{2 - 1/(s+1)})), including explicit s = 3 matrices \
    achieving OR(A) = Ω(N^{7/4}) and beating Brown's Ω(N^{5/3}) barrier infinitely often. \
    Historical credit (paywalled): Kollár–Rónyai–Szabó (1996, Combinatorica)."
