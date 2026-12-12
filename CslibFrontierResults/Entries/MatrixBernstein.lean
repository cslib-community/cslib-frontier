/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MatrixBernstein

/-!
# Collected results: Tropp's master MGF bound and Matrix Bernstein inequalities
-/

register_result "tropp-matrix-bernstein" where
  title := "Tropp's master MGF bound and Matrix Bernstein tail inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := Tropp2012,
      theorem := "Section 1.2.3 Theorem 1.4 (Matrix Bernstein) and Section 3.5 Lemma 3.4 \
        (Subadditivity of Matrix cgfs, feeding Section 3.6 Theorem 3.6)",
      locator := "arXiv:1004.4389v7, p. 4 and pp. 11–12" }
  ]
  theorems := [
    Cslib.Probability.tropp_master_mgf,
    Cslib.Probability.matrix_bernstein_tail,
    Cslib.Probability.matrix_bernstein_abs_tail
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked tropp_master_mgf, matrix_bernstein_tail, \
    and matrix_bernstein_abs_tail for faithfulness and non-vacuity (noting finite-support \
    PMF.pi p and strict 0 < t, 0 < L guards). Verified Tropp2012 (arXiv:1004.4389v7, \
    https://arxiv.org/pdf/1004.4389.pdf, SHA-256 0536851fddb683a2) and corrected theorem \
    mapping: tropp_master_mgf matches §3.5 Lemma 3.4 (p. 11, feeding §3.6 Thm. 3.6 on p. 12) \
    and matrix_bernstein_tail matches §1.2.3 Thm. 1.4 (p. 4). FoCM 12(4) journal pagination was \
    not checked."
  scope := "Finite sums of independent finite-support complex Hermitian random matrices over \
    PMF.pi p, building on Lieb's concavity theorem in MatrixCalculus.lean. Proves Tropp's master \
    trace-exponential MGF inequality (tropp_master_mgf), the one-sided largest-eigenvalue Matrix \
    Bernstein tail bound under the one-sided upper bound (hX k a).eigenvalues i ≤ L \
    (matrix_bernstein_tail), and the two-sided spectral-radius tail bound under \
    |(hX k a).eigenvalues i| ≤ L (matrix_bernstein_abs_tail). Continuous-distribution matrix \
    ensembles are not covered."
