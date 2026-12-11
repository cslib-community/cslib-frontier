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
      theorem := "Theorem 3.6 and Theorem 1.4",
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.tropp_master_mgf,
    Cslib.Probability.matrix_bernstein_tail,
    Cslib.Probability.matrix_bernstein_abs_tail
  ]
  review := .recorded
  scope := "Finite sums of independent finite-support complex Hermitian random matrices over \
    PMF.pi p, building on Lieb's concavity theorem in MatrixCalculus.lean. Proves Tropp's master \
    trace-exponential MGF inequality (tropp_master_mgf), the one-sided largest-eigenvalue Matrix \
    Bernstein tail bound under the one-sided upper bound (hX k a).eigenvalues i ≤ L \
    (matrix_bernstein_tail), and the two-sided spectral-radius tail bound under \
    |(hX k a).eigenvalues i| ≤ L (matrix_bernstein_abs_tail). Continuous-distribution matrix \
    ensembles are not covered; primary PDF pagination awaits verification."
