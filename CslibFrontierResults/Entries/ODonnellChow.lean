/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold

/-!
# Collected results: Chow uniqueness for polynomial threshold functions
-/

register_result "odonnell-polynomial-threshold-chow-uniqueness" where
  title := "Chow uniqueness for degree-k polynomial threshold functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 5.8",
      locator := "arXiv:2105.10386v1, Section 5.1, printed p. 116; Theorem 5.1 proof p. 114" }
  ]
  theorems := [Cslib.BitString.IsPTF.eq_of_fourierCoeff_eq]
  scope := "For every finite coordinate type and every natural k, a degree-k polynomial \
    threshold function is determined among all Boolean functions by its Fourier coefficients \
    on sets of cardinality at most k. Bool is read as signs using signVal, and Fourier \
    coefficients use uniform expectation. IsPTF uses a nowhere-zero strict sign representation. \
    This is equivalent to the source's sgn(0)=1 convention by a sufficiently small positive \
    constant perturbation, since the degree-bounded family includes the constant character; \
    that normalization equivalence is accepted in the source check, not separately formalized. \
    The arbitrary-character-family IsPTFOn extension is not identified with this source theorem."
