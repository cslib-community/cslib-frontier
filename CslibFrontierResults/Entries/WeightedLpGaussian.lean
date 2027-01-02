/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.BoxLowerBound
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SharpDirichletCore
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SharpDirichletWeightedLp
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SpdSchurBound

/-!
# Collected results: weighted-`L^p` singular Fourier Gaussian box and SPD bounds

Registers the library-original (`original := true`, `sources := []`) weighted-`L^p` (`0 < p < 1`)
singular Fourier cancellation lower bound for `D`-dimensional complex-modulated diagonal Gaussian
approximations to `[0, B)^D ∩ ℤ^D`, together with the sharp 1D periodic Gaussian upper bound,
sharp 1D Dirichlet kernel lower bound, and rotated symmetric positive definite (SPD) Gaussian
atom upper bound via Schur-complement induction.
-/

register_result "weighted-lp-dirichlet-lower-bound" where
  title := "Sharp weighted-Lp singular Fourier lower bound for the 1D Dirichlet kernel"
  topic := "approximation theory"
  original := true
  sources := []
  theorems := [
    Cslib.Analysis.Fourier.WeightedLpGaussian.dirichlet_weighted_lp_sharp_ge
  ]
  corollaries := [
    Cslib.Analysis.Fourier.WeightedLpGaussian.lpDirichletLowerSharp_ge_log_eulerMascheroni
  ]
  review := .recorded
  reviewNote := "Independent formulation recorded with original := true; awaiting \
    separate-context non-author review on the PR (not human review)."
  scope := "Covers all exponents 0 < p < 1 and box side lengths B ≥ 2. Lower-bounds the \
    |θ|^(p - 1)-weighted L^p integral of the 1D Dirichlet kernel dirichletKernelC B on \
    [-1/2, 1/2] by lpDirichletLowerSharp B p via an exact Wallis-Beta arch integral, a \
    main-lobe lower bracket, and AM-HM side-lobe pairing, with logarithmic Euler-Mascheroni \
    corollary lpDirichletLowerSharp B p ≥ lpMainLobeSharp p + (2 lpWallisArch p / π^p) * \
    (log ⌊B / 2⌋ + γ + 2 log 2 - 2)."

register_result "weighted-lp-gaussian-box-lower-bound" where
  title := "Weighted-Lp singular Fourier lower bound for D-dimensional complex Gaussian box \
    approximations"
  topic := "approximation theory"
  original := true
  sources := []
  theorems := [
    Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_weighted_lp_le,
    Cslib.Analysis.Fourier.WeightedLpGaussian.bounded_total_weight_complex_term_lower_bound
  ]
  corollaries := [
    Cslib.Analysis.Fourier.WeightedLpGaussian.complexDiag_weighted_lp_bound
  ]
  review := .recorded
  reviewNote := "Independent formulation recorded with original := true; awaiting \
    separate-context non-author review on the PR (not human review)."
  scope := "Covers all exponents 0 < p < 1, box side lengths B ≥ 2, and dimensions D : ℕ. \
    In 1D, periodicGaussian1D_weighted_lp_le bounds the |θ|^(p - 1)-weighted L^p integral of \
    every periodized Gaussian periodicGaussian1D y ξ on [-1/2, 1/2] uniformly across all scales \
    y > 0 and arbitrary shifts ξ ∈ ℝ by lpGaussianConst p = Γ(p / 2) / (p π)^(p / 2). For \
    D-dimensional complex-modulated diagonal Gaussian superpositions with positive coordinate \
    scales y k r > 0, total weight ∑ k, ‖w k‖ ≤ W_max, and ℓ¹(ℤ^D) error at most ε against \
    boxIndicatorC B, complexDiag_weighted_lp_bound and \
    bounded_total_weight_complex_term_lower_bound yield an explicit lower bound on the atom \
    count N whenever the numerator is nonnegative. Stated for diagonal complex Gaussian \
    superpositions; periodized non-diagonal SPD box lower bounds and running-time claims are \
    outside scope. Inline non-vacuity and boundary witnesses appear in BoxLowerBound.lean."

register_result "weighted-lp-spd-gaussian-bound" where
  title := "Weighted-Lp singular upper bound for arbitrary rotated SPD Gaussian atoms"
  topic := "approximation theory"
  original := true
  sources := []
  theorems := [
    Cslib.Analysis.Fourier.WeightedLpGaussian.spd_gaussian_weighted_lp_le
  ]
  review := .recorded
  reviewNote := "Independent formulation recorded with original := true; awaiting \
    separate-context non-author review on the PR (not human review)."
  scope := "Covers all exponents 0 < p < 1, dimensions D : ℕ, arbitrary symmetric positive \
    definite covariance matrices Y ≻ 0 on Fin D, and arbitrary frequency shifts ξ ∈ ℝ^D. \
    Extends the single-atom weighted-L^p upper bound (lpGaussianConst p)^D on ℝ^D via \
    Schur-complement induction and 1D bathtub rearrangement. Applies to non-periodized \
    rotated Gaussian atoms on ℝ^D; periodized SPD bounds are outside scope. Inline rotated 2x2 \
    and D = 0 witnesses appear in SpdSchurBound.lean."
