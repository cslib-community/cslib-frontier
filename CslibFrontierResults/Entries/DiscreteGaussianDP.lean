/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian

/-!
# Collected results: discrete Gaussian zCDP and sub-Gaussian tails
-/

register_result "cks20-discrete-gaussian-zcdp-tails" where
  title := "Discrete Gaussian mechanism: lattice and integer zCDP bounds, multivariate and \
    scaled-grid variants, and sub-Gaussian moments and tails"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Definition 1 (eq. (1)), Theorem 4, Proposition 5 (eq. (2)), Lemma 6 (eq. (3)), \
        Theorem 14, Lemma 16, Corollary 17, and §3.3 (eqs. (46)–(47))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §§1, 2.1, 2.4, 3, 3.3, pp. 3, 6–7, \
        15, 19–20, 26" },
    { paper := MicciancioRegev2007,
      theorem := "Lemma 2.9 (shifted lattice Gaussian mass maximum)",
      locator := "December 27, 2005 author version, p. 9 \
        (via ZLattice.gaussianMass_le_gaussianMass_zero)" }
  ]
  theorems := [
    Cslib.Privacy.renyiDiv_discreteGaussian_le,
    Cslib.Privacy.renyiDiv_discreteGaussian_eq,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussian,
    Cslib.Privacy.renyiDiv_discreteGaussian_int_le,
    Cslib.Privacy.renyiDiv_discreteGaussian_int_eq,
    Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian,
    Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian_div,
    Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian,
    Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian_isotropic,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussianGrid,
    Cslib.Privacy.discreteGaussian_mgf_le,
    Cslib.Privacy.discreteGaussian_second_moment_le,
    Cslib.Privacy.discreteGaussian_toOuterMeasure_Ici_le
  ]
  corollaries := [
    Cslib.Privacy.renyiMoment_discreteGaussian_eq,
    Cslib.Privacy.renyiDiv_discreteGaussianGrid_le,
    Cslib.Privacy.tsum_discreteGaussian_mul_exp_inner_le,
    Cslib.Privacy.discreteGaussian_inner_ge_le,
    Cslib.Privacy.tsum_discreteGaussian_mul_inner_sq_le,
    Cslib.Privacy.discreteGaussianInt_mgf_le,
    Cslib.Privacy.discreteGaussianInt_toOuterMeasure_Ici_le,
    Cslib.Privacy.discreteGaussianInt_toOuterMeasure_abs_ge_le,
    Cslib.Privacy.discreteGaussian_mean,
    Cslib.Privacy.discreteGaussian_toOuterMeasure_abs_ge_le,
    Cslib.Privacy.addNoise_discreteGaussian_toOuterMeasure_abs_sub_le
  ]
  review := .recorded
  scope := "Ideal discrete distributions (PMF L, PMF ℤ, PMF (ι → ℤ), PMF ℝ) over arbitrary \
    (D, Adj); exact finite-bit sampling algorithms (CKS20 §5) are not modelled here. The lattice \
    completing-the-square Rényi divergence bound and equality condition hold for every discrete \
    ℤ-submodule L of a finite-dimensional real inner product space E without IsZLattice or \
    MeasurableSpace, using ZLattice.gaussianMass_le_gaussianMass_zero (MicciancioRegev2007 \
    Lemma 2.9; 1-D case CKS20 Lemma 6). Proposition 5 is formalized for finite orders 1 < α \
    (matching ZeroConcentratedDP; no α → 1 KL limit). Theorem 14 covers arbitrary finite index \
    types [Fintype ι] with both weighted and isotropic ℓ₂ sensitivity. §3.3 eqs. (46)–(47) cover \
    arbitrary positive grid spacing γ > 0 (including dyadic grids 2⁻ᵏ • ℤ); convergence to the \
    continuous Gaussian (Proposition 27) is not formalized here. Corollary 17 proves both the \
    variance bound (E[X²] ≤ σ² with E[X] = 0) and sub-Gaussian tail Pr[X ≥ r] ≤ exp (-r² / (2 σ²)) \
    for all r ≥ 0."
