/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.Hypercontractivity

/-! # Product-space hypercontractivity, moment bounds, and Gaussian hypercontractivity -/

register_result "product-space-hypercontractivity-tensorization" where
  title := "Tensorization of hypercontractivity across independent ensembles and product spaces"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Proposition 3.14 and Theorem 3.17 (product-space form)",
      locator := "arXiv:math/0703683v6, Section 3.4, printed p. 19" }
  ]
  theorems := [
    Cslib.Probability.ProductSpace.lintegral_evalPoly_noise_le,
    Cslib.Probability.ProductSpace.finLpMean_noiseOp_le
  ]
  corollaries := [
    Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble.isHypercontractive_toMeasureEnsemble
  ]
  review := .recorded
  scope := "Tensorizes single-coordinate (p, q, η)-hypercontractivity across any finite family \
    of independent MeasureEnsemble probability spaces (Ω i, μ i) under Measure.pi μ for finite \
    1 ≤ p ≤ q and arbitrary real η : ℝ in ℝ≥0∞ lintegral form (lintegral_evalPoly_noise_le), \
    and combines tensorization with single-coordinate Wolff hypercontractivity (Wolff.lean, \
    Theorem 3.17) to derive finite product-space Wolff (2, q, η)-hypercontractivity \
    finLpMean (prodDist P) q (noiseOp (fun i => (P i).dist) η f) ≤ finLpMean (prodDist P) 2 f \
    for 2 ≤ q, any positive lower bound 0 < α ≤ (P i).minAtom across all coordinates, and signed \
    |η| ≤ wolffEta q α (finLpMean_noiseOp_le). Scope distinctions against Mossel (2010): \
    (1) Proposition 3.14 states binary union X ∪ Y of two independent (p, q, η)-hypercontractive \
    sequences for 0 < η < 1, whereas Lean proves direct induction over an arbitrary finite \
    family of independent single-coordinate ensembles for all η : ℝ; (2) Theorem 3.17 takes \
    α ≤ 1 / 2 as the exact least nonzero atom mass on a single space, whereas Lean accepts any \
    0 < α ≤ (P i).minAtom (including α > 1 / 2 via wolffEta q α = (√(q - 1))⁻¹) and lifts to \
    finite product spaces without proving sharpness optimality or the q = ∞ endpoint."

register_result "product-space-multilinear-degree-moment-bound" where
  title := "Degree-d L^q moment bound for multilinear polynomials on hypercontractive ensembles"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Proposition 3.15",
      locator := "arXiv:math/0703683v6, Section 3.4, printed p. 19" }
  ]
  theorems := [
    Cslib.Probability.ProductSpace.integral_abs_evalPoly_rpow_le
  ]
  corollaries := [
    Cslib.Probability.ProductSpace.integral_evalPoly_sq,
    Cslib.Probability.ProductSpace.integrable_and_integral_abs_evalPoly_rpow_le
  ]
  review := .recorded
  scope := "Covers any finite family of independent (2, q, η)-hypercontractive MeasureEnsemble \
    probability spaces (Ω i, μ i) with finite 2 ≤ q, 0 < η ≤ 1, and a multilinear polynomial \
    whose coefficients vanish above degree d (∀ σ, d < multiDeg σ → coeff σ = 0). Proves the \
    q-th power Bochner-integral bound \
    ∫ |evalPoly coeff (E · x)|^q ≤ (η^(-d) * √(∑ σ, coeff σ^2))^q \
    (integral_abs_evalPoly_rpow_le), together with Parseval's identity (integral_evalPoly_sq, \
    Proposition 3.6, printed p. 17) and L^q Bochner integrability \
    (integrable_and_integral_abs_evalPoly_rpow_le). Matches Mossel (2010) Proposition 3.15 \
    ‖Q(X)‖_q ≤ η^(-d) ‖Q(X)‖_2 raised to the q-th power, assuming per-coordinate \
    hypercontractivity of the independent ensembles rather than an abstract sequence-level \
    predicate and omitting the q = ∞ endpoint."

open Cslib.Probability.ProductSpace in
register_result "product-space-gaussian-hypercontractivity" where
  title := "One-dimensional, multivariate, and matching Gaussian (2, q, η)-hypercontractivity"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Theorem 3.16 (Gaussian case)",
      locator := "arXiv:math/0703683v6, Section 3.4, printed p. 19" }
  ]
  theorems := [
    integral_abs_add_mul_gaussianReal_le,
    isHypercontractive_stdGaussianEnsemble,
    OrthonormalBasisEnsemble.isHypercontractive_toMatchingGaussianEnsemble
  ]
  corollaries := [
    hasGaussianLaw_matchingGaussian,
    integral_matchingGaussian,
    integral_matchingGaussian_mul,
    matchingGaussian_map_pair_eq_correlatedGaussian
  ]
  review := .recorded
  scope := "Covers the Gaussian case of Mossel (2010) Theorem 3.16 for all finite 2 ≤ q and \
    signed |η| ≤ (√(q - 1))⁻¹: one-dimensional standard Gaussian (2, q, η)-hypercontractivity \
    under gaussianReal 0 1 (integral_abs_add_mul_gaussianReal_le, proved via CLT from Boolean \
    hypercontractivity), its multivariate stdGaussianEnsemble m generalization on \
    EuclideanSpace ℝ (Fin m) (isHypercontractive_stdGaussianEnsemble), and the Cholesky-free \
    matching Gaussian ensemble toMatchingGaussianEnsemble for any finite OrthonormalBasisEnsemble \
    (isHypercontractive_toMatchingGaussianEnsemble), alongside first/second moment and pair-law \
    agreements for matchingGaussian. Omits the uniform ±1 Rademacher case (formalized in \
    CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity), the Unif[-√3, √3] case of \
    Theorem 3.16, and the q = ∞ endpoint."

register_result "product-space-vector-multilinear-moment-bound" where
  title := "Vector-valued multilinear moment bound for hypercontractive ensembles"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Proposition 3.19",
      locator := "arXiv:math/0703683v6, Section 3.5, printed pp. 19-20" }
  ]
  theorems := [
    Cslib.Probability.ProductSpace.integral_prod_abs_evalPoly_pow_le
  ]
  corollaries := [
    Cslib.Probability.ProductSpace.prod_abs_pow_le_weighted_sum
  ]
  review := .recorded
  scope := "Covers any finite family of independent (2, q, η)-hypercontractive MeasureEnsemble \
    probability spaces (Ω i, μ i) with natural exponent q ≥ 2, 0 < η ≤ 1, k multilinear \
    polynomials Q : Fin k → ... of degree ≤ d, and a natural multi-index α : Fin k → ℕ with \
    ∑ j, α j = q. Proves ∫ ∏ j, |evalPoly (Q j) (E · x)|^(α j) ≤ η^(-(d * q)) * \
    ∏ j, (∑ σ, Q j σ ^ 2)^(α j / 2) (integral_prod_abs_evalPoly_pow_le), matching Mossel (2010) \
    Proposition 3.19 via Parseval (integral_evalPoly_sq). Requires per-coordinate \
    hypercontractivity of the independent ensembles and explicitly restricts to q ≥ 2 as needed \
    for (2, q, η)-hypercontractivity (omitting degenerate q = 0, 1 multi-indices)."
