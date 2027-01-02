/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.VectorInvariance

/-! # Mossel vector-valued invariance principle and correlated matching-Gaussian invariance -/

open Cslib.Probability.ProductSpace in
register_result "mossel-vector-invariance-principle" where
  title := "Vector-valued C^3 invariance principle on hypercontractive and finite product spaces"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Theorem 4.1",
      locator := "arXiv:math/0703683v6, Sections 4.1-4.2, printed pp. 20-21" }
  ]
  theorems := [
    abs_expect_sub_integral_hypercontractive_le,
    mossel_vector_invariance,
    abs_expect_sub_integral_matchingGaussian_le
  ]
  corollaries := [
    abs_integral_evalVecPoly_sub_le,
    abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le,
    abs_integral_sub_integral_ensemble_le,
    abs_sub_taylorTwo_le
  ]
  review := .recorded
  scope := "Covers any finite family of full-support finite probability spaces \
    (Ω i, P i : FiniteProbSpace (Ω i)) (excluding empty spaces and zero-mass atoms) with any \
    positive lower bound 0 < α ≤ (P i).minAtom, orthonormal basis ensembles \
    E i : OrthonormalBasisEnsemble (P i), a d-dimensional vector-valued multilinear polynomial \
    F : (∀ i, Ω i) → Fin d → ℝ of degree ≤ k \
    (∀ σ r, k < multiDeg σ → fourierCoeff E (fun x => F x r) σ = 0), a C^3 test function \
    ψ : (Fin d → ℝ) → ℝ (ContDiff ℝ 3 ψ) whose third partial derivatives satisfy \
    |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B uniformly, \
    and either any independent (2, 3, (1 / 2) * α ^ (1 / 6))-hypercontractive MeasureEnsembles \
    G i with (G i).dim = (E i).dim (abs_expect_sub_integral_hypercontractive_le, \
    mossel_vector_invariance) or the canonical matching Gaussian ensembles \
    (E i).toMatchingGaussianEnsemble (abs_expect_sub_integral_matchingGaussian_le), derived from \
    second-order Lindeberg replacement across general (2, 3, η)-hypercontractive independent \
    MeasureEnsembles allowing non-zero third moments (abs_integral_evalVecPoly_sub_le, \
    abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le). Scope distinctions against Mossel (2010) \
    Theorem 4.1 (printed pp. 20-21, which writes k for vector dimension and d for degree bound): \
    (1) under Mossel's Definition 3.10 total-variance/total-influence hypotheses \
    vecVariance ≤ V and ∀ i, vecInfluence i ≤ τ, abs_expect_sub_integral_hypercontractive_le \
    gives (B / 3) * k * d^(3/2) * V * (8 * α^(-1/2))^k * √τ, strictly sharper than Mossel's \
    2 * k * B * d^3 * (8 * α^(-1/2))^k * √τ at V = 1; (2) under weaker per-coordinate hypotheses \
    ∀ r, (prodDist P).variance (fun x => F x r) ≤ 1 and ∀ i r, influence (P ·).dist i (F · r) ≤ τ, \
    mossel_vector_invariance gives (B / 3) * k * d^3 * (8 * α^(-1/2))^k * √τ; (3) Mossel's H3 \
    takes α ≤ 1 / 2 as the exact least nonzero atom mass, whereas Lean accepts any \
    0 < α ≤ (P i).minAtom (including α > 1 / 2, where every Ω i is a singleton and the \
    difference is 0); (4) Mossel's Hypothesis H3 (printed p. 20) makes all comparison variables \
    independent, whereas Lean's MeasureEnsemble G i under product measure Measure.pi ν makes the \
    blocks independent across i while allowing dependence within each block i (a weaker \
    hypothesis; the canonical Gaussian specialization (E i).toMatchingGaussianEnsemble gives \
    uncorrelated jointly Gaussian basis variables within each block and hence full independence); \
    (5) covers smooth C^3 test functions on degree-≤ k polynomials only, omitting non-smooth \
    functionals (ζ, χ, f_{[0,1]}), noise-tail degree truncation, and low-degree influence bounds \
    (Theorem 4.2)."

open Cslib.Probability.ProductSpace in
register_result "mossel-correlated-gaussian-c3-invariance" where
  title := "Correlated matching-Gaussian C^3 invariance for degree-bounded multilinear polynomials"
  topic := "probability"
  original := true
  sources := []
  theorems := [
    MatchingGaussianFamily.abs_expect_sub_integral_le
  ]
  corollaries := [
    MatchingGaussianFamily.map_gauss_eq_matchingGaussian,
    MatchingGaussianFamily.integral_comp_evalVecPoly_eq,
    MatchingGaussianFamily.evalVecPoly_matchingGaussian_eq_fourier
  ]
  review := .recorded
  scope := "Independent preceding smooth-step entry (original := true, sources := []; background \
    context: Mossel2010 Corollary 4.3, arXiv:math/0703683v6 Section 4.3, printed p. 23; \
    Raghavendra2009Thesis Ch. 3 §3.6 Theorem 3.2, printed pp. 44-45 / PDF pp. 62-63, and \
    Ch. 7 §7.4.1 Observation 7.4.1 and Lemma 7.4.4, printed pp. 130-133 / PDF pp. 148-151). \
    Covers any finite family of independent MatchingGaussianFamily (P i) (ν i) pairs consisting \
    of arbitrary (possibly correlated and non-orthonormal) finite random-variable families \
    vars : Fin (M i).size → Ω i → ℝ on full-support FiniteProbSpace (Ω i) paired with jointly \
    Gaussian families gauss (HasGaussianLaw) matching all first and second moments \
    (E[gauss r] = E[vars r] and E[gauss r * gauss s] = E[vars r * vars s]). Proves Gaussian law \
    uniqueness via Measure.ext_of_charFunDual (map_gauss_eq_matchingGaussian), canonical Gaussian \
    integral transfer (integral_comp_evalVecPoly_eq), and the explicit degree-≤ k, C^3 invariance \
    bound |E[ψ(Q(M.vars))] - E[ψ(Q(M.gauss))]| ≤ \
    (B / 3) * k * d^(3/2) * V * (8 * α^(-1/2))^k * √τ under 0 < α ≤ (P i).minAtom, \
    ∀ σ r, k < multiDeg σ → Q σ r = 0, vecVariance ≤ V, ∀ i, vecInfluence i ≤ τ, ContDiff ℝ 3 ψ, \
    and uniform third-partial derivative bound B. This degree-bounded smooth C^3 bound is a \
    preceding step only and leaves the downstream nonsmooth, truncation, and CSP endpoints open: \
    (1) Mossel2010 Corollary 4.3 (printed p. 23) combines basis-independent linear-combination \
    ensembles with Theorem 4.2 for the non-smooth functionals ζ and χ under low-degree influence \
    Inf_i^{≤ log(1/τ)/K} and variance tail decay Var[Q_j^{>d}] ≤ (1 - γ)^{2d}, which remain open; \
    (2) Raghavendra2009Thesis Theorem 3.2(1) (printed pp. 44-45), Observation 7.4.1 (printed \
    p. 130), and Lemma 7.4.4 (printed p. 133) additionally apply noise smoothing H = T_{1-ε} F \
    and degree truncation at D = log_{1-ε} τ (and Theorem 3.2(2) treats the non-smooth \
    out-of-cube penalty ξ) for CSP payoff specialization, all of which remain open."
