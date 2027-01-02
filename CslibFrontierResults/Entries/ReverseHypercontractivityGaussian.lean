/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.GaussianReverseHC

/-!
# Gaussian reverse hypercontractivity and staircase Gram matrices
-/

register_result "gaussian-reverse-hypercontractivity" where
  title := "Gaussian two-function and one-function reverse hypercontractivity and reverse \
    small-set expansion"
  topic := "probability"
  original := true
  sources := [
    { paper := Borell1982,
      theorem := "Gaussian reverse hypercontractivity (background; paywalled)",
      locator := "Mathematische Zeitschrift 180(3), pp. 225-234 (metadata verified via Crossref \
        DOI 10.1007/BF01318906)" },
    { paper := MosselOleszkiewiczSen2013,
      theorem := "Section 1.1 and Section 12.3 (background)",
      locator := "arXiv:1108.1210v5, Section 1.1 p. 2, Section 12.3 p. 28" }
  ]
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.gaussian_two_function_reverseHC_correlated,
    Cslib.Probability.ReverseHypercontractivity.gaussian_two_function_reverseHC,
    Cslib.Probability.ReverseHypercontractivity.gaussian_one_function_reverseHC,
    Cslib.Probability.ReverseHypercontractivity.gaussian_reverse_small_set_expansion
  ]
  review := .recorded
  scope := "Independent formulation of finite-dimensional Gaussian reverse hypercontractivity and \
    reverse small-set expansion over Measure.pi (fun _ : ι => gaussianReal 0 1) for an arbitrary \
    finite index type [Fintype ι], proved via a 2D correlated Rademacher CLT from discrete Boolean \
    reverse hypercontractivity and correlatedGaussianPi_sum tensorization. Marked original := true \
    because Borell1982 is paywalled (bibliographic metadata verified via Crossref only, so exact \
    theorem numbering and assumptions were not checked firsthand) and MosselOleszkiewiczSen2013 \
    Section 12.3 (p. 28) only remarks that Sections 1-9 generalize to infinite probability spaces \
    without stating a Gaussian theorem. Two-function bounds \
    (gaussian_two_function_reverseHC_correlated and gaussian_two_function_reverseHC) cover \
    -1 < r, s ≤ 0, signed correlation |ρ| ≤ √(r * s), and nonnegative measurable functions with \
    integrability or L² hypotheses. The one-function bound (gaussian_one_function_reverseHC) \
    covers finite nonzero exponents q < p ≤ 1 (including the p = 1, ρ = 0 endpoint), \
    |ρ| ≤ √((1 - p) / (1 - q)), and bounded measurable f with c ≤ f z ≤ M (0 ≤ c, q < 0 → 0 < c), \
    omitting p = 0, q = 0, q = -∞, and unbounded f. Reverse small-set expansion \
    (gaussian_reverse_small_set_expansion) covers 0 ≤ ρ < 1, 0 ≤ a, b, and measurable sets A, B \
    of Gaussian measure at least exp(-(a^2 / 2)) and exp(-(b^2 / 2)), omitting ρ = 1 and ρ < 0."

register_result "staircase-gaussian-reverse-hypercontractivity" where
  title := "Positive-definite staircase Gram matrices, recursive threshold, and multivariate \
    Gaussian reverse hypercontractivity"
  topic := "probability"
  original := true
  sources := [
    { paper := GuruswamiLi2026,
      theorem := "Definition 2.2, Proposition 2.3, Definition 2.9 (staircase Gram matrix, \
        Schur-complement criterion, and recursive threshold c_R; multivariate Gaussian theorem \
        is an independent Gaussian-space analogue)",
      locator := "arXiv:2612.25490v2 / ECCC TR26-374 (unrefereed preprint), Section 2.2 pp. 5-6, \
        Section 2.5 pp. 8-9" }
  ]
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.staircaseGram_posDef_iff,
    Cslib.Probability.ReverseHypercontractivity.staircaseThreshold_pos_and_le_one,
    Cslib.Probability.ReverseHypercontractivity.multivariate_gaussian_reverseHC
  ]
  corollaries := [
    Cslib.Probability.ReverseHypercontractivity.staircaseThreshold_step_corr
  ]
  review := .recorded
  scope := "Formalizes the (k + 1) × (k + 1) staircase Gram matrix staircaseGram (Definition 2.2, \
    p. 5), the Schur-complement positive-definiteness criterion staircaseGram_posDef_iff \
    (Proposition 2.3, p. 6, allowing signed correlations |r 0| < 1), and the recursive threshold \
    staircaseThreshold (Definition 2.9, pp. 8-9, with positivity and step-correlation lemmas \
    staircaseThreshold_pos_and_le_one and staircaseThreshold_step_corr) from the unrefereed \
    preprint GuruswamiLi2026 (arXiv:2612.25490v2 / ECCC TR26-374), together with the independent \
    Gaussian-space multivariate reverse hypercontractivity theorem \
    multivariate_gaussian_reverseHC stated directly against \
    Cslib.ForMathlib.ProbabilityTheory.gaussianRows ι (staircaseGram r) for arbitrary [Fintype ι], \
    (staircaseGram r).PosDef, 0 < p ≤ staircaseThreshold r, and measurable bounded nonnegative \
    f : Fin (k + 1) → (ι → ℝ) → ℝ. General non-staircase Gaussian covariance matrices, unbounded \
    functions, and spherical configurations are out of scope here."
