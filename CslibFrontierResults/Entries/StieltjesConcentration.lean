/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.RandomMatrix.StieltjesConcentration

/-!
# Collected results: product-measure McDiarmid and Stieltjes concentration
-/

register_result "mcdiarmid-product-measure" where
  title := "McDiarmid's bounded-differences sub-Gaussian inequality on general product spaces"
  topic := "probability"
  sources := [
    { paper := McDiarmid1989,
      theorem := "Lemma 1.2",
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi
  ]
  review := .recorded
  scope := "Measurable functions f : (∀ i : Fin m, α i) → ℝ with coordinatewise bounded \
    differences c i on arbitrary product probability spaces Measure.pi μ (extending finite-PMF \
    HasBoundedDifferences.hasSubgaussianMGF_pi to continuous coordinate spaces via AzumaPi; \
    uniform boundedness follows internally from bounded differences). Primary PDF pagination for \
    McDiarmid1989 awaits verification."

register_result "stieltjes-transform-interlacing-concentration" where
  title := "Cauchy-interlacing stability and distribution-free Stieltjes concentration"
  topic := "matrix analysis"
  sources := [
    { paper := Tao2012,
      theorem := unverified,
      locator := "Section 2.4" },
    { paper := AndersonGuionnetZeitouni2010,
      theorem := unverified,
      locator := "Sections 2.3–2.4" }
  ]
  theorems := [
    Cslib.Probability.RandomMatrix.abs_empiricalCDF_sub_le_of_offRowCol_eq,
    Cslib.Probability.RandomMatrix.abs_eigCount_Icc_sub_le_two_of_offRowCol_eq,
    Cslib.Probability.RandomMatrix.abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq,
    Cslib.Probability.RandomMatrix.abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq,
    Cslib.Probability.RandomMatrix.measure_abs_empiricalCDF_sub_mean_ge_le,
    Cslib.Probability.RandomMatrix.measure_abs_eigCount_Icc_sub_mean_ge_le,
    Cslib.Probability.RandomMatrix.variance_empiricalStieltjes_le,
    Cslib.Probability.RandomMatrix.measure_norm_empiricalStieltjes_sub_mean_ge_le
  ]
  review := .recorded
  scope := "Real symmetric and complex Hermitian m × m matrices unified over [RCLike 𝕜] with \
    independent lower-triangular rows under arbitrary product probability measures Measure.pi μ \
    and arbitrary real scaling s, requiring no entry moment or boundedness hypotheses. Combines \
    Cauchy-interlacing row/column stability with product-measure McDiarmid and \
    HasSubgaussianMGF.variance_le. Exact theorem numbers and pages in Tao2012 and \
    AndersonGuionnetZeitouni2010 await primary-source verification."
