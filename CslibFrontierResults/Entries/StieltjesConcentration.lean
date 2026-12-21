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
    { paper := Tao2012,
      theorem := "Theorem 2.1.10 (McDiarmid's inequality)",
      locator := "Topics in Random Matrix Theory, Aug 2011 draft matrix-book.pdf (290 pp., \
        SHA-256 5d55ee58), §2.1.3 printed pp. 69–70 (PDF pp. 77–78)" }
  ]
  theorems := [
    Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Tao2012 \
    https://terrytao.wordpress.com/wp-content/uploads/2011/08/matrix-book.pdf (290 pp., SHA-256 \
    5d55ee58, §2.1.3 Thm. 2.1.10 printed pp. 69–70 / PDF pp. 77–78). Paywalled McDiarmid1989 \
    (Lemma 1.2) moved out of sources as historical credit. Verified HasBoundedDifferences and \
    hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi."
  scope := "Measurable functions f : (∀ i : Fin m, α i) → ℝ with coordinatewise bounded \
    differences c i on arbitrary product probability spaces Measure.pi μ (extending finite-PMF \
    HasBoundedDifferences.hasSubgaussianMGF_pi to continuous coordinate spaces via AzumaPi; \
    uniform boundedness follows internally from bounded differences). Proves the sharp \
    sub-Gaussian MGF form with variance proxy ∑ (c i / 2)^2 (implying the exponential tail bound \
    of Tao2012 Theorem 2.1.10 with explicit constants via HasSubgaussianMGF.measure_ge_le). \
    Historical credit: McDiarmid (1989, Lemma 1.2, paywalled, not in sources)."

register_result "stieltjes-transform-interlacing-concentration" where
  title := "Cauchy-interlacing stability and distribution-free Stieltjes concentration"
  topic := "matrix analysis"
  sources := [
    { paper := Tao2012,
      theorem := "Section 2.4.1 (Cauchy-interlacing ESD stability) and Section 2.4.3 Eqs. \
        (2.96)–(2.97) (Stieltjes stability and McDiarmid concentration)",
      locator := "Topics in Random Matrix Theory, Aug 2011 draft matrix-book.pdf (290 pp., \
        SHA-256 5d55ee58), §2.4.1 printed p. 137 (PDF p. 145) and §2.4.3 printed pp. 145–146 \
        (PDF pp. 153–154)" },
    { paper := AndersonGuionnetZeitouni2010,
      theorem := "Definition 2.4.1 (Stieltjes transform of a measure)",
      locator := "Author copy cupbook.pdf (NYU, 506 pp., SHA-256 6a7b44f2), §2.4 printed p. 43 \
        (PDF p. 57)" }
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
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Tao2012 \
    https://terrytao.wordpress.com/wp-content/uploads/2011/08/matrix-book.pdf (290 pp., SHA-256 \
    5d55ee58, §2.4.1 unnumbered Cauchy-interlacing ESD stability printed p. 137 / PDF p. 145, \
    §2.4.3 Eqs. (2.96)–(2.97) printed pp. 145–146 / PDF pp. 153–154) and \
    AndersonGuionnetZeitouni2010 https://cims.nyu.edu/~zeitouni/cupbook.pdf (506 pp., SHA-256 \
    6a7b44f2, §2.4 Def. 2.4.1 printed p. 43 / PDF p. 57; AGZ §2.3 Thm. 2.3.5 assumes \
    log-Sobolev and §2.4 Lemma 2.4.6 is Schur-complement, so only Def. 2.4.1 is cited). \
    Verified all 8 registered theorems."
  scope := "Real symmetric and complex Hermitian m × m matrices unified over [RCLike 𝕜] with \
    independent lower-triangular rows under arbitrary product probability measures Measure.pi μ \
    and arbitrary real scaling s, requiring no entry moment or boundedness hypotheses. Combines \
    Cauchy-interlacing row/column stability with product-measure McDiarmid and \
    HasSubgaussianMGF.variance_le."
