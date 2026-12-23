/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Renyi
import CslibFrontier.Privacy.DifferentialPrivacy.Measure
import CslibFrontier.Privacy.DifferentialPrivacy.ContinuousGaussian

/-!
# Collected results: measure-theoretic Rényi divergence, measure-level DP/RDP/zCDP, and continuous
analytic Gaussian differential privacy
-/

register_result "measure-renyi-divergence" where
  title := "Measure-theoretic Rényi divergence: monotonicity, definiteness, data processing, \
    adaptive composition, product additivity, and probability-event conversions"
  topic := "differential privacy"
  sources := [
    { paper := Mironov2017,
      theorem := "Definition 3, §III Post-processing, Proposition 1, Proposition 3, \
        Proposition 8, Proposition 9, Proposition 10, and Appendix A",
      locator := "arXiv:1702.07476v3, §§III–IV, Appendix A, pp. 3–5, 12–13" },
    { paper := BunSteinke2016,
      theorem := "Definition 2.1 and Lemma 2.2",
      locator := "arXiv:1605.02065v1, §2, pp. 11–12" },
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2.3, Proposition 12 (eqs. (12)–(13))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §2.3, pp. 13–14" }
  ]
  theorems := [
    Cslib.Probability.measureRenyiDiv_eq_zero_iff,
    Cslib.Probability.measureRenyiDiv_mono,
    Cslib.Probability.measureRenyiDiv_toMeasure_eq,
    Cslib.Probability.measureRenyiDiv_map_le,
    Cslib.Probability.measureRenyiDiv_comp_right_le,
    Cslib.Probability.measureRenyiDiv_compProd_le,
    Cslib.Probability.measureRenyiDiv_pi,
    Cslib.Probability.measure_le_rpow_of_measureRenyiDiv_le,
    Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp,
    Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps,
    Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le
  ]
  corollaries := [
    Cslib.Probability.one_le_measureRenyiMoment,
    Cslib.Probability.measureRenyiDiv_le_ofReal_iff,
    Cslib.Probability.measureRenyiDiv_compProd_left
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-continuous-gaussian-dp at commit 609d150010e95b8731880854fd3f15fe289580a7 \
    (see PR description 6-point primary-source audit; not human review): SOURCE PASS against \
    Mironov2017 arXiv:1702.07476v3 (SHA-256 0d8cd53f: Def. 3, §III Post-processing, Props. 1, 3, \
    8–10, App. A, pp. 3–5, 12–13), BunSteinke2016 arXiv:1605.02065v1 (SHA-256 dce7b0a7: Def. 2.1, \
    Lem. 2.2, §2, pp. 11–12), and CanonneKamathSteinke2020 arXiv:2004.00010v5/v6 (SHA-256 \
    c399f914/cee36ece: §2.3 Prop. 12 eqs. (12)–(13), pp. 13–14); paywalled CSF/LNCS/NeurIPS \
    proceedings copies not checked."
  scope := "General probability measures μ, ν : Measure Ω over arbitrary measurable spaces (with \
    [MeasurableSpace.CountableOrCountablyGenerated Ω Ω'] for adaptive composition compProd, \
    [Fintype ι] for product additivity, and [Countable X] [MeasurableSingletonClass X] for the \
    exact bridge to PMF.renyiDiv). Formalizes finite orders 1 < α in natural logarithms via \
    Radon–Nikodym derivatives (μ ≪ ν; ∞ otherwise); does not cover the α → 1 KL limit or \
    α = ∞ max-divergence endpoint, nor quasi-convexity or α < 1 properties."

register_result "measure-dp-rdp-zcdp" where
  title := "Measure-theoretic DP, Rényi DP, and zCDP: closures, Neyman–Pearson characterization, \
    and approximate-DP conversions"
  topic := "differential privacy"
  sources := [
    { paper := Mironov2017,
      theorem := "Definitions 2, 4, §III Post-processing, Proposition 1, and Proposition 3",
      locator := "arXiv:1702.07476v3, §§II–IV, pp. 2–5" },
    { paper := BunSteinke2016,
      theorem := "Definition 1.1, Proposition 1.3, Lemmas 1.7–1.8, Lemma 2.3, and Lemma 3.5",
      locator := "arXiv:1605.02065v1, §§1.1–1.2.3, 2.1, 3.2, pp. 4, 6–7, 12, 15" },
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2, Definition 3, Section 2.3 Proposition 12 (eqs. (12)–(13)), and \
        Corollary 13 (eqs. (15)–(16))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §§2, 2.3, pp. 6, 13–14" },
    { paper := BalleWang2018,
      theorem := "Theorem 5 (eq. (3), privacy-loss threshold characterization)",
      locator := "arXiv:1805.06530v2, §3, Appendix A.2, pp. 4, 17–18" }
  ]
  theorems := [
    Cslib.Privacy.measureDifferentiallyPrivate_true_iff_pairwiseClose,
    Cslib.Privacy.measureDifferentiallyPrivate_toMeasure_iff,
    Cslib.Privacy.measure_apply_le_iff_of_withDensity,
    Cslib.Privacy.measure_apply_le_ofReal_iff_of_withDensity,
    Cslib.Privacy.measureRenyiDP_toMeasure_iff,
    Cslib.Privacy.MeasureRenyiDP.comp_kernel,
    Cslib.Privacy.MeasureRenyiDP.compProd,
    Cslib.Privacy.MeasureRenyiDP.pi,
    Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate_sharp,
    Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate_sharp_eps,
    Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate,
    Cslib.Privacy.measureZeroConcentratedDP_toMeasure_iff,
    Cslib.Privacy.MeasureZeroConcentratedDP.comp_kernel,
    Cslib.Privacy.MeasureZeroConcentratedDP.compProd,
    Cslib.Privacy.MeasureZeroConcentratedDP.pi,
    Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate_sharp,
    Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate,
    Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate_of_zcdpBudgetOfApproxDP
  ]
  corollaries := [
    Cslib.Privacy.MeasureDifferentiallyPrivate.map,
    Cslib.Privacy.MeasureDifferentiallyPrivate.comp_kernel,
    Cslib.Privacy.MeasureDifferentiallyPrivate.conv,
    Cslib.Privacy.MeasureDifferentiallyPrivate.trans,
    Cslib.Privacy.MeasureRenyiDP.map,
    Cslib.Privacy.MeasureRenyiDP.measure_le_rpow,
    Cslib.Privacy.MeasureZeroConcentratedDP.map,
    Cslib.Privacy.MeasureZeroConcentratedDP.eq_of_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-continuous-gaussian-dp at commit 609d150010e95b8731880854fd3f15fe289580a7 \
    (see PR description 6-point primary-source audit; not human review): SOURCE PASS against \
    Mironov2017 arXiv:1702.07476v3 (SHA-256 0d8cd53f: Defs. 2, 4, §III Post-processing, Props. 1, \
    3, pp. 2–5), BunSteinke2016 arXiv:1605.02065v1 (SHA-256 dce7b0a7: Def. 1.1, Prop. 1.3, Lems. \
    1.7–1.8, 2.3, 3.5, pp. 4, 6–7, 12, 15), CanonneKamathSteinke2020 arXiv:2004.00010v5/v6 \
    (SHA-256 c399f914/cee36ece: §2 Def. 3, §2.3 Prop. 12 eqs. (12)–(13), Cor. 13 eqs. (15)–(16), \
    pp. 6, 13–14), and BalleWang2018 arXiv:1805.06530v2 (SHA-256 4bf85a0e: §3, App. A.2, Thm. 5 \
    eq. (3), pp. 4, 17–18); paywalled CSF/LNCS/NeurIPS/PMLR proceedings copies not checked."
  scope := "Measure-valued randomized mechanisms M : D → Measure Ω over arbitrary (D, Adj) and \
    measurable spaces Ω, quantifying MeasureDifferentiallyPrivate over all measurable sets. \
    MeasureRenyiDP and 1-parameter MeasureZeroConcentratedDP quantify over finite orders 1 < α \
    (matching discrete RenyiDifferentiallyPrivate and ZeroConcentratedDP via the exact \
    PMF.toMeasure bridges). Adaptive composition (compProd) uses Markov kernels on \
    CountableOrCountablyGenerated spaces; pure-DP to zCDP (Bun–Steinke Prop. 3.3) is already \
    formalized in discrete form in ZeroConcentrated.lean and is not duplicated here. The \
    Neyman–Pearson characterization (Balle–Wang Theorem 5) is proved in \
    measure_apply_le_iff_of_withDensity for arbitrary measurable densities f : Ω → ℝ≥0∞ with \
    [IsFiniteMeasure ν] (and in real-difference form measure_apply_le_ofReal_iff_of_withDensity \
    with [IsFiniteMeasure μ] as well)."

register_result "continuous-analytic-gaussian-dp" where
  title := "Continuous Gaussian mechanism: all-order Rényi divergence, multivariate zCDP, and \
    analytic (ε, δ)-DP characterization"
  topic := "differential privacy"
  sources := [
    { paper := Mironov2017,
      theorem := "Proposition 7 and Corollary 3 (Gaussian Rényi divergence and RDP)",
      locator := "arXiv:1702.07476v3, §VI-C, p. 8" },
    { paper := BunSteinke2016,
      theorem := "Proposition 1.6, Lemma 2.4, and Lemma 2.5 (1-D and multivariate Gaussian Rényi \
        divergence and zCDP)",
      locator := "arXiv:1605.02065v1, §§1.2.2, 2.2, pp. 7, 13" },
    { paper := BalleWang2018,
      theorem := "Theorem 2, Lemma 3, Lemma 6, Lemma 7, and Theorem 8 (eq. (6))",
      locator := "arXiv:1805.06530v2, §§2–3, Appendix A, pp. 2–5, 16–19" }
  ]
  theorems := [
    Cslib.Privacy.measureRenyiMoment_gaussianReal,
    Cslib.Privacy.renyiDiv_gaussianReal,
    Cslib.Privacy.renyiDiv_pi_gaussianReal,
    Cslib.Privacy.renyiDiv_pi_gaussianReal_const,
    Cslib.Privacy.measureZeroConcentratedDP_gaussianReal,
    Cslib.Privacy.measureZeroConcentratedDP_pi_gaussianReal,
    Cslib.Privacy.measureZeroConcentratedDP_pi_gaussianReal_isotropic,
    Cslib.Privacy.map_gaussianLogLikelihood_left,
    Cslib.Privacy.map_gaussianLogLikelihood_right,
    Cslib.Privacy.hasDerivAt_analyticGaussianDelta,
    Cslib.Privacy.strictMonoOn_analyticGaussianDelta,
    Cslib.Privacy.pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le,
    Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le,
    Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_iff_analyticGaussianDelta_le,
    Cslib.Privacy.analyticGaussianDelta_zero_le,
    Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_zero
  ]
  corollaries := [
    Cslib.Privacy.pi_gaussianReal_logLikelihood_ge,
    Cslib.Privacy.pi_gaussianReal_logLikelihood_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-continuous-gaussian-dp at commit 609d150010e95b8731880854fd3f15fe289580a7 \
    (see PR description 6-point primary-source audit; not human review): SOURCE PASS against \
    Mironov2017 arXiv:1702.07476v3 (SHA-256 0d8cd53f: §VI-C Prop. 7, Cor. 3, p. 8), \
    BunSteinke2016 arXiv:1605.02065v1 (SHA-256 dce7b0a7: §1.2.2 Prop. 1.6, §2.2 Lems. 2.4–2.5, \
    pp. 7, 13), and BalleWang2018 arXiv:1805.06530v2 (SHA-256 4bf85a0e: §§2–3, App. A, Thm. 2, \
    Lems. 3, 6, 7, Thm. 8 eq. (6), pp. 2–5, 16–19); paywalled CSF/LNCS/PMLR proceedings copies \
    not checked."
  scope := "Exact real-valued continuous Gaussian mechanisms via ProbabilityTheory.gaussianReal \
    and product measures Measure.pi over finite index types [Fintype ι] with positive variance \
    v ≠ 0 (no floating-point or finite-precision sampling errors). Covers all finite orders \
    1 < α for Rényi divergence (Mironov Prop. 7 / Cor. 3), 1-D and anisotropic/isotropic \
    multivariate zCDP (Bun–Steinke Prop. 1.6), the exact privacy-loss laws and Balle–Wang \
    analytic (ε, δ)-DP threshold characterization (Theorem 8 eq. (6), both sufficiency for any \
    ℓ₂ sensitivity upper bound Δ and exact iff when sSup = Δ > 0 without requiring the supremum \
    to be attained), and the ε = 0 high-privacy calibration (Theorem 2). Balle–Wang Algorithm 1 \
    (numerical root-finding), optimal denoising (§4), and Theorem 4 (whose printed proof on p. 16 \
    has an algebraic error in the e^{-3ε} exponent, which should be 1 = e^0, making the printed δ \
    upper bound false e.g. at ε = 1, δ = 0.35) are not formalized."
