/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Approximation.Raghavendra.DictatorTest

/-!
# Raghavendra finite-domain dictator test, influence bounds, and Basic SDP gap curve

Registers the claimed `[Raghavendra2009Thesis]` endpoints formalized in
`CslibFrontier.Computability.PCP.Approximation.Raghavendra.DictatorTest`: dictator-test
completeness and smoothed completeness, arithmetization and soundness-threshold definitions,
coordinatewise vector-valued relative influence bounds on the simplex, and the Basic SDP
integrality-gap ratio alongside the threshold gap curve.

## Attribution

Registers theorems from `CslibFrontier.Computability.PCP.Approximation.Raghavendra.DictatorTest`
(Samuel Schlesinger, building on `CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables` by
Vincent Liew and `CslibFrontier.Algorithms.Optimization.SDP.BasicCSP` and
`CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.EfronStein` by Samuel Schlesinger)
using `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
-/

register_result "raghavendra-dictator-test-completeness" where
  title := "Completeness and smoothed completeness of Raghavendra's finite-domain dictator test"
  topic := "hardness of approximation"
  sources := [
    { paper := Raghavendra2009Thesis,
      theorem := "Lemma 7.4.2 (completeness of DICT^eps_{V, mu}) and Lemma 7.4.1 \
        (alpha-smoothing)",
      locator := "Chapter 7, Section 7.2.4, pp. 125-126 (Lemma 7.4.1) and Section 7.3.2, \
        p. 127 (Lemma 7.4.2)" }
  ]
  theorems := [
    Cslib.PCP.Raghavendra.le_dictatorTest_dictatorFn,
    Cslib.PCP.Raghavendra.dictatorTest_smooth_dictatorFn
  ]
  corollaries := [
    Cslib.PCP.Raghavendra.dictatorTestConstraint_dictatorFn,
    Cslib.PCP.Raghavendra.dictatorTest_dictatorFn_indep,
    Cslib.PCP.Raghavendra.dictatorTest_mem_Icc,
    Cslib.PCP.Raghavendra.exists_smooth_euclidean_sdp
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against the 314-page Raghavendra2009Thesis PDF \
    (printed page = PDF page - 18; manual/sources/sdp-raghavendra.md). Pending separate \
    independent source review; not human-reviewed."
  scope := "For any finite domain D, arity k, WeightedGCSP I with nonnegative weights \
    (I.NonnegWeights) and payoffs bounded in an arbitrary interval [L, U] (I.PayoffBounded L U), \
    any feasible BasicSdpSolution S, noise rate 0 <= eps <= 1, and any dictator coordinate \
    j : Fin R: le_dictatorTest_dictatorFn proves S.obj - k * eps * (U - L) * I.totalWeight <= \
    dictatorTest S eps h0 h1 R (dictatorFn R j), and dictatorTest_smooth_dictatorFn combines \
    BasicSdpSolution.smooth (0 <= alpha, alpha * |D|^k <= 1) with le_dictatorTest_dictatorFn to \
    prove S.obj - (alpha * |D|^k + k * eps) * (U - L) * I.totalWeight <= dictatorTest \
    (S.smooth ...) eps h0 h1 R (dictatorFn R j). Specializes to S.obj - 2 * eps * k (and \
    S.obj - 2 * (alpha * |D|^k + k * eps)) on normalized I.totalWeight = 1, [-1, 1]-bounded \
    instances as in the thesis; note the thesis's internal numbering places Lemma 7.4.1 in \
    Section 7.2.4 (pp. 125-126) and Lemma 7.4.2 in Section 7.3.2 (p. 127). The smooth \
    probability spaces localProbSpace and scopeVarProbSpace use FiniteProbSpace.minAtom as the \
    actual minimum atom, bounded below by alpha (alpha_le_localProbSpace_minAtom, \
    alpha_le_scopeVarProbSpace_minAtom). Raghavendra2008 (STOC 2008) is paywalled and cited as \
    background credit only."

register_result "raghavendra-dictator-test-arithmetization-and-soundness-threshold" where
  title := "Finite-domain dictator test arithmetization, quasirandomness, and soundness threshold"
  topic := "hardness of approximation"
  sources := [
    { paper := Raghavendra2009Thesis,
      theorem := "Definitions 7.2.3, 7.3.1-7.3.4 and Eq. (7.7) (arithmetization of \
        DICT^eps_{V, mu})",
      locator := "Chapter 7, Section 7.2.2, pp. 123-124; Sections 7.3.1 and 7.3.3, pp. 126-128; \
        Section 7.4.1, pp. 131-133" }
  ]
  theorems := [
    Cslib.PCP.Raghavendra.dictatorTestConstraint_eq_resamp,
    Cslib.PCP.Raghavendra.expect_pi_payoffExt,
    Cslib.PCP.Raghavendra.dictatorTest_le_dictatorSoundness,
    Cslib.PCP.Raghavendra.dictatorSoundness_le_of_forall
  ]
  corollaries := [
    Cslib.PCP.Raghavendra.ofDiscreteFn_eq,
    Cslib.PCP.Raghavendra.dictatorTest_eq,
    Cslib.PCP.Raghavendra.isConstraintQuasirandom_iff,
    Cslib.PCP.Raghavendra.isQuasirandom_iff,
    Cslib.PCP.Raghavendra.dictatorSoundness_eq,
    Cslib.PCP.Raghavendra.alpha_le_localProbSpace_minAtom,
    Cslib.PCP.Raghavendra.alpha_le_scopeVarProbSpace_minAtom,
    Cslib.PCP.Raghavendra.expect_noiseCubeDist_eq_noiseOp,
    Cslib.PCP.Raghavendra.resampNoiseOp_eq_noiseOp,
    Cslib.PCP.Raghavendra.isQuasirandom_const
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against the 314-page Raghavendra2009Thesis PDF \
    (printed page = PDF page - 18; manual/sources/sdp-raghavendra.md). Pending separate \
    independent source review; not human-reviewed."
  scope := "Formalizes simplex-valued representations ofDiscreteFn (Def. 7.2.3, p. 123), \
    multilinear payoff extensions payoffExt and product multilinearity expect_pi_payoffExt \
    (Sec. 7.2.2, pp. 123-124), the finite-domain dictator test dictatorTest (Def. 7.3.1, \
    pp. 126-127) and its resampling arithmetization dictatorTestConstraint_eq_resamp (Sec. 7.4.1, \
    Eq. (7.7), pp. 131-132; coinciding with ProductSpace.noiseOp via \
    expect_noiseCubeDist_eq_noiseOp and resampNoiseOp_eq_noiseOp), and (beta, tau, eps)-\
    quasirandomness with soundness threshold dictatorSoundness (Defs. 7.3.2-7.3.4, p. 128). \
    Scope distinctions: (1) localProbSpace (Sec. 7.4.1, proof of Lemma 7.4.4, p. 133) and \
    scopeVarProbSpace (Sec. 7.3.1, p. 126) take the smoothness positivity witness pmf_pos and \
    use FiniteProbSpace.minAtom as the actual minimum atom, bounded below by alpha \
    (alpha_le_localProbSpace_minAtom, alpha_le_scopeVarProbSpace_minAtom); (2) dictatorSoundness \
    defines the soundness threshold (Def. 7.3.4) and proves its basic supremum bounds \
    (dictatorTest_le_dictatorSoundness, dictatorSoundness_le_of_forall) only, while the \
    rounding-duality soundness theorem (Theorem 7.5) and Unique Games hardness reduction \
    (Theorem 7.6) remain open. The module also provides a Boolean specialization bridge \
    (boolMeanToSimplex, BooleanSdpEncoding, booleanDictatorCSP, \
    isDictatorVsNoNotables_of_dictatorSoundness) onto Cslib.Logic.PL.CSP.IsDictatorVsNoNotables \
    (background: ODonnell2014, Chapter 7, Definition 7.37)."

register_result "raghavendra-vector-dist-influence-bounds" where
  title := "Coordinatewise vector-valued noise-smoothed influence sum and convexity bounds"
  topic := "probability"
  sources := [
    { paper := Raghavendra2009Thesis,
      theorem := "Lemma 3.0.2 and Proposition 3.0.13 (coordinatewise vector-valued extensions on \
        Delta_D)",
      locator := "Chapter 3, Sections 3.4.3 and 3.4.5, pp. 40-41; Chapter 7, Section 7.5, p. 140" }
  ]
  theorems := [
    Cslib.PCP.Raghavendra.sum_distInfluence_resampNoiseOp_le,
    Cslib.PCP.Raghavendra.distInfluence_expect_le
  ]
  corollaries := [
    Cslib.PCP.Raghavendra.distInfluence_eq_vecInfluence,
    Cslib.PCP.Raghavendra.distInfluence_resampNoiseOp_eq_vecInfluence
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against the 314-page Raghavendra2009Thesis PDF \
    (printed page = PDF page - 18; manual/sources/sdp-raghavendra.md). Pending separate \
    independent source review; not human-reviewed."
  scope := "Coordinatewise vector-valued extensions on simplex-valued functions Delta_D \
    (distInfluence mu l F = sum_{a : D} E_{x_{-l}}[Var_{x_l}[F(x)_a]], matching \
    ProductSpace.vecInfluence via distInfluence_eq_vecInfluence) of the scalar product-space \
    influence bounds in Lemma 3.0.2 and Proposition 3.0.13 (Sec. 3.4.3, pp. 40-41; used \
    coordinatewise in Sec. 7.5, p. 140): for any finite domain D, distribution mu : FinDist R D, \
    and 0 < eps <= 1, sum_distInfluence_resampNoiseOp_le proves sum_l distInfluence mu l \
    (resampNoiseOp mu eps ... F) <= 1 / (2 * eps) for every IsSimplexValued F, and \
    distInfluence_expect_le proves convexity of distInfluence under any finite mixture \
    M : FinDist R kappa without simplex restriction."

register_result "raghavendra-basic-sdp-gap-ratio-and-threshold-curve" where
  title := "Basic SDP worst-case integrality-gap ratio and threshold gap-curve bounds"
  topic := "approximation algorithms"
  sources := [
    { paper := Raghavendra2009Thesis,
      theorem := "GapRatio_Lambda and threshold gap curve inspired by Gap_Lambda(c)",
      locator := "Chapter 5, Section 5.2, p. 79; Chapter 7, Section 7.1, p. 120" }
  ]
  theorems := [
    Cslib.PCP.Raghavendra.gapRatio_le_integralityGap,
    Cslib.PCP.Raghavendra.gapCurve_le_integralOpt,
    Cslib.PCP.Raghavendra.gapRatio_mul_le_gapCurve
  ]
  corollaries := [
    Cslib.PCP.Raghavendra.gapRatio_eq,
    Cslib.PCP.Raghavendra.gapCurve_eq
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against the 314-page Raghavendra2009Thesis PDF \
    (printed page = PDF page - 18; manual/sources/sdp-raghavendra.md). Pending separate \
    independent source review; not human-reviewed."
  scope := "For any nonempty finite domain D, arity k, and payoff family \
    Lambda : Set ((Fin k -> D) -> R), gapRatio Lambda formalizes GapRatio_Lambda (Sec. 7.1, \
    p. 120) as the infimum of I.integralityGap over normalized Lambda-instances \
    (IsNormalizedInstanceOf Lambda I) with 0 < I.sdpValue, while gapCurve Lambda c defines a \
    threshold Basic SDP integrality-gap curve using c <= I.sdpValue rather than the thesis's \
    exact-value condition sdp(I) = c in Gap_Lambda(c) (Sec. 5.2, p. 79; Sec. 7.1, p. 120). \
    Scope distinctions: (1) gapCurve is a threshold variant inspired by Gap_Lambda(c) rather \
    than the exact-value curve; (2) gapCurve_le_integralOpt requires only a uniform lower bound \
    L <= P x on payoffs in Lambda; (3) gapRatio_le_integralityGap and gapRatio_mul_le_gapCurve \
    require nonnegative payoffs (0 <= P x for all P in Lambda and x) so the infimum set is \
    bounded below by 0, and gapRatio_mul_le_gapCurve additionally requires 0 < c and an \
    attaining normalized Lambda-instance with c <= I.sdpValue."
