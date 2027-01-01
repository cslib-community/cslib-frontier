/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.HypothesisTesting.CanonicalNoise
import CslibFrontier.Probability.HypothesisTesting.Tulap
import CslibFrontier.Privacy.DifferentialPrivacy.CanonicalNoise

/-!
# Collected results: canonical noise distributions and private hypothesis tests
-/

register_result "awan-vadhan-canonical-noise-distributions" where
  title := "Canonical noise distributions: recurrence, universal piecewise-recursive construction, \
    and inverse-transform quantile sampling"
  topic := "probability"
  sources := [
    { paper := AwanVadhan2023,
      theorem := "Definition 3.1, Lemma 3.6, Definition 3.7, Proposition 3.8, Theorem 3.9, \
        Lemmas F.1–F.5, and Proposition F.6",
      locator := "arXiv:2108.04303v4, §§2–3 & App. F, pp. 4–9 & Supp. pp. 5–13" }
  ]
  theorems := [
    Cslib.Probability.IsCND.cdf_eq_one_sub_of_pos,
    Cslib.Probability.IsCND.cdf_eq_apply_one_sub_of_lt_one,
    Cslib.Probability.continuous_cndCDF,
    Cslib.Probability.isCND_cndMeasure,
    Cslib.Probability.map_cdfQuantile_cndCDF
  ]
  corollaries := [
    Cslib.Probability.IsCND.cdf_cdfQuantile_add_one,
    Cslib.Probability.cdf_cndMeasure_eq
  ]
  review := .agentReviewed
  reviewNote := "Checked by tholop-source-24719 (independent non-author separate-context agent \
    6-point primary-source check, not human review; full report posted on \
    https://github.com/cslib-community/cslib-frontier/pull/24719) at commit \
    8b4f4b5f38c5e43516d7ce56eeb8a96fc511013c: SOURCE PASS against Jordan Awan and Salil Vadhan, \
    Canonical Noise Distributions and Private Hypothesis Tests, arXiv:2108.04303v4 (13 Jan 2023; \
    46 pages; SHA-256 73731511a6cef5bbce3de34e9602582adf1c0578c9eb724eb012f651eb2ed2fb; §§2–3 & \
    App. F, printed pp. 4–9 & Supp. pp. 5–13), opening IsNontrivialTradeOff, tradeOffFixedPoint, \
    cdfQuantile, IsCND, cndCDF, cndDensity, and cndMeasure; published Annals of Statistics \
    pagination not inspected."
  scope := "Pure-probability theory of canonical noise distributions (CNDs) for nontrivial \
    symmetric trade-off functions f. Formalizes generalized quantile inverse cdfQuantile on \
    interior levels p ∈ (0, 1) and 0 < F t (Lemmas F.1–F.2), fixed point c ∈ [0, 1/2) and \
    iterate convergence (Lemma F.4), the CND recurrence \
    F(x) = 1 - f(F(x - 1)) and F(x - 1) = f(1 - F(x)) (Lemma 3.6, repairing Lemma F.3's proof \
    gap for non-interval plateaus), the explicit piecewise-recursive CND cndCDF / cndMeasure \
    with concavity/convexity, density, continuity, exact CDF match, and CND optimality \
    (Definition 3.7, Proposition 3.8, Theorem 3.9), and recursive quantile inverse-transform \
    sampling (Proposition F.6)."

register_result "awan-vadhan-gaussian-and-tulap-cnds" where
  title := "Gaussian CND for Gaussian DP and Tulap CND for approximate differential privacy"
  topic := "probability"
  sources := [
    { paper := AwanVadhan2023,
      theorem := "Example 3.4 and Corollary 3.10",
      locator := "arXiv:2108.04303v4, §§3–3.1 & App. F, pp. 8, 10 & Supp. p. 13" }
  ]
  theorems := [
    Cslib.Probability.isCND_gaussianReal,
    Cslib.Probability.tulapCDF_eq_cndCDF,
    Cslib.Probability.isCND_tulap
  ]
  corollaries := [
    Cslib.Probability.tradeOffFixedPoint_approxDPTradeOff,
    Cslib.Probability.isNontrivialTradeOff_approxDPTradeOff
  ]
  review := .agentReviewed
  reviewNote := "Checked by tholop-source-24719 (independent non-author separate-context agent \
    6-point primary-source check, not human review; full report posted on \
    https://github.com/cslib-community/cslib-frontier/pull/24719) at commit \
    8b4f4b5f38c5e43516d7ce56eeb8a96fc511013c: SOURCE PASS against Jordan Awan and Salil Vadhan, \
    Canonical Noise Distributions and Private Hypothesis Tests, arXiv:2108.04303v4 (13 Jan 2023; \
    46 pages; SHA-256 73731511a6cef5bbce3de34e9602582adf1c0578c9eb724eb012f651eb2ed2fb; §§3–3.1 & \
    App. F, printed pp. 8, 10, 19 & Supp. p. 13), opening IsCND, tulapZeroCDF, tulapCDF, \
    tradeOffFixedPoint, cndCDF, and cndMeasure; published Annals of Statistics pagination not \
    inspected."
  scope := "Concrete CND instantiations for Gaussian DP and (ε, δ)-DP: proves that \
    𝒩(0, 1/μ²) is a CND for gaussianTradeOff μ for every μ > 0 (Example 3.4, correcting the \
    printed p. 8 variance typo 1/μ to 1/μ²), computes tradeOffFixedPoint (approxDPTradeOff ε δ) \
    = (1 - δ)/(1 + e^ε), and proves exact pointwise equality between Tulap(0, e^{-ε}, \
    2δe^{-ε}/(1 - e^{-ε} + 2δe^{-ε})) and cndCDF (approxDPTradeOff ε δ) for all ε > 0 and \
    0 ≤ δ ≤ 1, including the pure ε-DP untruncated Tulap limit at δ = 0 (Corollary 3.10)."

register_result "awan-vadhan-private-hypothesis-tests" where
  title := "Canonical noise mechanisms, Laplace non-CND counterexample, free f-DP p-values, and \
    most powerful f-DP binary tests"
  topic := "differential privacy"
  sources := [
    { paper := AwanVadhan2023,
      theorem := "Definition 3.1, Example 3.2 (continuous Laplace), Theorem 3.9, Lemma 4.1, \
        Corollary 4.3 and Theorem 4.5 (interior-valued tests), Lemma 4.7, Theorem 4.8, and \
        Lemma F.9 (finite monotone-likelihood-ratio specialization)",
      locator := "arXiv:2108.04303v4, §§3–4.2 & App. F, pp. 7–14 & Supp. pp. 13–17" }
  ]
  theorems := [
    Cslib.Privacy.fdp_additiveNoiseMechanism_of_isCND,
    Cslib.Privacy.tradeOff_additiveNoiseMechanism_eq_of_dist_eq,
    Cslib.Privacy.fdp_additiveNoiseMechanism_iff_tradeOff_shift_ge,
    Cslib.Privacy.fdp_cndMechanism,
    Cslib.Privacy.not_isCND_laplaceMeasure,
    Cslib.Privacy.isFDPTest_iff,
    Cslib.Privacy.isFDPTest_iff_cdfQuantile,
    Cslib.Privacy.fdp_cndTestStatistic,
    Cslib.Privacy.map_decide_cndTestStatistic,
    Cslib.Privacy.cndPValue_exact_level,
    Cslib.Privacy.cndCompositePValue_valid,
    Cslib.Privacy.cndPValue_power_ge,
    Cslib.Privacy.exists_exchangeable_isFDPTest,
    Cslib.Privacy.exists_ump_fdp_binary_test
  ]
  corollaries := [
    Cslib.Privacy.gaussianMechanism_eq_additiveNoiseMechanism,
    Cslib.Privacy.fdp_laplaceMeasure_shift,
    Cslib.Privacy.sensitivity_countTrue,
    Cslib.Privacy.neymanPearson_mlr_fin
  ]
  review := .agentReviewed
  reviewNote := "Checked by tholop-source-24719 (independent non-author separate-context agent \
    6-point primary-source check, not human review; full report posted on \
    https://github.com/cslib-community/cslib-frontier/pull/24719) at commit \
    8b4f4b5f38c5e43516d7ce56eeb8a96fc511013c: SOURCE PASS against Jordan Awan and Salil Vadhan, \
    Canonical Noise Distributions and Private Hypothesis Tests, arXiv:2108.04303v4 (13 Jan 2023; \
    46 pages; SHA-256 73731511a6cef5bbce3de34e9602582adf1c0578c9eb724eb012f651eb2ed2fb; §§3–4.2 & \
    App. F, printed pp. 7–14 & Supp. pp. 13–17), opening additiveNoiseMechanism, IsFDPTest, \
    cndTestStatistic, cndPValue, cndCompositePValue, IsExchangeable, countTrue, and binSumPMF; \
    published Annals of Statistics pagination not inspected."
  scope := "Differential-privacy and private hypothesis-testing layer for CNDs. Formalizes \
    additive-noise CND mechanisms (Definition 3.1(1) equivalence, f-DP and exact tightness at \
    |q x - q y| = Δ, specialization to cndMeasure and gaussianMechanism), the continuous Laplace \
    non-CND counterexample for every ε > 0 (Example 3.2), the f-DP test characterization \
    φ(x) ≤ 1 - f(φ(y)) (Lemma 4.1), and two results for interior-valued tests φ : D → (0, 1) \
    (the quantile characterization in Corollary 4.3 and the free f-DP statistic and simple and \
    composite p-values in Theorem 4.5, with unconditional power ≥ to cover CNDs with flat spots). \
    Includes the finite monotone-likelihood-ratio specialization of Lemma F.9, exchangeable \
    symmetrization under Hamming adjacency (Lemma 4.7), and existence and optimality of the most \
    powerful level-α f-DP binary test in all three equivalent forms (Theorem 4.8, using the \
    multiplication-form monotone likelihood ratio without positive-density assumptions, repairing \
    Appendix F's z_m < y crossing case, and using minimal threshold m = sInf {t | G t ≤ α} for \
    exact {t | p t ≤ α} = Ici m even when F has flat spots)."
