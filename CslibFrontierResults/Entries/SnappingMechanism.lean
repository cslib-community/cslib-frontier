/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.FloatingPointSafety
import CslibFrontier.Privacy.DifferentialPrivacy.SnappingMechanism

/-!
# Collected results: floating-point safety, sensitivity underestimation, and the snapping mechanism
-/

register_result "hdhsh22-floating-point-precision-attack" where
  title := "Floating-point addition granularity and precision-based attack on additive-noise \
    differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := HaneyDesfontainesHartmanShresthaHay2022,
      theorem := "Theorem 2 (floating-point addition granularity) and §2 / Appendix A \
        precision-based attack on additive-noise mechanisms",
      locator := "arXiv:2207.13793v1, §2 (p. 3) and Appendix A (p. 10)" }
  ]
  theorems := [
    Cslib.Privacy.fpAdd_isIntMultiple_half_ulp,
    Cslib.Privacy.not_differentiallyPrivate_fpAddNoise_of_not_intMultiple
  ]
  corollaries := [
    Cslib.Privacy.not_differentiallyPrivate_zero_fpAddNoise
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source audit by \
    tholop-source-floating-point-snapping at commit \
    d5a8a3b3a22f28107c862b606a97870a11bc45ef (meaning hash bc1d4b71adad1c7a; not human review): \
    6/6 SOURCE PASS against HaneyDesfontainesHartmanShresthaHay2022 arXiv:2207.13793v1 \
    (27 Jul 2022, 15 pp., SHA-256 \
    39a3bbff13b1eeddfa17fad04b30a1b8a55e3f074ecd8c43eb5260a47a88ab2c; \
    §2 p. 3 and Appendix A Theorem 2 p. 10), verifying all opened definitions, both registered \
    theorems, pure-DP corollary, standard-3 axioms [propext, Classical.choice, Quot.sound], \
    normal-float scope disclosures, and concrete k = 52 witnesses (δ = 0 and δ = 1/2)."
  scope := "Normal k-bit binary floating-point model augmented with zero (IsBinFloat k), omitting \
    subnormals, signed zeros, ±∞, and NaN (matching Appendix A, p. 10 of arXiv:2207.13793v1) and \
    generalizing IEEE-754 double precision (k = 52) to arbitrary mantissa width k : ℕ and any \
    nearest-float rounding operator IsNearestBinFloat k. fpAdd_isIntMultiple_half_ulp proves that \
    for x in binade [2^e, 2^{e+1}), every nearest-float sum of x + y is an integer multiple of \
    ulp(x) / 2 = 2^{e - k - 1}. not_differentiallyPrivate_fpAddNoise_of_not_intMultiple proves \
    that adding any floating-point noise N supported on IsBinFloat k to a 0/1 query breaks \
    (ε, δ)-DP for every ε : ℝ and every δ < Pr[N ∉ 2^{-(k + 1)} ℤ] (with pure-DP corollary \
    not_differentiallyPrivate_zero_fpAddNoise). Does not formalize the paper's interval-refining \
    sampler (Algorithm 1 / Theorem 1) or quantile-mechanism attacks."

register_result "csvw22-floating-point-sensitivity-underestimation" where
  title := "Floating-point bounded-sum sensitivity underestimation, accuracy-to-sensitivity \
    bounds, and float-to-integer discretization"
  topic := "differential privacy"
  sources := [
    { paper := CasacubertaShoemateVadhanWagaman2022,
      theorem := "§1.6 (nearest-float relative error), Definition 2.25, Lemma 2.27, Definition \
        2.33, Theorem 5.12 & Remark 5.15 (rounding-based sensitivity blow-up), Lemma 6.21, \
        Theorem 6.22(1), Theorem 6.23(1), and Method 6.40 / Theorem 6.42 / Corollaries \
        6.43–6.44 / Theorem 6.47 (reducing floats to integers)",
      locator := "arXiv:2207.10635v2, §§1.6, 2.5.1–2.5.2, 5.4, 6.5, 6.7, pp. 11, 30–32, 43–45, \
        64–66, 76–78" }
  ]
  theorems := [
    Cslib.Privacy.isNormalBinFloat_iff_isIntMultiple,
    Cslib.Privacy.isNormalFloat_iff_isIntMultiple,
    Cslib.Privacy.exists_fpSum_sensitivity_blowup,
    Cslib.Privacy.sensitivity_of_approx,
    Cslib.Privacy.fpSum_sub_sum_le,
    Cslib.Privacy.fpBoundedSum_accuracy_le,
    Cslib.Privacy.fpBoundedSum_sensitivity_le,
    Cslib.Privacy.float2Int_sum_sensitivity_le,
    Cslib.Privacy.differentiallyPrivate_float2IntLaplaceMeasurement,
    Cslib.Privacy.float2Int_sum_error_le,
    Cslib.Privacy.float2IntLaplaceMeasurement_accuracy
  ]
  corollaries := [
    Cslib.Privacy.abs_sub_le_unitRoundoff_mul,
    Cslib.Privacy.isNearestBinFloat_monotone,
    Cslib.Privacy.isBankersRound_midpoint_even,
    Cslib.Privacy.isNearestBinFloat_upper_half,
    Cslib.Privacy.exists_bankersRound,
    Cslib.Privacy.fpIterSum_eq_sum_of_isBinFloat,
    Cslib.Privacy.fpIterSum_sub_sum_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source audit by \
    tholop-source-floating-point-snapping at commit \
    d5a8a3b3a22f28107c862b606a97870a11bc45ef (meaning hash b7538a46e2485f53; not human review): \
    6/6 SOURCE PASS against CasacubertaShoemateVadhanWagaman2022 arXiv:2207.10635v2 \
    (10 Nov 2022, 91 pp., SHA-256 \
    1eefbeac22d671ada6138c3bdcfb9ded489e7a48932f8355253f65bb912e61a4; \
    §1.6 p. 11, §§2.5.1-2.5.2 pp. 30-32, §5.4 pp. 43-45, §6.5 pp. 64-66, §6.7 pp. 76-78), \
    verifying all 11 registered theorems and 7 corollaries, explicit n*(n-1) ≤ 2^(k+1) guard, \
    standard-3 axioms [propext, Classical.choice, Quot.sound], and concrete witnesses."
  scope := "Normal k-bit binary floating-point model (IsNormalBinFloat k, IsNormalFloat k eMin \
    eMax, IsBinFloat k) with nearest-float and ties-to-even banker's rounding (IsNearestBinFloat, \
    IsBankersRound), omitting subnormals and ±∞ saturation (matching the no-overflow normal-float \
    regime of §§2.5.1, 5.4, 6.5). exists_fpSum_sensitivity_blowup proves Theorem 5.12 and Remark \
    5.15 for any 1 < j with 2 j < k + 1, m : ℤ, n = 2^j + 1, and any banker's rounding function, \
    yielding Hamming-adjacent [L, U]-bounded float datasets whose iterative and idealized \
    compensated sums both differ by 2^{j + m - k} = (n - 1) · (U - L). fpSum_sub_sum_le proves \
    the unconditional exact recurrence error ((1 + 2^{-(k + 1)})^{n - 1} - 1) · ∑ |u_i| from the \
    p. 65 proof, while fpBoundedSum_accuracy_le and fpBoundedSum_sensitivity_le (packaged as \
    fpBoundedSumTransformation via approxTransformation) establish the quadratic n^2 / 2^{k + 1} \
    and (U - L) + n^2 / 2^k bounds under the explicit range guard n * (n - 1) ≤ 2 ^ (k + 1) \
    (sufficient hypothesis for the quadratic simplification of the exact recurrence, tight up to a \
    constant factor for that route since (1 + u)^{n - 1} - 1 ≤ n · u already fails once \
    (n - 1)^2 ≳ 2^{k + 2}; the printed unconditional statement is not formalized). \
    float2IntTransformation, float2IntLaplaceMeasurement, float2Int_sum_sensitivity_le, \
    differentiallyPrivate_float2IntLaplaceMeasurement, float2Int_sum_error_le, and \
    float2IntLaplaceMeasurement_accuracy formalize Method 6.40 / Theorem 6.42 / Corollaries \
    6.43–6.44 / Theorem 6.47 over exact discreteLaplace PMF laws, generalizing Method 6.40's \
    shift to arbitrary M : ℝ and enforcing [L, U] via inputDomain rather than re-clamping .eval \
    (matching §1.5), without modeling fixed-width integer overflow or randomized rounding \
    (Theorems 6.48–6.50). Does not cover integer repeated-rounding attacks (§§5.5–5.6), \
    pairwise/Kahan summation (Theorems 6.22–6.23(2–3)), or split summation with random \
    permutation (§6.6)."

register_result "dp-perturbed-grid-snapping-mechanism" where
  title := "Perturbed-grid clamped Laplace snapping mechanism: pure differential privacy under \
    compact-box approximate addition and accuracy tail bound"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.differentiallyPrivate_snappingMechanism,
    Cslib.Privacy.differentiallyPrivate_snappingMechanism_exact,
    Cslib.Privacy.differentiallyPrivate_snappingMechanism_binFloat,
    Cslib.Privacy.snappingMechanism_accuracy
  ]
  corollaries := [
    Cslib.Privacy.snappingIdxPMF_apply,
    Cslib.Privacy.snappingIdxPMF_support_subset,
    Cslib.Privacy.snappingIdxPMF_apply_le,
    Cslib.Privacy.snappingPMF_eq_map,
    Cslib.Privacy.snappingPMF_apply_mul,
    Cslib.Privacy.snappingPMF_support_subset
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point audit by \
    tholop-source-floating-point-snapping at commit \
    47cef556b922c691d9293c16f6570cd65a800503 (meaning hash cde270d52f2bf8bb; not human review): \
    6/6 SOURCE PASS for library-original entry (original := true, sources := []), verifying \
    snappingIdxPMF, snappingPMF, snappingMechanism, snappingMeasurement, all 4 registered \
    theorems and 6 corollaries, exact γ = 0 and k-bit rounded-noise binFloat specializations, \
    standard-3 axioms [propext, Classical.choice, Quot.sound], scope disclosures, and concrete \
    k = 52 existential witness (ε < 1 + 1 / 1000, tail < 1)."
  scope := "Library-original Lean formalization of a perturbed-grid clamped Laplace snapping \
    mechanism over exact continuous laplaceMeasure 0 σ noise plus an arbitrary monotone \
    approximate adder fpAdd satisfying a compact-box error bound |fpAdd w z - (w + z)| ≤ γ < Λ / 2 \
    on |w + z| ≤ (M + 1) Λ. Output values are clamped and snapped onto the finite uniform grid \
    {k Λ | -M ≤ k ≤ M} and packaged as a finite-support PMF ℝ (snappingPMF, snappingMechanism) and \
    an OpenDP pureDPMeasure Measurement (snappingMeasurement). Proves exact pure \
    ((Δ + 2 γ) / σ + log ((Λ + 2 γ) / (Λ - 2 γ)), 0)-DP via affine cell change-of-variables \
    (reducing to Δ / σ at γ = 0 and specializing to k-bit rounded-noise floating-point addition \
    fun w z => roundFP (w + roundFP z) with γ = 2^{-(k + 1)} (3 * M + 3) Λ whenever \
    3 * M + 3 < 2^k), together with the tail bound Pr[|Y - q x| > r + γ + Λ / 2] ≤ exp (-r / σ) \
    for |q x| ≤ M Λ and every r : ℝ. Note that adders factoring through exact real addition w + z \
    already attain (Δ / σ, 0)-DP by post-processing; this theorem addresses non-factoring monotone \
    adders. Differs from classical snapping mechanisms by using exact continuous laplaceMeasure 0 \
    σ pre-rounding noise (rather than floating-point λ ⊗ ln(U*)), arbitrary grid spacing Λ > 0 \
    (rather than 2^⌈log₂ λ⌉), and grid-index clamping to [-M, M] (rather than output re-clamping); \
    does not formalize finite-bit sampling of ln(U) or IEEE-754 hardware Float instructions, and \
    does not claim numbered theorem correspondence to uninspected snapping-mechanism papers."
