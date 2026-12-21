/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.SignedHypercontractivity

/-! # Signed-correlation hypercontractivity and average fourth moment -/

register_result "signed-correlation-hypercontractivity" where
  title := "Signed-correlation hypercontractivity, signed small-set expansion, and average \
    fourth moment on the Boolean cube"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := Bonami1970,
      theorem := "Chapitre III, Théorème 3",
      locator := "Ann. Inst. Fourier 20(2) (1970), Chapitre III, Théorème 3, printed pp. 376–380" },
    { paper := ODonnell2014,
      theorem := "Hypercontractivity, (p, 2)-, (2, q)-, (2, 4)-, Weak Two-Function, and \
        Small-Set Expansion Theorems",
      locator := "arXiv:2105.10386v1, Ch. 9, printed pp. 247–248; §9.2, p. 253; §9.4, pp. 260–261; \
        §9.5, p. 264; Exercise 9.17, p. 273" }
  ]
  theorems := [
    Cslib.BitString.lpNorm_two_noiseOp_le_of_abs_le,
    Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two_of_abs_le,
    Cslib.BitString.lpNorm_noiseOp_le_lpNorm_of_abs_le,
    Cslib.BitString.expect_noiseOp_pow_four_le_of_sq_le,
    Cslib.BitString.abs_expect_mul_noiseOp_le_lpNorm_mul_lpNorm,
    Cslib.BitString.abs_noiseStability_le_lpNorm_sq,
    Cslib.BitString.abs_noiseStability_indicator_le,
    Cslib.BitString.expect_expect_noiseOp_pow_four_signVal,
    Cslib.BitString.expect_expect_noiseOp_pow_four_signVal_one_third
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification against Bonami1970 (Ann. Inst. \
    Fourier 20(2), Numdam PDF SHA-256 72cbe01a, Chapitre III, Théorème 3, pp. 376–380) and \
    ODonnell2014 (arXiv:2105.10386v1, SHA-256 624b3357, Ch. 9, pp. 247–248, 253, 260–261, 264, \
    273); not human review."
  scope := "Uniform Boolean cube (ι → Bool) with finite index type ι. Lifts the (p, 2), \
    (2, q), (p, q) (for 1 ≤ p ≤ 2 ≤ q), (2, 4), weak two-function, noise-stability, and indicator \
    small-set expansion hypercontractivity inequalities of Hypercontractivity from 0 ≤ ρ \
    (O'Donnell Ch. 9) to all signed correlations -1 ≤ ρ ≤ 1 via T_{-ρ} f(x) = T_ρ f(¬x), \
    matching the even condition (q - 1) r² ≤ p - 1 of Bonami Chapitre III Théorème 3 in the \
    p ≤ 2 ≤ q regime, accompanied by the sharp failing control \
    noiseStability_neg_exceeds_unsigned_exponent at ρ = -1/3, α = 1/2. Also proves the original \
    elementary closed-form average over all Boolean functions f : (ι → Bool) → Bool of \
    𝔼_x (T_ρ ((-1)^f) x)⁴ = 3 ((1 + ρ²) / 2) ^ (2 n) - 2 ((1 + 6 ρ² + ρ⁴) / 8) ^ n (and its \
    ρ² = 1/3 specialization), which is not a separate theorem from Bonami or O'Donnell. The \
    q = ∞ endpoint, ranges outside 1 ≤ p ≤ 2 ≤ q (such as 1 < p ≤ q < 2 or 2 < p ≤ q), and \
    biased cubes are not covered."
