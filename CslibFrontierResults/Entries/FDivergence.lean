/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.FDivergence

/-!
# Collected results: Csiszár `f`-divergences
-/

register_result "csiszar-f-divergence-properties" where
  title := "Discrete Csiszár f-divergence boundary limits, Gibbs nonnegativity, affine \
    invariance, perspective duality, definiteness, joint convexity, data processing, and \
    pointwise generator monotonicity"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Definition 7.1, Remark 7.1, Remark 7.3, Proposition 7.2(2)–(3), (6), \
        Theorem 7.4 (Data processing), and Theorem 7.5(a)–(c) (Properties of f-divergences)",
      locator := "CUP prepublication PDF (2024-08-16), §7.1 (Definition 7.1, eq. (7.2), \
        Remark 7.1, Remark 7.3, Proposition 7.2(2)–(3), (6), eq. (7.12), pp. 115–118) and §7.2 \
        (Theorem 7.4, Theorem 7.5(a)–(c), p. 120 and fn. 2)" },
    { paper := SasonVerdu2016,
      theorem := "Definition 3, eqs. (33)–(37), Remark 1, Proposition 1, and pointwise generator \
        monotonicity (eq. (84))",
      locator := "arXiv:1508.00335v7, §II-B (Definition 3, eqs. (33)–(37), Remark 1, \
        Proposition 1) and §III (eq. (84))" },
    { paper := Csiszar1967,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.PMF.tendsto_fDivZeroLim,
    Cslib.Probability.PMF.tendsto_fDivRecSlope,
    Cslib.Probability.PMF.stdFDiv_of_disjoint,
    Cslib.Probability.PMF.stdFDiv_nonneg,
    Cslib.Probability.PMF.stdFDiv_add_linear,
    Cslib.Probability.PMF.stdFDiv_perspective,
    Cslib.Probability.PMF.stdFDiv_self,
    Cslib.Probability.PMF.stdFDiv_eq_zero_iff,
    Cslib.Probability.PMF.stdFDiv_bind_mixture_le,
    Cslib.Probability.PMF.stdFDiv_bind_le,
    Cslib.Probability.PMF.stdFDiv_map_le,
    Cslib.Probability.PMF.stdFDiv_mono_gen
  ]
  corollaries := [
    Cslib.Probability.PMF.stdFDiv_eq_sum,
    Cslib.Probability.PMF.stdFDiv_eq_coe_efDiv,
    Cslib.Probability.PMF.stdFDiv_bind_mixture_fin_le
  ]
  scope := "Standard discrete Csiszár f-divergence stdFDiv f p q : EReal over arbitrary discrete \
    distributions PMF X (without Fintype or MeasurableSpace; general-measure Radon–Nikodym \
    integrals are outside scope) for arbitrary convex generators f : ℝ → ℝ on (0, ∞) normalized \
    at f 1 = 0 (IsStdFDivGen f), with no nonnegativity or finite-f(0⁺) restriction. Support \
    boundaries: tendsto_fDivZeroLim certifies lim_{t → 0⁺} (f t : EReal) = fDivZeroLim f in \
    (-∞, +∞], tendsto_fDivRecSlope certifies lim_{t → ∞} (f t / t : EReal) = fDivRecSlope f in \
    (-∞, +∞], and stdFDiv_of_disjoint proves stdFDiv f p q = fDivZeroLim f + fDivRecSlope f on \
    disjoint supports (covering signed generators such as t ↦ t * log t or 1 - t and f(0⁺) = +∞ \
    generators such as reverse KL t - 1 - log t, -log t, reverse χ² (t - 1)² / t, and perspective \
    duals t * f(1 / t)). Nonnegativity, invariance, and duality: stdFDiv is defined directly as \
    positive-part minus negative-part sums of raw signed perspective terms stdFDivTerm f (p x) \
    (q x) (matching the literal finite sum via stdFDiv_eq_sum), so stdFDiv_nonneg proves genuine \
    Gibbs nonnegativity 0 ≤ stdFDiv f p q via supporting-line shifting at 1, alongside affine \
    invariance stdFDiv_add_linear and perspective duality stdFDiv_perspective. Definiteness \
    (stdFDiv_eq_zero_iff) assumes strict convexity at 1 on (0, ∞). Pointwise generator \
    monotonicity (stdFDiv_mono_gen) covers arbitrary signed generators with 0 ≤ c and ∀ t > 0, \
    f t ≤ c * g t (Sason–Verdú §III, eq. (84)), without constructing the sharpness supremum κ̄ of \
    §III-A Theorem 1. The generalized nonnegative engine efDiv / efDiv_ge_ofReal_one separately \
    retains an unnormalized, caller-supplied-recTop interface in ℝ≥0∞ for migrated callers."
