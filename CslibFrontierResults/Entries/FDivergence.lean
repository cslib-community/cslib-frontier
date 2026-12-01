/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.FDivergence

/-!
# Collected results: Csiszár `f`-divergences
-/

register_result "csiszar-f-divergence-properties" where
  title := "Gibbs lower bound, definiteness, joint convexity, data processing, and pointwise \
    generator monotonicity for discrete Csiszár f-divergences"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Definition 7.1, Theorem 7.4 (Data processing), and Theorem 7.5 (Properties of \
        f-divergences)",
      locator := "CUP prepublication PDF (2024-08-16), §7.1 (Definition 7.1, eq. (7.2), \
        Remark 7.1, pp. 115–116) and §7.2 (Theorem 7.4, Theorem 7.5(a)–(c), p. 120)" },
    { paper := SasonVerdu2016,
      theorem := "Definition 3, Proposition 1, and pointwise generator monotonicity (eq. (84))",
      locator := "arXiv:1508.00335v7, §II-B (Definition 3, eqs. (34)–(37), Proposition 1) and \
        §III (eq. (84))" },
    { paper := Csiszar1967,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.PMF.efDiv_ge_ofReal_one,
    Cslib.Probability.PMF.efDiv_eq_zero_iff,
    Cslib.Probability.PMF.efDiv_eq_zero_iff_of_strictConvexOn,
    Cslib.Probability.PMF.efDiv_bind_mixture_le,
    Cslib.Probability.PMF.efDiv_bind_le,
    Cslib.Probability.PMF.efDiv_map_le,
    Cslib.Probability.PMF.efDiv_mono_gen
  ]
  scope := "Discrete distributions PMF X over arbitrary types X without Fintype or \
    MeasurableSpace, for nonnegative convex generators f : ℝ → ℝ on [0, ∞) with recession slope \
    bound recTop : ℝ≥0∞ (IsFDivGen f recTop; f 1 = 0 is not required for Gibbs, joint convexity, \
    or data processing, and is assumed for definiteness). Because f : ℝ → ℝ is real-valued on \
    [0, ∞), f(0) is necessarily finite, excluding generators with f(0⁺) = +∞ (such as reverse KL \
    or reverse χ²) admitted by Polyanskiy–Wu Definition 7.1 and Sason–Verdú Definition 3 / eqs. \
    (34)–(37). For definiteness, efDiv_eq_zero_iff requires that nonnegative f vanishes uniquely \
    at 1 (covering tvGen as well as strictly convex generators, though strictly stronger than \
    strict convexity at 1 in Polyanskiy–Wu Theorem 7.5(a) p. 120 fn. 2 and Sason–Verdú \
    Proposition 1 p. 9 — e.g. hockeyStickGen 1 t = max (t - 1) 0 is strictly convex at 1 yet \
    vanishes on [0, 1]), and efDiv_eq_zero_iff_of_strictConvexOn assumes global StrictConvexOn \
    on [0, ∞). efDiv_mono_gen proves pointwise generator monotonicity (Sason–Verdú §III, \
    eq. (84): D_f ≤ c · D_g from f ≤ c · g and recF ≤ c · recG) without constructing the \
    sharpness supremum κ̄ of §III-A Theorem 1."
