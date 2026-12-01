/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.Renyi

/-!
# Collected results: Csiszár `f`-divergences and Rényi divergence order monotonicity
-/

register_result "csiszar-f-divergence-properties" where
  title := "Gibbs lower bound, definiteness, joint convexity, data processing, and functional \
    domination upper bound for discrete Csiszár f-divergences"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Definition 7.1, Theorem 7.4 (Data processing), and Theorem 7.5 (Properties of \
        f-divergences)",
      locator := "CUP prepublication PDF (2024-08-16), §7.1 (Definition 7.1, eq. (7.2), \
        Remark 7.1, pp. 115–116) and §7.2 (Theorem 7.4, Theorem 7.5(a)–(c), p. 120)" },
    { paper := SasonVerdu2016,
      theorem := "Definition 3, Proposition 1, and Theorem 1(a) (upper-bound half)",
      locator := "arXiv:1508.00335v7, §II-B (Definition 3, Proposition 1) and §III-A \
        (Theorem 1(a), upper-bound half)" },
    { paper := Csiszar1967,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.PMF.efDiv_ge_ofReal_one,
    Cslib.Probability.PMF.efDiv_eq_zero_iff_of_strictConvexOn,
    Cslib.Probability.PMF.efDiv_bind_mixture_le,
    Cslib.Probability.PMF.efDiv_bind_le,
    Cslib.Probability.PMF.efDiv_map_le,
    Cslib.Probability.PMF.efDiv_mono_gen
  ]
  scope := "Discrete distributions PMF X over arbitrary types X without Fintype or \
    MeasurableSpace, for nonnegative convex generators f : ℝ → ℝ on [0, ∞) with recession slope \
    bound recTop : ℝ≥0∞ (IsFDivGen f recTop; f 1 = 0 is not required for Gibbs, joint convexity, \
    or data processing, and is assumed for definiteness). Covers the discrete-PMF specialization \
    of Polyanskiy–Wu (2025) Theorems 7.4 and 7.5(a)–(c) and Sason–Verdú (2016) Proposition 1, \
    together with the upper-bound half of Sason–Verdú (2016) Theorem 1(a) (D_f ≤ c · D_g from \
    f ≤ c · g and recF ≤ c · recG, without the sharpness supremum Theorem 1(b))."

register_result "van-erven-harremoes-renyi-order-monotonicity" where
  title := "Order monotonicity of discrete Rényi divergence and max-divergence data processing"
  topic := "probability"
  sources := [
    { paper := vanErvenHarremoes2014,
      theorem := "Theorem 3 (Increasing in the Order, monotonicity half), Theorem 6 \
        (countable-space α = ∞ formula), and Theorem 9 (Data Processing Inequality at α = ∞)",
      locator := "arXiv:1206.2459v2, §II-C (Theorem 3, Theorem 6) and §III-A (Theorem 9; cf. \
        §II-B Example 1)" }
  ]
  theorems := [
    Cslib.Probability.PMF.renyiDiv_mono,
    Cslib.Probability.PMF.renyiDiv_le_maxDiv,
    Cslib.Probability.PMF.maxDiv_bind_le,
    Cslib.Probability.PMF.maxDiv_map_le
  ]
  scope := "Discrete distributions PMF X over arbitrary types X without Fintype or \
    MeasurableSpace, for orders 0 < α ≤ β and the α = ∞ endpoint PMF.maxDiv (excluding α = 0). \
    renyiDiv_mono and renyiDiv_le_maxDiv prove the nondecreasing monotonicity half of van \
    Erven–Harremoës (2014) Theorem 3 without the constancy characterization (P = Q(· | A)). \
    renyiDiv 1 is defined directly as efDiv InformationTheory.klFun ⊤ and maxDiv is defined \
    directly as log (⨆ x, p x / q x) (matching the countable-space closed form of Theorem 6), \
    without proving the limit theorems lim_{α → 1} D_α = D_1 (Theorem 5) or \
    lim_{α ↑ ∞} D_α = D_∞ (Theorem 6)."
