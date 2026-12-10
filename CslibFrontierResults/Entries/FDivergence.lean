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
  title := "Discrete Csiszár f-divergence boundary correspondence, vanishing, definiteness, \
    joint convexity, data processing, and pointwise generator monotonicity"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Definition 7.1, Proposition 7.2(2)–(3), Theorem 7.4 (Data processing), and \
        Theorem 7.5 (Properties of f-divergences)",
      locator := "CUP prepublication PDF (2024-08-16), §7.1 (Definition 7.1, eq. (7.2), \
        Remark 7.1, Proposition 7.2(2)–(3), (6), eq. (7.12), pp. 115–118) and §7.2 (Theorem 7.4, \
        Theorem 7.5(a)–(c), p. 120 and fn. 2)" },
    { paper := SasonVerdu2016,
      theorem := "Definition 3, Proposition 1, and pointwise generator monotonicity (eq. (84))",
      locator := "arXiv:1508.00335v7, §II-B (Definition 3, eqs. (33)–(37), Remark 1, \
        Proposition 1) and §III (eq. (84))" },
    { paper := Csiszar1967,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.PMF.tendsto_fDivRecSlope,
    Cslib.Probability.PMF.stdEFDiv_of_disjoint,
    Cslib.Probability.PMF.stdEFDiv_self,
    Cslib.Probability.PMF.stdEFDiv_eq_zero_iff,
    Cslib.Probability.PMF.stdEFDiv_bind_mixture_le,
    Cslib.Probability.PMF.stdEFDiv_bind_le,
    Cslib.Probability.PMF.stdEFDiv_map_le,
    Cslib.Probability.PMF.stdEFDiv_mono_gen
  ]
  scope := "Standard specialization stdEFDiv f p q = efDiv f (fDivRecSlope f) p q for discrete \
    distributions PMF X over arbitrary types X (without Fintype or MeasurableSpace) and standard \
    generators IsStdFDivGen f. Support boundaries: IsStdFDivGen.tendsto_zero enforces \
    f 0 = lim_{t → 0⁺} f t (ruling out upward jumps at 0), tendsto_fDivRecSlope certifies \
    lim_{t → ∞} ENNReal.ofReal (f t / t) = fDivRecSlope f for the singular mass q x = 0 (ruling \
    out loose upper bounds recTop), and stdEFDiv_of_disjoint verifies \
    stdEFDiv f p q = ENNReal.ofReal (f 0) + fDivRecSlope f on disjoint supports. Normalization \
    and nonnegativity: IsStdFDivGen enforces normalization f 1 = 0 and restricts to nonnegative \
    real-valued generators f : ℝ → ℝ on [0, ∞) (matching the nonnegative affine-shifted normal \
    form of Polyanskiy–Wu Proposition 7.2(6) and Sason–Verdú Remark 1); this forces finite f(0) \
    (excluding generators with f(0⁺) = +∞ such as reverse KL or reverse χ²) and makes \
    nonnegativity 0 ≤ stdEFDiv f p q hold by construction in ℝ≥0∞ rather than proving Gibbs' \
    inequality for signed convex generators (the generalized engine efDiv / efDiv_ge_ofReal_one \
    separately retains an unnormalized, caller-supplied-recTop interface for migrated callers). \
    Definiteness: stdEFDiv_eq_zero_iff assumes strict convexity at 1 on (0, ∞) (matching \
    Polyanskiy–Wu Theorem 7.5(a) p. 120 fn. 2 and Sason–Verdú Proposition 1, covering asymmetric \
    one-sided generators such as hockeyStickGen 1 t = max (t - 1) 0 as well as tvGen and \
    globally strictly convex generators). Pointwise generator monotonicity: stdEFDiv_mono_gen \
    derives both boundary inequalities (at 0⁺ and ∞) from 0 ≤ c and ∀ t > 0, f t ≤ c * g t \
    (Sason–Verdú §III, eq. (84)), without constructing the sharpness supremum κ̄ of §III-A \
    Theorem 1."
