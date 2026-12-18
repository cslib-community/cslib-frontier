/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saddle-Point Method and Hayman Admissibility

This module formalizes saddle-point coefficient upper bounds, Cauchy's polar coefficient integral
formula, Hayman admissibility, and Hayman's saddle-point asymptotic theorem, following
`[FlajoletSedgewick2009, Section IV.3 (p. 246) and Chapter VIII (pp. 549–566)]`:

* **Cauchy polar coefficient integral** (`[FlajoletSedgewick2009, Section VIII.3 Eq. (22), p. 554;
  Section VIII.5.1 Eq. (51), p. 565]`): `Cslib.Combinatorics.Analytic.coeff_eq_polar_integral`
  writes `[z^n] f(z)` as `(2π)⁻¹ r⁻ⁿ ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`.
* **Saddle-point upper bounds** (`[FlajoletSedgewick2009, Section IV.3 Proposition IV.1 Eq. (19),
  p. 246; Section VIII.2 Corollary VIII.1 Eq. (10), p. 549]`):
  `Cslib.Combinatorics.Analytic.saddlePoint_bound` and
  `Cslib.Combinatorics.Analytic.saddlePoint_bound_sInf` prove `a n ≤ (f r).re / r ^ n` and the
  infimum bound over `r ∈ (0, R)` for nonnegative-coefficient power series.
* **Hayman auxiliary functions and H-admissibility** (`[FlajoletSedgewick2009, Section VIII.5.1,
  Eq. (47)–(48) and Definition VIII.1, pp. 564–565]`): `Cslib.Combinatorics.Analytic.haymanA`,
  `Cslib.Combinatorics.Analytic.haymanB`, `Cslib.Combinatorics.Analytic.IsHaymanAdmissibleWith`,
  and `Cslib.Combinatorics.Analytic.HaymanAdmissible` formalize the capture (`H1`), locality
  (`H2`), and decay (`H3`) conditions uniformly for finite and infinite radii `0 < ρ ≤ ∞`,
  together with monotonicity (`IsHaymanAdmissibleWith.strictMonoOn_haymanA`) and Gaussian tail
  divergence (`IsHaymanAdmissibleWith.tendsto_cutoff_mul_sqrt_b`).
* **Hayman's Theorem** (`[FlajoletSedgewick2009, Section VIII.5.1, Theorem VIII.4, Eq. (49)–(50),
  pp. 565–566]`): `Cslib.Combinatorics.Analytic.HaymanAdmissible.exists_saddlePoint_seq`
  establishes eventual existence, uniqueness, and convergence `ζ n → ρ⁻` of the saddle-point
  sequence solving `haymanA f (ζ n) = n`, and `Cslib.Combinatorics.Analytic.hayman_isEquivalent`
  proves `p.coeff n ~ f (ζ n) / ((ζ n) ^ n * √(2 * π * haymanB f (ζ n)))` by splitting the Cauchy
  polar integral into the central Gaussian arc `[-θ₀, θ₀]` and negligible tail arcs.

Concrete applications (`Complex.exp` / Stirling's inverse factorial formula and involutions
`exp (z + z ^ 2 / 2)`) live in
`CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePointApplications`.

## Main definitions

* `Cslib.Combinatorics.Analytic.tendstoRadiusFilter`: filter of positive real radii approaching
  `ρ : ℝ≥0∞` from below (`atTop` if `ρ = ⊤`, `𝓝[<] ρ.toReal` otherwise).
* `Cslib.Combinatorics.Analytic.haymanA`: first Hayman auxiliary function `a(r) = r f'(r) / f(r)`.
* `Cslib.Combinatorics.Analytic.haymanB`: second Hayman auxiliary function `b(r) = r a'(r)`.
* `Cslib.Combinatorics.Analytic.IsHaymanAdmissibleWith`: Hayman-admissibility structure relative
  to a subinterval `(R₀, ρ)` and cutoff angle `θ₀`.
* `Cslib.Combinatorics.Analytic.HaymanAdmissible`: existential Hayman-admissibility predicate.

## Main results

* `Cslib.Combinatorics.Analytic.coeff_eq_polar_integral`: polar Cauchy integral formula for
  power series coefficients on `[-π, π]`.
* `Cslib.Combinatorics.Analytic.saddlePoint_bound`: nonnegative-coefficient saddle-point bound
  `a n ≤ (f r).re / r ^ n`.
* `Cslib.Combinatorics.Analytic.saddlePoint_bound_sInf`: infimum form over `r ∈ (0, R)`.
* `Cslib.Combinatorics.Analytic.haymanA_eq_complex`: identification of `haymanA f r` with the
  complex logarithmic derivative `r * deriv f r / f r` when `f` is analytic and real-valued on
  an open real interval.
* `Cslib.Combinatorics.Analytic.haymanB_eq_second_deriv`: second-derivative expansion
  `b(r) = a(r) + r ^ 2 * g''(r) / g(r) - a(r) ^ 2` (`Eq. (48)`).
* `Cslib.Combinatorics.Analytic.IsHaymanAdmissibleWith.strictMonoOn_haymanA`: continuity and
  strict monotonicity of `haymanA f` where `haymanB f > 0`.
* `Cslib.Combinatorics.Analytic.IsHaymanAdmissibleWith.tendsto_cutoff_mul_sqrt_b`: divergence
  `θ₀ r * √(b(r) / 2) → +∞` implied by `H1`, `H2`, and `H3`.
* `Cslib.Combinatorics.Analytic.HaymanAdmissible.exists_saddlePoint_seq`: eventual existence,
  uniqueness, and convergence `ζ n → ρ⁻` of the saddle-point root of `a(ζ) = n`.
* `Cslib.Combinatorics.Analytic.hayman_isEquivalent`: Hayman's saddle-point asymptotic theorem
  (`Theorem VIII.4`).

## References

* `[FlajoletSedgewick2009]`: Section IV.3, Proposition IV.1 Eq. (19) (p. 246); Section VIII.2,
  Corollary VIII.1 Eq. (10) (p. 549); Section VIII.3, Eq. (22) (p. 554); Section VIII.5.1,
  Eq. (47)–(48) (p. 564), Definition VIII.1 & Theorem VIII.4 Eq. (49)–(51) (pp. 565–566).
-/

public section

open Complex Metric Set Filter Asymptotics MeasureTheory
open scoped Topology NNReal ENNReal Real

namespace Cslib.Combinatorics.Analytic

section RadiusFilter

/-- The filter on `ℝ` of real radii `r` approaching `ρ : ℝ≥0∞` from below:
`atTop` when `ρ = ⊤`, and `𝓝[<] ρ.toReal` when `ρ ≠ ⊤`. -/
@[expose]
noncomputable def tendstoRadiusFilter (ρ : ℝ≥0∞) : Filter ℝ :=
  if ρ = ⊤ then atTop else 𝓝[<] ρ.toReal

/-- At infinite radius `ρ = ⊤`, `tendstoRadiusFilter ⊤` is `atTop`. -/
@[simp, scoped grind =]
theorem tendstoRadiusFilter_top : tendstoRadiusFilter ⊤ = atTop := by
  simp [tendstoRadiusFilter]

/-- At finite nonnegative radius `ρ = ENNReal.ofReal R`, `tendstoRadiusFilter ρ` is `𝓝[<] R`. -/
@[simp, scoped grind =]
theorem tendstoRadiusFilter_ofReal {R : ℝ} (hR : 0 ≤ R) :
    tendstoRadiusFilter (ENNReal.ofReal R) = 𝓝[<] R := by
  simp [tendstoRadiusFilter, ENNReal.toReal_ofReal hR]

/-- Characterization of sets in `tendstoRadiusFilter ρ` for `0 < ρ`: a set belongs to
`tendstoRadiusFilter ρ` iff it contains `{r | R₁ < r ∧ ENNReal.ofReal r < ρ}` for some `R₁ > 0`
with `ENNReal.ofReal R₁ < ρ`. -/
theorem mem_tendstoRadiusFilter_iff {ρ : ℝ≥0∞} (hρ : 0 < ρ) {s : Set ℝ} :
    s ∈ tendstoRadiusFilter ρ ↔
      ∃ R₁ : ℝ, 0 < R₁ ∧ ENNReal.ofReal R₁ < ρ ∧
        ∀ r : ℝ, R₁ < r → ENNReal.ofReal r < ρ → r ∈ s := by
  by_cases htop : ρ = ⊤
  · subst htop
    simp only [tendstoRadiusFilter_top, mem_atTop_sets, ENNReal.ofReal_lt_top, true_and]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨max a 1, by positivity,
        fun r hr _ => ha r (le_of_lt ((le_max_left a 1).trans_lt hr))⟩
    · rintro ⟨R₁, _, h⟩
      exact ⟨R₁ + 1, fun r hr => h r (by linarith) trivial⟩
  · have hpos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    simp only [tendstoRadiusFilter, htop, ↓reduceIte, mem_nhdsLT_iff_exists_Ioo_subset]
    constructor
    · rintro ⟨a, ha, hsub⟩
      refine ⟨max a (ρ.toReal / 2), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_, ?_⟩
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
        exact max_lt ha (by linarith)
      · intro r hr1 hrρ
        have hr_lt : r < ρ.toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [le_max_right a (ρ.toReal / 2)]) htop).mp
            hrρ
        exact hsub ⟨(le_max_left _ _).trans_lt hr1, hr_lt⟩
    · rintro ⟨R₁, hR₁, hR₁ρ, h⟩
      have hR₁_lt : R₁ < ρ.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR₁.le htop).mp hR₁ρ
      refine ⟨R₁, hR₁_lt, fun r hr => h r hr.1 ?_⟩
      exact (ENNReal.ofReal_lt_iff_lt_toReal (hR₁.le.trans hr.1.le) htop).mpr hr.2

/-- Eventuality along `tendstoRadiusFilter ρ` for `0 < ρ`. -/
theorem eventually_tendstoRadiusFilter {ρ : ℝ≥0∞} (hρ : 0 < ρ) {P : ℝ → Prop} :
    (∀ᶠ r in tendstoRadiusFilter ρ, P r) ↔
      ∃ R₁ : ℝ, 0 < R₁ ∧ ENNReal.ofReal R₁ < ρ ∧
        ∀ r : ℝ, R₁ < r → ENNReal.ofReal r < ρ → P r :=
  mem_tendstoRadiusFilter_iff hρ

private lemma exists_between_radius {ρ : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R)
    (hRρ : ENNReal.ofReal R < ρ) :
    ∃ r : ℝ, R < r ∧ ENNReal.ofReal r < ρ := by
  by_cases htop : ρ = ⊤
  · exact ⟨R + 1, by linarith, by simp [htop]⟩
  · have hlt : R < ρ.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR htop).mp hRρ
    refine ⟨(R + ρ.toReal) / 2, by linarith, ?_⟩
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop]
    linarith

private lemma eventually_mem_IooRadius {ρ : ℝ≥0∞} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hR₀ρ : ENNReal.ofReal R₀ < ρ) :
    ∀ᶠ r in tendstoRadiusFilter ρ, R₀ < r ∧ ENNReal.ofReal r < ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (by simp) hR₀ρ
  rw [eventually_tendstoRadiusFilter hρ]
  obtain ⟨R₁, hR₀₁, hR₁ρ⟩ := exists_between_radius hR₀ hR₀ρ
  exact ⟨R₁, hR₀.trans_lt hR₀₁, hR₁ρ, fun r hr1 hrρ => ⟨hR₀₁.trans hr1, hrρ⟩⟩

private lemma IooRadius_eq {ρ : ℝ≥0∞} {R₁ : ℝ} (hR₁ : 0 ≤ R₁) :
    {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ} =
      if ρ = ⊤ then Ioi R₁ else Ioo R₁ ρ.toReal := by
  ext r
  split_ifs with htop
  · simp [htop]
  · simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
    intro hr1
    exact ENNReal.ofReal_lt_iff_lt_toReal (hR₁.trans hr1.le) htop

end RadiusFilter

section CauchyAndSaddleBounds

/-- **Cauchy polar coefficient integral formula** (`[FlajoletSedgewick2009, Section VIII.3 Eq. (22),
p. 554; Section VIII.5.1 Eq. (51), p. 565]`): for `f` differentiable on `Metric.ball 0 r` and
continuous on `Metric.closedBall 0 r` (`0 < r`) with formal power series `p` at `0`,
`p.coeff n = (2π)⁻¹ r⁻ⁿ ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`. -/
theorem coeff_eq_polar_integral {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ)⁻¹ ^ n *
        ∫ θ in (-Real.pi)..Real.pi,
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hp_eq : p = cauchyPowerSeries f 0 R :=
    hp.eq_formalMultilinearSeries
      (hf.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < R from hr)).hasFPowerSeriesAt
  have hcoeff : p.coeff n = (2 * Real.pi * I : ℂ)⁻¹ *
      ∮ z in C(0, r), (1 / (z - 0)) ^ n * (z - 0)⁻¹ * f z := by
    have hR_val : (R : ℝ) = r := rfl
    change p n (fun _ => 1) = _
    rw [hp_eq, cauchyPowerSeries_apply f 0 R n 1, hR_val]
    simp [smul_eq_mul, mul_assoc]
  rw [hcoeff, circleIntegral]
  have hsimp : ∀ θ : ℝ,
      deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ - 0)) ^ n * (circleMap 0 r θ - 0)⁻¹ *
        f (circleMap 0 r θ)) =
      I * (r : ℂ)⁻¹ ^ n *
        (f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) := by
    intro θ
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hpow : (Complex.exp ((θ : ℂ) * I))⁻¹ ^ n = Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
      congr 1
      ring
    simp only [circleMap, zero_add, sub_zero, deriv_circleMap, smul_eq_mul, one_div,
      mul_inv, mul_pow, hpow]
    field_simp [hrC, hexp]
  simp_rw [hsimp, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic
      (fun θ : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) (2 * Real.pi) := fun θ => by
    dsimp only
    have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : Complex.exp (-(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
      have h3 : Complex.exp (-(n : ℂ) * (2 * Real.pi * I)) = 1 := by
        rw [show -(n : ℂ) * (2 * Real.pi * I) = -((n : ℂ) * (2 * Real.pi * I)) by ring,
          Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
      rw [show -(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I =
            -(n : ℂ) * (θ : ℂ) * I + -(n : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, h3, mul_one]
    rw [h1, h2]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift, ← mul_assoc]
  congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [Complex.I_ne_zero, h2pi]

/-- **Saddle-point upper bound for nonnegative-coefficient series** (`[FlajoletSedgewick2009,
Section IV.3 Proposition IV.1 Eq. (19), p. 246; Section VIII.2 Corollary VIII.1 Eq. (10),
p. 549]`): if `f` has power series `∑ a_k z^k` with `a_k ≥ 0` on `Metric.eball 0 R`, then for
every `r > 0` with `ENNReal.ofReal r < R` and every `n : ℕ`, `a n ≤ (f r).re / r ^ n`. -/
theorem saddlePoint_bound {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {f : ℂ → ℂ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun k => (a k : ℂ))) 0 R)
    {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < R) (n : ℕ) :
    a n ≤ (f (r : ℂ)).re / r ^ n := by
  have hmem : (r : ℂ) ∈ eball (0 : ℂ) R := by
    rw [mem_eball_zero_iff, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrR
  have hsum : HasSum (fun k => (r : ℂ) ^ k * (a k : ℂ)) (f (r : ℂ)) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hf.hasSum hmem
  have hre : HasSum (fun k => r ^ k * a k) (f (r : ℂ)).re := by
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using Complex.reCLM.hasSum hsum
  rw [le_div_iff₀ (pow_pos hr n), mul_comm, ← hre.tsum_eq]
  exact hre.summable.le_tsum n (fun k _ => mul_nonneg (pow_nonneg hr.le k) (ha k))

/-- **Infimum saddle-point upper bound** (`[FlajoletSedgewick2009, Section IV.3 Proposition IV.1
Eq. (19), p. 246]`): for a nonnegative-coefficient power series representing `f` on
`Metric.eball 0 R`, `a n ≤ inf_{0 < r < R} (f r).re / r ^ n`. -/
theorem saddlePoint_bound_sInf {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {f : ℂ → ℂ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun k => (a k : ℂ))) 0 R)
    (n : ℕ) :
    a n ≤ sInf ((fun r : ℝ => (f (r : ℂ)).re / r ^ n) ''
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}) := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := exists_between_radius le_rfl (by simpa using hf.r_pos)
  refine le_csInf ⟨_, ⟨r₀, ⟨hr₀, hr₀R⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, ⟨hr, hrR⟩, rfl⟩
  exact saddlePoint_bound ha hf hr hrR n

end CauchyAndSaddleBounds

section HaymanDefinitions

/-- First Hayman auxiliary function `a(r) = r * f'(r) / f(r)` along the positive real axis
(`[FlajoletSedgewick2009, Section VIII.5.1, Eq. (47)–(48), p. 564]`). -/
@[expose]
noncomputable def haymanA (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (fun x : ℝ => (f (x : ℂ)).re) r / (f (r : ℂ)).re

/-- Second Hayman auxiliary function `b(r) = r * a'(r)` along the positive real axis
(`[FlajoletSedgewick2009, Section VIII.5.1, Eq. (47)–(48), p. 564]`). -/
@[expose]
noncomputable def haymanB (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (haymanA f) r

private lemma hasDerivAt_re_of_real_on {f : ℂ → ℂ} {s : Set ℝ} (hs : IsOpen s) {r : ℝ}
    (hr : r ∈ s) (hd : DifferentiableAt ℂ f (r : ℂ)) (him : ∀ x ∈ s, (f (x : ℂ)).im = 0) :
    HasDerivAt (fun x : ℝ => (f (x : ℂ)).re) (deriv f (r : ℂ)).re r ∧
      (deriv f (r : ℂ)).im = 0 := by
  have hcomp : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (r : ℂ)) r := by
    simpa using hd.hasDerivAt.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ => (f (x : ℂ)).re) (deriv f (r : ℂ)).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hcomp
  have him_deriv : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) (deriv f (r : ℂ)).im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hcomp
  have hzero : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds hr) him)
  exact ⟨hre, him_deriv.unique hzero⟩

/-- Identification of `haymanA f r` with the complex logarithmic derivative `r * deriv f r / f r`
when `f` is complex-differentiable at `r` and real-valued on an open interval containing `r`
(`[FlajoletSedgewick2009, Section VIII.5.1, Eq. (48), p. 564]`). -/
theorem haymanA_eq_complex {f : ℂ → ℂ} {s : Set ℝ} (hs : IsOpen s) {r : ℝ} (hr : r ∈ s)
    (hd : DifferentiableAt ℂ f (r : ℂ)) (him : ∀ x ∈ s, (f (x : ℂ)).im = 0) :
    (haymanA f r : ℂ) = (r : ℂ) * deriv f (r : ℂ) / f (r : ℂ) := by
  obtain ⟨hre, him_d⟩ := hasDerivAt_re_of_real_on hs hr hd him
  have hf_eq : f (r : ℂ) = ((f (r : ℂ)).re : ℂ) := Complex.ext rfl (him r hr)
  have hd_eq : deriv f (r : ℂ) = ((deriv f (r : ℂ)).re : ℂ) := Complex.ext rfl him_d
  rw [haymanA, hre.deriv, hf_eq, hd_eq]
  push_cast
  rfl

/-- Second-derivative formula `b(r) = a(r) + r ^ 2 * g''(r) / g(r) - a(r) ^ 2` where
`g x = (f x).re` (`[FlajoletSedgewick2009, Section VIII.5.1, Eq. (48), p. 564]`). -/
theorem haymanB_eq_second_deriv {f : ℂ → ℂ} {s : Set ℝ} (hs : IsOpen s) {r : ℝ} (hr : r ∈ s)
    (h2 : ContDiffOn ℝ 2 (fun x : ℝ => (f (x : ℂ)).re) s) (hpos : 0 < (f (r : ℂ)).re) :
    let g : ℝ → ℝ := fun x => (f (x : ℂ)).re
    haymanB f r = haymanA f r + r ^ 2 * deriv (deriv g) r / g r - (haymanA f r) ^ 2 := by
  intro g
  have h1 : DifferentiableAt ℝ g r :=
    (h2.contDiffAt (hs.mem_nhds hr)).differentiableAt (by norm_num)
  have h1' : DifferentiableAt ℝ (deriv g) r := by
    have hcd1 : ContDiffOn ℝ 1 (deriv g) s :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hs (n := 1)).mp h2).2.2
    exact (hcd1.contDiffAt (hs.mem_nhds hr)).differentiableAt one_ne_zero
  have hnum : HasDerivAt (fun x : ℝ => x * deriv g x) (deriv g r + r * deriv (deriv g) r) r := by
    simpa only [one_mul] using (hasDerivAt_id' r).fun_mul h1'.hasDerivAt
  have hA : HasDerivAt (haymanA f)
      (((deriv g r + r * deriv (deriv g) r) * g r - (r * deriv g r) * deriv g r) / (g r) ^ 2) r :=
    hnum.div h1.hasDerivAt hpos.ne'
  rw [haymanB, hA.deriv, haymanA]
  have hne : g r ≠ 0 := hpos.ne'
  change r * (((deriv g r + r * deriv (deriv g) r) * g r - (r * deriv g r) * deriv g r) /
    (g r) ^ 2) = r * deriv g r / g r + r ^ 2 * deriv (deriv g) r / g r - (r * deriv g r / g r) ^ 2
  field_simp [hne]

/-- Hayman-admissibility conditions for `f` on `Metric.eball 0 ρ` relative to a lower endpoint
`R₀` and cutoff angle `θ₀` (`[FlajoletSedgewick2009, Section VIII.5.1, Definition VIII.1,
p. 565]`). -/
structure IsHaymanAdmissibleWith (f : ℂ → ℂ) (ρ : ℝ≥0∞) (R₀ : ℝ) (θ₀ : ℝ → ℝ) : Prop where
  /-- The lower endpoint `R₀` is nonnegative. -/
  R₀_nonneg : 0 ≤ R₀
  /-- The lower endpoint `R₀` is strictly below the radius `ρ`. -/
  R₀_lt : ENNReal.ofReal R₀ < ρ
  /-- `f` is complex-differentiable (equivalently analytic) on `Metric.eball 0 ρ`. -/
  differentiableOn : DifferentiableOn ℂ f (eball 0 ρ)
  /-- `f` is real-valued and strictly positive on `(R₀, ρ)`. -/
  pos_real : ∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → 0 < (f (r : ℂ)).re ∧ (f (r : ℂ)).im = 0
  /-- The cutoff angle satisfies `0 < θ₀ r < π` on `(R₀, ρ)`. -/
  θ₀_mem : ∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → 0 < θ₀ r ∧ θ₀ r < Real.pi
  /-- **H1 (Capture, `a`):** `haymanA f r → +∞` as `r → ρ⁻`. -/
  tendsto_a : Tendsto (haymanA f) (tendstoRadiusFilter ρ) atTop
  /-- **H1 (Capture, `b`):** `haymanB f r → +∞` as `r → ρ⁻`. -/
  tendsto_b : Tendsto (haymanB f) (tendstoRadiusFilter ρ) atTop
  /-- **H2 (Locality):** `f (r * exp (θ * I)) ~ f r * exp (i * θ * a(r) - θ^2 * b(r) / 2)`
  uniformly in `|θ| ≤ θ₀ r` as `r → ρ⁻`. -/
  locality : ∀ ε > 0, ∀ᶠ r in tendstoRadiusFilter ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
    ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) -
      f (r : ℂ) * Complex.exp (((θ * haymanA f r : ℝ) : ℂ) * I -
        ((θ ^ 2 * haymanB f r / 2 : ℝ) : ℂ))‖ ≤
    ε * ((f (r : ℂ)).re * Real.exp (-(θ ^ 2 * haymanB f r / 2)))
  /-- **H3 (Decay):** `f (r * exp (θ * I)) = o(f r / √(b(r)))` uniformly in `θ₀ r ≤ |θ| ≤ π`
  as `r → ρ⁻`. -/
  decay : ∀ ε > 0, ∀ᶠ r in tendstoRadiusFilter ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
    ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤ ε * ((f (r : ℂ)).re / Real.sqrt (haymanB f r))

/-- **Hayman admissibility** (`[FlajoletSedgewick2009, Section VIII.5.1, Definition VIII.1,
p. 565]`): `f` is H-admissible on `Metric.eball 0 ρ` if it satisfies capture, locality, and decay
for some subinterval `(R₀, ρ)` and cutoff angle `θ₀`. -/
@[expose]
def HaymanAdmissible (f : ℂ → ℂ) (ρ : ℝ≥0∞) : Prop :=
  ∃ R₀ θ₀, IsHaymanAdmissibleWith f ρ R₀ θ₀

end HaymanDefinitions

section SaddlePointExistence

/-- Continuity and strict monotonicity of `haymanA f` on `{r | R₁ < r ∧ ENNReal.ofReal r < ρ}`
whenever `haymanB f > 0` there (`[FlajoletSedgewick2009, Section VIII.5.1, p. 564]`). -/
theorem IsHaymanAdmissibleWith.strictMonoOn_haymanA {f : ℂ → ℂ} {ρ : ℝ≥0∞} {R₀ R₁ : ℝ}
    {θ₀ : ℝ → ℝ} (hW : IsHaymanAdmissibleWith f ρ R₀ θ₀) (hR₀₁ : R₀ ≤ R₁) (hR₁_pos : 0 < R₁)
    (hb : ∀ r : ℝ, R₁ < r → ENNReal.ofReal r < ρ → 0 < haymanB f r) :
    ContinuousOn (haymanA f) {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ} ∧
      StrictMonoOn (haymanA f) {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ} := by
  let I : Set ℝ := {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ}
  have hI_eq := IooRadius_eq (ρ := ρ) hR₁_pos.le
  have hI_open : IsOpen I := by
    rw [show I = _ from hI_eq]
    split_ifs <;> [exact isOpen_Ioi; exact isOpen_Ioo]
  have hI_conv : Convex ℝ I := by
    rw [show I = _ from hI_eq]
    split_ifs <;> [exact convex_Ioi R₁; exact convex_Ioo R₁ ρ.toReal]
  have hsub : (fun x : ℝ => (x : ℂ)) '' I ⊆ eball (0 : ℂ) ρ := by
    rintro _ ⟨r, ⟨hr1, hrρ⟩, rfl⟩
    rw [mem_eball_zero_iff, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (hR₁_pos.le.trans hr1.le)]
    exact hrρ
  have hcd_C : ContDiffOn ℂ 2 f (eball 0 ρ) := hW.differentiableOn.contDiffOn isOpen_eball
  have hcd_R : ContDiffOn ℝ 2 (fun x : ℝ => (f (x : ℂ)).re) I :=
    Complex.reCLM.contDiff.contDiffOn.comp
      ((hcd_C.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
        fun x hx => hsub ⟨x, hx, rfl⟩)
      (mapsTo_univ _ _)
  have hcd_d : ContDiffOn ℝ 1 (deriv (fun x : ℝ => (f (x : ℂ)).re)) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hI_open (n := 1)).mp hcd_R).2.2
  have hdiff : DifferentiableOn ℝ (haymanA f) I := fun r hr => by
    have hg := (hcd_R.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)
    have hg' := (hcd_d.contDiffAt (hI_open.mem_nhds hr)).differentiableAt one_ne_zero
    have hpos : (f (r : ℂ)).re ≠ 0 := (hW.pos_real r (hR₀₁.trans_lt hr.1) hr.2).1.ne'
    exact ((differentiableAt_id.mul hg').div hg hpos).differentiableWithinAt
  refine ⟨hdiff.continuousOn, strictMonoOn_of_deriv_pos hI_conv hdiff.continuousOn fun r hr => ?_⟩
  have hrI : r ∈ I := interior_subset hr
  have hbr : 0 < haymanB f r := hb r hrI.1 hrI.2
  have hr_pos : 0 < r := hR₁_pos.trans hrI.1
  rw [haymanB] at hbr
  nlinarith

/-- **Existence, uniqueness, and convergence of the Hayman saddle-point sequence**
(`[FlajoletSedgewick2009, Section VIII.5.1, Theorem VIII.4, Eq. (49), p. 565]`): for any
`HaymanAdmissible f ρ`, there exist `R₁ > 0` with `ENNReal.ofReal R₁ < ρ` and `N : ℕ` such that
for every `n ≥ N` there is a unique `r` with `R₁ < r`, `ENNReal.ofReal r < ρ`, and
`haymanA f r = n`; moreover any sequence `ζ` eventually selecting this root converges along
`tendstoRadiusFilter ρ`. -/
theorem HaymanAdmissible.exists_saddlePoint_seq {f : ℂ → ℂ} {ρ : ℝ≥0∞}
    (hf : HaymanAdmissible f ρ) :
    ∃ (R₁ : ℝ) (N : ℕ), 0 < R₁ ∧ ENNReal.ofReal R₁ < ρ ∧
      (∀ n ≥ N, ∃! r : ℝ, R₁ < r ∧ ENNReal.ofReal r < ρ ∧ haymanA f r = n) ∧
      (∀ ζ : ℕ → ℝ,
        (∀ᶠ n in atTop, R₁ < ζ n ∧ ENNReal.ofReal (ζ n) < ρ ∧ haymanA f (ζ n) = n) →
        Tendsto ζ atTop (tendstoRadiusFilter ρ)) := by
  rcases hf with ⟨R₀, θ₀, hW⟩
  have hρ : 0 < ρ := lt_of_le_of_lt (by simp) hW.R₀_lt
  have hb_pos : ∀ᶠ r in tendstoRadiusFilter ρ,
      (R₀ < r ∧ ENNReal.ofReal r < ρ) ∧ 0 < haymanB f r :=
    (eventually_mem_IooRadius hW.R₀_nonneg hW.R₀_lt).and
      (hW.tendsto_b.eventually (eventually_gt_atTop 0))
  obtain ⟨R₁, hR₁_pos, hR₁ρ, hR₁⟩ := (eventually_tendstoRadiusFilter hρ).mp hb_pos
  have hR₀₁ : R₀ ≤ R₁ := by
    by_contra hlt
    push Not at hlt
    have hrρ : ENNReal.ofReal ((R₁ + R₀) / 2) < ρ :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hW.R₀_lt
    exact (hR₁ ((R₁ + R₀) / 2) (by linarith) hrρ).1.1.not_ge (by linarith)
  obtain ⟨hcont, hstrict⟩ := hW.strictMonoOn_haymanA hR₀₁ hR₁_pos
    fun r hr1 hrρ => (hR₁ r hr1 hrρ).2
  obtain ⟨R₂, hR₁₂, hR₂ρ⟩ := exists_between_radius hR₁_pos.le hR₁ρ
  refine ⟨R₁, Nat.ceil (max 0 (haymanA f R₂)) + 1, hR₁_pos, hR₁ρ, ?_, ?_⟩
  · intro n hn
    have hlt_n : haymanA f R₂ < (n : ℝ) :=
      ((le_max_right 0 _).trans (Nat.le_ceil _)).trans_lt (by
        have hlt : Nat.ceil (max 0 (haymanA f R₂)) < n := Nat.lt_of_succ_le hn
        exact_mod_cast hlt)
    have hgt : ∀ᶠ r in tendstoRadiusFilter ρ, R₂ < r ∧ (n : ℝ) < haymanA f r :=
      ((eventually_mem_IooRadius (hR₁_pos.le.trans hR₁₂.le) hR₂ρ).mono fun _ h => h.1).and
        (hW.tendsto_a.eventually (eventually_gt_atTop (n : ℝ)))
    obtain ⟨R₃, hR₃_pos, hR₃ρ, hR₃⟩ := (eventually_tendstoRadiusFilter hρ).mp hgt
    obtain ⟨R₄, hR₃₄, hR₄ρ⟩ := exists_between_radius hR₃_pos.le hR₃ρ
    obtain ⟨hR₂₄, hn_lt⟩ := hR₃ R₄ hR₃₄ hR₄ρ
    have hsub : Icc R₂ R₄ ⊆ {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ} := fun x hx =>
      ⟨hR₁₂.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hR₄ρ⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hR₂₄.le (hcont.mono hsub) ⟨hlt_n, hn_lt⟩
    have hrI : R₁ < r ∧ ENNReal.ofReal r < ρ := hsub ⟨hr_mem.1.le, hr_mem.2.le⟩
    exact ⟨r, ⟨hrI.1, hrI.2, hr_eq⟩,
      fun y hy => hstrict.injOn ⟨hy.1, hy.2.1⟩ hrI (hy.2.2.trans hr_eq.symm)⟩
  · intro ζ hζ
    rw [tendsto_iff_eventually]
    intro P hP
    obtain ⟨R', _, hR'ρ, hR'⟩ := (eventually_tendstoRadiusFilter hρ).mp hP
    have hR''I : max R' R₂ ∈ {r : ℝ | R₁ < r ∧ ENNReal.ofReal r < ρ} := by
      refine ⟨hR₁₂.trans_le (le_max_right _ _), ?_⟩
      rcases max_cases R' R₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> assumption
    filter_upwards [hζ, eventually_gt_atTop (Nat.ceil (max 0 (haymanA f (max R' R₂))))] with
      n hn hngt
    have hlt_a : haymanA f (max R' R₂) < haymanA f (ζ n) := by
      rw [hn.2.2]
      have hceil : haymanA f (max R' R₂) ≤ (Nat.ceil (max 0 (haymanA f (max R' R₂))) : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      exact hceil.trans_lt (Nat.cast_lt.mpr hngt)
    have hR''_lt : max R' R₂ < ζ n := by
      by_contra hle
      push Not at hle
      exact hlt_a.not_ge (hstrict.monotoneOn ⟨hn.1, hn.2.1⟩ hR''I hle)
    exact hR' (ζ n) ((le_max_left R' R₂).trans_lt hR''_lt) hn.2.1

end SaddlePointExistence

section HaymanTheorem

/-- **Gaussian tail-completion divergence** (`[FlajoletSedgewick2009, Section VIII.5.1, Theorem
VIII.4 Step (iii), p. 566]`): combining capture (`H1`), locality (`H2`), and decay (`H3`) at
`θ = θ₀ r` implies `θ₀ r * √(b(r) / 2) → +∞` as `r → ρ⁻`. -/
theorem IsHaymanAdmissibleWith.tendsto_cutoff_mul_sqrt_b {f : ℂ → ℂ} {ρ : ℝ≥0∞} {R₀ : ℝ}
    {θ₀ : ℝ → ℝ} (hW : IsHaymanAdmissibleWith f ρ R₀ θ₀) :
    Tendsto (fun r : ℝ => θ₀ r * Real.sqrt (haymanB f r / 2))
      (tendstoRadiusFilter ρ) atTop := by
  have hcomb : ∀ᶠ r in tendstoRadiusFilter ρ,
      Real.log (Real.sqrt (haymanB f r) / 2) ≤ (θ₀ r * Real.sqrt (haymanB f r / 2)) ^ 2 := by
    filter_upwards [eventually_mem_IooRadius hW.R₀_nonneg hW.R₀_lt,
      hW.tendsto_b.eventually (eventually_gt_atTop (4 : ℝ)),
      hW.locality (1 / 2) (by positivity), hW.decay 1 one_pos]
      with r ⟨hr0, hrρ⟩ hb hloc hdec'
    obtain ⟨hfr_pos, hfr_im⟩ := hW.pos_real r hr0 hrρ
    obtain ⟨hθ_pos, hθ_lt⟩ := hW.θ₀_mem r hr0 hrρ
    have hnorm_model : ‖f (r : ℂ) * Complex.exp (((θ₀ r * haymanA f r : ℝ) : ℂ) * I -
        ((θ₀ r ^ 2 * haymanB f r / 2 : ℝ) : ℂ))‖ =
        (f (r : ℂ)).re * Real.exp (-(θ₀ r ^ 2 * haymanB f r / 2)) := by
      have hf_norm : ‖f (r : ℂ)‖ = (f (r : ℂ)).re := by
        conv_lhs => rw [show f (r : ℂ) = ((f (r : ℂ)).re : ℂ) from Complex.ext rfl hfr_im]
        rw [Complex.norm_real, Real.norm_of_nonneg hfr_pos.le]
      rw [norm_mul, hf_norm, sub_eq_add_neg, Complex.exp_add, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri := norm_sub_norm_le
      (f (r : ℂ) * Complex.exp (((θ₀ r * haymanA f r : ℝ) : ℂ) * I -
        ((θ₀ r ^ 2 * haymanB f r / 2 : ℝ) : ℂ)))
      (f ((r : ℂ) * Complex.exp ((θ₀ r : ℂ) * I)))
    have hloc0 := hloc (θ₀ r) (by rw [abs_of_pos hθ_pos])
    rw [norm_sub_rev, hnorm_model] at htri
    have hup := hdec' (θ₀ r) (by rw [abs_of_pos hθ_pos]) (by rw [abs_of_pos hθ_pos]; exact hθ_lt.le)
    have h1 : (1 / 2) * Real.exp (-(θ₀ r ^ 2 * haymanB f r / 2)) ≤
        1 / Real.sqrt (haymanB f r) := by
      have h2 : (f (r : ℂ)).re * ((1 / 2) * Real.exp (-(θ₀ r ^ 2 * haymanB f r / 2))) ≤
          (f (r : ℂ)).re * (1 / Real.sqrt (haymanB f r)) := by
        rw [mul_one_div]
        linarith
      exact le_of_mul_le_mul_left h2 hfr_pos
    have hsq_pos : 0 < Real.sqrt (haymanB f r) := Real.sqrt_pos.mpr (by linarith)
    have hexp_pos := Real.exp_pos (θ₀ r ^ 2 * haymanB f r / 2)
    have hmain : Real.sqrt (haymanB f r) / 2 ≤ Real.exp (θ₀ r ^ 2 * haymanB f r / 2) := by
      rw [Real.exp_neg] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hsq_pos.le
      rw [mul_one_div_cancel hsq_pos.ne'] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 hexp_pos.le
      rw [show Real.sqrt (haymanB f r) * (1 / 2 * (Real.exp (θ₀ r ^ 2 * haymanB f r / 2))⁻¹) *
            Real.exp (θ₀ r ^ 2 * haymanB f r / 2) = Real.sqrt (haymanB f r) / 2 by
          field_simp [hexp_pos.ne'], one_mul] at h4
      exact h4
    rw [mul_pow, Real.sq_sqrt (by linarith), show θ₀ r ^ 2 * (haymanB f r / 2) =
      θ₀ r ^ 2 * haymanB f r / 2 by ring]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hmain
  have hlog : Tendsto (fun r => Real.log (Real.sqrt (haymanB f r) / 2))
      (tendstoRadiusFilter ρ) atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.Tendsto.atTop_div_const zero_lt_two (Real.tendsto_sqrt_atTop.comp hW.tendsto_b))
  refine (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ hcomb hlog)).congr' ?_
  filter_upwards [eventually_mem_IooRadius hW.R₀_nonneg hW.R₀_lt] with r ⟨hr0, hrρ⟩
  exact Real.sqrt_sq (mul_nonneg (hW.θ₀_mem r hr0 hrρ).1.le (Real.sqrt_nonneg _))

private lemma gaussian_tail_diff_eq {b θ : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2)) - (∫ t in (-θ)..θ, Real.exp (-(b / 2) * t ^ 2)) =
      (Real.sqrt (b / 2))⁻¹ *
        ((∫ u : ℝ, Real.exp (-u ^ 2)) -
          (∫ u in (-(θ * Real.sqrt (b / 2)))..(θ * Real.sqrt (b / 2)), Real.exp (-u ^ 2))) := by
  have hs : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.mpr (by linarith)
  have hfull : ∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2) =
      (Real.sqrt (b / 2))⁻¹ * ∫ u : ℝ, Real.exp (-u ^ 2) := by
    rw [integral_gaussian (b / 2),
      show (fun u : ℝ => Real.exp (-u ^ 2)) = fun u => Real.exp (-(1 : ℝ) * u ^ 2) by ext u; simp,
      integral_gaussian 1, div_one, Real.sqrt_div Real.pi_nonneg, div_eq_inv_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.exp (-u ^ 2))
    hs.ne' (a := -θ) (b := θ)
  have hfun : (fun x : ℝ => Real.exp (-(Real.sqrt (b / 2) * x) ^ 2)) =
      fun x => Real.exp (-(b / 2) * x ^ 2) :=
    funext fun x => by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring_nf
  rw [hfun, smul_eq_mul, show Real.sqrt (b / 2) * -θ = -(θ * Real.sqrt (b / 2)) by ring,
    show Real.sqrt (b / 2) * θ = θ * Real.sqrt (b / 2) by ring] at hcomp
  rw [hfull, hcomp, ← mul_sub]

private lemma norm_polar_tail_arc_le {f : ℂ → ℂ} {r a b C : ℝ} {n : ℕ}
    (hab : a ≤ b) (hba : b - a ≤ Real.pi)
    (hdec : ∀ t ∈ Ioc a b, ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I))‖ ≤ C) (hC : 0 ≤ C) :
    ‖∫ t in a..b, f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) *
        Complex.exp (-(n : ℂ) * (t : ℂ) * I)‖ ≤ Real.pi * C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := fun t : ℝ =>
      f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I))
    fun t ht => by
      rw [uIoc_of_le hab] at ht
      rw [norm_mul, show -(n : ℂ) * (t : ℂ) * I = ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hdec t ht
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  calc _ ≤ C * (b - a) := h1
    _ ≤ C * Real.pi := mul_le_mul_of_nonneg_left hba hC
    _ = Real.pi * C := mul_comm C Real.pi

private lemma hayman_model_eq {f : ℂ → ℂ} {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (n : ℕ) :
    f (r : ℂ) / ((r : ℂ) ^ n * (Real.sqrt (2 * Real.pi * b) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ)⁻¹ ^ n *
        (f (r : ℂ) * Complex.ofReal (∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2))) := by
  have hreal : (r ^ n * Real.sqrt (2 * Real.pi * b))⁻¹ =
      (2 * Real.pi)⁻¹ * r⁻¹ ^ n * (∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2)) := by
    rw [integral_gaussian (b / 2), show Real.pi / (b / 2) = 2 * Real.pi / b by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), inv_pow]
    field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity, show Real.sqrt b ≠ 0 by positivity,
      show Real.sqrt (2 * Real.pi) ≠ 0 by positivity, pow_ne_zero n hr.ne']
    rw [Real.sq_sqrt (by positivity)]
  have hcast := congrArg (fun x : ℝ => f (r : ℂ) * (x : ℂ)) hreal
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at hcast
  rw [div_eq_mul_inv]
  linear_combination hcast

private lemma hayman_central_err_le {f : ℂ → ℂ} {r θ b ε : ℝ} (hθ : 0 < θ) (hb : 0 < b)
    (hfr : 0 < (f (r : ℂ)).re) (hε : 0 < ε) (n : ℕ) (ha : haymanA f r = n) (hb_eq : haymanB f r = b)
    (hloc : ∀ t : ℝ, |t| ≤ θ →
      ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) -
        f (r : ℂ) * Complex.exp (((t * haymanA f r : ℝ) : ℂ) * I -
          ((t ^ 2 * haymanB f r / 2 : ℝ) : ℂ))‖ ≤
      ε * ((f (r : ℂ)).re * Real.exp (-(t ^ 2 * haymanB f r / 2))))
    (hcont : Continuous fun t : ℝ =>
      f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) -
        f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ)) :
    ‖∫ t in (-θ)..θ,
        (f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) -
          f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ))‖ ≤
      ε * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(b / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hpt : ∀ t ∈ Icc (-θ) θ,
      ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) -
        f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ)‖ ≤
      ε * (f (r : ℂ)).re * Real.exp (-(b / 2) * t ^ 2) := fun t ht => by
    have hexp : Complex.exp (((t * haymanA f r : ℝ) : ℂ) * I -
        ((t ^ 2 * haymanB f r / 2 : ℝ) : ℂ)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) =
        (Real.exp (-(b / 2) * t ^ 2) : ℂ) := by
      rw [← Complex.exp_add, ha, hb_eq, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [show f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) -
          f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ) =
        (f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) -
          f (r : ℂ) * Complex.exp (((t * haymanA f r : ℝ) : ℂ) * I -
            ((t ^ 2 * haymanB f r / 2 : ℝ) : ℂ))) * Complex.exp (-(n : ℂ) * (t : ℂ) * I) by
      rw [sub_mul, mul_assoc (f (r : ℂ)), hexp]]
    rw [norm_mul, show -(n : ℂ) * (t : ℂ) * I = ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa only [hb_eq, show -(t ^ 2 * b / 2) = -(b / 2) * t ^ 2 by ring, mul_assoc] using
      hloc t (abs_le.mpr ht)
  have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -θ) (b := θ)
    (by linarith)).trans (intervalIntegral.integral_mono_on (by linarith)
      (hcont.norm.intervalIntegrable (-θ) θ)
      (hint.const_mul (ε * (f (r : ℂ)).re)).intervalIntegrable hpt)
  rw [intervalIntegral.integral_const_mul] at h1
  have h3 : (∫ t in (-θ)..θ, Real.exp (-(b / 2) * t ^ 2)) ≤ Real.sqrt (2 * Real.pi / b) := by
    rw [← show Real.pi / (b / 2) = 2 * Real.pi / b by ring, ← integral_gaussian (b / 2),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma hayman_step_bound {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ℝ≥0∞}
    {r θ c : ℝ} {n : ℕ}
    (hr : 0 < r) (hrρ : ENNReal.ofReal r < ρ)
    (hd : DifferentiableOn ℂ f (eball 0 ρ)) (hp : HasFPowerSeriesAt f p 0)
    (hfr_pos : 0 < (f (r : ℂ)).re) (hfr_im : (f (r : ℂ)).im = 0)
    (hθ : 0 < θ) (hθπ : θ < Real.pi) (hb : 0 < haymanB f r) (hc : 0 < c)
    (ha : haymanA f r = n)
    (hloc : ∀ t : ℝ, |t| ≤ θ →
      ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) -
        f (r : ℂ) * Complex.exp (((t * haymanA f r : ℝ) : ℂ) * I -
          ((t ^ 2 * haymanB f r / 2 : ℝ) : ℂ))‖ ≤
      (c / 3) * ((f (r : ℂ)).re * Real.exp (-(t ^ 2 * haymanB f r / 2))))
    (hdec : ∀ t : ℝ, θ ≤ |t| → |t| ≤ Real.pi →
      ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * I))‖ ≤
        (c / 3 * Real.sqrt (2 * Real.pi) / (2 * Real.pi)) *
          ((f (r : ℂ)).re / Real.sqrt (haymanB f r)))
    (hgauss : |(∫ u : ℝ, Real.exp (-u ^ 2)) -
        (∫ u in (-(θ * Real.sqrt (haymanB f r / 2)))..(θ * Real.sqrt (haymanB f r / 2)),
          Real.exp (-u ^ 2))| ≤ (c / 3) * Real.sqrt Real.pi) :
    ‖p.coeff n - f (r : ℂ) / ((r : ℂ) ^ n * (Real.sqrt (2 * Real.pi * haymanB f r) : ℂ))‖ ≤
      c * ‖f (r : ℂ) / ((r : ℂ) ^ n * (Real.sqrt (2 * Real.pi * haymanB f r) : ℂ))‖ := by
  set b := haymanB f r
  have hdiff_cl : DiffContOnCl ℂ f (ball 0 r) :=
    ((hd.mono fun z hz => by
      simpa only [mem_eball_zero_iff, ← ofReal_norm] using
        (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hz)).trans_lt hrρ).mono
      closure_ball_subset_closedBall).diffContOnCl
  let g : ℝ → ℂ := fun t =>
    f ((r : ℂ) * Complex.exp ((t : ℂ) * I)) * Complex.exp (-(n : ℂ) * (t : ℂ) * I)
  have hg_cont : Continuous g :=
    (hdiff_cl.continuousOn.comp_continuous (by fun_prop) fun t => by
      rw [closure_ball (0 : ℂ) hr.ne', mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]).mul (by fun_prop)
  set I_L := ∫ t in (-Real.pi)..(-θ), g t
  set I_R := ∫ t in θ..Real.pi, g t
  set I_C := ∫ t in (-θ)..θ, (g t - f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ))
  set I_G := (∫ t : ℝ, Real.exp (-(b / 2) * t ^ 2)) - (∫ t in (-θ)..θ, Real.exp (-(b / 2) * t ^ 2))
  have hdecomp : p.coeff n - f (r : ℂ) / ((r : ℂ) ^ n * (Real.sqrt (2 * Real.pi * b) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ)⁻¹ ^ n * (I_L + I_R + I_C - f (r : ℂ) * Complex.ofReal I_G) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) (-θ))
      (hg_cont.intervalIntegrable (μ := volume) (-θ) θ)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) θ)
      (hg_cont.intervalIntegrable (μ := volume) θ Real.pi)).symm
    have hcen_eq : (∫ t in (-θ)..θ, g t) -
        f (r : ℂ) * Complex.ofReal (∫ t in (-θ)..θ, Real.exp (-(b / 2) * t ^ 2)) = I_C := by
      dsimp only [I_C]
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t : ℝ =>
            f (r : ℂ) * (Real.exp (-(b / 2) * t ^ 2) : ℂ)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [coeff_eq_polar_integral hr hdiff_cl hp n, hayman_model_eq hr hb n, hsplit2, hsplit,
      ← hcen_eq]
    dsimp only [I_G]
    rw [Complex.ofReal_sub]
    ring
  have hf_norm : ‖f (r : ℂ)‖ = (f (r : ℂ)).re := by
    conv_lhs => rw [show f (r : ℂ) = ((f (r : ℂ)).re : ℂ) from Complex.ext rfl hfr_im]
    rw [Complex.norm_real, Real.norm_of_nonneg hfr_pos.le]
  have hleft := norm_polar_tail_arc_le (f := f) (r := r) (n := n) (a := -Real.pi) (b := -θ)
    (by linarith) (by linarith) (fun t ht => hdec t ((by linarith [ht.2] : θ ≤ -t).trans
      (neg_le_abs t)) (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩)) (by positivity)
  have hright := norm_polar_tail_arc_le (f := f) (r := r) (n := n) (a := θ) (b := Real.pi)
    hθπ.le (by linarith) (fun t ht => hdec t (ht.1.le.trans (le_abs_self t))
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) (by positivity)
  have htail_eq : 2 * Real.pi * (c / 3 * Real.sqrt (2 * Real.pi) / (2 * Real.pi) *
      ((f (r : ℂ)).re / Real.sqrt b)) = (c / 3) * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b) := by
    rw [Real.sqrt_div (by positivity)]
    field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
  have hcen : ‖I_C‖ ≤ (c / 3) * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b) :=
    hayman_central_err_le hθ hb hfr_pos (by positivity) n ha rfl hloc (hg_cont.sub (by fun_prop))
  have hgtail : ‖f (r : ℂ) * Complex.ofReal I_G‖ ≤
      (c / 3) * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b) := by
    rw [norm_mul, hf_norm, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [I_G]
    rw [gaussian_tail_diff_eq hb, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    calc _ ≤ (f (r : ℂ)).re * ((Real.sqrt (b / 2))⁻¹ * ((c / 3) * Real.sqrt Real.pi)) := by gcongr
      _ = (c / 3) * (f (r : ℂ)).re * ((Real.sqrt (b / 2))⁻¹ * Real.sqrt Real.pi) := by ring
      _ = (c / 3) * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b) := by
        congr 1
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), inv_div, div_mul_eq_mul_div]
  rw [hdecomp, hayman_model_eq hr hb n]
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, Real.norm_of_nonneg hr.le, hf_norm,
    integral_gaussian (b / 2), show Real.pi / (b / 2) = 2 * Real.pi / b by ring,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (by
    linarith [norm_sub_le (I_L + I_R + I_C) (f (r : ℂ) * Complex.ofReal I_G),
      norm_add_le (I_L + I_R) I_C, norm_add_le I_L I_R] :
      ‖I_L + I_R + I_C - f (r : ℂ) * Complex.ofReal I_G‖ ≤
        c * (f (r : ℂ)).re * Real.sqrt (2 * Real.pi / b)) (by positivity)).trans_eq (by ring)

/-- **Hayman's Saddle-Point Asymptotic Theorem** (`[FlajoletSedgewick2009, Section VIII.5.1,
Theorem VIII.4, Eq. (49)–(50), pp. 565–566]`): if `f` is `HaymanAdmissible` on `Metric.eball 0 ρ`
with formal power series `p` at `0`, and `ζ : ℕ → ℝ` approaches `ρ` from below while eventually
solving the saddle-point equation `haymanA f (ζ n) = n`, then
`p.coeff n ~ f (ζ n) / ((ζ n) ^ n * √(2 * π * haymanB f (ζ n)))` as `n → ∞`. -/
theorem hayman_isEquivalent {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ℝ≥0∞}
    (hf : HaymanAdmissible f ρ) (hp : HasFPowerSeriesAt f p 0)
    {ζ : ℕ → ℝ} (hζ_tendsto : Tendsto ζ atTop (tendstoRadiusFilter ρ))
    (hζ_eq : ∀ᶠ n in atTop, haymanA f (ζ n) = n) :
    (fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ =>
        f (ζ n) / ((ζ n : ℂ) ^ n * (Real.sqrt (2 * Real.pi * haymanB f (ζ n)) : ℂ)) := by
  rcases hf with ⟨R₀, θ₀, hW⟩
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  have hθb : Tendsto (fun n => θ₀ (ζ n) * Real.sqrt (haymanB f (ζ n) / 2)) atTop atTop :=
    hW.tendsto_cutoff_mul_sqrt_b.comp hζ_tendsto
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa only [one_mul, neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hgauss_lim : Tendsto
      (fun n => ∫ u in (-(θ₀ (ζ n) * Real.sqrt (haymanB f (ζ n) / 2)))..
        (θ₀ (ζ n) * Real.sqrt (haymanB f (ζ n) / 2)), Real.exp (-u ^ 2))
      atTop (𝓝 (∫ u : ℝ, Real.exp (-u ^ 2))) :=
    intervalIntegral_tendsto_integral hgauss_int (tendsto_neg_atTop_atBot.comp hθb) hθb
  have hgauss_ev : ∀ᶠ n in atTop,
      |(∫ u : ℝ, Real.exp (-u ^ 2)) -
        (∫ u in (-(θ₀ (ζ n) * Real.sqrt (haymanB f (ζ n) / 2)))..
          (θ₀ (ζ n) * Real.sqrt (haymanB f (ζ n) / 2)), Real.exp (-u ^ 2))| ≤
        (c / 3) * Real.sqrt Real.pi := by
    have h := (Metric.tendsto_atTop.mp hgauss_lim) ((c / 3) * Real.sqrt Real.pi) (by positivity)
    filter_upwards [eventually_ge_atTop h.choose] with n hn
    have hd := h.choose_spec n hn
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd.le
  filter_upwards [hζ_tendsto.eventually (eventually_mem_IooRadius hW.R₀_nonneg hW.R₀_lt),
    hζ_tendsto.eventually (hW.tendsto_b.eventually (eventually_gt_atTop (0 : ℝ))),
    hζ_eq,
    hζ_tendsto.eventually (hW.locality (c / 3) (by positivity)),
    hζ_tendsto.eventually (hW.decay (c / 3 * Real.sqrt (2 * Real.pi) / (2 * Real.pi))
      (by positivity)),
    hgauss_ev] with n ⟨hr0, hrρ⟩ hb ha hloc hdec hgauss
  obtain ⟨hfr_pos, hfr_im⟩ := hW.pos_real (ζ n) hr0 hrρ
  obtain ⟨hθ_pos, hθ_lt⟩ := hW.θ₀_mem (ζ n) hr0 hrρ
  exact hayman_step_bound (hW.R₀_nonneg.trans_lt hr0) hrρ hW.differentiableOn hp
    hfr_pos hfr_im hθ_pos hθ_lt hb hc ha hloc hdec hgauss

/-- Non-admissibility boundary check (`[FlajoletSedgewick2009, Section VIII.5.1, p. 565]`):
`z ↦ exp (z ^ 2)` is not Hayman admissible on `Metric.eball 0 ⊤`, since it attains modulus
`exp (r ^ 2)` at `θ = π` and therefore violates the decay condition `H3`. -/
private example : ¬ HaymanAdmissible (fun z : ℂ => Complex.exp (z ^ 2)) ⊤ := by
  rintro ⟨R₀, θ₀, hW⟩
  have hdec : ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
      ‖Complex.exp (((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2)‖ ≤
        (1 / 2) * ((Complex.exp ((r : ℂ) ^ 2)).re /
          Real.sqrt (haymanB (fun z : ℂ => Complex.exp (z ^ 2)) r)) := by
    simpa only [tendstoRadiusFilter_top] using hW.decay (1 / 2) (by positivity)
  have hb_lim : Tendsto (fun r => Real.sqrt (haymanB (fun z : ℂ => Complex.exp (z ^ 2)) r))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (by simpa only [tendstoRadiusFilter_top] using hW.tendsto_b)
  have hev : ∀ᶠ r : ℝ in atTop,
      R₀ < r ∧ 1 < Real.sqrt (haymanB (fun z : ℂ => Complex.exp (z ^ 2)) r) ∧
        ‖Complex.exp (((r : ℂ) * Complex.exp ((Real.pi : ℂ) * I)) ^ 2)‖ ≤
          (1 / 2) * ((Complex.exp ((r : ℂ) ^ 2)).re /
            Real.sqrt (haymanB (fun z : ℂ => Complex.exp (z ^ 2)) r)) := by
    filter_upwards [eventually_gt_atTop R₀, hb_lim.eventually (eventually_gt_atTop (1 : ℝ)),
      hdec] with r hr hb hdec'
    refine ⟨hr, hb, hdec' Real.pi ?_ (by rw [abs_of_pos Real.pi_pos])⟩
    rw [abs_of_pos Real.pi_pos]
    exact (hW.θ₀_mem r hr ENNReal.ofReal_lt_top).2.le
  obtain ⟨r, _, hb, hineq⟩ := hev.exists
  have hpi : ((r : ℂ) * Complex.exp ((Real.pi : ℂ) * I)) ^ 2 = (r : ℂ) ^ 2 := by
    rw [Complex.exp_pi_mul_I]
    ring
  rw [hpi, show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
    Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (Real.exp_pos _).le] at hineq
  have hdiv : Real.exp (r ^ 2) / Real.sqrt (haymanB (fun z : ℂ => Complex.exp (z ^ 2)) r) <
      Real.exp (r ^ 2) := div_lt_self (Real.exp_pos _) hb
  linarith [Real.exp_pos (r ^ 2)]

end HaymanTheorem

end Cslib.Combinatorics.Analytic
