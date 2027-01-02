/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.ExactGaussianLargeYGamma
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Weighted-`L^p` Periodic Gaussian Bound for Large Variance (`y ≥ 5 / 4`)

Combines alternating-series cosine-moment bounds with `gamma_lower_two_rpow_mul` and Poisson
summation to prove the sharp bound
`∫ θ in [-1/2, 1/2], (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p`
for all `y ≥ 5 / 4`, `0 < p < 1`, and arbitrary shift `ξ ∈ ℝ`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_weighted_lp_le_large_y`: sharp
  weighted-`L^p` bound for all `y ≥ 5 / 4`, `0 < p < 1`, and `ξ ∈ ℝ`.

## References

Original elementary Fourier-analytic proof built on Mathlib's integration and Gamma APIs.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

private lemma intervalIntegrable_trig_abs_rpow {p : ℝ} (hp0 : 0 < p)
    (trig : ℝ → ℝ) (htrig_meas : Measurable trig) (htrig_bd : ∀ x, |trig x| ≤ 1) :
    IntervalIntegrable (fun θ : ℝ => trig θ * |θ| ^ (p - 1)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
  have hpow : IntervalIntegrable (fun θ : ℝ => |θ| ^ (p - 1)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)).mpr
      ((integrableOn_abs_rpow_Icc hp0).mono_set Set.Ioc_subset_Icc_self)
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => trig θ * |θ| ^ (p - 1))
      (volume.restrict (Set.uIoc (-(1 / 2 : ℝ)) (1 / 2))) :=
    (htrig_meas.mul (continuous_abs.measurable.pow_const (p - 1))).aestronglyMeasurable
  refine hpow.mono_fun' hmeas (Filter.Eventually.of_forall fun θ => ?_)
  have hnn : 0 ≤ |θ| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg θ) _
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (htrig_bd θ)

private lemma tendsto_intervalIntegral_nhdsGT_zero {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) b) volume) :
    Tendsto (fun ε : ℝ => ∫ x in ε..b, g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Set.Ioc (0 : ℝ) b, g x)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) b)
  let F : ℝ → ℝ → ℝ := fun ε x => (Set.Ioc ε b).indicator g x
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    filter_upwards with ε
    exact (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖F ε x‖ ≤ ‖g x‖ := by
    filter_upwards with ε
    filter_upwards with x
    dsimp [F]
    by_cases hx : x ∈ Set.Ioc ε b
    · simp [hx]
    · simp [hx]
  have hbound_int : Integrable (fun x => ‖g x‖) μ := hg_int.norm
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ => F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := by
      have hmem : Set.Iio x ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hx0
      exact nhdsWithin_le_nhds hmem
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with ε hε
    have hxmem : x ∈ Set.Ioc ε b := ⟨hε, hx.2⟩
    simp [F, hxmem]
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ)) (F := F) (f := g) (bound := fun x => ‖g x‖)
    hF_meas h_bound hbound_int h_lim
  refine Tendsto.congr' ?_ h
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b := by
    have hmem : Set.Iio b ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hb
    exact nhdsWithin_le_nhds hmem
  filter_upwards [hev_pos, hev_lt] with ε hε0 hεb
  change (∫ x, F ε x ∂μ) = ∫ x in ε..b, g x
  have h1 : ∫ x, F ε x ∂μ = ∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioc ε b).indicator g x := rfl
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) b ∩ Set.Ioc ε b = Set.Ioc ε b := by
    ext x
    constructor
    · intro hx; exact hx.2
    · intro hx; exact ⟨⟨lt_trans hε0 hx.1, hx.2⟩, hx⟩
  rw [hinter, ← intervalIntegral.integral_of_le hεb.le]

private lemma tendsto_sin_mul_rpow_zero {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun ε : ℝ => Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpow : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hp0.ne'] at h
  have h_abs : Tendsto (fun ε : ℝ => |Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards with ε
      exact abs_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := by simpa using hε
      have hεp : 0 ≤ ε ^ (p - 1) := Real.rpow_nonneg hε0.le _
      have hsin : |Real.sin (Real.pi * ε)| ≤ Real.pi * ε := by
        have h := Real.abs_sin_le_abs (x := Real.pi * ε)
        rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hε0.le)] at h
      have hεpow : ε * ε ^ (p - 1) = ε ^ p := by
        calc ε * ε ^ (p - 1) = ε ^ 1 * ε ^ (p - 1) := by rw [Real.rpow_one]
          _ = ε ^ (1 + (p - 1)) := (Real.rpow_add hε0 1 (p - 1)).symm
          _ = ε ^ p := by congr 1; ring
      rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_nonneg hεp]
      calc |Real.sin (Real.pi * ε)| / Real.pi * ε ^ (p - 1)
          ≤ (Real.pi * ε) / Real.pi * ε ^ (p - 1) := by
            apply mul_le_mul_of_nonneg_right _ hεp
            exact div_le_div_of_nonneg_right hsin Real.pi_pos.le
        _ = ε * ε ^ (p - 1) := by field_simp [Real.pi_ne_zero]
        _ = ε ^ p := hεpow
  exact (tendsto_zero_iff_abs_tendsto_zero
    (f := fun ε : ℝ => Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1))).mpr (by
      simpa [Function.comp_def] using h_abs)

private lemma hasDerivAt_sin_pi_div_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa [mul_comm] using (hasDerivAt_id t).const_mul Real.pi
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
      (Real.cos (Real.pi * t) * Real.pi) t := by
    simpa [mul_comm] using hlin.sin
  exact (hsin.div_const Real.pi).congr_deriv (by field_simp [Real.pi_ne_zero])

private lemma intervalIntegrable_cos_pi_mul_rpow {p : ℝ} (hp0 : 0 < p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) volume a b := by
  have hpow := intervalIntegral.intervalIntegrable_rpow'
    (r := p - 1) (a := a) (b := b) (by linarith)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1))
      (volume.restrict (Set.uIoc a b)) :=
    (((by fun_prop : Continuous fun t : ℝ => Real.cos (Real.pi * t)).measurable).mul
      (measurable_id.pow_const (p - 1))).aestronglyMeasurable
  refine hpow.mono_fun' hmeas ?_
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hnn : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg (lt_of_le_of_lt ha ht.1).le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)

private lemma intervalIntegrable_sin_add_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    IntervalIntegrable (fun u : ℝ => Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2))
      volume (0 : ℝ) 1 := by
  have hbound : IntervalIntegrable (fun u : ℝ => Real.pi * u ^ (p - 1)) volume (0 : ℝ) 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul Real.pi
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (((by fun_prop : Continuous fun u : ℝ => Real.sin (Real.pi * u)).measurable).mul
      (((by fun_prop : Continuous fun u : ℝ => u + (k : ℝ)).measurable).pow_const
        (p - 2))).aestronglyMeasurable
  refine hbound.mono_fun' hmeas ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnn : 0 ≤ (u + (k : ℝ)) ^ (p - 2) := Real.rpow_nonneg (by linarith) _
  have hsin : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
    simpa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hu0.le)] using
      Real.abs_sin_le_abs (x := Real.pi * u)
  have hbase_le : (u + (k : ℝ)) ^ (p - 2) ≤ u ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith : p - 2 ≤ 0)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  calc |Real.sin (Real.pi * u)| * (u + (k : ℝ)) ^ (p - 2)
      ≤ (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2) := mul_le_mul_of_nonneg_right hsin hnn
    _ ≤ (Real.pi * u) * u ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hbase_le (mul_nonneg Real.pi_pos.le hu0.le)
    _ = Real.pi * u ^ (p - 1) := by
        rw [mul_assoc, ← Real.rpow_one_add' hu0.le (by linarith : (1 : ℝ) + (p - 2) ≠ 0)]
        congr 2; ring

private lemma cos0_ibp_eps {p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ θ in ε..1, Real.cos (Real.pi * θ) * θ ^ (p - 1) =
      - (Real.sin (Real.pi * ε) / Real.pi) * ε ^ (p - 1) +
        ((1 - p) / Real.pi) *
          ∫ θ in ε..1, Real.sin (Real.pi * θ) * θ ^ (p - 2) := by
  have hderU : ∀ t ∈ Set.uIcc ε 1,
      HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hε1] at ht
    exact (Real.hasDerivAt_rpow_const (x := t) (p := p - 1)
      (Or.inl (lt_of_lt_of_le hε0 ht.1).ne')).congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring])
  have hu' : IntervalIntegrable (fun t : ℝ => (p - 1) * t ^ (p - 2)) volume ε 1 := by
    have hcont : ContinuousOn (fun t : ℝ => (p - 1) * t ^ (p - 2)) (Set.Icc ε 1) := fun t ht =>
      (continuousAt_const.mul (Real.continuousAt_rpow_const t (p - 2)
        (Or.inl (lt_of_lt_of_le hε0 ht.1).ne'))).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hε1
  have hv' : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t)) volume ε 1 :=
    (by fun_prop : Continuous fun t : ℝ =>
      Real.cos (Real.pi * t)).continuousOn.intervalIntegrable_of_Icc hε1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ε) (b := 1)
    hderU (fun t _ => hasDerivAt_sin_pi_div_pi t) hu' hv'
  rw [show Real.sin (Real.pi * 1) / Real.pi = 0 by rw [mul_one, Real.sin_pi]; simp,
    mul_zero, zero_sub] at hibp
  have hu'v : ∫ t in ε..1, ((p - 1) * t ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
      ((p - 1) / Real.pi) * ∫ t in ε..1, Real.sin (Real.pi * t) * t ^ (p - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [intervalIntegral.integral_congr (fun t _ => mul_comm _ _), hibp, hu'v]
  ring

private lemma cos0_integral_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * u) * u ^ (p - 1) =
      ((1 - p) / Real.pi) * ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2) := by
  have hmeas_cos : Measurable (fun θ : ℝ => Real.cos (Real.pi * θ) * θ ^ (p - 1)) :=
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 1))
  have hmeas_sin : Measurable (fun θ : ℝ => Real.sin (Real.pi * θ) * θ ^ (p - 2)) :=
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 2))
  have hint_cos : IntegrableOn (fun θ : ℝ => Real.cos (Real.pi * θ) * θ ^ (p - 1))
      (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_cos_pi_mul_rpow hp0 le_rfl (by norm_num))
  have hint_sin : IntegrableOn (fun θ : ℝ => Real.sin (Real.pi * θ) * θ ^ (p - 2))
      (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (by simpa using intervalIntegrable_sin_add_rpow hp0 hp1 0)
  have hL := tendsto_intervalIntegral_nhdsGT_zero (b := 1) (by norm_num) hmeas_cos hint_cos
  have hS := tendsto_intervalIntegral_nhdsGT_zero (b := 1) (by norm_num) hmeas_sin hint_sin
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hL hS
  have hBneg : Tendsto (fun ε : ℝ => - (Real.sin (Real.pi * ε) / Real.pi) * ε ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hneg : Tendsto (fun ε : ℝ => -(Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_sin_mul_rpow_zero hp0).neg
    exact hneg.congr fun ε => by ring
  have hR := hBneg.add (hS.const_mul ((1 - p) / Real.pi))
  have hlt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hEqLim : Tendsto (fun ε : ℝ => ∫ θ in ε..1, Real.cos (Real.pi * θ) * θ ^ (p - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (0 + ((1 - p) / Real.pi) * ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2))) :=
    hR.congr' (by
      filter_upwards [self_mem_nhdsWithin, hlt1] with ε hε0 hε1
      exact (cos0_ibp_eps hε0 hε1.le).symm)
  simpa using tendsto_nhds_unique hL hEqLim

private def altC (p : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2)

private def altL (p : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * u) * (u + (k : ℝ)) ^ (p - 1)

private lemma altC_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 ≤ altC p k := by
  unfold altC
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro u hu
  have hsin : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hu.1)
      (by nlinarith [Real.pi_pos, hu.2])
  have hbase : 0 ≤ (u + (k : ℝ)) ^ (p - 2) :=
    Real.rpow_nonneg (by
      have hu0 : 0 ≤ u := hu.1
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith) _
  exact mul_nonneg hsin hbase

private lemma altC_antitone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Antitone (altC p) := by
  intro i j hij
  have hint : ∀ k : ℕ, IntegrableOn
      (fun u : ℝ => Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2))
      (Set.Ioc (0 : ℝ) 1) volume := fun k =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_sin_add_rpow hp0 hp1 k)
  unfold altC
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_mono_ae (hint j) (hint i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hsin : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1.le)
      (by nlinarith [Real.pi_pos, hu.2])
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hle : (u + (j : ℝ)) ^ (p - 2) ≤ (u + (i : ℝ)) ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) i]) (by linarith)
      (by linarith : p - 2 ≤ 0)
  exact mul_le_mul_of_nonneg_left hle hsin

private lemma altC_zero_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    altC p 0 ≤ Real.pi / p := by
  have hIntL' : IntervalIntegrable
      (fun u : ℝ => Real.sin (Real.pi * u) * u ^ (p - 2)) volume (0 : ℝ) 1 := by
    simpa using intervalIntegrable_sin_add_rpow hp0 hp1 0
  have hIntR : IntervalIntegrable (fun u : ℝ => Real.pi * u ^ (p - 1)) volume (0 : ℝ) 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul Real.pi
  have hmono : (∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2)) ≤
      ∫ u in (0 : ℝ)..1, Real.pi * u ^ (p - 1) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hIntL' hIntR ?_
    intro u hu
    have hsin_le : Real.sin (Real.pi * u) ≤ Real.pi * u := by
      have h := Real.sin_le (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu.1)
      exact h
    have hbase_nn : 0 ≤ u ^ (p - 2) := Real.rpow_nonneg hu.1 _
    have hcalc : u * u ^ (p - 2) = u ^ (p - 1) := by
      by_cases hu0 : u = 0
      · subst u
        rw [Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero,
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        calc u * u ^ (p - 2) = u ^ 1 * u ^ (p - 2) := by rw [Real.rpow_one]
          _ = u ^ (1 + (p - 2)) := (Real.rpow_add hupos 1 (p - 2)).symm
          _ = u ^ (p - 1) := by congr 1; ring
    calc Real.sin (Real.pi * u) * u ^ (p - 2)
        ≤ (Real.pi * u) * u ^ (p - 2) := mul_le_mul_of_nonneg_right hsin_le hbase_nn
      _ = Real.pi * (u * u ^ (p - 2)) := by ring
      _ = Real.pi * u ^ (p - 1) := by rw [hcalc]
  have hEval : ∫ u in (0 : ℝ)..1, Real.pi * u ^ (p - 1) = Real.pi / p := by
    rw [intervalIntegral.integral_const_mul]
    have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := p - 1) (Or.inl (by linarith : -1 < p - 1))
    rw [show p - 1 + 1 = p by ring, Real.one_rpow, Real.zero_rpow hp0.ne', sub_zero] at h
    rw [h]
    field_simp [hp0.ne']
  unfold altC
  simp only [Nat.cast_zero, add_zero]
  linarith

private lemma alternating_sum_bounds {a : ℕ → ℝ}
    (hanonneg : ∀ k, 0 ≤ a k) (haanti : Antitone a) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  let S (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k
  have hpair : ∀ m : ℕ, 0 ≤ S (2 * m) ∧ S (2 * m) ≤ a 0 - a (2 * m) ∧
      0 ≤ S (2 * m + 1) ∧ S (2 * m + 1) ≤ a 0 := by
    intro m
    induction m with
    | zero => simp [S, hanonneg 0]
    | succ m ih =>
      have h2 : S (2 * m + 2) = S (2 * m) + (a (2 * m) - a (2 * m + 1)) := by
        simp only [S, Finset.sum_range_succ, pow_succ, Even.neg_one_pow (even_two_mul m)]
        ring
      have h3 : S (2 * m + 3) = S (2 * m + 2) + a (2 * m + 2) := by
        simp only [S, Finset.sum_range_succ,
          Even.neg_one_pow (⟨m + 1, by omega⟩ : Even (2 * m + 2)), one_mul]
      have h1 := haanti (by omega : 2 * m ≤ 2 * m + 1)
      have h2' := haanti (by omega : 2 * m + 1 ≤ 2 * m + 2)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring]
      exact ⟨by linarith, by linarith, by linarith [hanonneg (2 * m + 2)], by linarith⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact ⟨(hpair m).1, by linarith [(hpair m).2.1, hanonneg (2 * m)]⟩
  · exact ⟨(hpair m).2.2.1, (hpair m).2.2.2⟩

private lemma cos_shift_unit {p : ℝ} (k : ℕ) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) =
      (-1 : ℝ) ^ k * altL p k := by
  unfold altL
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1))
    (a := (0 : ℝ)) (b := 1) (d := (k : ℝ))
  rw [zero_add, add_comm (1 : ℝ) (k : ℝ),
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hshift
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by
    rw [show Real.pi * (u + (k : ℝ)) = Real.pi * u + (k : ℝ) * Real.pi by ring,
      Real.cos_add_nat_mul_pi]; ring

private lemma altL_eq_altC_of_pos {p : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    altL p k = ((1 - p) / Real.pi) * altC p k := by
  unfold altL altC
  have hbase_pos : ∀ t : ℝ, 0 ≤ t → 0 < t + (k : ℝ) := fun t ht => by cast_linarith [hk, ht]
  have hderU : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s + (k : ℝ)) ^ (p - 1)) ((p - 1) * (t + (k : ℝ)) ^ (p - 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hlin : HasDerivAt (fun s : ℝ => s + (k : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).add_const (k : ℝ)
    exact (hlin.rpow_const (p := p - 1) (Or.inl (hbase_pos t ht.1).ne')).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hu' : IntervalIntegrable (fun t : ℝ => (p - 1) * (t + (k : ℝ)) ^ (p - 2))
      volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn (fun t : ℝ => (p - 1) * (t + (k : ℝ)) ^ (p - 2)) (Set.Icc 0 1) :=
      fun t ht => (continuousAt_const.mul (ContinuousAt.comp
        (g := fun s : ℝ => s ^ (p - 2)) (f := fun s : ℝ => s + (k : ℝ))
        (Real.continuousAt_rpow_const (t + (k : ℝ)) (p - 2) (Or.inl (hbase_pos t ht.1).ne'))
        (by fun_prop))).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hv' : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t)) volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous fun t : ℝ =>
      Real.cos (Real.pi * t)).continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    hderU (fun t _ => hasDerivAt_sin_pi_div_pi t) hu' hv'
  rw [show Real.sin (Real.pi * 1) / Real.pi = 0 by rw [mul_one, Real.sin_pi]; simp,
    show Real.sin (Real.pi * 0) / Real.pi = 0 by simp] at hibp
  simp only [mul_zero, sub_zero, zero_sub] at hibp
  have hu'v : ∫ t in (0 : ℝ)..1,
        ((p - 1) * (t + (k : ℝ)) ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
      ((p - 1) / Real.pi) *
        ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * (t + (k : ℝ)) ^ (p - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [intervalIntegral.integral_congr (fun t _ => mul_comm _ _), hibp, hu'v]
  ring

private lemma altL_zero_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    altL p 0 = ((1 - p) / Real.pi) * altC p 0 := by
  simpa [altL, altC] using cos0_integral_eq hp0 hp1

private lemma cos_integral_scaling {p : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) =
      (2 * (n : ℝ)) ^ (-p) *
        ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) := by
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ := 2 * (n : ℝ)
  have hcpos : 0 < c := by positivity
  have h := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => Real.cos (Real.pi * t) * (t / c) ^ (p - 1)) (a := (0 : ℝ)) (b := 1 / 2)
    hcpos.ne'
  rw [mul_zero, show c * (1 / 2) = (n : ℝ) by dsimp [c]; ring, smul_eq_mul] at h
  have hL : ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) =
      ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * (c * θ)) * (c * θ / c) ^ (p - 1) :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [mul_div_cancel_left₀ θ hcpos.ne', show Real.pi * (c * θ) = 2 * Real.pi * (n : ℝ) * θ by
        dsimp [c]; ring]
  have hR : ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * (t / c) ^ (p - 1) =
      c ^ (1 - p) * ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hNpos.le fun t ht => by
      rw [Real.div_rpow ht.1.le hcpos.le, div_eq_mul_inv, ← Real.rpow_neg hcpos.le,
        show -(p - 1) = 1 - p by ring]
      ring
  rw [hL, h, hR, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hcpos,
    show (-1 : ℝ) + (1 - p) = -p by ring]

private lemma scaled_cos_integral_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) ∧
      ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) ≤
        (1 - p) / (p * (2 * (n : ℝ)) ^ p) := by
  have hNpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let K : ℝ := ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)
  let S : ℝ := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * altC p k
  have hIntEach : ∀ k < n, IntervalIntegrable
      (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by cast_linarith
    exact intervalIntegrable_cos_pi_mul_rpow hp0 hk0 hkle
  have hKsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ))
    (f := fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) (n := n) hIntEach
  have hKsplit' : (∑ k ∈ Finset.range n,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) = K := by
    dsimp [K]
    simpa using hKsplit
  have hK_eq_S : K = ((1 - p) / Real.pi) * S := by
    rw [← hKsplit']
    calc ∑ k ∈ Finset.range n,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)
        = ∑ k ∈ Finset.range n, ((1 - p) / Real.pi) * ((-1 : ℝ) ^ k * altC p k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hIk := cos_shift_unit (p := p) k
          rw [hIk]
          by_cases hk0 : k = 0
          · subst k
            rw [altL_zero_eq hp0 hp1]
            ring
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            rw [altL_eq_altC_of_pos hk1]
            ring
      _ = ((1 - p) / Real.pi) * S := by
          rw [← Finset.mul_sum]
  have hS_bounds := alternating_sum_bounds (a := altC p)
    (altC_nonneg hp0 hp1) (altC_antitone hp0 hp1) n
  have hC0 := altC_zero_bound hp0 hp1
  have hS_nonneg : 0 ≤ S := hS_bounds.1
  have hS_le : S ≤ Real.pi / p := le_trans hS_bounds.2 hC0
  have hcoef_nonneg : 0 ≤ (1 - p) / Real.pi :=
    div_nonneg (by linarith) Real.pi_pos.le
  have hK_nonneg : 0 ≤ K := by
    rw [hK_eq_S]
    exact mul_nonneg hcoef_nonneg hS_nonneg
  have hK_le : K ≤ (1 - p) / p := by
    rw [hK_eq_S]
    calc ((1 - p) / Real.pi) * S ≤ ((1 - p) / Real.pi) * (Real.pi / p) :=
          mul_le_mul_of_nonneg_left hS_le hcoef_nonneg
      _ = (1 - p) / p := by
          field_simp [Real.pi_ne_zero, hp0.ne']
  have hscale := cos_integral_scaling (p := p) hn
  have hcpos : 0 < 2 * (n : ℝ) := by positivity
  have hcpow_nonneg : 0 ≤ (2 * (n : ℝ)) ^ (-p) :=
    Real.rpow_nonneg hcpos.le _
  constructor
  · rw [hscale]
    exact mul_nonneg hcpow_nonneg hK_nonneg
  · rw [hscale]
    calc (2 * (n : ℝ)) ^ (-p) * K
        ≤ (2 * (n : ℝ)) ^ (-p) * ((1 - p) / p) :=
          mul_le_mul_of_nonneg_left hK_le hcpow_nonneg
      _ = (1 - p) / (p * (2 * (n : ℝ)) ^ p) := by
          have h2p : 0 < (2 * (n : ℝ)) ^ p := Real.rpow_pos_of_pos hcpos p
          rw [Real.rpow_neg hcpos.le p]
          field_simp [hp0.ne', h2p.ne']

private lemma two_mul_two_mul_rpow_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℝ} (hN : 1 ≤ N) :
    2 * ((1 - p) / (p * (2 * N) ^ p)) ≤ (1 - p) * (2 : ℝ) ^ (1 - p) / p := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have h2Np : (2 * N) ^ p = (2 : ℝ) ^ p * N ^ p :=
    Real.mul_rpow (by norm_num) hNpos.le
  have h2pow : (2 : ℝ) ^ (1 - p) = 2 * ((2 : ℝ) ^ p)⁻¹ := by
    rw [show (1 : ℝ) - p = 1 + (-p) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hNp_pos : 0 < N ^ p := Real.rpow_pos_of_pos hNpos p
  have hNp1 : (1 : ℝ) ≤ N ^ p := one_le_rpow hN hp0.le
  have hleft : 2 * ((1 - p) / (p * (2 * N) ^ p)) =
      (1 - p) * (2 * ((2 : ℝ) ^ p)⁻¹) / (p * N ^ p) := by
    rw [h2Np]
    field_simp [hp0.ne', h2p_pos.ne', hNp_pos.ne']
  rw [hleft, ← h2pow]
  have hcoef_nonneg : 0 ≤ (1 - p) * (2 : ℝ) ^ (1 - p) := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have hden : p ≤ p * N ^ p := by
    simpa using mul_le_mul_of_nonneg_left hNp1 hp0.le
  rw [div_le_div_iff₀ (mul_pos hp0 hNp_pos) hp0]
  exact mul_le_mul_of_nonneg_left hden hcoef_nonneg

/-- Quantitative upper bound on the weighted cosine moment
`∫ θ in [-1 / 2, 1 / 2], cos (2 * π * n * (θ - ξ)) * |θ| ^ (p - 1)`. -/
private lemma integral_cos_rpow_abs_sub_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Real.cos (2 * Real.pi * (n : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) ≤
      (1 - p) * (2 : ℝ) ^ (1 - p) / p := by
  let gE : ℝ → ℝ := fun θ => Real.cos (2 * Real.pi * (n : ℝ) * θ) * |θ| ^ (p - 1)
  let gO : ℝ → ℝ := fun θ => Real.sin (2 * Real.pi * (n : ℝ) * θ) * |θ| ^ (p - 1)
  have hIntE : IntervalIntegrable gE volume (-(1 / 2 : ℝ)) (1 / 2) :=
    intervalIntegrable_trig_abs_rpow hp0 _ (by fun_prop) fun _ => Real.abs_cos_le_one _
  have hIntO : IntervalIntegrable gO volume (-(1 / 2 : ℝ)) (1 / 2) :=
    intervalIntegrable_trig_abs_rpow hp0 _ (by fun_prop) fun _ => Real.abs_sin_le_one _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have hcos_sub : ∀ θ : ℝ,
      Real.cos (2 * Real.pi * (n : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) =
        Real.cos (2 * Real.pi * (n : ℝ) * ξ) * gE θ +
          Real.sin (2 * Real.pi * (n : ℝ) * ξ) * gO θ := fun θ => by
    rw [show 2 * Real.pi * (n : ℝ) * (θ - ξ) =
        2 * Real.pi * (n : ℝ) * θ - 2 * Real.pi * (n : ℝ) * ξ by ring, Real.cos_sub]
    dsimp [gE, gO]; ring
  rw [intervalIntegral.integral_congr (fun θ _ => hcos_sub θ),
    intervalIntegral.integral_add (hIntE.const_mul _) (hIntO.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hOdd_zero : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), gO θ = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := gO) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    rw [show (fun x : ℝ => gO (-x)) = fun x => -gO x from funext fun x => by
      dsimp [gO]; rw [mul_neg, Real.sin_neg, abs_neg]; ring, intervalIntegral.integral_neg] at hcomp
    linarith
  have hEven_two : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), gE θ =
      2 * ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by
    have hIccE : IntegrableOn gE (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hIntE).congr_set_ae
        MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_Icc_symm_of_even (by norm_num) hIccE
        (fun θ => by dsimp [gE]; rw [mul_neg, Real.cos_neg, abs_neg]),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun θ hθ => by
      dsimp [gE]; rw [abs_of_pos hθ.1]
  rw [hOdd_zero, hEven_two, mul_zero, add_zero]
  have hJ := scaled_cos_integral_bounds (p := p) hp0 hp1 n hn
  have hstep1 : Real.cos (2 * Real.pi * (n : ℝ) * ξ) *
        (2 * ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1)) ≤
      2 * ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) :=
    mul_le_of_le_one_left (by linarith [hJ.1]) (Real.cos_le_one _)
  linarith [hstep1, hJ.2,
    two_mul_two_mul_rpow_bound (p := p) (N := (n : ℝ)) hp0 hp1 (by exact_mod_cast hn)]

/-! ## Large-y periodic Gaussian weighted Lp bound -/

private lemma summable_exp_neg_sq_nat_shift {c : ℝ} (hc : c < 0) :
    Summable (fun k : ℕ => Real.exp (c * ((k : ℝ) + 1) ^ 2)) := by
  have h := (summable_int_iff_summable_nat_and_neg.mp
    (summable_shifted_gaussian (by linarith : 0 < -c) 0)).1.comp_injective Nat.succ_injective
  exact h.congr fun k => by dsimp only [Function.comp_def]; congr 1; push_cast; ring

private lemma summable_coeff {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  have h := summable_exp_neg_sq_nat_shift (c := -Real.pi * y) (by nlinarith [Real.pi_pos, hy])
  simpa [Nat.cast_add, Nat.cast_one] using h.mul_left 2

private lemma pg_cos_series {y : ℝ} (hy : 0 < y) (s : ℝ) :
    periodicGaussian1D y 0 s =
      1 + ∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s) := by
  let F : ℤ → ℝ := fun n =>
    Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * s)
  have hF_even : Function.Even F := fun n => by
    dsimp [F]; push_cast
    rw [neg_sq, show 2 * Real.pi * (-(n : ℝ)) * s = -(2 * Real.pi * (n : ℝ) * s) by ring,
      Real.cos_neg]
  have hshift := summable_exp_neg_sq_nat_shift (c := -Real.pi * y) (by nlinarith [Real.pi_pos, hy])
  have hbound : ∀ k : ℕ, ‖F ((k : ℤ) + 1)‖ ≤
      Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2) := fun k => by
    dsimp [F]; push_cast
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hF_pos : Summable (fun k : ℕ => F ((k : ℤ) + 1)) := Summable.of_norm_bounded hshift hbound
  have hF_neg : Summable (fun k : ℕ => F (-((k : ℤ) + 1))) :=
    Summable.of_norm_bounded hshift fun k => by rw [Real.norm_eq_abs, hF_even]; exact hbound k
  calc periodicGaussian1D y 0 s
      = ∑' n : ℤ, F n := periodicGaussian1D_zero_poisson_cos hy s
    _ = (∑' k : ℕ, F ((k : ℤ) + 1)) + F 0 + (∑' k : ℕ, F (-((k : ℤ) + 1))) :=
        tsum_of_add_one_of_neg_add_one hF_pos hF_neg
    _ = 1 + 2 * ∑' k : ℕ, F ((k : ℤ) + 1) := by
        rw [show F 0 = 1 by simp [F],
          show (∑' k : ℕ, F (-((k : ℤ) + 1))) = ∑' k : ℕ, F ((k : ℤ) + 1) from
            tsum_congr fun k => hF_even ((k : ℤ) + 1)]; ring
    _ = 1 + ∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s) := by
        congr 1; rw [← tsum_mul_left]
        exact tsum_congr fun k => by dsimp [F]; push_cast; ring

private lemma coeff_sum_le_one_twentieth {y : ℝ} (hy : (5 / 4 : ℝ) ≤ y) :
    (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ (1 / 20 : ℝ) := by
  let r : ℝ := Real.exp (-(5 * Real.pi / 4))
  have h5pi : (392 / 100 : ℝ) < 5 * Real.pi / 4 := by nlinarith [Real.pi_gt_d4]
  have h41 : (41 : ℝ) ≤ Real.exp (392 / 100 : ℝ) := by
    have hbase : (13 / 5 : ℝ) ≤ Real.exp (98 / 100 : ℝ) :=
      (by norm_num [Finset.sum_range_succ] :
        (13 / 5 : ℝ) ≤ ∑ i ∈ Finset.range 4, (98 / 100 : ℝ) ^ i / (i.factorial : ℝ)).trans
        (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 5) hbase 4
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢; linarith
  have hr_le : r ≤ (1 / 41 : ℝ) := by
    calc r ≤ Real.exp (-(392 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp (392 / 100 : ℝ) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) h41
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have hgeom : Summable (fun k : ℕ => r ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun k => (pow_succ' r k).symm
  have hterms : ∀ k : ℕ,
      Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ r ^ (k + 1) := fun k => by
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero (k + 1)
    have hpow : Real.exp (-(5 * Real.pi / 4) * ((k + 1 : ℕ) : ℝ)) = r ^ (k + 1) := by
      dsimp [r]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hpiy : 5 * Real.pi / 4 ≤ Real.pi * y := by nlinarith [Real.pi_pos, hy]
    have hprod : (Real.pi * y) * ((k + 1 : ℕ) : ℝ) ≤ (Real.pi * y) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [← hpow]
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
  have hgeom_val : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
    rw [show (fun k : ℕ => r ^ (k + 1)) = fun k => r * r ^ k from funext fun k => pow_succ' r k,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hrfrac : r / (1 - r) ≤ (1 / 40 : ℝ) := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  calc (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2))
      ≤ ∑' k : ℕ, 2 * r ^ (k + 1) :=
        Summable.tsum_le_tsum (fun k => by linarith [hterms k])
          (summable_coeff (by linarith)) (hgeom.mul_left 2)
    _ = 2 * (r / (1 - r)) := by rw [tsum_mul_left, hgeom_val]
    _ ≤ 1 / 20 := by linarith

/-- Dominated-convergence bound on the weighted cosine-series tail
`∫ θ in [-1/2, 1/2], (periodicGaussian1D y ξ θ - 1) * |θ| ^ (p - 1)` for `y ≥ 5 / 4`. -/
private lemma integral_periodicGaussian1D_sub_one_le {y p : ℝ} (hy : (5 / 4 : ℝ) ≤ y)
    (hp0 : 0 < p) (hp1 : p < 1) (ξ : ℝ) :
    (∀ θ : ℝ, |periodicGaussian1D y ξ θ - 1| ≤ (1 / 20 : ℝ)) ∧
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (periodicGaussian1D y ξ θ - 1) * |θ| ^ (p - 1) ≤
      (1 / 20 : ℝ) * ((1 - p) * (2 : ℝ) ^ (1 - p) / p) := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
  let I : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let w : ℝ → ℝ := fun θ => |θ| ^ (p - 1)
  let c : ℕ → ℝ := fun k => 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)
  let A : ℕ → ℝ → ℝ := fun k θ => c k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))
  let F : ℕ → ℝ → ℝ := fun k θ => A k θ * w θ
  have hAbsInt : IntegrableOn w I volume := integrableOn_abs_rpow_Icc hp0
  have hcoeff_summ : Summable c := summable_coeff hy0
  have hseries : ∀ θ : ℝ, periodicGaussian1D y ξ θ - 1 = ∑' k : ℕ, A k θ := fun θ => by
    have h := pg_cos_series hy0 (θ - ξ)
    rw [← periodicGaussian1D_eq_zero_sub] at h
    linarith
  have hA_bound : ∀ k θ, |A k θ| ≤ c k := fun k θ => by
    dsimp [A, c]
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hs_bound : ∀ θ : ℝ, |periodicGaussian1D y ξ θ - 1| ≤ (1 / 20 : ℝ) := fun θ => by
    have hA_summ : Summable (fun k : ℕ => A k θ) :=
      Summable.of_norm_bounded hcoeff_summ fun k => by simpa [Real.norm_eq_abs] using hA_bound k θ
    rw [hseries θ, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hA_summ.norm).trans
      ((Summable.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hA_bound k θ)
        hA_summ.norm hcoeff_summ).trans (coeff_sum_le_one_twentieth hy))
  have hF_bound : ∀ k θ, ‖F k θ‖ ≤ c k * w θ := fun k θ => by
    have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
    simpa only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn] using
      mul_le_mul_of_nonneg_right (hA_bound k θ) hw_nn
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict I) := fun k =>
    (hAbsInt.const_mul (c k)).mono'
      (((measurable_const.mul (by fun_prop : Continuous fun θ : ℝ =>
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))).measurable).mul
        (continuous_abs.measurable.pow_const (p - 1))).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hF_bound k))
  have hF_sum : Summable (fun k : ℕ => ∫ θ in I, ‖F k θ‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => by
        have h := MeasureTheory.integral_mono_ae (hF_int k).norm (hAbsInt.const_mul (c k))
          (Filter.Eventually.of_forall (hF_bound k))
        rwa [MeasureTheory.integral_const_mul, integral_rpow_abs_sub_one_Icc p hp0] at h)
      (hcoeff_summ.mul_right ((2 : ℝ) ^ (1 - p) / p))
  have hIntS1_eq : ∫ θ in I, (periodicGaussian1D y ξ θ - 1) * w θ = ∑' k : ℕ, ∫ θ in I, F k θ := by
    rw [show (fun θ : ℝ => (periodicGaussian1D y ξ θ - 1) * w θ) = fun θ => ∑' k : ℕ, F k θ from
      funext fun θ => by
        rw [hseries θ, mul_comm, ← tsum_mul_left]
        exact tsum_congr fun k => by dsimp [F]; ring]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  refine ⟨hs_bound, ?_⟩
  rw [hIntS1_eq]
  let C : ℝ := (1 - p) * (2 : ℝ) ^ (1 - p) / p
  have hIntF_le : ∀ k : ℕ, ∫ θ in I, F k θ ≤ c k * C := fun k => by
    rw [show F k = fun θ => c k * (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * w θ) from
      funext fun θ => by dsimp [F, A]; ring, MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_cos_rpow_abs_sub_one_le hp0 hp1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) ξ)
      (by dsimp [c]; positivity)
  have hsum_intF : Summable (fun k : ℕ => ∫ θ in I, F k θ) :=
    Summable.of_norm_bounded hF_sum fun k => MeasureTheory.norm_integral_le_integral_norm (F k)
  calc (∑' k : ℕ, ∫ θ in I, F k θ)
      ≤ ∑' k : ℕ, c k * C := Summable.tsum_le_tsum hIntF_le hsum_intF (hcoeff_summ.mul_right C)
    _ = (∑' k : ℕ, c k) * C := tsum_mul_right
    _ ≤ (1 / 20) * C :=
      mul_le_mul_of_nonneg_right (coeff_sum_le_one_twentieth hy) (by dsimp [C]; positivity)

/-- Sharp `lpGaussianConst p` weighted-`L^p` bound for 1D periodized Gaussians
at variance `y ≥ 5 / 4`, `0 < p < 1`, and arbitrary phase shift `ξ ∈ ℝ`. -/
theorem periodicGaussian1D_weighted_lp_le_large_y {y p : ℝ} (hy : (5 / 4 : ℝ) ≤ y)
    (hp0 : 0 < p) (hp1 : p < 1) (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
  let I : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let w : ℝ → ℝ := fun θ => |θ| ^ (p - 1)
  let s : ℝ → ℝ := periodicGaussian1D y ξ
  obtain ⟨hs_bound, hIntS1_bound⟩ := integral_periodicGaussian1D_sub_one_le hy hp0 hp1 ξ
  have hAbsInt : IntegrableOn w I volume := integrableOn_abs_rpow_Icc hp0
  have hIntS1 : IntegrableOn (fun θ : ℝ => (s θ - 1) * w θ) I volume :=
    (hAbsInt.const_mul (1 / 20 : ℝ)).mono'
      (((measurable_periodicGaussian1D y ξ).sub measurable_const).mul
        (continuous_abs.measurable.pow_const (p - 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_right (hs_bound θ) hw_nn)
  have hInt_le := MeasureTheory.integral_mono_ae
    (integrableOn_periodicGaussian1D_weighted hy0 hp0 ξ) (hAbsInt.add (hIntS1.const_mul p))
    (Filter.Eventually.of_forall fun θ => by
      have htan := rpow_one_add_le_one_add_mul_self
        (s := s θ - 1) (by linarith [(abs_le.mp (hs_bound θ)).1]) hp0.le hp1.le
      rw [show 1 + (s θ - 1) = s θ by ring] at htan
      have hmul := mul_le_mul_of_nonneg_right htan (Real.rpow_nonneg (abs_nonneg θ) (p - 1))
      dsimp only [Pi.add_apply, s, w] at hmul ⊢
      linarith)
  simp only [Pi.add_apply] at hInt_le
  calc ∫ θ in I, s θ ^ p * w θ
      ≤ (∫ θ in I, w θ) + p * ∫ θ in I, (s θ - 1) * w θ := by
        rwa [MeasureTheory.integral_add hAbsInt (hIntS1.const_mul p),
          MeasureTheory.integral_const_mul] at hInt_le
    _ ≤ (2 : ℝ) ^ (1 - p) / p + p * ((1 / 20 : ℝ) * ((1 - p) * (2 : ℝ) ^ (1 - p) / p)) := by
        rw [integral_rpow_abs_sub_one_Icc p hp0]
        linarith [mul_le_mul_of_nonneg_left hIntS1_bound hp0.le]
    _ = (2 : ℝ) ^ (1 - p) / p * (1 + (1 / 20 : ℝ) * p * (1 - p)) := by field_simp [hp0.ne']
    _ ≤ lpGaussianConst p := gamma_lower_two_rpow_mul hp0 hp1


end Cslib.Analysis.Fourier.WeightedLpGaussian
