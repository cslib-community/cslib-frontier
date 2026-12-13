/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.SignRankIntersection.SphericalMeasure.GaussianPolar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Spherical ring step and exact odd-dimensional disintegration

Defines `ringStep`, `ringAvg`, `latitudeMeasure`, and `latitudePoint`, proves `O(d)`-equivariance
and norm/inner-product a.e. properties of `ringStep`, and establishes exact disintegration of
`sphereMeasure (2 * K + 3)` and its product measure along the first coordinate `s ∈ [-1, 1]` with
Gegenbauer density `gegenbauerNormConst K * (1 - s²) ^ K`.
-/

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Cslib.Communication.SignRankIntersection

/-! ### Spherical ring step and averaging operator `ringAvg` -/

/-- Random step on the unit sphere at inner product `s` from `x`, using Gaussian seed `h`:
`ringStep s x h = s • x + √(1 - s²) • normalizeVec (h - ⟪h, x⟫ • x)`. -/
@[expose] noncomputable def ringStep {d : ℕ} (s : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let w := h - ⟪h, x⟫ • x
  s • x + √(1 - s ^ 2) • normalizeVec w

/-- Spherical ring averaging operator `T_s f(x) = 𝔼_{h ~ N(0, I)}[f(ringStep s x h)]`. -/
@[expose] noncomputable def ringAvg {d : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ h, f (ringStep s x h) ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem measurable_ringStep {d : ℕ} :
    Measurable
      (fun ⟨s, x, h⟩ => ringStep s x h :
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hs : Measurable (fun p : ℝ × E × E => p.1) := measurable_fst
  have hx : Measurable (fun p : ℝ × E × E => p.2.1) := measurable_fst.comp measurable_snd
  have hh : Measurable (fun p : ℝ × E × E => p.2.2) := measurable_snd.comp measurable_snd
  have hinner : Measurable (fun p : ℝ × E × E => ⟪p.2.2, p.2.1⟫) :=
    continuous_inner.measurable.comp (hh.prodMk hx)
  have hw : Measurable (fun p : ℝ × E × E => p.2.2 - ⟪p.2.2, p.2.1⟫ • p.2.1) :=
    hh.sub (hinner.smul hx)
  exact (hs.smul hx).add
    ((Real.continuous_sqrt.measurable.comp (measurable_const.sub (hs.pow_const 2))).smul
      ((measurable_normalizeVec d).comp hw))

/-- Pointwise uniform bound `|ringAvg s f x| ≤ C` whenever `∀ y, |f y| ≤ C`. -/
theorem abs_ringAvg_le {d : ℕ} {s : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : EuclideanSpace ℝ (Fin d)) : |ringAvg s f x| ≤ C :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const C) (Filter.Eventually.of_forall fun _ => hC _)).trans
      (by rw [integral_const, probReal_univ, one_smul])

/-- Joint integrability of `f x * g (ringStep s x h)` and `f (ringStep s x h) * g x` under
`sphereMeasure d × stdGaussian` for bounded measurable `f` and `g`. -/
theorem integrable_ringStep_mul {d : ℕ} (s : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hCf0 : 0 ≤ Cf) (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        f p.1 * g (ringStep s p.1 p.2))
      ((sphereMeasure d).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        f (ringStep s p.1 p.2) * g p.1)
      ((sphereMeasure d).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hstep : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ringStep s p.1 p.2) :=
    measurable_ringStep.comp (measurable_const.prodMk measurable_id)
  refine ⟨Integrable.of_bound ((hf.comp measurable_fst).mul (hg.comp hstep)).aestronglyMeasurable
      (Cf * Cg) (Filter.Eventually.of_forall fun p => ?_),
    Integrable.of_bound ((hf.comp hstep).mul (hg.comp measurable_fst)).aestronglyMeasurable
      (Cf * Cg) (Filter.Eventually.of_forall fun p => ?_)⟩
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0

theorem ringStep_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    ringStep s (U x) (U h) = U (ringStep s x h) := by
  simp only [ringStep, normalizeVec, U.inner_map_map, map_add, map_sub, map_smul]
  rw [show U h - ⟪h, x⟫ • U x = U (h - ⟪h, x⟫ • x) by simp, U.norm_map]

theorem ringAvg_comp_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ringAvg s (f ∘ U) x = ringAvg s f (U x) := by
  unfold ringAvg
  have h1 : (fun h => (f ∘ U) (ringStep s x h)) = fun h => f (ringStep s (U x) (U h)) := by
    ext h
    simp [ringStep_linearIsometryEquiv]
  rw [h1]
  have hmp : MeasurePreserving U (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨U.continuous.measurable, stdGaussian_map U⟩
  exact hmp.integral_comp U.toHomeomorph.measurableEmbedding (fun h => f (ringStep s (U x) h))

theorem ringStep_inner_left_ae {d : ℕ} (s : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ⟪x, ringStep s x h⟫ = s := by
  filter_upwards with h
  simp only [ringStep, normalizeVec, inner_add_right, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one, real_inner_comm h x, sub_self, mul_zero,
    add_zero]

theorem ringStep_norm_ae {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ‖ringStep s x h‖ = 1 := by
  -- `h - ⟪h, x⟫ • x ≠ 0` a.e. since `d ≥ 2`, choose a unit vector `e ⊥ x`.
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e0 (by omega) hx
  let e1 : EuclideanSpace ℝ (Fin d) := U (EuclideanSpace.single ⟨1, hd⟩ 1)
  have he1_ne : e1 ≠ 0 := by
    intro h0
    have := U.injective (h0.trans (map_zero U).symm)
    have h1 := congr_fun (congr_arg WithLp.ofLp this) ⟨1, hd⟩
    simp at h1
  have he1_orth : ⟪e1, x⟫ = 0 := by
    rw [← hU, show e1 = U (EuclideanSpace.single ⟨1, hd⟩ 1) from rfl, U.inner_map_map]
    simp [EuclideanSpace.inner_single_left]
  have hzero : stdGaussian (EuclideanSpace ℝ (Fin d)) {h | ⟪e1, h⟫ = 0} = 0 := by
    have hle := stdGaussian_inner_mem_le he1_ne (measurableSet_singleton (0 : ℝ))
    rw [Real.volume_singleton, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hae : ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ⟪e1, h⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hae] with h hh
  have hw_ne : h - ⟪h, x⟫ • x ≠ 0 := by
    intro h0
    have : ⟪e1, h - ⟪h, x⟫ • x⟫ = 0 := by rw [h0, inner_zero_right]
    rw [inner_sub_right, inner_smul_right, he1_orth, mul_zero, sub_zero] at this
    exact hh this
  set w := h - ⟪h, x⟫ • x
  have hwx : ⟪x, normalizeVec w⟫ = 0 := by
    simp only [normalizeVec, w, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      hx, one_pow, mul_one, real_inner_comm h x, sub_self, mul_zero]
  have hwn : ‖normalizeVec w‖ = 1 := by
    simp [normalizeVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hsq : ‖ringStep s x h‖ ^ 2 = 1 := by
    simp only [ringStep]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hwn,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
      inner_smul_left, inner_smul_right, hwx]
    ring
  nlinarith [norm_nonneg (ringStep s x h)]

/-! ### Exact disintegration in odd dimension `2 K + 3` -/

/-- The law of the first coordinate of `sphereMeasure (2 * K + 3)`, with Gegenbauer density
`gegenbauerNormConst K * (1 - s ^ 2) ^ K` on `(-1, 1]` (uniform on `(-1, 1]` when `K = 0`). -/
noncomputable def latitudeMeasure (K : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun s =>
    ENNReal.ofReal (gegenbauerNormConst K * (1 - s ^ 2) ^ K)

theorem integral_latitudeMeasure (K : ℕ) (g : ℝ → ℝ) :
    ∫ s, g s ∂latitudeMeasure K =
      gegenbauerNormConst K * ∫ s in (-1 : ℝ)..1, g s * (1 - s ^ 2) ^ K := by
  have hm : Measurable (fun s : ℝ =>
      ENNReal.ofReal (gegenbauerNormConst K * (1 - s ^ 2) ^ K)) := by
    have h : Continuous (fun s : ℝ => gegenbauerNormConst K * (1 - s ^ 2) ^ K) := by
      fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp h.measurable
  rw [latitudeMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (gegenbauerNormConst_pos K).le
    (pow_nonneg (by nlinarith [hs.1.le, hs.2]) K)), smul_eq_mul]
  ring

instance isProbabilityMeasure_latitudeMeasure (K : ℕ) :
    IsProbabilityMeasure (latitudeMeasure K) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := integral_latitudeMeasure K (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h
  rw [h, gegenbauerNormConst, inv_mul_cancel₀]
  exact (lt_of_lt_of_le (by positivity) (integral_one_sub_sq_pow_ge K)).ne'

/-- Build a point in `ℝ ^ (2 * K + 3)` with first coordinate `p.1` and equatorial component
`√(1 - p.1 ^ 2) • p.2`, lying on the unit sphere whenever `p.1 ∈ [-1, 1]` and `‖p.2‖ = 1`. -/
@[expose] noncomputable def latitudePoint (K : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin (2 * K + 2))) : EuclideanSpace ℝ (Fin (2 * K + 3)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp (√(1 - p.1 ^ 2) • p.2)))

private noncomputable def coordCons {m : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))

private theorem gaussian_split (m : ℕ) :
    Measurable (@coordCons m) ∧
      (∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), ‖coordCons (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2) ∧
      MeasurePreserving (@coordCons m)
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
        (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hemb_meas : Measurable (@coordCons m) := by
    refine (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.cases measurable_fst (fun j => ?_) i
    exact (measurable_pi_apply j).comp
      ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable.comp measurable_snd)
  have hemb_norm_sq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ‖coordCons (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
    intro t v
    rw [coordCons, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hmp_split : MeasurePreserving (@coordCons m)
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).symm
    have h2 := (MeasurePreserving.id (gaussianReal 0 1)).prod
      (measurePreserving_toLp_pi_gaussianReal (Fin m))
    have h3 := measurePreserving_toLp_pi_gaussianReal (Fin (m + 1))
    refine ⟨hemb_meas, ?_⟩
    rw [← h3.map_eq, ← h1.map_eq, ← h2.map_eq,
      Measure.map_map hemb_meas h2.measurable,
      Measure.map_map h3.measurable h1.measurable]
    congr 1
    ext ⟨t, v⟩ i
    refine Fin.cases ?_ ?_ i
    · simp [coordCons, Fin.insertNthEquiv]
    · intro j
      simp [coordCons, Fin.insertNthEquiv]
  exact ⟨hemb_meas, hemb_norm_sq, hmp_split⟩

theorem measurable_latitudePoint (K : ℕ) : Measurable (latitudePoint K) :=
  (gaussian_split (2 * K + 2)).1.comp (measurable_fst.prodMk
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_fst.pow_const 2))).smul measurable_snd))

private theorem gaussian_prod_norm_eq_withDensity (K : ℕ) :
    ∃ c₀ : ℝ≥0∞,
      (gaussianReal 0 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm) =
        c₀ • (volume.restrict (Set.univ ×ˢ Ioi (0 : ℝ))).withDensity
          (fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) := by
  obtain ⟨c, hrad⟩ := (stdGaussian_polar_factor (2 * K + 1)).2
  refine ⟨ENNReal.ofReal (√(2 * π))⁻¹ * c, ?_⟩
  have hgauss : gaussianReal 0 1 = ENNReal.ofReal (√(2 * π))⁻¹ • volume.withDensity
      fun t : ℝ => ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_smul _ (by fun_prop)]
    exact congrArg _ (funext fun t => by
      simp [gaussianPDF, gaussianPDFReal, ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))])
  rw [hgauss, hrad, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, prod_withDensity (by fun_prop) (by fun_prop),
    show (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
        (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
  congr 2
  ext ⟨t, r⟩
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
  congr 3
  ring

private theorem gaussian_lat_polarCoord_congr (K : ℕ) (A : Set ℝ) :
    let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
    let k : ℝ × ℝ → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
    let u : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2))
    let g : ℝ × ℝ → ℝ≥0∞ := (lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ))).indicator k
    let v : ℝ → ℝ≥0∞ := (Ioo 0 π).indicator fun θ =>
      ENNReal.ofReal (Real.sin θ) *
        A.indicator (fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)) (Real.cos θ)
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 • g (polarCoord.symm p) = u p.1 * v p.2 := by
  intro lat k u g v
  rintro ⟨ρ, θ⟩ ⟨hρ : (0 : ℝ) < ρ, hθ⟩
  have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hsin_iff : 0 < ρ * Real.sin θ ↔ θ ∈ Ioo 0 π := by
    rw [mul_pos_iff_of_pos_left hρ]
    refine ⟨fun hs => ⟨by_contra fun hle => ?_, hθ.2⟩,
      fun h => Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 (not_lt.1 hle))
      (by linarith [hθ.1]), Real.sin_neg θ]
  have hmem_iff : polarCoord.symm (ρ, θ) ∈ lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ)) ↔
      θ ∈ Ioo 0 π ∧ Real.cos θ ∈ A := by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_Ioi, polarCoord_symm_apply, lat, hsq, Real.sqrt_sq hρ.le,
      mul_div_cancel_left₀ _ hρ.ne', hsin_iff, and_comm]
  by_cases h : θ ∈ Ioo 0 π ∧ Real.cos θ ∈ A
  · dsimp only [g, v, u]
    rw [Set.indicator_of_mem (hmem_iff.2 h), Set.indicator_of_mem h.1, Set.indicator_of_mem h.2]
    simp only [k, polarCoord_symm_apply, smul_eq_mul, hsq, ← ENNReal.ofReal_mul hρ.le,
      ← ENNReal.ofReal_mul (Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2).le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2))]
    congr 1
    rw [mul_pow, pow_succ (Real.sin θ), pow_mul, Real.sin_sq]
    ring
  · dsimp only [g, v]
    rw [Set.indicator_of_notMem (mt hmem_iff.1 h), smul_zero]
    by_cases hθp : θ ∈ Ioo 0 π
    · simp [Set.indicator_of_mem hθp, Set.indicator_of_notMem (fun ha => h ⟨hθp, ha⟩)]
    · simp [Set.indicator_of_notMem hθp]

private theorem gaussian_latitude_law (K : ℕ) :
    ((gaussianReal 0 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)).map
      (fun p : ℝ × ℝ => p.1 / √(p.1 ^ 2 + p.2 ^ 2)) = latitudeMeasure K := by
  let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
  have hlat_meas : Measurable lat := by fun_prop
  obtain ⟨c₀, hν⟩ := gaussian_prod_norm_eq_withDensity K
  let k : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
  let u : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2))
  have hpow_meas : Measurable fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) ^ K) := by fun_prop
  let ν := (gaussianReal 0 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)
  let C : ℝ≥0∞ := c₀ * ∫⁻ ρ in Ioi (0 : ℝ), u ρ
  let μ₀ : Measure ℝ :=
    (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)
  have hlaw : ν.map lat = C • μ₀ := by
    ext A hA
    let g : ℝ × ℝ → ℝ≥0∞ := (lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ))).indicator k
    let v : ℝ → ℝ≥0∞ := (Ioo 0 π).indicator fun θ =>
      ENNReal.ofReal (Real.sin θ) *
        A.indicator (fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)) (Real.cos θ)
    have hv_meas : Measurable v :=
      ((by fun_prop : Measurable fun θ => ENNReal.ofReal (Real.sin θ)).mul
        ((hpow_meas.indicator hA).comp Real.continuous_cos.measurable)).indicator measurableSet_Ioo
    rw [Measure.map_apply hlat_meas hA]
    dsimp only [ν]
    rw [hν, smul_apply, smul_eq_mul,
      withDensity_apply _ (hlat_meas hA), Measure.restrict_restrict (hlat_meas hA),
      ← lintegral_indicator ((hlat_meas hA).inter (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← lintegral_comp_polarCoord_symm g, polarCoord_target,
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        (gaussian_lat_polarCoord_congr K A),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (by fun_prop : Measurable u).aemeasurable hv_meas.aemeasurable,
      smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl),
      setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => by
        rw [← abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2), ← abs_neg]),
      ← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt) Real.cosPartialHomeomorph.injOn,
      show Real.cos '' Set.Ioo 0 π = Set.Ioo (-1 : ℝ) 1 from
        Real.cosPartialHomeomorph.image_source_eq_target,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_indicator hA, withDensity_apply _ hA]
  have hlat_smul : latitudeMeasure K = ENNReal.ofReal (gegenbauerNormConst K) • μ₀ := by
    rw [latitudeMeasure, ← withDensity_smul _ hpow_meas]
    exact congrArg _ (funext fun s => ENNReal.ofReal_mul (gegenbauerNormConst_pos K).le)
  have hμ₀_one : ENNReal.ofReal (gegenbauerNormConst K) * μ₀ Set.univ = 1 := by
    simpa [hlat_smul] using (measure_univ : latitudeMeasure K Set.univ = 1)
  have hu : C * μ₀ Set.univ = 1 := by
    simpa [Measure.map_apply hlat_meas .univ] using
      (congr_arg (fun μ : Measure ℝ => μ Set.univ) hlaw).symm
  have hne0 : μ₀ Set.univ ≠ 0 := right_ne_zero_of_mul <| by
    rw [hμ₀_one]
    exact one_ne_zero
  have hne_top : μ₀ Set.univ ≠ ⊤ := fun htop => ENNReal.top_ne_one <| by
    rwa [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (gegenbauerNormConst_pos K)).ne'] at hμ₀_one
  rw [hlaw, (ENNReal.mul_left_inj hne0 hne_top).mp (hu.trans hμ₀_one.symm), ← hlat_smul]

/-- The normalized Gaussian in odd dimension `2 * K + 3` is the pushforward of the product of
`latitudeMeasure K` and `sphereMeasure (2 * K + 2)` under `latitudePoint K`. -/
theorem sphereMeasure_eq_map_latitudePoint (K : ℕ) :
    sphereMeasure (2 * K + 3) =
      ((latitudeMeasure K).prod (sphereMeasure (2 * K + 2))).map (latitudePoint K) := by
  let m := 2 * K + 2
  let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
  have hlat_meas : Measurable lat := by fun_prop
  have ⟨hemb_meas, hemb_norm_sq, hmp_split⟩ := gaussian_split m
  have hae : (normalizeVec ∘ @coordCons m) =ᵐ[
      (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))]
      (fun p => latitudePoint K (lat (p.1, ‖p.2‖), normalizeVec p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_ne_zero_stdGaussian (d := m) (by omega))] with ⟨t, z⟩ hz
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hden : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
    have htot : ‖coordCons (t, z)‖ = √(t ^ 2 + ‖z‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hemb_norm_sq]
    have hrad : √(1 - (t / √(t ^ 2 + ‖z‖ ^ 2)) ^ 2) = ‖z‖ / √(t ^ 2 + ‖z‖ ^ 2) := by
      have h1 : 1 - (t / √(t ^ 2 + ‖z‖ ^ 2)) ^ 2 = ‖z‖ ^ 2 / (t ^ 2 + ‖z‖ ^ 2) := by
        rw [div_pow, Real.sq_sqrt hden.le]
        field_simp [hden.ne']
        ring
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, normalizeVec, htot]
      simp [coordCons, latitudePoint, lat, div_eq_inv_mul]
    · intro j
      simp only [Function.comp_apply, normalizeVec, htot]
      simp only [coordCons, latitudePoint, lat, hrad, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Fin.cons_succ]
      field_simp [hnorm_pos.ne']
  rw [sphereMeasure_def, ← hmp_split.map_eq,
    Measure.map_map (measurable_normalizeVec (2 * K + 3)) hemb_meas,
    Measure.map_congr hae,
    show (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        latitudePoint K (lat (p.1, ‖p.2‖), normalizeVec p.2)) =
      (latitudePoint K ∘ Prod.map lat id ∘ MeasurableEquiv.prodAssoc.symm) ∘
        Prod.map id (fun z => (‖z‖, normalizeVec z)) from rfl,
    ← Measure.map_map
      ((measurable_latitudePoint K).comp
        ((hlat_meas.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable))
      (measurable_id.prodMap (continuous_norm.measurable.prodMk (measurable_normalizeVec m))),
    ← Measure.map_prod_map _ _ measurable_id
      (continuous_norm.measurable.prodMk (measurable_normalizeVec m)),
    Measure.map_id, (stdGaussian_polar_factor (2 * K + 1)).1,
    ← Measure.prodAssoc_prod,
    Measure.map_map
      ((measurable_latitudePoint K).comp
        ((hlat_meas.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable))
      MeasurableEquiv.prodAssoc.measurable,
    show ((latitudePoint K ∘ Prod.map lat id ∘ MeasurableEquiv.prodAssoc.symm) ∘
        MeasurableEquiv.prodAssoc) = latitudePoint K ∘ Prod.map lat id by
      ext ⟨⟨t, r⟩, u⟩
      rfl,
    ← Measure.map_map (measurable_latitudePoint K) (hlat_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hlat_meas measurable_id, Measure.map_id, gaussian_latitude_law K]

private theorem ringAvg_e0_eq_integral_latitudePoint (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ y, |Φ y| ≤ B) (s : ℝ) :
    ringAvg s Φ (EuclideanSpace.single 0 1) =
      ∫ u, Φ (latitudePoint K (s, u)) ∂sphereMeasure (2 * K + 2) := by
  let m := 2 * K + 2
  have ⟨_, hemb_norm_sq, hmp_split⟩ := gaussian_split m
  let e0 : EuclideanSpace ℝ (Fin (2 * K + 3)) := EuclideanSpace.single 0 1
  unfold ringAvg
  rw [sphereMeasure_def]
  have hfm1 : Measurable (fun h : EuclideanSpace ℝ (Fin (2 * K + 3)) => Φ (ringStep s e0 h)) :=
    hΦ.comp (measurable_ringStep.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hfm2 : Measurable (fun u : EuclideanSpace ℝ (Fin m) => Φ (latitudePoint K (s, u))) :=
    hΦ.comp ((measurable_latitudePoint K).comp (measurable_const.prodMk measurable_id))
  rw [← hmp_split.map_eq,
    integral_map hmp_split.measurable.aemeasurable hfm1.aestronglyMeasurable,
    integral_map (measurable_normalizeVec m).aemeasurable hfm2.aestronglyMeasurable]
  have hstep (p : ℝ × EuclideanSpace ℝ (Fin m)) :
      ringStep s e0 (coordCons p) = latitudePoint K (s, normalizeVec p.2) := by
    rcases p with ⟨t, v⟩
    have hinner : ⟪coordCons (t, v), e0⟫ = t := by
      simp [coordCons, e0, EuclideanSpace.inner_single_right]
    have hsub : coordCons (t, v) - t • e0 = coordCons (0, v) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [coordCons, e0]
      · intro j
        simp [coordCons, e0]
    have hnorm0 : ‖coordCons (0, v)‖ = ‖v‖ := by
      nlinarith [hemb_norm_sq 0 v, norm_nonneg (coordCons (0, v)), norm_nonneg v]
    simp only [ringStep, hinner, hsub, normalizeVec, hnorm0]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [coordCons, latitudePoint, e0]
    · intro j
      simp [coordCons, latitudePoint, e0]
  simp_rw [hstep]
  have hint : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Φ (latitudePoint K (s, normalizeVec p.2)))
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
    Integrable.of_bound
      (hfm2.comp ((measurable_normalizeVec m).comp measurable_snd)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)
  rw [integral_prod _ hint]
  dsimp only [m]
  simp [integral_const]

/-- Exact disintegration of `sphereMeasure (2 K + 3)` along coordinate `0` (`s ∈ [-1, 1]`):
`∫ y, Φ y ∂sphereMeasure (2 K + 3) = c_K ∫_{-1}^1 (ringAvg s Φ e₀) (1 - s²) ^ K ds`. -/
theorem integral_sphereMeasure_disintegrate_e0 (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    (hbd : ∃ B, ∀ y, |Φ y| ≤ B) :
    ∫ y, Φ y ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1,
          ringAvg s Φ (EuclideanSpace.single 0 1) * (1 - s ^ 2) ^ K := by
  obtain ⟨B, hB⟩ := hbd
  rw [sphereMeasure_eq_map_latitudePoint K,
    integral_map (measurable_latitudePoint K).aemeasurable hΦ.aestronglyMeasurable,
    integral_prod (fun p => Φ (latitudePoint K p))
      (Integrable.of_bound (hΦ.comp (measurable_latitudePoint K)).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)),
    integral_latitudeMeasure]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [ringAvg_e0_eq_integral_latitudePoint K hΦ hB s]

private theorem integral_sphereMeasure_disintegrate_at_unit (K : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ}
    (hΨ : Measurable Ψ) {B : ℝ} (hB : ∀ p, |Ψ p| ≤ B)
    {x : EuclideanSpace ℝ (Fin (2 * K + 3))} (hx : ‖x‖ = 1) :
    ∫ y, Ψ (x, y) ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1, ringAvg s (fun y => Ψ (x, y)) x * (1 - s ^ 2) ^ K := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e0 (d := d) (by omega) hx
  have hfm : Measurable (fun y : E => Ψ (x, y)) :=
    hΨ.comp (measurable_const.prodMk measurable_id)
  rw [← sphereMeasure_map_linearIsometryEquiv U,
    integral_map U.continuous.measurable.aemeasurable hfm.aestronglyMeasurable]
  have hdis_u := integral_sphereMeasure_disintegrate_e0 K (Φ := fun y => Ψ (x, U y))
    (hΨ.comp (measurable_const.prodMk U.continuous.measurable)) ⟨B, fun y => hB _⟩
  rw [hdis_u]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hcomp : ringAvg s (fun y => Ψ (x, U y)) (EuclideanSpace.single 0 1) =
      ringAvg s (fun y => Ψ (x, y)) x := by
    have h1 := ringAvg_comp_linearIsometryEquiv U s (fun y => Ψ (x, y))
      (EuclideanSpace.single 0 1)
    have hU0 : U (EuclideanSpace.single 0 1) = x := hU
    simpa [Function.comp_def, hU0] using h1
  rw [hcomp]

/-- Two-variable disintegration of `sphereMeasure (2 K + 3) × sphereMeasure (2 K + 3)` into the
inner product `s = ⟪x, y⟫` with density `gegenbauerNormConst K * (1 - s²) ^ K`. -/
theorem integral_sphereMeasure_prod_disintegrate (K : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ}
    (hΨ : Measurable Ψ) (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, ∫ y, Ψ (x, y) ∂sphereMeasure (2 * K + 3) ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1,
          (∫ x, ∫ h, Ψ (x, ringStep s x h) ∂stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3)))
            ∂sphereMeasure (2 * K + 3)) * (1 - s ^ 2) ^ K := by
  obtain ⟨B, hB⟩ := hbd
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  have hcongr : ∫ x, ∫ y, Ψ (x, y) ∂sphereMeasure d ∂sphereMeasure d =
      ∫ x, (gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1, ringAvg s (fun y => Ψ (x, y)) x * (1 - s ^ 2) ^ K)
        ∂sphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
    exact integral_sphereMeasure_disintegrate_at_unit K hΨ hB hx
  rw [hcongr, integral_const_mul]
  congr 1
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_xs : Integrable (fun p : E × ℝ =>
      ringAvg p.2 (fun y => Ψ (p.1, y)) p.1 * (1 - p.2 ^ 2) ^ K)
      ((sphereMeasure d).prod (volume.restrict (Set.Ioc (-1) 1))) := by
    have hmeas : Measurable (fun p : E × ℝ =>
        ringAvg p.2 (fun y => Ψ (p.1, y)) p.1 * (1 - p.2 ^ 2) ^ K) := by
      have hm1 : Measurable (fun q : (E × ℝ) × E => Ψ (q.1.1, ringStep q.1.2 q.1.1 q.2)) :=
        hΨ.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_ringStep.comp ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      have hm2 : Measurable (fun p : E × ℝ => ringAvg p.2 (fun y => Ψ (p.1, y)) p.1) :=
        hm1.stronglyMeasurable.integral_prod_right.measurable
      exact hm2.mul ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const K)
    refine (integrable_const B).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have h1ms : |(1 - p.2 ^ 2) ^ K| ≤ 1 := by
      have h0 : 0 ≤ 1 - p.2 ^ 2 := by nlinarith [hp.1.le, hp.2]
      rw [abs_pow, abs_of_nonneg h0]
      exact pow_le_one₀ h0 (by nlinarith [sq_nonneg p.2])
    have hr : |ringAvg p.2 (fun y => Ψ (p.1, y)) p.1| ≤ B := abs_ringAvg_le (fun _ => hB _) _
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (ringAvg p.2 (fun y => Ψ (p.1, y)) p.1), abs_nonneg ((1 - p.2 ^ 2) ^ K)]
  rw [integral_integral_swap hint_xs]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [integral_mul_const]
  rfl

end Cslib.Communication.SignRankIntersection
