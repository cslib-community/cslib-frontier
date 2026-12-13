/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.SignRankIntersection.SphericalMeasure.GaussianPolar
public import CslibFrontier.Computability.Communication.SignRankIntersection.SphericalMeasure.Disintegration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform sphere measure, Gaussian polar decomposition, and spherical ring averaging

This file sets up the rotational-symmetry measure-theoretic infrastructure used in the continuous
Forster lower bound for intersections of halfspaces following [BunJuvekar2026].

`SphericalMeasure.GaussianPolar` provides `sphereMeasure d`, `O(d)`-invariance, Householder
reflections, Gaussian polar decomposition, and `gegenbauerNormConst`.
`SphericalMeasure.Disintegration` provides `ringStep`, `ringAvg`, and exact odd-dimensional
disintegration (`sphereMeasure_eq_map_latitudePoint`, `integral_sphereMeasure_disintegrate_e0`,
`integral_sphereMeasure_prod_disintegrate`). Here we prove joint symmetry and marginal invariance
of the spherical ring averaging operator `ringAvg s` (`ringStep_joint_symm`,
`ringStep_map_eq_sphereMeasure`, `integral_sphereMeasure_ringAvg_symm`,
`integral_sphereMeasure_ringAvg`).

## Main definitions

* `Cslib.Communication.SignRankIntersection.normalizeVec`: radial normalization `x ↦ ‖x‖⁻¹ • x`.
* `Cslib.Communication.SignRankIntersection.sphereMeasure`: uniform probability measure on the
  unit sphere in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.Communication.SignRankIntersection.gegenbauerNormConst`: normalizing constant
  `(∫_{-1}^1 (1 - s²) ^ K ds)⁻¹`.
* `Cslib.Communication.SignRankIntersection.latitudeMeasure` and
  `Cslib.Communication.SignRankIntersection.latitudePoint`: first-coordinate Gegenbauer law and
  recombination map for odd dimension `2 K + 3`.
* `Cslib.Communication.SignRankIntersection.ringStep` and
  `Cslib.Communication.SignRankIntersection.ringAvg`: random step at inner product `s` and the
  corresponding spherical ring averaging operator `T_s`.

## References

* [M. Bun and M. Juvekar, *UPPᶜᶜ is Not Closed Under Intersection*][BunJuvekar2026].
-/

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Cslib.Communication.SignRankIntersection

/-! ### Joint symmetry and marginal invariance of `ringAvg` -/

private theorem ringAvg_pair_continuousOn {d : ℕ} (a b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hab : ∃ C, ∀ x, |a x| ≤ C)
    (hbb : ∃ C, ∀ x, |b x| ≤ C) :
    ContinuousOn (fun t : ℝ => ∫ x, a x * ringAvg t b x ∂sphereMeasure d) (Icc (-1) 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Ca, hCa⟩ := hab
  obtain ⟨Cb, hCb⟩ := hbb
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0)
  rw [continuousOn_iff_continuous_domRestrict]
  have hstep_cont (x h : E) : Continuous (fun t : Icc (-1 : ℝ) 1 => ringStep t.val x h) := by
    unfold ringStep normalizeVec
    fun_prop
  have hring_cont (x : E) : Continuous (fun t : Icc (-1 : ℝ) 1 => ringAvg t.val b x) := by
    refine continuous_of_dominated (bound := fun _ => Cb)
      (fun t => (hb.measurable.comp (measurable_ringStep.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
      (fun t => Filter.Eventually.of_forall fun h => by
        simpa [Real.norm_eq_abs] using hCb _)
      (integrable_const Cb)
      (Filter.Eventually.of_forall fun h => hb.comp (hstep_cont x h))
  refine continuous_of_dominated (bound := fun _ => Ca * Cb)
    (fun t => by
      have hm1 : StronglyMeasurable (Function.uncurry fun x h : E => b (ringStep t.val x h)) := by
        have : Measurable (Function.uncurry fun x h : E => b (ringStep t.val x h)) :=
          hb.measurable.comp (measurable_ringStep.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
        exact this.stronglyMeasurable
      have hm : Measurable (fun x : E => ringAvg t.val b x) :=
        hm1.integral_prod_right.measurable
      exact (ha.measurable.mul hm).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCa x) (abs_ringAvg_le hCb x) (abs_nonneg _) hCa0)
    (integrable_const (Ca * Cb))
    (Filter.Eventually.of_forall fun x => continuous_const.mul (hring_cont x))

private theorem measurable_ringAvg_pair_integral {d : ℕ} (a b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun t : ℝ =>
      ∫ x, ∫ h, a x * b (ringStep t x h) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ∂sphereMeasure d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm1 : Measurable (Function.uncurry fun p : ℝ × E =>
      fun h : E => a p.2 * b (ringStep p.1 p.2 h)) :=
    (ha.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (hb.measurable.comp (measurable_ringStep.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

private theorem eq_zero_on_Ioo_of_continuousOn_nonneg_integral_eq_zero {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc (-1) 1)) (hG_nn : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ G u)
    (hzero : ∫ u in (-1 : ℝ)..1, G u = 0) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1, G t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < G t := lt_of_le_of_ne (hG_nn t ⟨ht.1.le, ht.2.le⟩) (Ne.symm hne)
  have hcont_at : ContinuousAt G t := hG_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hev : ∀ᶠ u in 𝓝 t, G t / 2 < G u := hcont_at.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  set ε : ℝ := min (δ / 2) (min ((t + 1) / 2) ((1 - t) / 2))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hε_δ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε_lo : -1 ≤ t - ε := by
    have : ε ≤ (t + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_hi : t + ε ≤ 1 := by
    have : ε ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hci_sub {a b : ℝ} (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) :
      IntervalIntegrable G volume a b := by
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (hG_cont.mono hsub).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hci_sub hε_lo le_rfl (by linarith)) (hci_sub (by linarith) hε_lo le_rfl)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hci_sub (by linarith) hε_lo hε_hi) (hci_sub hε_hi (by linarith) le_rfl)
  have hL_nn : 0 ≤ ∫ u in (-1 : ℝ)..(t - ε), G u :=
    intervalIntegral.integral_nonneg hε_lo fun u hu => hG_nn u ⟨hu.1, by linarith [hu.2]⟩
  have hR_nn : 0 ≤ ∫ u in (t + ε)..(1 : ℝ), G u :=
    intervalIntegral.integral_nonneg hε_hi fun u hu => hG_nn u ⟨by linarith [hu.1], hu.2⟩
  have hM_ge : ε * G t ≤ ∫ u in (t - ε)..(t + ε), G u := by
    have hlow : ∫ _u in (t - ε)..(t + ε), G t / 2 ≤ ∫ u in (t - ε)..(t + ε), G u :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hci_sub (by linarith) hε_lo hε_hi) fun u hu => by
          refine (hδ_ball ?_).le
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    linarith
  linarith [mul_pos hε_pos hpos, hzero, h1, h2, hL_nn, hR_nn, hM_ge]

private theorem ringAvg_pair_psi_props (K : ℕ)
    (f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ) (hf : Continuous f) (hg : Continuous g)
    {Cf Cg : ℝ} (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg) :
    let μ := sphereMeasure (2 * K + 3)
    let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂μ
    let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂μ
    let ψ : ℝ → ℝ := fun t => if t ∈ Icc (-1 : ℝ) 1 then M₁ t - M₂ t else 0
    Measurable ψ ∧ (∃ C, ∀ t, |ψ t| ≤ C) ∧
      ∫ x, ∫ y, ψ ⟪x, y⟫ * (f x * g y) ∂μ ∂μ =
        ∫ x, ∫ y, ψ ⟪x, y⟫ * (g x * f y) ∂μ ∂μ := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sphereMeasure d
  let γ := stdGaussian E
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
  let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂μ
  let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂μ
  let ψ : ℝ → ℝ := fun t => if t ∈ Icc (-1 : ℝ) 1 then M₁ t - M₂ t else 0
  have hM_eq_t (a b : E → ℝ) (t : ℝ) :
      (∫ x, a x * ringAvg t b x ∂μ) = ∫ x, ∫ h, a x * b (ringStep t x h) ∂γ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [ringAvg, γ]
    rw [integral_const_mul]
  have hψ_meas : Measurable ψ := by
    have h1 : Measurable M₁ := by
      have heq : M₁ = fun t => ∫ x, ∫ h, f x * g (ringStep t x h) ∂γ ∂μ :=
        funext fun t => hM_eq_t f g t
      rw [heq]
      exact measurable_ringAvg_pair_integral f g hf hg
    have h2 : Measurable M₂ := by
      have heq : M₂ = fun t => ∫ x, ∫ h, g x * f (ringStep t x h) ∂γ ∂μ :=
        funext fun t => hM_eq_t g f t
      rw [heq]
      exact measurable_ringAvg_pair_integral g f hg hf
    exact (h1.sub h2).ite measurableSet_Icc measurable_const
  have hψ_bd : ∃ C, ∀ t, |ψ t| ≤ C := by
    have hM_bd {a b : E → ℝ} {Ca Cb : ℝ} (hCa0 : 0 ≤ Ca)
        (hCa : ∀ x, |a x| ≤ Ca) (hCb : ∀ x, |b x| ≤ Cb) (t : ℝ) :
        |∫ x, a x * ringAvg t b x ∂μ| ≤ Ca * Cb :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const (Ca * Cb)) (Filter.Eventually.of_forall fun x => by
            dsimp only
            rw [abs_mul]
            exact mul_le_mul (hCa x) (abs_ringAvg_le hCb x) (abs_nonneg _) hCa0)).trans
          (by rw [integral_const, probReal_univ, one_smul])
    refine ⟨2 * (Cf * Cg), fun t => ?_⟩
    unfold ψ
    split_ifs
    · linarith [abs_sub (M₁ t) (M₂ t), hM_bd hCf0 hCf hCg t, hM_bd hCg0 hCg hCf t]
    · rw [abs_zero]
      positivity
  obtain ⟨Cψ, hCψ⟩ := hψ_bd
  refine ⟨hψ_meas, ⟨Cψ, hCψ⟩, ?_⟩
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x =>
      integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    dsimp only
    rw [real_inner_comm x y]
    ring
  · exact Integrable.of_bound
      ((hψ_meas.comp continuous_inner.measurable).mul ((hf.measurable.comp measurable_fst).mul
        (hg.measurable.comp measurable_snd))).aestronglyMeasurable
      (Cψ * (Cf * Cg)) (Filter.Eventually.of_forall fun p => by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hCψ _) (mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0)
          (by positivity) ((abs_nonneg _).trans (hCψ 0)))

private theorem ringAvg_pair_step_integral (K : ℕ)
    (a b : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ)
    (ψ : ℝ → ℝ) (M : ℝ → ℝ) (hM : ∀ t ∈ Icc (-1 : ℝ) 1, ψ t = M t)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h))
      ∂stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))) ∂sphereMeasure (2 * K + 3)) =
      M t * ∫ x, a x * ringAvg t b x ∂sphereMeasure (2 * K + 3) := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sphereMeasure d
  let γ := stdGaussian E
  have h1 : ∀ᵐ x ∂μ,
      ∫ h, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h)) ∂γ =
        ψ t * (a x * ringAvg t b x) := by
    filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
    have h2 : ∀ᵐ h ∂γ, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h)) =
        (ψ t * a x) * b (ringStep t x h) := by
      filter_upwards [ringStep_inner_left_ae t hx] with h hh
      rw [hh]
      ring
    rw [integral_congr_ae h2, integral_const_mul, mul_assoc]
    rfl
  rw [integral_congr_ae h1, integral_const_mul, hM t ht]

private theorem ringAvg_pair_disintegrate_sq_eq_zero (K : ℕ)
    (f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ) (hf : Continuous f) (hg : Continuous g)
    {Cf Cg : ℝ} (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg) :
    let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂sphereMeasure (2 * K + 3)
    let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂sphereMeasure (2 * K + 3)
    ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) ^ 2 * (1 - t ^ 2) ^ K = 0 := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
  let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂sphereMeasure d
  let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂sphereMeasure d
  let ψ : ℝ → ℝ := fun t => if t ∈ Icc (-1 : ℝ) 1 then M₁ t - M₂ t else 0
  obtain ⟨hψ_meas, ⟨Cψ, hCψ⟩, hFub⟩ := ringAvg_pair_psi_props K f g hf hg hCf hCg
  have hdis (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) (Ca Cb : ℝ)
      (hCa0 : 0 ≤ Ca) (hCa : ∀ x, |a x| ≤ Ca) (hCb : ∀ x, |b x| ≤ Cb) :=
    integral_sphereMeasure_prod_disintegrate K
      (Ψ := fun p => ψ ⟪p.1, p.2⟫ * (a p.1 * b p.2))
      ((hψ_meas.comp continuous_inner.measurable).mul
        ((ha.measurable.comp measurable_fst).mul (hb.measurable.comp measurable_snd)))
      ⟨Cψ * (Ca * Cb), fun p => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hCψ _) (mul_le_mul (hCa _) (hCb _) (abs_nonneg _) hCa0)
          (by positivity) ((abs_nonneg _).trans (hCψ 0))⟩
  have hψ_eq : ∀ t ∈ Icc (-1 : ℝ) 1, ψ t = M₁ t - M₂ t :=
    fun t ht => by simp only [ψ, ht, ↓reduceIte]
  rw [hdis f g hf hg Cf Cg hCf0 hCf hCg, hdis g f hg hf Cg Cf hCg0 hCg hCf] at hFub
  have hcancel := mul_left_cancel₀ (gegenbauerNormConst_pos K).ne' hFub
  have heq1 : ∫ t in (-1 : ℝ)..1,
      (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (f x * g (ringStep t x h))
        ∂stdGaussian E ∂sphereMeasure d) * (1 - t ^ 2) ^ K =
    ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) * M₁ t * (1 - t ^ 2) ^ K :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [ringAvg_pair_step_integral K f g ψ (fun u => M₁ u - M₂ u) hψ_eq t ht]
  have heq2 : ∫ t in (-1 : ℝ)..1,
      (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (g x * f (ringStep t x h))
        ∂stdGaussian E ∂sphereMeasure d) * (1 - t ^ 2) ^ K =
    ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) * M₂ t * (1 - t ^ 2) ^ K :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [ringAvg_pair_step_integral K g f ψ (fun u => M₁ u - M₂ u) hψ_eq t ht]
  rw [heq1, heq2] at hcancel
  have hcont_M₁ : ContinuousOn M₁ (Icc (-1) 1) :=
    ringAvg_pair_continuousOn f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hcont_M₂ : ContinuousOn M₂ (Icc (-1) 1) :=
    ringAvg_pair_continuousOn g f hg hf ⟨Cg, hCg⟩ ⟨Cf, hCf⟩
  have hpow_cont : Continuous fun t : ℝ => (1 - t ^ 2) ^ K :=
    (continuous_const.sub (continuous_pow 2)).pow K
  have hci {M : ℝ → ℝ} (hM : ContinuousOn M (Icc (-1) 1)) :
      IntervalIntegrable (fun t => (M₁ t - M₂ t) * M t * (1 - t ^ 2) ^ K) volume (-1) 1 :=
    (((hcont_M₁.sub hcont_M₂).mul hM).mul hpow_cont.continuousOn).intervalIntegrable_of_Icc
      (by norm_num)
  have hsub := intervalIntegral.integral_sub (hci hcont_M₁) (hci hcont_M₂)
  rw [hcancel, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ => by ring

private theorem ringAvg_symm_of_continuous (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * ringAvg s g x ∂sphereMeasure (2 * K + 3) =
      ∫ x, ringAvg s f x * g x ∂sphereMeasure (2 * K + 3) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂sphereMeasure (2 * K + 3)
  let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂sphereMeasure (2 * K + 3)
  have hcont_diff : ContinuousOn (fun t : ℝ => M₁ t - M₂ t) (Icc (-1) 1) :=
    (ringAvg_pair_continuousOn f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩).sub
      (ringAvg_pair_continuousOn g f hg hf ⟨Cg, hCg⟩ ⟨Cf, hCf⟩)
  have hzero_sq := ringAvg_pair_disintegrate_sq_eq_zero K f g hf hg hCf hCg
  have hcont_sq : ContinuousOn (fun t : ℝ => (M₁ t - M₂ t) ^ 2 * (1 - t ^ 2) ^ K) (Icc (-1) 1) :=
    (hcont_diff.pow 2).mul ((continuous_const.sub (continuous_pow 2)).pow K).continuousOn
  have hG_nn : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ (M₁ u - M₂ u) ^ 2 * (1 - u ^ 2) ^ K := fun u hu =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (by nlinarith [hu.1, hu.2]) K)
  have hvanish_open : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, M₁ t = M₂ t := by
    intro t ht
    have hG0 := eq_zero_on_Ioo_of_continuousOn_nonneg_integral_eq_zero hcont_sq hG_nn hzero_sq t ht
    have h1ms : (1 - t ^ 2) ^ K ≠ 0 := (pow_pos (by nlinarith [ht.1, ht.2]) K).ne'
    have hsq0 : (M₁ t - M₂ t) ^ 2 = 0 := (mul_eq_zero.mp hG0).resolve_right h1ms
    linarith [sq_eq_zero_iff.mp hsq0]
  have hcl : s ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hs
  have h0 : M₁ s - M₂ s = 0 := by
    have hzero_on : Set.EqOn (fun t => M₁ t - M₂ t) 0 (Set.Ioo (-1) 1) :=
      fun t ht => sub_eq_zero.mpr (hvanish_open t ht)
    have hlim : Filter.Tendsto (fun t => M₁ t - M₂ t) (𝓝[Set.Ioo (-1 : ℝ) 1] s) (𝓝 (M₁ s - M₂ s)) :=
      (hcont_diff.continuousWithinAt hs).mono Set.Ioo_subset_Icc_self
    have hlim0 : Filter.Tendsto (fun t => M₁ t - M₂ t) (𝓝[Set.Ioo (-1 : ℝ) 1] s) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero_on ht).symm)
    have : (𝓝[Set.Ioo (-1 : ℝ) 1] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique hlim hlim0
  simpa [M₁, M₂, mul_comm] using show M₁ s = M₂ s by linarith

private theorem ringStep_pair_integral_eq_of_continuous (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ p : EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)),
        f p.1 * g (ringStep s p.1 p.2)
      ∂((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))) =
    ∫ p : EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)),
        f (ringStep s p.1 p.2) * g p.1
      ∂((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have ⟨hint1, hint2⟩ := integrable_ringStep_mul s hf.measurable hg.measurable
    ((abs_nonneg _).trans (hCf 0)) hCf hCg
  rw [integral_prod _ hint1, integral_prod _ hint2]
  simp_rw [integral_const_mul, integral_mul_const]
  exact ringAvg_symm_of_continuous K hs f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩

private theorem ringStep_charFunDual_re_im_eq (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (t₁ t₂ : EuclideanSpace ℝ (Fin (2 * K + 3))) :
    let E := EuclideanSpace ℝ (Fin (2 * K + 3))
    let ν := (sphereMeasure (2 * K + 3)).prod (stdGaussian E)
    ∫ p : E × E,
        ((Real.cos ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ -
            Real.sin ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) +
        ((Real.cos ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ +
            Real.sin ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) * Complex.I
        ∂ν =
      ∫ p : E × E,
        ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ -
            Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ : ℝ) : ℂ) +
        ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ +
            Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ : ℝ) : ℂ) * Complex.I
        ∂ν := by
  let E := EuclideanSpace ℝ (Fin (2 * K + 3))
  let ν := (sphereMeasure (2 * K + 3)).prod (stdGaussian E)
  have hc (t : E) : Continuous (fun x : E => Real.cos ⟪t, x⟫) :=
    Real.continuous_cos.comp (continuous_const.inner continuous_id)
  have hs_cont (t : E) : Continuous (fun x : E => Real.sin ⟪t, x⟫) :=
    Real.continuous_sin.comp (continuous_const.inner continuous_id)
  have hcb (t : E) : ∃ C, ∀ x : E, |Real.cos ⟪t, x⟫| ≤ C := ⟨1, fun _ => Real.abs_cos_le_one _⟩
  have hsb (t : E) : ∃ C, ∀ x : E, |Real.sin ⟪t, x⟫| ≤ C := ⟨1, fun _ => Real.abs_sin_le_one _⟩
  have hcc := ringStep_pair_integral_eq_of_continuous K hs _ _ (hc t₁) (hc t₂) (hcb t₁) (hcb t₂)
  have hss :=
    ringStep_pair_integral_eq_of_continuous K hs _ _ (hs_cont t₁) (hs_cont t₂) (hsb t₁) (hsb t₂)
  have hcs :=
    ringStep_pair_integral_eq_of_continuous K hs _ _ (hc t₁) (hs_cont t₂) (hcb t₁) (hsb t₂)
  have hsc :=
    ringStep_pair_integral_eq_of_continuous K hs _ _ (hs_cont t₁) (hc t₂) (hsb t₁) (hcb t₂)
  have h1cc := integrable_ringStep_mul s (hc t₁).measurable (hc t₂).measurable zero_le_one
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)
  have h1ss := integrable_ringStep_mul s (hs_cont t₁).measurable (hs_cont t₂).measurable zero_le_one
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)
  have h1cs := integrable_ringStep_mul s (hc t₁).measurable (hs_cont t₂).measurable zero_le_one
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _)
  have h1sc := integrable_ringStep_mul s (hs_cont t₁).measurable (hc t₂).measurable zero_le_one
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_cos_le_one _)
  have hre1 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ -
          Real.sin ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ)) ν :=
    (h1cc.1.sub h1ss.1).ofReal
  have him1 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ +
          Real.sin ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) * Complex.I) ν :=
    (h1cs.1.add h1sc.1).ofReal.mul_const Complex.I
  have hre2 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ -
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ : ℝ) : ℂ)) ν :=
    (h1cc.2.sub h1ss.2).ofReal
  have him2 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ +
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ : ℝ) : ℂ) * Complex.I) ν :=
    (h1cs.2.add h1sc.2).ofReal.mul_const Complex.I
  dsimp only
  rw [integral_add hre1 him1, integral_add hre2 him2,
    integral_mul_const, integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_sub h1cc.1 h1ss.1, integral_sub h1cc.2 h1ss.2,
    integral_add h1cs.1 h1sc.1, integral_add h1cs.2 h1sc.2, hcc, hss, hcs, hsc]

private theorem ringStep_charFunDual_eq (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)))) :
    charFunDual (((sphereMeasure (2 * K + 3)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
      (fun p => (p.1, ringStep s p.1 p.2))) L =
    charFunDual (((sphereMeasure (2 * K + 3)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
      (fun p => (ringStep s p.1 p.2, p.1))) L := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inr ℝ E E)
  let t₁ : E := (InnerProductSpace.toDual ℝ E).symm L₁
  let t₂ : E := (InnerProductSpace.toDual ℝ E).symm L₂
  have hL_eq (x y : E) : L (x, y) = ⟪t₁, x⟫ + ⟪t₂, y⟫ := by
    have hsplit : (x, y) = (x, (0 : E)) + ((0 : E), y) := by
      ext <;> simp
    rw [hsplit, map_add]
    have h1 : L (x, 0) = L₁ x := rfl
    have h2 : L (0, y) = L₂ y := rfl
    rw [h1, h2]
    have ht1 : ⟪t₁, x⟫ = L₁ x := by simp [t₁]
    have ht2 : ⟪t₂, y⟫ = L₂ y := by simp [t₂]
    rw [ht1, ht2]
  have hmp1 : Measurable (fun p : E × E => (p.1, ringStep s p.1 p.2)) :=
    measurable_fst.prodMk (measurable_ringStep.comp (measurable_const.prodMk measurable_id))
  have hmp2 : Measurable (fun p : E × E => (ringStep s p.1 p.2, p.1)) :=
    (measurable_ringStep.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst
  have hchar_cont : Continuous (fun x : E × E => Complex.exp ((L x : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hmp1.aemeasurable hchar_cont.aestronglyMeasurable,
    integral_map hmp2.aemeasurable hchar_cont.aestronglyMeasurable]
  have hexp_split (x y : E) :
      Complex.exp ((L (x, y) : ℝ) * Complex.I) =
        ((Real.cos ⟪t₁, x⟫ * Real.cos ⟪t₂, y⟫ - Real.sin ⟪t₁, x⟫ * Real.sin ⟪t₂, y⟫ : ℝ) : ℂ) +
        ((Real.cos ⟪t₁, x⟫ * Real.sin ⟪t₂, y⟫ + Real.sin ⟪t₁, x⟫ * Real.cos ⟪t₂, y⟫ : ℝ) : ℂ) *
          Complex.I := by
    rw [hL_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_mul_I,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [hexp_split]
  exact ringStep_charFunDual_re_im_eq K hs t₁ t₂

/-- Symmetry of `(x, ringStep s x h)` under `sphereMeasure (2 K + 3) × stdGaussian`: the joint
law of `(x, ringStep s x h)` equals the joint law of `(ringStep s x h, x)` for all `s ∈ [-1, 1]`. -/
theorem ringStep_joint_symm (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (p.1, ringStep s p.1 p.2)) =
      ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (ringStep s p.1 p.2, p.1)) := by
  apply Measure.ext_of_charFunDual
  ext L
  exact ringStep_charFunDual_eq K hs L

/-- Marginal invariance of `ringStep`: for `x ~ sphereMeasure (2 K + 3)` and independent
`h ~ stdGaussian`, `ringStep s x h` has distribution `sphereMeasure (2 K + 3)`. -/
theorem ringStep_map_eq_sphereMeasure (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => ringStep s p.1 p.2) =
      sphereMeasure (2 * K + 3) := by
  have hsym := congr_arg (Measure.map Prod.fst) (ringStep_joint_symm K hs)
  have hmp1 : Measurable (fun p : EuclideanSpace ℝ (Fin (2 * K + 3)) ×
      EuclideanSpace ℝ (Fin (2 * K + 3)) => (p.1, ringStep s p.1 p.2)) :=
    measurable_fst.prodMk (measurable_ringStep.comp (measurable_const.prodMk measurable_id))
  have hmp2 : Measurable (fun p : EuclideanSpace ℝ (Fin (2 * K + 3)) ×
      EuclideanSpace ℝ (Fin (2 * K + 3)) => (ringStep s p.1 p.2, p.1)) :=
    (measurable_ringStep.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst
  rw [Measure.map_map measurable_fst hmp1, Measure.map_map measurable_fst hmp2] at hsym
  have hfst : ((sphereMeasure (2 * K + 3)).prod
      (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map Prod.fst =
      sphereMeasure (2 * K + 3) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact hsym.symm.trans hfst

/-- Self-adjointness of `ringAvg s` on bounded measurable functions. -/
theorem integral_sphereMeasure_ringAvg_symm (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * ringAvg s g x ∂sphereMeasure (2 * K + 3) =
      ∫ x, ringAvg s f x * g x ∂sphereMeasure (2 * K + 3) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  let E := EuclideanSpace ℝ (Fin (2 * K + 3))
  have hmp1 : Measurable (fun p : E × E => (p.1, ringStep s p.1 p.2)) :=
    measurable_fst.prodMk (measurable_ringStep.comp (measurable_const.prodMk measurable_id))
  have hmp2 : Measurable (fun p : E × E => (ringStep s p.1 p.2, p.1)) :=
    (measurable_ringStep.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst
  have hfg_m : Measurable (fun q : E × E => f q.1 * g q.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have heq := congr_arg (fun ν => ∫ q : E × E, f q.1 * g q.2 ∂ν) (ringStep_joint_symm K hs)
  rw [integral_map hmp1.aemeasurable hfg_m.aestronglyMeasurable,
    integral_map hmp2.aemeasurable hfg_m.aestronglyMeasurable] at heq
  dsimp only at heq
  have ⟨hint1, hint2⟩ := integrable_ringStep_mul s hf hg hCf0 hCf hCg
  rw [integral_prod _ hint1, integral_prod _ hint2] at heq
  simpa only [ringAvg, integral_const_mul, integral_mul_const] using heq

/-- Marginal integral invariance of `ringAvg s` on bounded measurable functions. -/
theorem integral_sphereMeasure_ringAvg (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hf : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ x, ringAvg s f x ∂sphereMeasure (2 * K + 3) = ∫ x, f x ∂sphereMeasure (2 * K + 3) := by
  have h := integral_sphereMeasure_ringAvg_symm K hs (f := fun _ => (1 : ℝ)) (g := f)
    measurable_const hf ⟨1, fun _ => by norm_num⟩ hfb
  have hone : ∀ x : EuclideanSpace ℝ (Fin (2 * K + 3)), ringAvg s (fun _ => (1 : ℝ)) x = 1 :=
    fun x => by simp [ringAvg, integral_const]
  simpa [hone] using h

end Cslib.Communication.SignRankIntersection
