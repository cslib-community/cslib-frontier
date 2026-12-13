/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform sphere measure, Gaussian polar decomposition, and Gegenbauer normalizing constant

Defines the uniform probability measure `sphereMeasure d` on the unit sphere in
`EuclideanSpace ℝ (Fin d)` as the radial pushforward of `stdGaussian`, proves `O(d)`-invariance
and Householder transitiveness (`exists_linearIsometryEquiv_e0`), establishes Gaussian density
and polar decomposition (`stdGaussian_eq_withDensity`, `stdGaussian_polar_factor`,
`integral_stdGaussian_normalize_norm`), and bounds the odd-dimensional Gegenbauer normalizing
constant `gegenbauerNormConst`.
-/

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Cslib.Communication.SignRankIntersection

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- The uniform probability measure on the unit sphere in `EuclideanSpace ℝ (Fin d)`, defined as
the pushforward of the standard Gaussian measure under radial normalization. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec

/-- Unfolding lemma for `sphereMeasure d` as the radial pushforward of `stdGaussian`. -/
theorem sphereMeasure_def (d : ℕ) :
    sphereMeasure d = (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec := by
  unfold sphereMeasure
  rfl

theorem measurable_normalizeVec (d : ℕ) : Measurable (@normalizeVec d) := by
  unfold normalizeVec
  fun_prop

instance isProbabilityMeasure_sphereMeasure (d : ℕ) : IsProbabilityMeasure (sphereMeasure d) :=
  ⟨by rw [sphereMeasure, Measure.map_apply (measurable_normalizeVec d) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

theorem stdGaussian_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hd⟩
    simp [e0] at this
  have hsub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | ⟪e0, x⟫ ∈ ({0} : Set ℝ)} := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    simp
  have hle := (measure_mono hsub).trans
    (stdGaussian_inner_mem_le he0 (measurableSet_singleton (0 : ℝ)))
  rw [Real.volume_singleton, mul_zero] at hle
  exact le_antisymm hle bot_le

theorem ae_ne_zero_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  rw [ae_iff]
  simpa using stdGaussian_singleton_zero_eq_zero hd

theorem ae_norm_eq_one_sphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂sphereMeasure d, ‖x‖ = 1 := by
  unfold sphereMeasure
  rw [ae_map_iff (measurable_normalizeVec d).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_ne_zero_stdGaussian hd] with x hx
  simp [normalizeVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- `sphereMeasure d` is invariant under every linear isometry equivalence (`O(d)`-invariance). -/
theorem sphereMeasure_map_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (sphereMeasure d).map U = sphereMeasure d := by
  unfold sphereMeasure
  rw [Measure.map_map U.continuous.measurable (measurable_normalizeVec d)]
  have hcomp : (⇑U ∘ normalizeVec) = normalizeVec ∘ ⇑U := by
    ext x
    simp [normalizeVec, map_smul, U.norm_map]
  rw [hcomp, ← Measure.map_map (measurable_normalizeVec d) U.continuous.measurable,
    stdGaussian_map U]

/-- Explicit Householder reflection sending `e₀` to any unit vector `x`. -/
theorem exists_linearIsometryEquiv_e0 {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ 1) = x := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases hxe : x = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [e0, hxe]⟩
  · set v : EuclideanSpace ℝ (Fin d) := e0 - x
    have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxe)
    have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun y => y - (2 * ⟪v, y⟫ / ‖v‖ ^ 2) • v
        map_add' := fun y z => by
          rw [inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c y => by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
          congr 2
          ring }
    have hnorm : ∀ y, ‖f y‖ = ‖y‖ := by
      intro y
      have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm y v]
        field_simp [hvn]
        ring
      nlinarith [norm_nonneg (f y), norm_nonneg y]
    have hinv : ∀ y, f (f y) = y := by
      intro y
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hcoef : 2 * (⟪v, y⟫ - 2 * ⟪v, y⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * ⟪v, y⟫ / ‖v‖ ^ 2) := by
        field_simp [hvn]
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
    let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { e with norm_map' := hnorm }
    refine ⟨U, ?_⟩
    change f e0 = x
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    have hvsq : ‖v‖ ^ 2 = 2 * ⟪v, e0⟫ := by
      have h1 : ‖v‖ ^ 2 = ‖e0‖ ^ 2 - 2 * ⟪e0, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real e0 x
      have h2 : ⟪v, e0⟫ = ‖e0‖ ^ 2 - ⟪x, e0⟫ := by
        simp only [v, inner_sub_left, real_inner_self_eq_norm_sq]
      rw [he0, one_pow] at h1 h2
      rw [hx, one_pow] at h1
      have hcomm : ⟪e0, x⟫ = ⟪x, e0⟫ := real_inner_comm x e0
      linarith
    have hcoef : 2 * ⟪v, e0⟫ / ‖v‖ ^ 2 = 1 := by
      rw [hvsq, div_self (hvsq ▸ hvn)]
    rw [hcoef, one_smul]
    simp [v]

/-! ### Gaussian density and polar decomposition -/

private theorem pi_gaussianReal_eq_withDensity (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin d → ℝ =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-(∑ i : Fin d, x i ^ 2) / 2))) := by
  have hpdf_eq (x : Fin d → ℝ) :
      ∏ i : Fin d, gaussianPDFReal 0 1 (x i) =
        (√(2 * π))⁻¹ ^ d * Real.exp (-(∑ i : Fin d, x i ^ 2) / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [← sum_div, ← sum_neg_distrib]
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin d → ℝ,
      (Set.univ.pi s).indicator
        (fun x => ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-(∑ i : Fin d, x i ^ 2) / 2))) x =
      ENNReal.ofReal (∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ← hpdf_eq]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hprod0 : ∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i) = 0 :=
        prod_eq_zero (mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hprod0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  have hint_i (i : Fin d) : Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume :=
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint_prod : Integrable (fun x : Fin d → ℝ =>
      ∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i)) volume :=
    Integrable.fintype_prod hint_i
  have hnn_prod : ∀ x : Fin d → ℝ,
      0 ≤ ∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i) := fun x =>
    prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall hnn_prod)]
  have hvol_pi : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d => volume := rfl
  rw [hvol_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _]
  refine prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  have hind_i (t : ℝ) : (s i).indicator (gaussianPDF 0 1) t =
      ENNReal.ofReal ((s i).indicator (gaussianPDFReal 0 1) t) := by
    by_cases ht : t ∈ s i
    · simp [ht, gaussianPDF]
    · simp [ht]
  simp_rw [hind_i]
  exact ofReal_integral_eq_lintegral_ofReal (hint_i i)
    (Filter.Eventually.of_forall fun t =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _)

theorem stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity]
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hcomp : (fun x : Fin d → ℝ =>
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-(∑ i : Fin d, x i ^ 2) / 2))) =
      f ∘ WithLp.toLp 2 := by
    ext x
    simp only [f, Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [hcomp]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := PiLp.volume_preserving_toLp (Fin d)
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs),
    withDensity_apply _ hs]
  have h1 := hmp.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding f s
  exact h1

private theorem stdGaussian_eq_map_toSphere_prod_withDensity (m : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      (((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere).prod
        ((Measure.volumeIoiPow m).withDensity fun r =>
          ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r.val ^ 2 / 2)))).map
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (m + 1)))).symm) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have : Nontrivial E :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h0 => by
      simpa using congr_fun (congr_arg WithLp.ofLp h0) 0⟩⟩
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r ^ 2 / 2))
  have hρ : Measurable ρ := ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow m
  let νR : Measure (Set.Ioi (0 : ℝ)) := μR.withDensity (fun r => ρ r.val)
  let φ : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → E :=
    Subtype.val ∘ (homeomorphUnitSphereProd E).symm
  have hφ_meas : Measurable φ :=
    measurable_subtypeVal.comp (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hφ_norm (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : ‖φ p‖ = p.2.val := by
    simp [φ, homeomorphUnitSphereProd, norm_smul, abs_of_pos p.2.property.out]
  have hmp := (show Module.finrank ℝ E - 1 = m by simp [E]) ▸
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hφ_vol : (μS.prod μR).map φ = volume := by
    have hsymm : (μS.prod μR).map (homeomorphUnitSphereProd E).symm = volume.comap Subtype.val :=
      (hmp.symm (homeomorphUnitSphereProd E).toMeasurableEquiv).map_eq
    rw [show φ = Subtype.val ∘ (homeomorphUnitSphereProd E).symm from rfl,
      ← Measure.map_map measurable_subtypeVal
        (homeomorphUnitSphereProd E).symm.continuous.measurable,
      hsymm, (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).map_comap,
      Subtype.range_coe, restrict_compl_singleton]
  rw [show μS.prod νR = (μS.prod μR).withDensity (fun p => ρ p.2.val) from
    prod_withDensity_right (hρ.comp measurable_subtypeVal), stdGaussian_eq_withDensity (m + 1)]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
    ← hφ_vol]
  change ∫⁻ x in s, (ρ ∘ norm) x ∂(μS.prod μR).map φ = _
  rw [setLIntegral_map hs (hρ.comp continuous_norm.measurable) hφ_meas]
  exact setLIntegral_congr_fun (hφ_meas hs) fun p _ => by simp [hφ_norm p]

private theorem stdGaussian_map_norm_eq_withDensity (m : ℕ)
    (νR : Measure (Set.Ioi (0 : ℝ)))
    (hνR : νR = (Measure.volumeIoiPow m).withDensity fun r =>
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r.val ^ 2 / 2)))
    (cS : ℝ≥0∞)
    (hrad : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      (cS • νR).map Subtype.val) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      (cS * ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1))) •
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun r => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2))) := by
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r ^ 2 / 2))
  have hρ : Measurable ρ := ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  have hm1 : Measurable fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_subtypeVal.pow_const _)
  have hm2 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  have hmc := (MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).map_comap
    (volume : Measure ℝ)
  rw [Subtype.range_coe] at hmc
  rw [hrad]
  ext s hs
  rw [Measure.map_apply measurable_subtypeVal hs, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, withDensity_apply _ hs, ← hmc, setLIntegral_map hs hm2 measurable_subtypeVal,
    show νR = (volume.comap Subtype.val).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) * ρ r.val) from by
        rw [hνR]
        exact (withDensity_mul _ hm1 (hρ.comp measurable_subtypeVal)).symm,
    withDensity_apply _ (measurable_subtypeVal hs), mul_assoc,
    ← lintegral_const_mul _ (show Measurable fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (r.val ^ m * Real.exp (-r.val ^ 2 / 2)) from
        hm2.comp measurable_subtypeVal)]
  congr 1
  refine setLIntegral_congr_fun (measurable_subtypeVal hs) fun r _ => ?_
  dsimp only [ρ]
  rw [← ENNReal.ofReal_mul (pow_nonneg r.property.out.le _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Polar decomposition of `stdGaussian` in dimension `m + 1`: independence of norm and direction
`(‖x‖, normalizeVec x)` together with the radial density `r ^ m * exp (-r ^ 2 / 2)` on `(0, ∞)`. -/
theorem stdGaussian_polar_factor (m : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (‖x‖, normalizeVec x)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm).prod (sphereMeasure (m + 1)) ∧
    ∃ c : ℝ≥0∞, (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      c • (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have : Nontrivial E :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h0 => by
      simpa using congr_fun (congr_arg WithLp.ofLp h0) 0⟩⟩
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let νR : Measure (Set.Ioi (0 : ℝ)) := (Measure.volumeIoiPow m).withDensity fun r =>
    ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r.val ^ 2 / 2))
  let φ : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → E :=
    Subtype.val ∘ (homeomorphUnitSphereProd E).symm
  have hφ_meas : Measurable φ :=
    measurable_subtypeVal.comp (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hφ_norm (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : ‖φ p‖ = p.2.val := by
    simp [φ, homeomorphUnitSphereProd, norm_smul, abs_of_pos p.2.property.out]
  have hφ_dir (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : normalizeVec (φ p) = p.1.val := by
    simp [φ, homeomorphUnitSphereProd, normalizeVec, norm_smul, abs_of_pos p.2.property.out,
      smul_smul, inv_mul_cancel₀ p.2.property.out.ne']
  have hstd : stdGaussian E = (μS.prod νR).map φ :=
    stdGaussian_eq_map_toSphere_prod_withDensity m
  have hcS0 : μS Set.univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure E)))
  have hcSt : μS Set.univ ≠ ⊤ := measure_ne_top μS Set.univ
  have hprod_one : μS Set.univ * νR Set.univ = 1 := by
    simpa [hstd, Measure.map_apply hφ_meas .univ, ← univ_prod_univ, Measure.prod_prod] using
      (measure_univ : (stdGaussian E) Set.univ = 1)
  let μS₁ : Measure (Metric.sphere (0 : E) 1) := (μS Set.univ)⁻¹ • μS
  let νR₁ : Measure (Set.Ioi (0 : ℝ)) := (μS Set.univ) • νR
  have : IsProbabilityMeasure μS₁ := ⟨by simp [μS₁, ENNReal.inv_mul_cancel hcS0 hcSt]⟩
  have : IsProbabilityMeasure νR₁ := ⟨by simp [νR₁, hprod_one]⟩
  have hstd₁ : stdGaussian E = (μS₁.prod νR₁).map φ := by
    rw [hstd, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.inv_mul_cancel hcS0 hcSt, one_smul]
  have hsph : sphereMeasure (m + 1) = μS₁.map Subtype.val := by
    rw [sphereMeasure, hstd₁, Measure.map_map (measurable_normalizeVec (m + 1)) hφ_meas,
      show normalizeVec ∘ φ = Subtype.val ∘ Prod.fst from funext hφ_dir,
      ← Measure.map_map measurable_subtypeVal measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hrad : (stdGaussian E).map norm = νR₁.map Subtype.val := by
    rw [hstd₁, Measure.map_map continuous_norm.measurable hφ_meas,
      show norm ∘ φ = Subtype.val ∘ Prod.snd from funext hφ_norm,
      ← Measure.map_map measurable_subtypeVal measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul]
  refine ⟨?_, μS Set.univ * ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1)),
    stdGaussian_map_norm_eq_withDensity m νR rfl (μS Set.univ) hrad⟩
  rw [hsph, hrad, hstd₁, Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    ← Measure.prod_swap,
    Measure.map_map (continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))) hφ_meas,
    Measure.map_map
      ((continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))).comp hφ_meas)
      measurable_swap]
  congr 1
  exact funext fun p => Prod.ext (hφ_norm p.swap) (hφ_dir p.swap)

/-- Independence of direction `normalizeVec x` and radius `‖x‖` under `stdGaussian`. -/
theorem integral_stdGaussian_normalize_norm {d : ℕ} (hd : 1 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hΨ : Measurable Ψ)
    (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, Ψ (normalizeVec x, ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ u, ∫ z, Ψ (u, ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂sphereMeasure d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨B, hB⟩ := hbd
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (normalizeVec x, ‖x‖)) =
      (sphereMeasure (m + 1)).prod ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm) := by
    rw [← Measure.prod_swap, ← (stdGaussian_polar_factor m).1,
      Measure.map_map measurable_swap
        (continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1)))]
    rfl
  rw [← integral_map
      ((measurable_normalizeVec (m + 1)).prodMk continuous_norm.measurable).aemeasurable
      hΨ.aestronglyMeasurable, hmap,
    integral_prod _ (Integrable.of_bound hΨ.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact integral_map continuous_norm.measurable.aemeasurable
    (hΨ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-! ### Gegenbauer normalizing constant and radial density in odd dimension `2 K + 3` -/

/-- Normalizing constant `(∫_{-1}^1 (1 - s²) ^ K ds)⁻¹` for the Gegenbauer weight on `[-1, 1]`. -/
@[expose] noncomputable def gegenbauerNormConst (K : ℕ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ K)⁻¹

theorem integral_one_sub_sq_pow_ge (K : ℕ) :
    ((K : ℝ) + 1)⁻¹ ≤ ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ K := by
  have hcont : Continuous (fun s : ℝ => (1 - s ^ 2) ^ K) := by fun_prop
  have hci (a b : ℝ) : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ K) volume a b :=
    hcont.intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hci (-1) 0) (hci 0 1)
  have hneg : 0 ≤ ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ K :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
      pow_nonneg (by nlinarith [hs.1, hs.2]) K
  have hpos : ((K : ℝ) + 1)⁻¹ ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ K := by
    have hci1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ K) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ => (1 - s) ^ K).intervalIntegrable 0 1
    have hcomp : ∫ s in (0 : ℝ)..1, (1 - s) ^ K ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ K :=
      intervalIntegral.integral_mono_on (by norm_num) hci1 (hci 0 1) fun s hs =>
        pow_le_pow_left₀ (by linarith [hs.2]) (by nlinarith [hs.1, hs.2]) K
    have heval : ∫ s in (0 : ℝ)..1, (1 - s) ^ K = ((K : ℝ) + 1)⁻¹ := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun t => t ^ K) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at h1
      rw [h1, integral_pow]
      simp
    linarith
  linarith

theorem gegenbauerNormConst_pos (K : ℕ) : 0 < gegenbauerNormConst K := by
  unfold gegenbauerNormConst
  exact inv_pos.mpr (lt_of_lt_of_le (by positivity) (integral_one_sub_sq_pow_ge K))

theorem gegenbauerNormConst_le (K : ℕ) : gegenbauerNormConst K ≤ (K : ℝ) + 1 := by
  unfold gegenbauerNormConst
  rw [← inv_inv ((K : ℝ) + 1)]
  exact inv_anti₀ (by positivity) (integral_one_sub_sq_pow_ge K)

end Cslib.Communication.SignRankIntersection
