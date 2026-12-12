/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform sphere measure, Gaussian polar decomposition, and spherical ring averaging

This file sets up the rotational-symmetry measure-theoretic infrastructure used in the continuous
Forster lower bound for intersections of halfspaces following [BunJuvekar2026].

For ambient dimension `d`, we define the uniform probability measure `sphereMeasure d` on the unit
sphere in `EuclideanSpace ℝ (Fin d)` as the pushforward of `stdGaussian` under radial
normalization `x ↦ ‖x‖⁻¹ • x`. Using Mathlib's `stdGaussian_map` and polar decomposition
`Measure.measurePreserving_homeomorphUnitSphereProd`, we establish:

* `O(d)`-invariance of `sphereMeasure d` (`sphereMeasure_map_linearIsometryEquiv`) and an explicit
  Householder reflection sending `e₀` to any unit vector (`exists_linearIsometryEquiv_e0`).
* Independence of direction and radius under `stdGaussian` (`integral_stdGaussian_normalize_norm`).
* For odd dimension `d = 2 K + 3`, exact disintegration of `sphereMeasure (2 K + 3)` along the
  first coordinate `s ∈ [-1, 1]` with Gegenbauer density `gegenbauerNormConst K * (1 - s²) ^ K`
  (`integral_sphereMeasure_disintegrate_e0`), where `0 < gegenbauerNormConst K ≤ K + 1`.
  The law `sphereMeasure_eq_map_latitudePoint` realizes this as a pushforward of independent
  `latitudeMeasure K` and `sphereMeasure (2 K + 2)` samples.
* Symmetry and marginal invariance of the spherical ring averaging operator `ringAvg s`
  (`ringStep_map_eq_sphereMeasure`, `integral_sphereMeasure_ringAvg_symm`).

## Main definitions

* `Cslib.Communication.SignRankIntersection.normalizeVec`: radial normalization `x ↦ ‖x‖⁻¹ • x`.
* `Cslib.Communication.SignRankIntersection.sphereMeasure`: uniform probability measure on the
  unit sphere in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.Communication.SignRankIntersection.gegenbauerNormConst`: normalizing constant
  `(∫_{-1}^1 (1 - s²) ^ K ds)⁻¹`.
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

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- The uniform probability measure on the unit sphere in `EuclideanSpace ℝ (Fin d)`, defined as
the pushforward of the standard Gaussian measure under radial normalization. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec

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
          rw [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun c y => by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
          congr 2; ring }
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
        field_simp [hvn]; ring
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
    by_cases ht : t ∈ s i <;> simp [ht, gaussianPDF]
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
  have hf_meas : Measurable f := by unfold f; fun_prop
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

private theorem one_sub_sq_nonneg {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 1) : 0 ≤ 1 - s ^ 2 := by
  nlinarith

private theorem one_sub_sq_pos {s : ℝ} (h1 : -1 < s) (h2 : s < 1) : 0 < 1 - s ^ 2 := by
  nlinarith

private theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = (x * √x)⁻¹ := by
  rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private theorem exp_neg_sq_div_two_mul (a b : ℝ) :
    Real.exp (-a ^ 2 / 2) * Real.exp (-b ^ 2 / 2) = Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
  rw [← Real.exp_add]; congr 1; ring

private theorem stdGaussian_polar {d : ℕ} (hd : 1 ≤ d)
    {F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hF : Measurable F) (hFbd : ∃ C, ∀ p, |F p| ≤ C) :
    let E := EuclideanSpace ℝ (Fin d)
    let ρ : ℝ → ℝ := fun r => (√(2 * π))⁻¹ ^ d * Real.exp (-r ^ 2 / 2)
    let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
    let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow (d - 1)
    Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        ρ p.2.val * F (p.1.val, p.2.val)) (μS.prod μR) ∧
      ∫ x, F (normalizeVec x, ‖x‖) ∂stdGaussian E =
        ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
          ρ p.2.val * F (p.1.val, p.2.val) ∂(μS.prod μR) := by
  intro E ρ μS μR
  have : Nontrivial E :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h0 => by
      simpa using congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hd⟩⟩⟩
  have hρ_nn (r : ℝ) : 0 ≤ ρ r :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) _) (Real.exp_nonneg _)
  have hρ_meas : Measurable ρ :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_id.pow_const 2).neg).div_const 2))
  have hmp := (show Module.finrank ℝ E - 1 = d - 1 by simp [E]) ▸
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl
  have hint : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      ρ p.2.val * F (p.1.val, p.2.val)) (μS.prod μR) := by
    obtain ⟨C, hC⟩ := hFbd
    have h1 : Integrable (fun x : E => ρ ‖x‖) volume := by
      rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
      refine (Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, ρ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
        EuclideanSpace.norm_sq_eq]
      congr 2
      simp only [Real.norm_eq_abs, sq_abs, ← sum_div, ← sum_neg_distrib]
    have h2 : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => ρ p.2.val)
        (μS.prod μR) := by
      rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _),
        show (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => ρ p.2.val) ∘
            ⇑(homeomorphUnitSphereProd E) = (fun x : E => ρ ‖x‖) ∘ Subtype.val by
          ext x
          simp [homeomorphUnitSphereProd],
        ← hemb.integrable_map_iff, hemb.map_comap]
      exact h1.integrableOn
    have hm_prod : Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        ρ p.2.val * F (p.1.val, p.2.val)) :=
      (hρ_meas.comp (measurable_subtypeVal.comp measurable_snd)).mul
        (hF.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
          (measurable_subtypeVal.comp measurable_snd)))
    refine (h2.const_mul C).mono' hm_prod.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (p.1.val, p.2.val)) (hρ_nn _)
  refine ⟨hint, ?_⟩
  rw [stdGaussian_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x : E => ENNReal.ofReal (ρ ‖x‖)) from
        ENNReal.continuous_ofReal.measurable.comp (hρ_meas.comp continuous_norm.measurable))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul]
  rw [← setIntegral_univ, ← setIntegral_congr_set (MeasureTheory.ae_eq_univ.2
    (compl_compl ({0} : Set E) ▸ (measure_singleton (0 : E) : (volume : Measure E) {0} = 0)))]
  have hmc := hemb.map_comap (volume : Measure E)
  rw [Subtype.range_coe] at hmc
  rw [← hmc, hemb.integral_map, ← hmp.integral_comp (Homeomorph.measurableEmbedding _)
    (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => ρ p.2.val * F (p.1.val, p.2.val))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [homeomorphUnitSphereProd, normalizeVec]

/-- Independence of direction `normalizeVec x` and radius `‖x‖` under `stdGaussian`. -/
theorem integral_stdGaussian_normalize_norm {d : ℕ} (hd : 1 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hΨ : Measurable Ψ)
    (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, Ψ (normalizeVec x, ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ u, ∫ z, Ψ (u, ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂sphereMeasure d := by
  obtain ⟨B, hB⟩ := hbd
  let E := EuclideanSpace ℝ (Fin d)
  let ρ : ℝ → ℝ := fun r => (√(2 * π))⁻¹ ^ d * Real.exp (-r ^ 2 / 2)
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow (d - 1)
  have hpolar (F : E × ℝ → ℝ) (hF : Measurable F) (hFbd : ∃ C, ∀ p, |F p| ≤ C) :=
    stdGaussian_polar hd hF hFbd
  have hprod_one : (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS) *
      (∫ r : Set.Ioi (0 : ℝ), ρ r.val ∂μR) = 1 := by
    have ⟨hi, he⟩ := hpolar (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    rw [integral_prod _ hi] at he
    simp only [integral_const, probReal_univ, mul_one, smul_eq_mul] at he ⊢
    linarith
  have hS0_pos : 0 < ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS := by
    have : Nontrivial E := by
      refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_⟩⟩
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hd⟩
      simp at this
    simp only [integral_const, smul_eq_mul, mul_one]
    have hne : μS ≠ 0 := Measure.toSphere_ne_zero (μ := (volume : Measure E))
    have htop : μS univ ≠ ⊤ := measure_ne_top μS univ
    have h0 : μS univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hne
    exact ENNReal.toReal_pos h0 htop
  have hR0_eq : ∫ r : Set.Ioi (0 : ℝ), ρ r.val ∂μR =
      (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_one
  have hrad (g : ℝ → ℝ) (hg : Measurable g) (hgbd : ∃ C, ∀ r, |g r| ≤ C) :
      ∫ z, g ‖z‖ ∂stdGaussian E =
        (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS) *
          ∫ r : Set.Ioi (0 : ℝ), ρ r.val * g r.val ∂μR := by
    have ⟨hi, he⟩ := hpolar (fun p => g p.2) (hg.comp measurable_snd)
      (let ⟨C, hC⟩ := hgbd; ⟨C, fun p => hC p.2⟩)
    dsimp only at hi he
    rw [he, integral_prod _ hi]
    simp only [integral_const, smul_eq_mul, mul_one]
    rfl
  have hsph (f : E → ℝ) (hf : Measurable f) (hfbd : ∃ C, ∀ u, |f u| ≤ C) :
      ∫ u, f u ∂sphereMeasure d =
        (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS)⁻¹ *
          ∫ u : Metric.sphere (0 : E) 1, f u.val ∂μS := by
    unfold sphereMeasure
    rw [integral_map (measurable_normalizeVec d).aemeasurable hf.aestronglyMeasurable]
    have ⟨hi, he⟩ := hpolar (fun p => f p.1) (hf.comp measurable_fst)
      (let ⟨C, hC⟩ := hfbd; ⟨C, fun p => hC p.1⟩)
    dsimp only at hi he
    rw [he, integral_prod _ hi]
    simp_rw [integral_mul_const]
    rw [hR0_eq, integral_const_mul]
  have ⟨hiΨ, heΨ⟩ := hpolar Ψ hΨ ⟨B, hB⟩
  dsimp only at hiΨ heΨ
  rw [heΨ, integral_prod _ hiΨ]
  have hinner_meas : Measurable (fun u : E => ∫ z, Ψ (u, ‖z‖) ∂stdGaussian E) := by
    have hm : Measurable (Function.uncurry fun u z : E => Ψ (u, ‖z‖)) :=
      hΨ.comp (measurable_fst.prodMk (continuous_norm.measurable.comp measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hinner_bd : ∃ C, ∀ u : E, |∫ z, Ψ (u, ‖z‖) ∂stdGaussian E| ≤ C :=
    ⟨B, fun u => (abs_integral_le_integral_abs).trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const B) (Filter.Eventually.of_forall fun z => hB (u, ‖z‖))).trans
        (by rw [integral_const, probReal_univ, one_smul])⟩
  rw [hsph _ hinner_meas hinner_bd]
  have hsub (u : Metric.sphere (0 : E) 1) :
      ∫ z, Ψ (u.val, ‖z‖) ∂stdGaussian E =
        (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂μS) *
          ∫ r : Set.Ioi (0 : ℝ), ρ r.val * Ψ (u.val, r.val) ∂μR :=
    hrad (fun r => Ψ (u.val, r)) (hΨ.comp (measurable_const.prodMk measurable_id))
      ⟨B, fun r => hB (u.val, r)⟩
  simp_rw [hsub, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hS0_pos.ne', one_mul]
  rfl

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

private theorem abs_ringAvg_le {d : ℕ} {s : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : EuclideanSpace ℝ (Fin d)) : |ringAvg s f x| ≤ C :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const C) (Filter.Eventually.of_forall fun _ => hC _)).trans
      (by rw [integral_const, probReal_univ, one_smul])

private theorem integrable_ringStep_mul {d : ℕ} (s : ℝ)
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
  exact ⟨Integrable.of_bound ((hf.comp measurable_fst).mul (hg.comp hstep)).aestronglyMeasurable
      (Cf * Cg) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0),
    Integrable.of_bound ((hf.comp hstep).mul (hg.comp measurable_fst)).aestronglyMeasurable
      (Cf * Cg) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0)⟩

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
    ext h; simp [ringStep_linearIsometryEquiv]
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
    rw [ae_iff]; simpa using hzero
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

/-- The law of the first coordinate in dimension `2 K + 3`. At `K = 0` its density
is constant on `(-1, 1]`. -/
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
    (pow_nonneg (one_sub_sq_nonneg hs.1.le hs.2) K)), smul_eq_mul]
  ring

instance isProbabilityMeasure_latitudeMeasure (K : ℕ) :
    IsProbabilityMeasure (latitudeMeasure K) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := integral_latitudeMeasure K (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h
  rw [h, gegenbauerNormConst, inv_mul_cancel₀]
  exact (lt_of_lt_of_le (by positivity) (integral_one_sub_sq_pow_ge K)).ne'

/-- Build a point with latitude `s` from an independent equatorial direction `u`. -/
@[expose] noncomputable def latitudePoint (K : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin (2 * K + 2))) : EuclideanSpace ℝ (Fin (2 * K + 3)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp (√(1 - p.1 ^ 2) • p.2)))

private theorem gaussian_split (m : ℕ) :
    let d := m + 1
    let emb : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) :=
      fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
    Measurable emb ∧
      (∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), ‖emb (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2) ∧
      MeasurePreserving emb ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  intro d emb
  have hemb_meas : Measurable emb := by
    refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.cases measurable_fst (fun j => ?_) i
    exact (measurable_pi_apply j).comp
      ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable.comp measurable_snd)
  have hemb_norm_sq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ‖emb (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
    intro t v
    dsimp only [emb]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  -- Standard Gaussian on `E` equals `(gaussianReal 0 1).prod (stdGaussian E')` pushed along `emb`.
  have hmp_split : MeasurePreserving emb
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d => ℝ) 0).symm
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1))
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin d => gaussianReal 0 1) 0).symm
    have h2 : MeasurePreserving
        (Prod.map id (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1))
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
      (MeasurePreserving.id _).prod (measurePreserving_toLp_pi_gaussianReal (Fin m))
    have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        (Measure.pi fun _ : Fin d => gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      measurePreserving_toLp_pi_gaussianReal (Fin d)
    refine ⟨hemb_meas, ?_⟩
    rw [← h3.map_eq, ← h1.map_eq, ← h2.map_eq,
      Measure.map_map hemb_meas h2.measurable,
      Measure.map_map h3.measurable h1.measurable]
    congr 1
    ext ⟨t, v⟩ i
    refine Fin.cases ?_ ?_ i <;> simp [emb, Fin.insertNthEquiv]
  exact ⟨hemb_meas, hemb_norm_sq, hmp_split⟩

theorem measurable_latitudePoint (K : ℕ) : Measurable (latitudePoint K) := by
  have h := (gaussian_split (2 * K + 2)).1
  exact h.comp (measurable_fst.prodMk
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_fst.pow_const 2))).smul measurable_snd))

private theorem integral_map_latitudePoint (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    (hbd : ∃ B, ∀ y, |Φ y| ≤ B) :
    ∫ y, Φ y ∂(((latitudeMeasure K).prod (sphereMeasure (2 * K + 2))).map (latitudePoint K)) =
      ∫ s, ∫ u, Φ (latitudePoint K (s, u)) ∂sphereMeasure (2 * K + 2) ∂latitudeMeasure K := by
  obtain ⟨B, hB⟩ := hbd
  rw [integral_map (measurable_latitudePoint K).aemeasurable hΦ.aestronglyMeasurable]
  exact integral_prod _ (Integrable.of_bound
    (hΦ.comp (measurable_latitudePoint K)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _))

private theorem integral_gaussian_latitude (K : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (hbd : ∃ B, ∀ s, |g s| ≤ B) :
    let m := 2 * K + 2
    ∫ t, ∫ z : EuclideanSpace ℝ (Fin m), g (t / √(t ^ 2 + ‖z‖ ^ 2))
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ∂gaussianReal 0 1 =
      ∫ s, g s ∂latitudeMeasure K := by
  intro m
  -- Radial density of `‖z‖` under `stdGaussian` on `Fin m` is `∝ r^(2K+1) exp(-r²/2)`.
  have hradial_law (F : ℝ → ℝ) (hF : Measurable F) (hFbd : ∃ C, ∀ r, |F r| ≤ C) :
      ∫ z : EuclideanSpace ℝ (Fin m), F ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        ((∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2))⁻¹) *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2) * F r := by
    let E' := EuclideanSpace ℝ (Fin m)
    let ρ' : ℝ → ℝ := fun r => (√(2 * π))⁻¹ ^ m * Real.exp (-r ^ 2 / 2)
    have hraw (G : ℝ → ℝ) (hG : Measurable G) (hGbd : ∃ C, ∀ r, |G r| ≤ C) :
        ∫ z : E', G ‖z‖ ∂stdGaussian E' =
          ((volume : Measure E').toSphere.real univ * (√(2 * π))⁻¹ ^ m) *
            ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2) * G r := by
      have ⟨hint_prod, hpol⟩ := stdGaussian_polar (d := m) (by omega)
        (F := fun p => G p.2) (hG.comp measurable_snd)
        (let ⟨C, hC⟩ := hGbd; ⟨C, fun p => hC p.2⟩)
      have hdim_m : m - 1 = 2 * K + 1 := rfl
      rw [hdim_m] at hint_prod hpol
      rw [hpol, integral_prod _ hint_prod]
      dsimp only
      rw [integral_const, smul_eq_mul]
      have hioi : ∫ r : Set.Ioi (0 : ℝ), ρ' r.val * G r.val ∂Measure.volumeIoiPow (2 * K + 1) =
          (√(2 * π))⁻¹ ^ m *
            ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2) * G r := by
        have hm_ioi :
            Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ (2 * K + 1))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_subtypeVal.pow_const _)
        rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hm_ioi
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hemb := MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))
        have hrew (r : Set.Ioi (0 : ℝ)) :
            (ENNReal.ofReal (r.val ^ (2 * K + 1))).toReal • (ρ' r.val * G r.val) =
              (√(2 * π))⁻¹ ^ m * (r.val ^ (2 * K + 1) * Real.exp (-r.val ^ 2 / 2) * G r.val) := by
          rw [ENNReal.toReal_ofReal (pow_nonneg r.property.out.le _), smul_eq_mul]
          simp only [ρ']; ring
        simp_rw [hrew, integral_const_mul]
        congr 1
        have hmc := hemb.map_comap (volume : Measure ℝ)
        rw [Subtype.range_coe] at hmc
        rw [← hmc, hemb.integral_map]
      rw [hioi]
      ring
    have h1 := hraw (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
    have hconst : (volume : Measure E').toSphere.real univ * (√(2 * π))⁻¹ ^ m =
        (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left h1.symm
    rw [hraw F hF hFbd, hconst]
  -- Evaluate the 2D integral via `t = r * s / √(1 - s²)` and `r = √(1 - s²) * ρ`.
  let cr := (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2))⁻¹
  have h2d (h : ℝ → ℝ) (hh : Measurable h) (hhbd : ∃ C, ∀ s, |h s| ≤ C) :
      ∫ t, ∫ z : EuclideanSpace ℝ (Fin m), h (t / √(t ^ 2 + ‖z‖ ^ 2))
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ∂gaussianReal 0 1 =
        (cr * (√(2 * π))⁻¹ * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2)) *
          ∫ s in (-1 : ℝ)..1, h s * (1 - s ^ 2) ^ K := by
    obtain ⟨C, hC⟩ := hhbd
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hinner (t : ℝ) :
        ∫ z : EuclideanSpace ℝ (Fin m), h (t / √(t ^ 2 + ‖z‖ ^ 2))
            ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
          cr * ∫ r in Set.Ioi (0 : ℝ),
            r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2) * h (t / √(t ^ 2 + r ^ 2)) :=
      hradial_law (fun r => h (t / √(t ^ 2 + r ^ 2)))
        (hh.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2)))))
        ⟨C, fun r => hC _⟩
    simp_rw [hinner, integral_const_mul]
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, gaussianPDFReal]
    have hpull_pi :
        ∫ t : ℝ, (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) *
          ∫ r in Set.Ioi (0 : ℝ),
            r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2) * h (t / √(t ^ 2 + r ^ 2)) =
        (√(2 * π))⁻¹ * ∫ t : ℝ, ∫ r in Set.Ioi (0 : ℝ),
            r ^ (2 * K + 1) * Real.exp (-(t ^ 2 + r ^ 2) / 2) * h (t / √(t ^ 2 + r ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [mul_assoc, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [← exp_neg_sq_div_two_mul t r]; ring
    rw [hpull_pi]
    have hint_r_exp : IntegrableOn (fun r : ℝ => r ^ (2 * K + 1) * Real.exp (-r ^ 2 / 2))
        (Set.Ioi 0) volume := by
      have h1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
        (s := ((2 * K + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * K + 1)])
      refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
      dsimp only
      rw [Real.rpow_natCast]; congr 2; ring
    have hint_t_exp : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) volume := by
      have := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      exact this.congr (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; ring)
    have hint_tr : Integrable (fun p : ℝ × ℝ =>
        p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
          h (p.1 / √(p.1 ^ 2 + p.2 ^ 2)))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (C * Real.exp (-p.1 ^ 2 / 2)) * (p.2 ^ (2 * K + 1) * Real.exp (-p.2 ^ 2 / 2)))
          (volume.prod (volume.restrict (Set.Ioi 0))) :=
        (hint_t_exp.const_mul C).mul_prod hint_r_exp
      have hm_tr : Measurable (fun p : ℝ × ℝ =>
          p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) *
            h (p.1 / √(p.1 ^ 2 + p.2 ^ 2))) :=
        (((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
          ((((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg).div_const 2))).mul
          (hh.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp
            ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))))
      refine hdom.mono' hm_tr.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
        with p hp
      have hr0 : 0 < p.2 := hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _),
        abs_of_pos (Real.exp_pos _), ← exp_neg_sq_div_two_mul p.1 p.2]
      have hnn : 0 ≤ p.2 ^ (2 * K + 1) * (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
        positivity
      calc p.2 ^ (2 * K + 1) * (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) *
            |h (p.1 / √(p.1 ^ 2 + p.2 ^ 2))|
          ≤ p.2 ^ (2 * K + 1) * (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) * C :=
            mul_le_mul_of_nonneg_left (hC _) hnn
        _ = C * Real.exp (-p.1 ^ 2 / 2) * (p.2 ^ (2 * K + 1) * Real.exp (-p.2 ^ 2 / 2)) := by ring
    rw [integral_integral_swap hint_tr]
    have hsubst_t (r : ℝ) (hr : 0 < r) :
        ∫ t : ℝ, r ^ (2 * K + 1) * Real.exp (-(t ^ 2 + r ^ 2) / 2) *
          h (t / √(t ^ 2 + r ^ 2)) =
        ∫ s in Set.Ioo (-1 : ℝ) 1,
          r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-r ^ 2 / (2 * (1 - s ^ 2))) * h s := by
      let φ : ℝ → ℝ := fun s => r * s / √(1 - s ^ 2)
      let φ' : ℝ → ℝ := fun s => r * (1 - s ^ 2) ^ (-(3 / 2 : ℝ))
      have h1ms_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 2 :=
        one_sub_sq_pos hs.1 hs.2
      have hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Set.Ioo (-1 : ℝ) 1) s := by
        intro s hs
        have hpos := h1ms_pos hs
        have hd1 : HasDerivAt (fun x : ℝ => r * x) r s := by
          simpa using (hasDerivAt_id s).const_mul r
        have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
          have := (hasDerivAt_pow 2 s).const_sub (1 : ℝ)
          simpa [Nat.cast_ofNat] using this
        have hd3 : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) ((-2 * s) / (2 * √(1 - s ^ 2))) s := by
          simpa using HasDerivAt.sqrt hd2 hpos.ne'
        have hdiv := hd1.div hd3 (Real.sqrt_pos.mpr hpos).ne'
        refine hdiv.hasDerivWithinAt.congr_deriv ?_
        have hsq : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
        simp only [φ', rpow_neg_three_halves hpos]
        have hsq_ne : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hpos.ne', hsq_ne]
        nlinarith [hsq]
      have hinj : Set.InjOn φ (Set.Ioo (-1 : ℝ) 1) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hp1 := h1ms_pos hs₁
        have hp2 := h1ms_pos hs₂
        have hdiv : s₁ / √(1 - s₁ ^ 2) = s₂ / √(1 - s₂ ^ 2) := by
          simp only [φ] at heq
          have : r * (s₁ / √(1 - s₁ ^ 2)) = r * (s₂ / √(1 - s₂ ^ 2)) := by
            simpa [mul_div_assoc] using heq
          exact mul_left_cancel₀ hr.ne' this
        have hsq_eq : s₁ ^ 2 / (1 - s₁ ^ 2) = s₂ ^ 2 / (1 - s₂ ^ 2) := by
          have := congr_arg (fun z => z ^ 2) hdiv
          simpa [div_pow, Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le] using this
        have hs_sq : s₁ ^ 2 = s₂ ^ 2 := by
          rw [div_eq_div_iff hp1.ne' hp2.ne'] at hsq_eq
          linarith
        have hsign : (0 ≤ s₁ ↔ 0 ≤ s₂) := by
          have h1 : 0 ≤ s₁ ↔ 0 ≤ s₁ / √(1 - s₁ ^ 2) :=
            (div_nonneg_iff.trans
              (by simp [Real.sqrt_pos.mpr hp1, (Real.sqrt_pos.mpr hp1).le])).symm
          have h2 : 0 ≤ s₂ ↔ 0 ≤ s₂ / √(1 - s₂ ^ 2) :=
            (div_nonneg_iff.trans
              (by simp [Real.sqrt_pos.mpr hp2, (Real.sqrt_pos.mpr hp2).le])).symm
          rw [h1, h2, hdiv]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with h | h
        · exact h
        · have : s₁ = 0 := by
            by_cases h0 : 0 ≤ s₁
            · have := hsign.mp h0; linarith
            · have : ¬ 0 ≤ s₂ := mt hsign.mpr h0; linarith
          linarith
      have himg : φ '' Set.Ioo (-1 : ℝ) 1 = Set.univ := by
        ext t
        simp only [Set.mem_image, Set.mem_Ioo, Set.mem_univ, iff_true]
        let s := t / √(t ^ 2 + r ^ 2)
        have hden : 0 < t ^ 2 + r ^ 2 := by positivity
        have hsq_lt : s ^ 2 < 1 := by
          simp only [s, div_pow, Real.sq_sqrt hden.le]
          rw [div_lt_one hden]; nlinarith
        have hs_mem : -1 < s ∧ s < 1 := ⟨by nlinarith, by nlinarith⟩
        refine ⟨s, hs_mem, ?_⟩
        have h1ms : 1 - s ^ 2 = r ^ 2 / (t ^ 2 + r ^ 2) := by
          simp only [s, div_pow, Real.sq_sqrt hden.le]
          field_simp [hden.ne']; ring
        simp only [φ, h1ms, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, s]
        field_simp [hr.ne', (Real.sqrt_pos.mpr hden).ne']
      have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
        (fun t => r ^ (2 * K + 1) * Real.exp (-(t ^ 2 + r ^ 2) / 2) * h (t / √(t ^ 2 + r ^ 2)))
      rw [himg, setIntegral_univ] at hcov
      rw [hcov]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hpos := h1ms_pos hs
      have hφ'_pos : 0 < φ' s := by unfold φ'; positivity
      have hsum_sq : φ s ^ 2 + r ^ 2 = r ^ 2 / (1 - s ^ 2) := by
        simp only [φ, div_pow, mul_pow, Real.sq_sqrt hpos.le]
        field_simp [hpos.ne']; ring
      have hratio : φ s / √(φ s ^ 2 + r ^ 2) = s := by
        rw [hsum_sq, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
        simp only [φ]
        field_simp [hr.ne', (Real.sqrt_pos.mpr hpos).ne']
      rw [abs_of_pos hφ'_pos, smul_eq_mul, hratio, hsum_sq]
      simp only [φ']
      have hpow : r * r ^ (2 * K + 1) = r ^ (2 * K + 2) := by ring
      have hexp_eq : -(r ^ 2 / (1 - s ^ 2)) / 2 = -r ^ 2 / (2 * (1 - s ^ 2)) := by
        field_simp [hpos.ne']
      rw [hexp_eq]
      linear_combination ((1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-r ^ 2 / (2 * (1 - s ^ 2))) * h s) * hpow
    rw [setIntegral_congr_fun measurableSet_Ioi hsubst_t]
    have hscale_base (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
        ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-r ^ 2 / (2 * (1 - s ^ 2))) =
        (1 - s ^ 2) ^ K * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2) := by
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsqp : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr hpos
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi
        (fun r : ℝ => r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-r ^ 2 / (2 * (1 - s ^ 2)))) 0 hsqp
      simp only [mul_zero, smul_eq_mul] at hsc
      have heq : ∫ ρ in Set.Ioi (0 : ℝ), (√(1 - s ^ 2) * ρ) ^ (2 * K + 2) *
          (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(√(1 - s ^ 2) * ρ) ^ 2 / (2 * (1 - s ^ 2))) =
        (√(1 - s ^ 2))⁻¹ * (1 - s ^ 2) ^ K *
          ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        have h1 : (√(1 - s ^ 2) * ρ) ^ 2 / (2 * (1 - s ^ 2)) = ρ ^ 2 / 2 := by
          rw [mul_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
        have h2 : (√(1 - s ^ 2)) ^ (2 * K + 2) = (1 - s ^ 2) ^ (K + 1) := by
          rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul, Real.sq_sqrt hpos.le]
        rw [mul_pow, h2, rpow_neg_three_halves hpos, neg_div, h1, ← neg_div, pow_succ]
        field_simp [hpos.ne', hsqp.ne']
      rw [heq] at hsc
      have := congr_arg (fun z => √(1 - s ^ 2) * z) hsc
      simp only [← mul_assoc, mul_inv_cancel₀ hsqp.ne', one_mul] at this
      exact this.symm
    have hint_rs : Integrable (fun p : ℝ × ℝ =>
        p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2))) * h p.2)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-1) 1))) := by
      have hm_ker : Measurable (fun p : ℝ × ℝ =>
          p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2)))) :=
        ((measurable_fst.pow_const _).mul
          ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _)).mul
          (Real.continuous_exp.measurable.comp
            (((measurable_fst.pow_const 2).neg).div
              (measurable_const.mul (measurable_const.sub (measurable_snd.pow_const 2)))))
      have htonelli : ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2))))
          ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-1) 1))) < ⊤ := by
        have hm_ofReal : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2))))) :=
          ENNReal.continuous_ofReal.measurable.comp hm_ker
        rw [lintegral_prod_symm _ hm_ofReal.aemeasurable]
        have hscale_r (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
            ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-r ^ 2 / (2 * (1 - s ^ 2)))) =
            ENNReal.ofReal ((1 - s ^ 2) ^ K *
              ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2)) := by
          have hpos : 0 < 1 - s ^ 2 := one_sub_sq_pos hs.1 hs.2
          have hint_s : IntegrableOn (fun r : ℝ => r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-r ^ 2 / (2 * (1 - s ^ 2)))) (Set.Ioi 0) volume := by
            have h1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := (2 * (1 - s ^ 2))⁻¹)
              (by positivity) (s := ((2 * K + 2 : ℕ) : ℝ))
              (by linarith [Nat.cast_nonneg (α := ℝ) (2 * K + 2)])
            refine (Integrable.const_mul h1 ((1 - s ^ 2) ^ (-(3 / 2 : ℝ)))).congr
              (Filter.Eventually.of_forall fun r => ?_)
            dsimp only
            rw [Real.rpow_natCast]
            have he : -(2 * (1 - s ^ 2))⁻¹ * r ^ 2 = -r ^ 2 / (2 * (1 - s ^ 2)) := by ring
            rw [he]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal hint_s
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
              have : (0 : ℝ) < r := hr; positivity), hscale_base s hs]
        calc ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-r ^ 2 / (2 * (1 - s ^ 2))))
            = ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
                ENNReal.ofReal ((1 - s ^ 2) ^ K *
                  ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2)) :=
              setLIntegral_congr_fun measurableSet_Ioo hscale_r
          _ ≤ ∫⁻ _s in Set.Ioo (-1 : ℝ) 1,
                ENNReal.ofReal
                  (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
              have h1ms : (1 - s ^ 2) ^ K ≤ 1 :=
                pow_le_one₀ (one_sub_sq_nonneg hs.1.le hs.2.le) (by nlinarith)
              have hnn : 0 ≤ ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2) :=
                setIntegral_nonneg measurableSet_Ioi fun ρ hρ => by
                  have : (0 : ℝ) < ρ := hρ; positivity
              exact mul_le_of_le_one_left hnn h1ms
          _ < ⊤ := by
              rw [setLIntegral_const, Real.volume_Ioo]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hdom_int : Integrable (fun p : ℝ × ℝ =>
          C * (p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2)))))
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-1) 1))) := by
        refine Integrable.const_mul ?_ C
        refine ⟨hm_ker.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal]
        · exact htonelli
        · filter_upwards
            [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
             Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)]
            with p hp1 hp2
          have hpos : 0 < 1 - p.2 ^ 2 := one_sub_sq_pos hp2.1 hp2.2
          have : 0 < p.1 := hp1
          positivity
      refine hdom_int.mono' (hm_ker.mul (hh.comp measurable_snd)).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
      have hpos : 0 < 1 - p.2 ^ 2 := one_sub_sq_pos hp2.1 hp2.2
      have hr0 : 0 < p.1 := hp1
      have hfac : 0 ≤ p.1 ^ (2 * K + 2) * (1 - p.2 ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-p.1 ^ 2 / (2 * (1 - p.2 ^ 2))) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC p.2) hfac
    rw [integral_integral_swap hint_rs]
    have hscale_s (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
        ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * K + 2) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-r ^ 2 / (2 * (1 - s ^ 2))) * h s =
        (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2)) *
          (h s * (1 - s ^ 2) ^ K) := by
      rw [integral_mul_const, hscale_base s hs]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hscale_s, integral_const_mul]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  -- Identify the constant via `h ≡ 1`!
  have hconst_id :
      cr * (√(2 * π))⁻¹ * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2) =
        gegenbauerNormConst K := by
    have h1 := h2d (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    simp only [integral_const, probReal_univ, one_smul] at h1
    simp_rw [one_mul] at h1
    unfold gegenbauerNormConst
    exact eq_inv_of_mul_eq_one_left h1.symm
  rw [h2d g hg hbd, hconst_id, integral_latitudeMeasure]

private theorem integral_sphereMeasure_latitude (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    (hbd : ∃ B, ∀ y, |Φ y| ≤ B) :
    ∫ y, Φ y ∂sphereMeasure (2 * K + 3) =
      ∫ y, Φ y ∂(((latitudeMeasure K).prod (sphereMeasure (2 * K + 2))).map (latitudePoint K)) := by
  rw [integral_map_latitudePoint K hΦ hbd]
  obtain ⟨B, hB⟩ := hbd
  let d := 2 * K + 3
  let m := 2 * K + 2
  let emb : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
  have hemb_meas : Measurable emb := (gaussian_split m).1
  have hemb_norm_sq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ‖emb (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := (gaussian_split m).2.1
  have hmp_split : MeasurePreserving emb
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := (gaussian_split m).2.2
  let g : ℝ → ℝ := fun s => ∫ u, Φ (emb (s, √(1 - s ^ 2) • u)) ∂sphereMeasure m
  have hg_meas : Measurable g := by
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        Φ (emb (p.1, √(1 - p.1 ^ 2) • p.2))) :=
      hΦ.comp (hemb_meas.comp (measurable_fst.prodMk
        ((Real.continuous_sqrt.measurable.comp
          (measurable_const.sub (measurable_fst.pow_const 2))).smul measurable_snd)))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hg_bd : ∀ s, |g s| ≤ B := fun s =>
    abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const B) (Filter.Eventually.of_forall fun u => hB _)).trans
        (by rw [integral_const, probReal_univ, one_smul])
  -- Express `∫ y, Φ y ∂sphereMeasure d` as `∫ t, ∫ z, g(t/√(t²+‖z‖²))`.
  have hlhs_eq :
      ∫ y, Φ y ∂sphereMeasure d =
        ∫ t, ∫ z : EuclideanSpace ℝ (Fin m), g (t / √(t ^ 2 + ‖z‖ ^ 2))
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ∂gaussianReal 0 1 := by
    unfold sphereMeasure
    have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => Φ (normalizeVec x)) :=
      hΦ.comp (measurable_normalizeVec d)
    rw [integral_map (measurable_normalizeVec d).aemeasurable hΦ.aestronglyMeasurable,
      ← hmp_split.map_eq,
      integral_map hmp_split.measurable.aemeasurable hfm.aestronglyMeasurable]
    have hint_all : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Φ (normalizeVec (emb p)))
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
      Integrable.of_bound (hfm.comp hemb_meas).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)
    rw [integral_prod _ hint_all]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    -- Apply independence of `normalizeVec z` and `‖z‖` under `stdGaussian` on `Fin m`!
    let Ψ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun q =>
      Φ (emb (t / √(t ^ 2 + q.2 ^ 2), (q.2 / √(t ^ 2 + q.2 ^ 2)) • q.1))
    have hΨ_meas : Measurable Ψ := by
      have hden_m : Measurable (fun q : EuclideanSpace ℝ (Fin m) × ℝ => √(t ^ 2 + q.2 ^ 2)) :=
        Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_snd.pow_const 2))
      exact hΦ.comp (hemb_meas.comp
        ((measurable_const.div hden_m).prodMk ((measurable_snd.div hden_m).smul measurable_fst)))
    have hΨ_bd : ∃ C, ∀ q, |Ψ q| ≤ C := ⟨B, fun q => hB _⟩
    have hcongr : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin m)),
        Φ (normalizeVec (emb (t, z))) = Ψ (normalizeVec z, ‖z‖) := by
      filter_upwards [ae_ne_zero_stdGaussian (d := m) (by omega)] with z hz
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have htot : ‖emb (t, z)‖ = √(t ^ 2 + ‖z‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hemb_norm_sq]
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [normalizeVec, emb, htot, div_eq_inv_mul]
      · intro j
        simp only [normalizeVec, emb, htot, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Fin.cons_succ]
        field_simp [hnorm_pos.ne']
    dsimp only
    rw [integral_congr_ae hcongr,
      integral_stdGaussian_normalize_norm (d := m) (by omega) hΨ_meas hΨ_bd]
    have hswap :
        ∫ u, ∫ z, Ψ (u, ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ∂sphereMeasure m =
          ∫ z, ∫ u, Ψ (u, ‖z‖) ∂sphereMeasure m ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
      refine integral_integral_swap ?_
      exact Integrable.of_bound
        (hΨ_meas.comp (measurable_fst.prodMk
          (continuous_norm.measurable.comp measurable_snd))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun p => by
          dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]; exact hB _)
    rw [hswap]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_stdGaussian (d := m) (by omega)] with z hz
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hrad_eq : ‖z‖ / √(t ^ 2 + ‖z‖ ^ 2) = √(1 - (t / √(t ^ 2 + ‖z‖ ^ 2)) ^ 2) := by
      have hden : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
      have h1 : 1 - (t / √(t ^ 2 + ‖z‖ ^ 2)) ^ 2 = ‖z‖ ^ 2 / (t ^ 2 + ‖z‖ ^ 2) := by
        rw [div_pow, Real.sq_sqrt hden.le]
        field_simp [hden.ne']
        ring
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
    simp only [Ψ, g, hrad_eq]
  exact hlhs_eq.trans (integral_gaussian_latitude K hg_meas ⟨B, hg_bd⟩)

/-- The normalized Gaussian is the image of a product measure. The residual dimension
is at least two, even for `K = 0`, so the zero residual has Gaussian mass zero. -/
theorem sphereMeasure_eq_map_latitudePoint (K : ℕ) :
    sphereMeasure (2 * K + 3) =
      ((latitudeMeasure K).prod (sphereMeasure (2 * K + 2))).map (latitudePoint K) := by
  refine Measure.ext fun A hA => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hi : Measurable (A.indicator (1 : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ)) :=
    measurable_one.indicator hA
  have h := integral_sphereMeasure_latitude K hi ⟨1, fun y => by
    by_cases hy : y ∈ A <;> simp [hy]⟩
  rw [integral_indicator_one hA, integral_indicator_one hA] at h
  exact h

/-- Exact disintegration of `sphereMeasure (2 K + 3)` along coordinate `0` (`s ∈ [-1, 1]`):
`∫ y, Φ y ∂sphereMeasure (2 K + 3) = c_K ∫_{-1}^1 (ringAvg s Φ e₀) (1 - s²) ^ K ds`. -/
theorem integral_sphereMeasure_disintegrate_e0 (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    (hbd : ∃ B, ∀ y, |Φ y| ≤ B) :
    ∫ y, Φ y ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1,
          ringAvg s Φ (EuclideanSpace.single 0 1) * (1 - s ^ 2) ^ K := by
  rw [sphereMeasure_eq_map_latitudePoint K, integral_map_latitudePoint K hΦ hbd,
    integral_latitudeMeasure]
  obtain ⟨B, hB⟩ := hbd
  let d := 2 * K + 3
  let m := 2 * K + 2
  let emb : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
  have hemb_meas : Measurable emb := (gaussian_split m).1
  have hemb_norm_sq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ‖emb (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := (gaussian_split m).2.1
  have hmp_split : MeasurePreserving emb
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := (gaussian_split m).2.2
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hring_eq (s : ℝ) :
      ringAvg s Φ e0 = ∫ u, Φ (emb (s, √(1 - s ^ 2) • u)) ∂sphereMeasure m := by
    unfold ringAvg sphereMeasure
    have hfm1 : Measurable (fun h : EuclideanSpace ℝ (Fin d) => Φ (ringStep s e0 h)) :=
      hΦ.comp (measurable_ringStep.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    have hfm2 : Measurable (fun u : EuclideanSpace ℝ (Fin m) =>
        Φ (emb (s, √(1 - s ^ 2) • u))) :=
      hΦ.comp (hemb_meas.comp (measurable_const.prodMk (measurable_id.const_smul (√(1 - s ^ 2)))))
    rw [← hmp_split.map_eq,
      integral_map hmp_split.measurable.aemeasurable hfm1.aestronglyMeasurable,
      integral_map (measurable_normalizeVec m).aemeasurable hfm2.aestronglyMeasurable]
    have hstep (t : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
        ringStep s e0 (emb (t, v)) = emb (s, √(1 - s ^ 2) • normalizeVec v) := by
      have hinner : ⟪emb (t, v), e0⟫ = t := by
        simp [emb, e0, EuclideanSpace.inner_single_right]
      have hsub : emb (t, v) - t • e0 = emb (0, v) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [emb, e0]
      have hnorm0 : ‖emb (0, v)‖ = ‖v‖ := by
        have hsq := hemb_norm_sq 0 v
        nlinarith [norm_nonneg (emb (0, v)), norm_nonneg v]
      simp only [ringStep, hinner, hsub, normalizeVec, hnorm0]
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [emb, e0]
    simp_rw [hstep]
    have hint : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Φ (emb (s, √(1 - s ^ 2) • normalizeVec p.2)))
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
      Integrable.of_bound
        (hfm2.comp ((measurable_normalizeVec m).comp measurable_snd)).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)
    rw [integral_prod _ hint]
    simp [integral_const]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact congrArg (fun a : ℝ => a * (1 - s ^ 2) ^ K) (hring_eq s).symm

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
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  have hdis (x : E) (hx : ‖x‖ = 1) :
      ∫ y, Ψ (x, y) ∂sphereMeasure d =
        gegenbauerNormConst K *
          ∫ s in (-1 : ℝ)..1, ringAvg s (fun y => Ψ (x, y)) x * (1 - s ^ 2) ^ K := by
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
  have hcongr : ∫ x, ∫ y, Ψ (x, y) ∂sphereMeasure d ∂sphereMeasure d =
      ∫ x, (gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1, ringAvg s (fun y => Ψ (x, y)) x * (1 - s ^ 2) ^ K)
        ∂sphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
    exact hdis x hx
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
      have h0 : 0 ≤ 1 - p.2 ^ 2 := one_sub_sq_nonneg hp.1.le hp.2
      rw [abs_pow, abs_of_nonneg h0]
      exact pow_le_one₀ h0 (by nlinarith [sq_nonneg p.2])
    have hr : |ringAvg p.2 (fun y => Ψ (p.1, y)) p.1| ≤ B := abs_ringAvg_le (fun _ => hB _) _
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (ringAvg p.2 (fun y => Ψ (p.1, y)) p.1), abs_nonneg ((1 - p.2 ^ 2) ^ K)]
  rw [integral_integral_swap hint_xs]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [integral_mul_const]
  rfl

/-- Symmetry of `(x, ringStep s x h)` under `sphereMeasure (2 K + 3) × stdGaussian`: the joint
law of `(x, ringStep s x h)` equals the joint law of `(ringStep s x h, x)` for all `s ∈ [-1, 1]`. -/
theorem ringStep_joint_symm (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (p.1, ringStep s p.1 p.2)) =
      ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (ringStep s p.1 p.2, p.1)) := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sphereMeasure d
  let γ := stdGaussian E
  -- First show `∫ x, f x * ringAvg s g x ∂μ = ∫ x, ringAvg s f x * g x ∂μ` for continuous `f, g`.
  have hsymm_cont (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
      ∫ x, f x * ringAvg s g x ∂μ = ∫ x, ringAvg s f x * g x ∂μ := by
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
    have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
    let M₁ : ℝ → ℝ := fun t => ∫ x, f x * ringAvg t g x ∂μ
    let M₂ : ℝ → ℝ := fun t => ∫ x, g x * ringAvg t f x ∂μ
    have hM_eq_t (t : ℝ) :
        M₁ t = ∫ x, ∫ h, f x * g (ringStep t x h) ∂γ ∂μ ∧
        M₂ t = ∫ x, ∫ h, g x * f (ringStep t x h) ∂γ ∂μ := by
      constructor
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [M₁, ringAvg, γ]; rw [integral_const_mul]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [M₂, ringAvg, γ]; rw [integral_const_mul]
    -- Continuity of `M₁` and `M₂` on `Icc (-1) 1` via dominated convergence.
    have hcont_M (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b)
        (hab : ∃ C, ∀ x, |a x| ≤ C) (hbb : ∃ C, ∀ x, |b x| ≤ C) :
        ContinuousOn (fun t : ℝ => ∫ x, a x * ringAvg t b x ∂μ) (Icc (-1) 1) := by
      obtain ⟨Ca, hCa⟩ := hab
      obtain ⟨Cb, hCb⟩ := hbb
      have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0)
      have hCb0 : 0 ≤ Cb := (abs_nonneg _).trans (hCb 0)
      rw [continuousOn_iff_continuous_domRestrict]
      have hstep_cont (x h : E) : Continuous (fun t : Icc (-1 : ℝ) 1 => ringStep t.val x h) := by
        unfold ringStep normalizeVec; fun_prop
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
          have hm1 : StronglyMeasurable (Function.uncurry fun x h : E => b (ringStep t.val x h)) :=
              by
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
    have hcont_diff : ContinuousOn (fun t : ℝ => M₁ t - M₂ t) (Icc (-1) 1) :=
      (hcont_M f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩).sub (hcont_M g f hg hf ⟨Cg, hCg⟩ ⟨Cf, hCf⟩)
    -- Show `∫_{-1}^1 (M₁ t - M₂ t)² * (1 - t²)^K dt = 0` via two-variable disintegration + Fubini!
    let ψ : ℝ → ℝ := fun t => if t ∈ Icc (-1 : ℝ) 1 then M₁ t - M₂ t else 0
    have hψ_meas : Measurable ψ := by
      have hmeas_M (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) :
          Measurable (fun t : ℝ => ∫ x, ∫ h, a x * b (ringStep t x h) ∂γ ∂μ) := by
        have hm1 : Measurable (Function.uncurry fun p : ℝ × E =>
            fun h : E => a p.2 * b (ringStep p.1 p.2 h)) :=
          (ha.measurable.comp (measurable_snd.comp measurable_fst)).mul
            (hb.measurable.comp (measurable_ringStep.comp
              ((measurable_fst.comp measurable_fst).prodMk
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
        exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
      have h1 : Measurable (fun t : ℝ => M₁ t) := by
        have heq : (fun t : ℝ => M₁ t) = fun t => ∫ x, ∫ h, f x * g (ringStep t x h) ∂γ ∂μ :=
          funext fun t => (hM_eq_t t).1
        rw [heq]; exact hmeas_M f g hf hg
      have h2 : Measurable (fun t : ℝ => M₂ t) := by
        have heq : (fun t : ℝ => M₂ t) = fun t => ∫ x, ∫ h, g x * f (ringStep t x h) ∂γ ∂μ :=
          funext fun t => (hM_eq_t t).2
        rw [heq]; exact hmeas_M g f hg hf
      exact (h1.sub h2).ite measurableSet_Icc measurable_const
    have hψ_bd : ∃ C, ∀ t, |ψ t| ≤ C := by
      have hM_bd {a b : E → ℝ} {Ca Cb : ℝ} (hCa0 : 0 ≤ Ca)
          (hCa : ∀ x, |a x| ≤ Ca) (hCb : ∀ x, |b x| ≤ Cb) (t : ℝ) :
          |∫ x, a x * ringAvg t b x ∂μ| ≤ Ca * Cb :=
        abs_integral_le_integral_abs.trans <|
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const (Ca * Cb)) (Filter.Eventually.of_forall fun x => by
              dsimp only; rw [abs_mul]
              exact mul_le_mul (hCa x) (abs_ringAvg_le hCb x) (abs_nonneg _) hCa0)).trans
            (by rw [integral_const, probReal_univ, one_smul])
      refine ⟨2 * (Cf * Cg), fun t => ?_⟩
      unfold ψ
      split_ifs
      · linarith [abs_sub (M₁ t) (M₂ t), hM_bd hCf0 hCf hCg t, hM_bd hCg0 hCg hCf t]
      · rw [abs_zero]; positivity
    obtain ⟨Cψ, hCψ⟩ := hψ_bd
    have hFub :
        ∫ x, ∫ y, ψ ⟪x, y⟫ * (f x * g y) ∂μ ∂μ =
          ∫ x, ∫ y, ψ ⟪x, y⟫ * (g x * f y) ∂μ ∂μ := by
      rw [integral_integral_swap]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x =>
          integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
        dsimp only; rw [real_inner_comm x y]; ring
      · exact Integrable.of_bound
          ((hψ_meas.comp continuous_inner.measurable).mul ((hf.measurable.comp measurable_fst).mul
            (hg.measurable.comp measurable_snd))).aestronglyMeasurable
          (Cψ * (Cf * Cg)) (Filter.Eventually.of_forall fun p => by
            dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (hCψ _) (mul_le_mul (hCf _) (hCg _) (abs_nonneg _) hCf0)
              (by positivity) ((abs_nonneg _).trans (hCψ 0)))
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
    have hdis1 := hdis f g hf hg Cf Cg hCf0 hCf hCg
    have hdis2 := hdis g f hg hf Cg Cf hCg0 hCg hCf
    have hI (a b : E → ℝ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h)) ∂γ ∂μ) =
          (M₁ t - M₂ t) * ∫ x, a x * ringAvg t b x ∂μ := by
      have h1 : ∀ᵐ x ∂μ,
          ∫ h, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h)) ∂γ =
            ψ t * (a x * ringAvg t b x) := by
        filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
        have h2 : ∀ᵐ h ∂γ, ψ ⟪x, ringStep t x h⟫ * (a x * b (ringStep t x h)) =
            (ψ t * a x) * b (ringStep t x h) := by
          filter_upwards [ringStep_inner_left_ae t hx] with h hh
          rw [hh]; ring
        rw [integral_congr_ae h2, integral_const_mul, mul_assoc]; rfl
      rw [integral_congr_ae h1, integral_const_mul]
      simp only [ψ, ht, ↓reduceIte]
    have hI1 (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) := hI f g t ht
    have hI2 (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) := hI g f t ht
    rw [hdis1, hdis2] at hFub
    have hcancel := mul_left_cancel₀ (gegenbauerNormConst_pos K).ne' hFub
    have hzero_sq : ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) ^ 2 * (1 - t ^ 2) ^ K = 0 := by
      have heq1 : ∫ t in (-1 : ℝ)..1,
          (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (f x * g (ringStep t x h)) ∂γ ∂μ) * (1 - t ^ 2) ^ K =
        ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) * M₁ t * (1 - t ^ 2) ^ K :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hI1 t ht]
      have heq2 : ∫ t in (-1 : ℝ)..1,
          (∫ x, ∫ h, ψ ⟪x, ringStep t x h⟫ * (g x * f (ringStep t x h)) ∂γ ∂μ) * (1 - t ^ 2) ^ K =
        ∫ t in (-1 : ℝ)..1, (M₁ t - M₂ t) * M₂ t * (1 - t ^ 2) ^ K :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hI2 t ht]
      rw [heq1, heq2] at hcancel
      have hpow_cont : Continuous fun t : ℝ => (1 - t ^ 2) ^ K :=
        (continuous_const.sub (continuous_pow 2)).pow K
      have hci {M : ℝ → ℝ} (hM : ContinuousOn M (Icc (-1) 1)) :
          IntervalIntegrable (fun t => (M₁ t - M₂ t) * M t * (1 - t ^ 2) ^ K) volume (-1) 1 :=
        ((hcont_diff.mul hM).mul hpow_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)
      have hsub := intervalIntegral.integral_sub
        (hci (hcont_M f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩))
        (hci (hcont_M g f hg hf ⟨Cg, hCg⟩ ⟨Cf, hCf⟩))
      rw [hcancel, sub_self] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => by ring
    -- Since `(M₁ - M₂)² (1 - t²)^K ≥ 0` is continuous on `[-1, 1]` and integrates to `0`,
    -- `M₁ = M₂` on `(-1, 1)`, hence on `[-1, 1]` by continuity.
    have hcont_sq : ContinuousOn (fun t : ℝ => (M₁ t - M₂ t) ^ 2 * (1 - t ^ 2) ^ K) (Icc (-1) 1) :=
      (hcont_diff.pow 2).mul ((continuous_const.sub (continuous_pow 2)).pow K).continuousOn
    have hvanish_open : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, M₁ t = M₂ t := by
      intro t ht
      let G : ℝ → ℝ := fun u => (M₁ u - M₂ u) ^ 2 * (1 - u ^ 2) ^ K
      have hG_nn : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ G u := fun u hu =>
        mul_nonneg (sq_nonneg _) (pow_nonneg (by nlinarith [hu.1, hu.2]) K)
      have hG_zero : G t = 0 := by
        by_contra hne
        have hpos : 0 < G t := lt_of_le_of_ne (hG_nn t ⟨ht.1.le, ht.2.le⟩) (Ne.symm hne)
        have hcont_at : ContinuousAt G t :=
          hcont_sq.continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hev : ∀ᶠ u in 𝓝 t, G t / 2 < G u :=
          hcont_at.eventually (lt_mem_nhds (by linarith))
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
          have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 :=
            fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact (hcont_sq.mono hsub).intervalIntegrable_of_Icc hab
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hci_sub hε_lo le_rfl (by linarith))
          (hci_sub (by linarith) hε_lo le_rfl)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hci_sub (by linarith) hε_lo hε_hi)
          (hci_sub hε_hi (by linarith) le_rfl)
        have hL_nn : 0 ≤ ∫ u in (-1 : ℝ)..(t - ε), G u :=
          intervalIntegral.integral_nonneg hε_lo fun u hu =>
            hG_nn u ⟨hu.1, by linarith [hu.2]⟩
        have hR_nn : 0 ≤ ∫ u in (t + ε)..(1 : ℝ), G u :=
          intervalIntegral.integral_nonneg hε_hi fun u hu =>
            hG_nn u ⟨by linarith [hu.1], hu.2⟩
        have hM_ge : ε * G t ≤ ∫ u in (t - ε)..(t + ε), G u := by
          have hlow : ∫ _u in (t - ε)..(t + ε), G t / 2 ≤ ∫ u in (t - ε)..(t + ε), G u :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hci_sub (by linarith) hε_lo hε_hi)
              fun u hu => (hδ_ball (by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).le
          rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
          linarith
        have hzero_G : ∫ u in (-1 : ℝ)..1, G u = 0 := hzero_sq
        linarith [mul_pos hε_pos hpos, hzero_G, h1, h2, hL_nn, hR_nn, hM_ge]
      have h1ms : (1 - t ^ 2) ^ K ≠ 0 := (pow_pos (by nlinarith [ht.1, ht.2]) K).ne'
      have hsq0 : (M₁ t - M₂ t) ^ 2 = 0 := (mul_eq_zero.mp hG_zero).resolve_right h1ms
      linarith [sq_eq_zero_iff.mp hsq0]
    -- Extend `M₁ t = M₂ t` from `Ioo (-1) 1` to `Icc (-1) 1` by continuity.
    have heq_s : M₁ s = M₂ s := by
      have hcl : s ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hs
      have h0 : M₁ s - M₂ s = 0 := by
        have hzero_on : Set.EqOn (fun t => M₁ t - M₂ t) 0 (Set.Ioo (-1) 1) :=
          fun t ht => sub_eq_zero.mpr (hvanish_open t ht)
        have hmem := hcont_diff.continuousWithinAt hs
        have hlim : Filter.Tendsto (fun t => M₁ t - M₂ t) (𝓝[Set.Ioo (-1) 1] s) (𝓝 (M₁ s - M₂ s)) :=
          hmem.mono Set.Ioo_subset_Icc_self
        have hlim0 : Filter.Tendsto (fun t => M₁ t - M₂ t) (𝓝[Set.Ioo (-1) 1] s) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero_on ht).symm)
        have : (𝓝[Set.Ioo (-1 : ℝ) 1] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact tendsto_nhds_unique hlim hlim0
      linarith
    simpa [M₁, M₂, mul_comm] using heq_s
  -- Conclude equality of joint laws on `E × E` via `Measure.ext_of_charFunDual`!
  apply Measure.ext_of_charFunDual
  ext L
  let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inr ℝ E E)
  let t₁ : E := (InnerProductSpace.toDual ℝ E).symm L₁
  let t₂ : E := (InnerProductSpace.toDual ℝ E).symm L₂
  have hL_eq (x y : E) : L (x, y) = ⟪t₁, x⟫ + ⟪t₂, y⟫ := by
    have hsplit : (x, y) = (x, (0 : E)) + ((0 : E), y) := by ext <;> simp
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
  -- Show real and imaginary parts match using `hsymm_cont` on `cos` and `sin`!
  have hpair_eq (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
      ∫ p : E × E, f p.1 * g (ringStep s p.1 p.2) ∂(μ.prod γ) =
        ∫ p : E × E, f (ringStep s p.1 p.2) * g p.1 ∂(μ.prod γ) := by
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    have ⟨hint1, hint2⟩ := integrable_ringStep_mul s hf.measurable hg.measurable
      ((abs_nonneg _).trans (hCf 0)) hCf hCg
    rw [integral_prod _ hint1, integral_prod _ hint2]
    simp_rw [integral_const_mul, integral_mul_const]
    exact hsymm_cont f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hc (t : E) : Continuous (fun x : E => Real.cos ⟪t, x⟫) :=
    Real.continuous_cos.comp (continuous_const.inner continuous_id)
  have hs_cont (t : E) : Continuous (fun x : E => Real.sin ⟪t, x⟫) :=
    Real.continuous_sin.comp (continuous_const.inner continuous_id)
  have hcb (t : E) : ∃ C, ∀ x : E, |Real.cos ⟪t, x⟫| ≤ C := ⟨1, fun _ => Real.abs_cos_le_one _⟩
  have hsb (t : E) : ∃ C, ∀ x : E, |Real.sin ⟪t, x⟫| ≤ C := ⟨1, fun _ => Real.abs_sin_le_one _⟩
  have hcc := hpair_eq _ _ (hc t₁) (hc t₂) (hcb t₁) (hcb t₂)
  have hss := hpair_eq _ _ (hs_cont t₁) (hs_cont t₂) (hsb t₁) (hsb t₂)
  have hcs := hpair_eq _ _ (hc t₁) (hs_cont t₂) (hcb t₁) (hsb t₂)
  have hsc := hpair_eq _ _ (hs_cont t₁) (hc t₂) (hsb t₁) (hcb t₂)
  have h1cc := integrable_ringStep_mul s (hc t₁).measurable (hc t₂).measurable zero_le_one
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)
  have h1ss := integrable_ringStep_mul s (hs_cont t₁).measurable (hs_cont t₂).measurable zero_le_one
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)
  have h1cs := integrable_ringStep_mul s (hc t₁).measurable (hs_cont t₂).measurable zero_le_one
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _)
  have h1sc := integrable_ringStep_mul s (hs_cont t₁).measurable (hc t₂).measurable zero_le_one
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_cos_le_one _)
  simp_rw [hexp_split]
  change ∫ p : E × E,
      ((Real.cos ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ -
          Real.sin ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) +
      ((Real.cos ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ +
          Real.sin ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) * Complex.I
      ∂(μ.prod γ) =
    ∫ p : E × E,
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ -
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ : ℝ) : ℂ) +
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ +
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ : ℝ) : ℂ) * Complex.I
      ∂(μ.prod γ)
  have hre1 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ -
          Real.sin ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ)) (μ.prod γ) :=
    (h1cc.1.sub h1ss.1).ofReal
  have him1 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, p.1⟫ * Real.sin ⟪t₂, ringStep s p.1 p.2⟫ +
          Real.sin ⟪t₁, p.1⟫ * Real.cos ⟪t₂, ringStep s p.1 p.2⟫ : ℝ) : ℂ) * Complex.I)
      (μ.prod γ) :=
    (h1cs.1.add h1sc.1).ofReal.mul_const Complex.I
  have hre2 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ -
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ : ℝ) : ℂ)) (μ.prod γ) :=
    (h1cc.2.sub h1ss.2).ofReal
  have him2 : Integrable (fun p : E × E =>
      ((Real.cos ⟪t₁, ringStep s p.1 p.2⟫ * Real.sin ⟪t₂, p.1⟫ +
          Real.sin ⟪t₁, ringStep s p.1 p.2⟫ * Real.cos ⟪t₂, p.1⟫ : ℝ) : ℂ) * Complex.I)
      (μ.prod γ) :=
    (h1cs.2.add h1sc.2).ofReal.mul_const Complex.I
  rw [integral_add hre1 him1, integral_add hre2 him2,
    integral_mul_const, integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_sub h1cc.1 h1ss.1, integral_sub h1cc.2 h1ss.2,
    integral_add h1cs.1 h1sc.1, integral_add h1cs.2 h1sc.2, hcc, hss, hcs, hsc]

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
