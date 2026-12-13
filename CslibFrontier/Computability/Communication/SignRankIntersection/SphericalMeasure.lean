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
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

private theorem stdGaussian_polar_factor (m : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (‖x‖, normalizeVec x)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm).prod (sphereMeasure (m + 1)) ∧
    ∃ c : ℝ≥0∞, (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      c • (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2))) := by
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
  have hφ_dir (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : normalizeVec (φ p) = p.1.val := by
    simp [φ, homeomorphUnitSphereProd, normalizeVec, norm_smul, abs_of_pos p.2.property.out,
      smul_smul, inv_mul_cancel₀ p.2.property.out.ne']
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
  have hstd : stdGaussian E = (μS.prod νR).map φ := by
    rw [show μS.prod νR = (μS.prod μR).withDensity (fun p => ρ p.2.val) from
      prod_withDensity_right (hρ.comp measurable_subtypeVal), stdGaussian_eq_withDensity (m + 1)]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
      ← hφ_vol]
    change ∫⁻ x in s, (ρ ∘ norm) x ∂(μS.prod μR).map φ = _
    rw [setLIntegral_map hs (hρ.comp continuous_norm.measurable) hφ_meas]
    exact setLIntegral_congr_fun (hφ_meas hs) fun p _ => by simp [hφ_norm p]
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
  refine ⟨?_, μS Set.univ * ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1)), ?_⟩
  · rw [hsph, hrad, hstd₁, Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
      ← Measure.prod_swap,
      Measure.map_map (continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))) hφ_meas,
      Measure.map_map
        ((continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))).comp hφ_meas)
        measurable_swap]
    congr 1
    ext p <;> simp [hφ_norm, hφ_dir]
  · rw [hrad]
    ext s hs
    have hm1 : Measurable fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_subtypeVal.pow_const _)
    have hm2 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    have hmc := (MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).map_comap
      (volume : Measure ℝ)
    rw [Subtype.range_coe] at hmc
    rw [Measure.map_apply measurable_subtypeVal hs, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, withDensity_apply _ hs, ← hmc, setLIntegral_map hs hm2 measurable_subtypeVal,
      show νR = (volume.comap Subtype.val).withDensity
        (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) * ρ r.val) from
          (withDensity_mul _ hm1 (hρ.comp measurable_subtypeVal)).symm,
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
    (pow_nonneg (one_sub_sq_nonneg hs.1.le hs.2) K)), smul_eq_mul]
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
    refine Fin.cases ?_ ?_ i <;> simp [coordCons, Fin.insertNthEquiv]
  exact ⟨hemb_meas, hemb_norm_sq, hmp_split⟩

theorem measurable_latitudePoint (K : ℕ) : Measurable (latitudePoint K) :=
  (gaussian_split (2 * K + 2)).1.comp (measurable_fst.prodMk
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_fst.pow_const 2))).smul measurable_snd))

private theorem gaussian_latitude_law (K : ℕ) :
    ((gaussianReal 0 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)).map
      (fun p : ℝ × ℝ => p.1 / √(p.1 ^ 2 + p.2 ^ 2)) = latitudeMeasure K := by
  let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
  have hlat_meas : Measurable lat := by fun_prop
  obtain ⟨c, hrad⟩ := (stdGaussian_polar_factor (2 * K + 1)).2
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (√(2 * π))⁻¹ * c
  let k : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.2 ^ (2 * K + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
  let u : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2))
  have hpow_meas : Measurable fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) ^ K) := by fun_prop
  let ν := (gaussianReal 0 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)
  have hν : ν = c₀ • (volume.restrict (Set.univ ×ˢ Ioi (0 : ℝ))).withDensity k := by
    have hgauss : gaussianReal 0 1 = ENNReal.ofReal (√(2 * π))⁻¹ • volume.withDensity
        fun t : ℝ => ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_smul _ (by fun_prop)]
      exact congrArg _ (funext fun t => by
        simp [gaussianPDF, gaussianPDFReal, ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))])
    dsimp only [ν]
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
  let C : ℝ≥0∞ := c₀ * ∫⁻ ρ in Ioi (0 : ℝ), u ρ
  let μ₀ : Measure ℝ :=
    (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)
  have hlaw : ν.map lat = C • μ₀ := by
    ext A hA
    let g : ℝ × ℝ → ℝ≥0∞ := (lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ))).indicator k
    let v : ℝ → ℝ≥0∞ := (Ioo 0 π).indicator fun θ =>
      ENNReal.ofReal (Real.sin θ) *
        A.indicator (fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)) (Real.cos θ)
    have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 • g (polarCoord.symm p) = u p.1 * v p.2 := by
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
    have hv_meas : Measurable v :=
      ((by fun_prop : Measurable fun θ => ENNReal.ofReal (Real.sin θ)).mul
        ((hpow_meas.indicator hA).comp Real.continuous_cos.measurable)).indicator measurableSet_Ioo
    rw [Measure.map_apply hlat_meas hA, hν, smul_apply, smul_eq_mul,
      withDensity_apply _ (hlat_meas hA), Measure.restrict_restrict (hlat_meas hA),
      ← lintegral_indicator ((hlat_meas hA).inter (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← lintegral_comp_polarCoord_symm g, polarCoord_target,
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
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
  rw [hlaw, (ENNReal.mul_left_inj (right_ne_zero_of_mul (by rw [hμ₀_one]; exact one_ne_zero))
    (fun htop => ENNReal.top_ne_one <| by
      rwa [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (gegenbauerNormConst_pos K)).ne']
        at hμ₀_one)).mp (hu.trans hμ₀_one.symm), ← hlat_smul]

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
  rw [sphereMeasure, ← hmp_split.map_eq,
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
  let m := 2 * K + 2
  have ⟨hemb_meas, hemb_norm_sq, hmp_split⟩ := gaussian_split m
  let e0 : EuclideanSpace ℝ (Fin (2 * K + 3)) := EuclideanSpace.single 0 1
  have hring_eq (s : ℝ) :
      ringAvg s Φ e0 = ∫ u, Φ (latitudePoint K (s, u)) ∂sphereMeasure m := by
    unfold ringAvg sphereMeasure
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
        ext i; refine Fin.cases ?_ ?_ i <;> simp [coordCons, e0]
      have hnorm0 : ‖coordCons (0, v)‖ = ‖v‖ := by
        nlinarith [hemb_norm_sq 0 v, norm_nonneg (coordCons (0, v)), norm_nonneg v]
      simp only [ringStep, hinner, hsub, normalizeVec, hnorm0]
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [coordCons, latitudePoint, e0]
    simp_rw [hstep]
    have hint : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Φ (latitudePoint K (s, normalizeVec p.2)))
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) :=
      Integrable.of_bound
        (hfm2.comp ((measurable_normalizeVec m).comp measurable_snd)).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)
    rw [integral_prod _ hint]
    simp [integral_const]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [hring_eq s]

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
