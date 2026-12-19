/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peikert's continuous-then-discrete Gaussian convolution and ellipsoid covariance splitting

This module provides foundational Gaussian convolution and covariance-splitting tools:

1. **Two-step Peikert sample law (`peikertSampleMeasure`):** sampling `x ← ν_r` continuously and
   then `y ← D_{L, s, x}` gives a discrete probability measure on `↥L` that is measurable in the
   center (`measurable_discreteGaussian_measure`), satisfies Peikert's pointwise lower bound
   (`peikert_sample_lower_bound_center`), and lies within total variation distance `4 * ε` of
   `D_{L, √(r² + s²), 0}` whenever `η_ε(L) ≤ s` (`peikert_sample_tvDist_le`, matching the
   isotropic zero-centered specialization of BLPRS13 Lemma 2.10, p. 7).
2. **Ellipsoid covariance decomposition (`gaussianVec_ellipsoid_add_eq_gaussianWeight`):** splitting
   an isotropic Gaussian `ν_{ξ α}` into `U' *ᵥ g' + f` where `g'` is i.i.d. `ν_α` and `f` has
   covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`.

## Attribution

Adapted from `anthropics/formal-math` (`QL.Cited.BLPRS13.Extended`, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`) to `cslib-frontier`'s `ZLattice.discreteGaussian`,
`ProbabilityTheory.gaussianVec`, and Mathlib's full-`L¹` `MeasureTheory.tvDist`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped _root_.Matrix ENNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

/-- The map `c ↦ (ZLattice.discreteGaussian L s hs c).toMeasure` is measurable in the center
`c : E`. -/
theorem measurable_discreteGaussian_measure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s) :
    Measurable fun c : E => (ZLattice.discreteGaussian L s hs c).toMeasure := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hmass : Measurable fun c : E => ENNReal.ofReal (ZLattice.gaussianMass L s c) :=
    ENNReal.measurable_ofReal.comp (ZLattice.continuous_gaussianMass L s hs).measurable
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun c : E => (ZLattice.discreteGaussian L s hs c).toMeasure S) =
      fun c : E => ∑' z : ↥L, Set.indicator S (fun w => (ZLattice.discreteGaussian L s hs c) w) z :=
    funext fun c => PMF.toMeasure_apply _ hS
  rw [heq]
  refine Measurable.tsum fun z => ?_
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz, ZLattice.discreteGaussian_apply]
    exact (ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight s).measurable.comp
        (measurable_const.sub measurable_id))).div hmass
  · simp only [Set.indicator_of_notMem hz, measurable_const]

/-- Two-step Peikert continuous-then-discrete Gaussian sample measure on `↥L`: sample `x ← ν_r`
from the continuous Gaussian of parameter `r > 0` on `E`, then sample `y ← D_{L, s, x}`. -/
@[expose] noncomputable def peikertSampleMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] (r s : ℝ) (_hr : 0 < r) (hs : 0 < s) :
    Measure ↥L :=
  (volume.withDensity fun x : E =>
      ENNReal.ofReal (gaussianWeight r x / r ^ Module.finrank ℝ E)).bind
    fun x => (ZLattice.discreteGaussian L s hs x).toMeasure

instance isProbabilityMeasure_peikertSampleMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (peikertSampleMeasure L r s hr hs) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gaussianWeight (E := E) r hr
  refine ⟨?_⟩
  rw [peikertSampleMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_discreteGaussian_measure L s hs).aemeasurable]
  simp

end Cslib.ForMathlib.ZLattice

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Lebesgue convolution integral of two Gaussian weights with `t ^ 2 = r ^ 2 + s ^ 2`. -/
theorem lintegral_gaussianWeight_mul_gaussianWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (z : E) :
    ∫⁻ x : E, ENNReal.ofReal (gaussianWeight s (z - x) * gaussianWeight r x) ∂volume =
      ENNReal.ofReal ((r * s / t) ^ Module.finrank ℝ E * gaussianWeight t z) := by
  let u : ℝ := r * s / t
  have hu : 0 < u := div_pos (mul_pos hr hs) ht
  have hsq : ∀ x : E, gaussianWeight s (z - x) * gaussianWeight r x =
      gaussianWeight t z * gaussianWeight u (x - (r ^ 2 / t ^ 2) • z) := fun x => by
    simp only [ProbabilityTheory.gaussianWeight, ← Real.exp_add]
    congr 1
    rw [norm_sub_sq_real z x, norm_sub_sq_real x ((r ^ 2 / t ^ 2) • z), real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), real_inner_comm x z]
    dsimp only [u]
    field_simp
    rw [ht2]
    ring
  have hint_u : ∫⁻ x : E, ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) ∂volume =
      ENNReal.ofReal (u ^ Module.finrank ℝ E) := by
    have hg : Integrable (fun x : E => gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) volume :=
      (ProbabilityTheory.integrable_gaussianWeight_real u hu).comp_sub_right _
    rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ =>
        (ProbabilityTheory.gaussianWeight_pos u _).le),
      integral_sub_right_eq_self (gaussianWeight u) _,
      ProbabilityTheory.integral_gaussianWeight u hu]
  have hm_u : Measurable fun x : E => ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight u).measurable.comp (measurable_id.sub_const _))
  simp_rw [hsq, ENNReal.ofReal_mul (ProbabilityTheory.gaussianWeight_pos t z).le,
    lintegral_const_mul _ hm_u, hint_u, ← ENNReal.ofReal_mul
    (ProbabilityTheory.gaussianWeight_pos t z).le, mul_comm (gaussianWeight t z)]
  rfl

end Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.ForMathlib.ZLattice

open Cslib.ForMathlib.ProbabilityTheory

/-- Peikert's discrete-Gaussian convolution pointwise lower bound around center `c : E` when
`smoothingParameter L ε ≤ s`. -/
theorem peikert_sample_lower_bound_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hη : ZLattice.smoothingParameter L ε ≤ s) (c : E) (z : ↥L) :
    ENNReal.ofReal (ZLattice.covolume L volume / (t ^ Module.finrank ℝ E * (1 + ε)) *
        gaussianWeight t ((z : E) - c)) ≤
      ∫⁻ x : E, (ZLattice.discreteGaussian L s hs (c + x)) z *
        ENNReal.ofReal (gaussianWeight r x / r ^ Module.finrank ℝ E) ∂volume := by
  let d := Module.finrank ℝ E
  let K : ℝ := ZLattice.covolume L volume / (r ^ d * s ^ d * (1 + ε))
  have hK : 0 ≤ K := div_nonneg (ZLattice.covolume_pos L volume).le (by positivity)
  have hpt (x : E) :
      ENNReal.ofReal K * ENNReal.ofReal (gaussianWeight s (((z : E) - c) - x) *
          gaussianWeight r x) ≤
        (ZLattice.discreteGaussian L s hs (c + x)) z *
          ENNReal.ofReal (gaussianWeight r x / r ^ d) := by
    have hmass_bd :=
      (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη (c + x)).2
    have hmass_pos := ZLattice.gaussianMass_pos L s hs (c + x)
    have hdiv1 : 0 ≤ gaussianWeight s ((z : E) - (c + x)) / ZLattice.gaussianMass L s (c + x) :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos.le
    have hdiv2 : 0 ≤ gaussianWeight r x / r ^ d :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos r x).le (pow_nonneg hr.le d)
    rw [ZLattice.discreteGaussian_apply, ← ENNReal.ofReal_div_of_pos hmass_pos,
      ← ENNReal.ofReal_mul hdiv1, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos hmass_bd)
      hdiv2))
    rw [show (z : E) - (c + x) = ((z : E) - c) - x by abel]
    dsimp only [K, d]
    field_simp
  have hconv := lintegral_gaussianWeight_mul_gaussianWeight hr hs ht ht2 ((z : E) - c)
  have hm : Measurable fun x : E =>
      ENNReal.ofReal (gaussianWeight s (((z : E) - c) - x) * gaussianWeight r x) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight s).measurable.comp
        (measurable_const.sub measurable_id)).mul
        (ProbabilityTheory.continuous_gaussianWeight r).measurable)
  have hlhs : ENNReal.ofReal (ZLattice.covolume L volume / (t ^ d * (1 + ε)) *
      gaussianWeight t ((z : E) - c)) =
      ENNReal.ofReal K *
        ENNReal.ofReal ((r * s / t) ^ d * gaussianWeight t ((z : E) - c)) := by
    rw [← ENNReal.ofReal_mul hK]
    congr 1
    dsimp only [K, d]
    rw [div_pow, mul_pow]
    field_simp
  rw [hlhs, ← hconv, ← lintegral_const_mul _ hm]
  exact lintegral_mono hpt

/-- **Lemma 2.10** (BLPRS13, p. 7, citing Peikert 2010, Theorem 3.1; isotropic zero-centered
`tvDist` form): total variation distance between `peikertSampleMeasure L r s hr hs` and
`(ZLattice.discreteGaussian L t ht 0).toMeasure` is at most `4 * ε` (full-`L¹` convention). -/
theorem peikert_sample_tvDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hη : ZLattice.smoothingParameter L ε ≤ s) :
    tvDist (peikertSampleMeasure L r s hr hs)
        (ZLattice.discreteGaussian L t ht 0).toMeasure ≤ 4 * ε := by
  by_cases hεhalf : ε ≤ 1 / 2
  · have hcov_pos := ZLattice.covolume_pos L volume
    have hmass_t := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le L t ht ε hε
      (hη.trans ((sq_le_sq₀ hs.le ht.le).mp (by nlinarith [sq_nonneg r]))) 0).1
    have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
    have hpt (z : ↥L) :
        ENNReal.ofReal (1 - 2 * ε) * (ZLattice.discreteGaussian L t ht 0) z ≤
          peikertSampleMeasure L r s hr hs {z} := by
      refine le_trans ?_ ((peikert_sample_lower_bound_center L hr hs ht ht2 hε hη 0 z).trans_eq ?_)
      · rw [ZLattice.discreteGaussian_apply, ← ENNReal.ofReal_div_of_pos hmass_t_pos,
          ← ENNReal.ofReal_mul (by linarith)]
        simp_rw [sub_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_coef : (1 - 2 * ε) / ZLattice.gaussianMass L t 0 ≤
            ZLattice.covolume L volume / (t ^ Module.finrank ℝ E * (1 + ε)) := by
          rw [div_le_div_iff₀ hmass_t_pos (by positivity)]
          have := mul_le_mul_of_nonneg_right hmass_t hcov_pos.le
          rw [mul_right_comm, div_mul_cancel₀ _ hcov_pos.ne'] at this
          have h1 : (1 - 2 * ε) * (1 + ε) ≤ 1 - ε := by nlinarith [sq_nonneg ε]
          nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.le (Module.finrank ℝ E))]
        have hmul := mul_le_mul_of_nonneg_right hle_coef
          (ProbabilityTheory.gaussianWeight_pos t (z : E)).le
        exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
      · have hm_d : Measurable fun x : E =>
            ENNReal.ofReal (gaussianWeight r x / r ^ Module.finrank ℝ E) :=
          ENNReal.measurable_ofReal.comp
            ((ProbabilityTheory.continuous_gaussianWeight r).measurable.div_const _)
        have hm_w : Measurable fun x : E => (ZLattice.discreteGaussian L s hs x).toMeasure {z} :=
          (Measure.measurable_coe (measurableSet_singleton z)).comp
            (measurable_discreteGaussian_measure L s hs)
        rw [peikertSampleMeasure, Measure.bind_apply (measurableSet_singleton z)
            (measurable_discreteGaussian_measure L s hs).aemeasurable,
          lintegral_withDensity_eq_lintegral_mul volume hm_d hm_w]
        simp_rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), zero_add]
        exact lintegral_congr_ae (.of_forall fun _ => mul_comm _ _)
    let μ := peikertSampleMeasure L r s hr hs
    let ν := (ZLattice.discreteGaussian L t ht 0).toMeasure
    have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    have hsum (ρ : Measure ↥L) (S : Set ↥L) : ρ S = ∑' x : S, ρ {x.val} :=
      (congrArg ρ (Set.ext fun _ => by simp)).trans (measure_iUnion
        (fun _ _ h => Set.disjoint_singleton.mpr fun he => h (Subtype.ext he))
        fun _ => measurableSet_singleton _)
    have hle : ENNReal.ofReal (1 - 2 * ε) • ν ≤ μ := Measure.le_iff'.mpr fun S => by
      simp only [smul_apply, smul_eq_mul, hsum ν S, hsum μ S, ← ENNReal.tsum_mul_left,
        ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact tsum_le_tsum fun x => hpt x.val
    let ξ := ENNReal.ofReal (1 - 2 * ε) • ν
    have hξν : ξ ≤ ν := Measure.le_iff'.mpr fun S =>
      mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (by linarith))
    have _ : IsFiniteMeasure ξ := isFiniteMeasure_of_le ν hξν
    have hξu : ξ.real Set.univ = 1 - 2 * ε := by
      simp [ξ, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 2 * ε)]
    rw [tvDist_comm]
    exact (tvDist_triangle ν ξ μ).trans_eq (by
      rw [tvDist_of_ge hξν, tvDist_of_le hle, probReal_univ (μ := ν),
        probReal_univ (μ := μ), hξu]
      ring)
  · refine tvDist_le_add.trans ?_
    rw [probReal_univ, probReal_univ]
    linarith [not_le.mp hεhalf]

end Cslib.ForMathlib.ZLattice

namespace Cslib.ForMathlib.ProbabilityTheory

/-- `Measure.pi` of i.i.d. centered Gaussians of parameter `α` coincides with `gaussianVec` of
covariance `(α ^ 2 / (2 * π)) • 1`. -/
theorem pi_gaussianReal_eq_gaussianVec (k : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  let σ : ℝ := α / √(2 * Real.pi)
  have hscale : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [ProbabilityTheory.gaussianVec_map Matrix.PosSemidef.one]
    congr 1
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    dsimp only [σ]
    rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
  have hpi : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal := by
    rw [ProbabilityTheory.gaussianVec_one, show (fun x : Fin k → ℝ =>
        (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x) = fun x i => σ * x i from funext fun x => by
        ext i; simp [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul],
      Measure.pi_map_pi fun _ => (measurable_const_mul σ).aemeasurable]
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    dsimp only [σ]
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal', div_pow,
      Real.sq_sqrt (by positivity), mul_one, max_eq_left (by positivity)]
  exact hpi.symm.trans hscale

/-- Splitting isotropic continuous Gaussian noise of parameter `ξ * α` on
`EuclideanSpace ℝ (Fin m)` into `U' *ᵥ g' + f` where `g'` is i.i.d. `ν_α` on `Fin (m - 1)` and `f`
has covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`. -/
theorem gaussianVec_ellipsoid_add_eq_gaussianWeight {m : ℕ}
    (U' : Matrix (Fin m) (Fin (m - 1)) ℝ) {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues U' k ≤ ξ) :
    ((Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod
        (gaussianVec ((α ^ 2 / (2 * Real.pi)) •
          (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
  let c : ℝ := α ^ 2 / (2 * Real.pi)
  have hc : 0 ≤ c := by positivity
  have hS1 : (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc
  have hS2 : (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)).PosSemidef :=
    (Cslib.ForMathlib.Matrix.posSemidef_sub_mul_transpose_of_singularValues_le U' hsv).smul hc
  have hpsd_u : (U' * (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * U'ᵀ).PosSemidef := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact (Matrix.posSemidef_self_mul_conjTranspose U').smul hc
  have hstep1 :
      ((Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod
        (gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p => U' *ᵥ p.fst + p.snd) =
      gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [pi_gaussianReal_eq_gaussianVec (m - 1) α,
      show (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => U' *ᵥ p.fst + p.snd) =
        (fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.fst + q.snd) ∘
          Prod.map (fun x : Fin (m - 1) → ℝ => U' *ᵥ x) id from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map (μa := gaussianVec _) (μc := gaussianVec _)
        (f := fun x : Fin (m - 1) → ℝ => U' *ᵥ x) (g := id) (hf := by fun_prop)
        (hg := measurable_id),
      ProbabilityTheory.gaussianVec_map hS1 U', Measure.map_id,
      ProbabilityTheory.gaussianVec_add hpsd_u hS2]
    congr 1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← smul_add, add_sub_cancel, smul_smul]
    congr 1
    simp only [c]
    ring
  let σ' : ℝ := (ξ * α) / √(2 * Real.pi)
  have hstep2 : Measure.map (WithLp.toLp 2)
        (gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ))) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    rw [ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian
        (E := EuclideanSpace ℝ (Fin m)) (ξ * α) (mul_pos hξ hα),
      ← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.gaussianVec_one,
      Measure.map_map (by fun_prop) (by fun_prop),
      show ((fun x : EuclideanSpace ℝ (Fin m) => σ' • x) ∘
          (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))) =
          (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
            fun x : Fin m → ℝ => (σ' • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x from funext fun x =>
          by
            ext i
            simp [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul],
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ProbabilityTheory.gaussianVec_map Matrix.PosSemidef.one]
    congr 2
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    simp only [σ', ← sq, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  rw [show (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun p => U' *ᵥ p.fst + p.snd) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hstep1, hstep2]

private lemma norm_sq_mulVec_eq_dotProduct_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = dotProduct v ((Aᵀ * A) *ᵥ v) := by
  have hdot : ∑ i : Fin m, ‖(WithLp.toLp 2 (A *ᵥ v)) i‖ ^ 2 = dotProduct (A *ᵥ v) (A *ᵥ v) := by
    simp [dotProduct, sq]
  rw [EuclideanSpace.norm_sq_eq, hdot]
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- If `v ↦ A *ᵥ v` is injective on `Fin d → ℝ`, all eigenvalues of `Aᵀ * A` are strictly
positive. -/
theorem gaussianWeight_mulVec_eigenvalues_pos {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hinj : ∀ v : Fin d → ℝ, A *ᵥ v = 0 → v = 0) (k : Fin d) :
    0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self A
  let u := hG.eigenvectorBasis k
  have hu_norm : ‖u‖ = 1 := hG.eigenvectorBasis.orthonormal.1 k
  have hAu_ne : A *ᵥ u.ofLp ≠ 0 := fun h0 => by
    have hu0 : u = 0 := PiLp.ext (congrFun (hinj u.ofLp h0))
    simp [hu0] at hu_norm
  have hpos : 0 < ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 := by
    have hnorm : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ≠ 0 := fun h0 =>
      hAu_ne (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
    exact sq_pos_iff.mpr hnorm
  have heq : hG.eigenvalues k = ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 := by
    rw [norm_sq_mulVec_eq_dotProduct_transpose, hG.eigenvalues_eq k, RCLike.re_to_real,
      star_trivial]
    rfl
  exact heq ▸ hpos

private lemma eigenvectorUnitary_transpose_mul_self {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    let Q : Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    Qᵀ * Q = 1 := by
  intro Q
  have hu := Unitary.coe_star_mul_self
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at hu
  exact (Matrix.conjTranspose_eq_transpose_of_trivial Q) ▸ hu

private lemma gaussianWeight_mulVec_prod {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {t : ℝ} (ht : 0 < t) (w' : Fin d → ℝ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
    gaussianWeight t (WithLp.toLp 2 (A *ᵥ (Q *ᵥ w'))) =
      ∏ k : Fin d, gaussianWeight (t / √(hG.eigenvalues k)) (w' k) := by
  intro hG Q
  have hconj := hG.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hconj
  have hQ_conj : Qᵀ * (Aᵀ * A) * Q = Matrix.diagonal hG.eigenvalues := by
    change Qᴴ * (Aᵀ * A) * Q = Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) at hconj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at hconj
  have hnorm :
      ‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ w'))‖ ^ 2 = ∑ k : Fin d, hG.eigenvalues k * w' k ^ 2 := by
    rw [Matrix.mulVec_mulVec, norm_sq_mulVec_eq_dotProduct_transpose,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A Q,
      ← Matrix.mul_assoc Qᵀ (Aᵀ * A) Q, hQ_conj]
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  simp_rw [ProbabilityTheory.gaussianWeight]
  rw [hnorm, ← Real.exp_sum]
  congr 1
  have heq : (Real.pi * ∑ k, hG.eigenvalues k * w' k ^ 2) / t ^ 2 =
      ∑ k, Real.pi * w' k ^ 2 / (t / √(hG.eigenvalues k)) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, Real.sq_sqrt (hpos k).le]
    field_simp [(hpos k).ne', ht.ne']
  simpa [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib] using congrArg Neg.neg heq

private lemma map_eigenvectorUnitary_volume {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    let Q : Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    Measure.map Q.mulVecLin volume = (volume : Measure (Fin d → ℝ)) := by
  intro Q
  have hdet_sq : Q.det ^ 2 = 1 := by
    have := congrArg Matrix.det (eigenvectorUnitary_transpose_mul_self A)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
    exact this
  have hdet_ne : Q.det ≠ 0 := fun h0 => by simp [h0] at hdet_sq
  have habs : |Q.det| = 1 := by rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Gaussian weight integral along an injective linear embedding `w' ↦ A *ᵥ w'`. -/
theorem gaussianWeight_mulVec_integral {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) ∂volume =
      ENNReal.ofReal (∏ k : Fin d,
        t / √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)) := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self A
  let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
  let σ : Fin d → ℝ := fun k => t / √(hG.eigenvalues k)
  have hσ_pos (k : Fin d) : 0 < σ k := div_pos ht (Real.sqrt_pos.mpr (hpos k))
  have hQ_meas : Measurable (Q.mulVecLin : (Fin d → ℝ) → Fin d → ℝ) :=
    (LinearMap.continuous_on_pi Q.mulVecLin).measurable
  have hfm : Measurable fun w' : Fin d → ℝ =>
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) :=
    ENNReal.measurable_ofReal.comp ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (LinearMap.continuous_on_pi A.mulVecLin).measurable))
  calc ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) ∂volume
      = ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')))
          ∂(Measure.map Q.mulVecLin volume) := by rw [map_eigenvectorUnitary_volume A]
    _ = ∫⁻ w' : Fin d → ℝ,
          ∏ k : Fin d, ENNReal.ofReal (gaussianWeight (σ k) (w' k)) ∂volume := by
          rw [lintegral_map hfm hQ_meas]
          refine lintegral_congr fun w' => ?_
          change ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ (Q *ᵥ w')))) = _
          rw [gaussianWeight_mulVec_prod A hpos ht w', ENNReal.ofReal_prod_of_nonneg fun k _ =>
            (ProbabilityTheory.gaussianWeight_pos (σ k) _).le]
    _ = ∏ k : Fin d, ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight (σ k) x) ∂volume :=
          MeasureTheory.lintegral_fintype_prod_eq_prod fun k =>
            ENNReal.measurable_ofReal.comp
              (ProbabilityTheory.continuous_gaussianWeight _).measurable
    _ = ∏ k : Fin d, ENNReal.ofReal (σ k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal
              (ProbabilityTheory.integrable_gaussianWeight_real (σ k) (hσ_pos k))
              (.of_forall fun _ => (ProbabilityTheory.gaussianWeight_pos _ _).le),
            ProbabilityTheory.integral_gaussianWeight (σ k) (hσ_pos k), Module.finrank_self,
            pow_one]
    _ = ENNReal.ofReal (∏ k : Fin d, σ k) :=
          (ENNReal.ofReal_prod_of_nonneg fun k _ => (hσ_pos k).le).symm

private lemma lintegral_normalized_gaussianWeight_conv {s α t : ℝ} (hs : 0 < s) (hα : 0 < α)
    (ht : 0 < t) (hsq : t ^ 2 = s ^ 2 + α ^ 2) (z : ℝ) :
    ENNReal.ofReal (gaussianWeight t z / t) =
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight α (z - x) / α) ∂
        (volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight s x / s)) := by
  have hm_s : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight s x / s) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight s).measurable.div_const _)
  have hm_α : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight α (z - x) / α) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        (measurable_const.sub measurable_id)).div_const _)
  have hm_prod : Measurable fun x : ℝ =>
      ENNReal.ofReal (gaussianWeight α (z - x) * gaussianWeight s x) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        (measurable_const.sub measurable_id)).mul
          (ProbabilityTheory.continuous_gaussianWeight s).measurable)
  have heq_int (x : ℝ) :
      ENNReal.ofReal (gaussianWeight s x / s) * ENNReal.ofReal (gaussianWeight α (z - x) / α) =
        ENNReal.ofReal (s * α)⁻¹ *
          ENNReal.ofReal (gaussianWeight α (z - x) * gaussianWeight s x) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (ProbabilityTheory.gaussianWeight_pos s x).le hs.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hs hα).le)]
    congr 1
    ring
  have h1d := lintegral_gaussianWeight_mul_gaussianWeight hs hα ht hsq z
  rw [Module.finrank_self, pow_one] at h1d
  rw [lintegral_withDensity_eq_lintegral_mul volume hm_s hm_α]
  simp_rw [Pi.mul_apply, heq_int]
  rw [lintegral_const_mul _ hm_prod, h1d, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hs hα).le)]
  congr 1
  field_simp [hs.ne', hα.ne']

/-- Convolution representation of `gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))` by an
isotropic Gaussian of parameter `α` when every singular value of `A` is at most `ξ` and
`ξ * α < t`. -/
theorem gaussianWeight_mulVec_conv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {ξ α t : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (ht_gt : ξ * α < t)
    (hsv : ∀ k : Fin (Fintype.card (Fin d)),
      Cslib.ForMathlib.Matrix.singularValues A k ≤ ξ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let I₀ : ℝ := ∏ k : Fin d, t / √(hG.eigenvalues k)
    ∃ μ_Q : Measure (Fin d → ℝ), IsProbabilityMeasure μ_Q ∧
      ∀ w' : Fin d → ℝ,
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')) / I₀) =
          ∫⁻ δ : Fin d → ℝ,
            ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - δ)) / α ^ d) ∂μ_Q := by
  intro hG I₀
  let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
  have hQ_mul : Q * Qᵀ = 1 := mul_eq_one_comm.mpr (eigenvectorUnitary_transpose_mul_self A)
  have ht : 0 < t := lt_trans (mul_pos hξ hα) ht_gt
  let t_k : Fin d → ℝ := fun k => t / √(hG.eigenvalues k)
  let s_k : Fin d → ℝ := fun k => √(t_k k ^ 2 - α ^ 2)
  have ht_k_gt (k : Fin d) : α < t_k k := by
    have _ : Nonempty (Fin d) := ⟨k⟩
    have heig : hG.eigenvalues k ≤ ξ ^ 2 := (hG.eigenvalues₀_antitone (Nat.zero_le _)).trans
      ((Cslib.ForMathlib.Matrix.singularValues_sq A ⟨0, Fintype.card_pos⟩).symm ▸
        pow_le_pow_left₀ (Cslib.ForMathlib.Matrix.singularValues_nonneg A _) (hsv _) 2)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (hpos k)), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hξ.le, heig⟩) hα.le).trans_lt ht_gt
  have hsub (k : Fin d) : 0 < t_k k ^ 2 - α ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hα.le (lt_trans hα (ht_k_gt k)).le).mpr (ht_k_gt k))
  have hs_k_pos (k : Fin d) : 0 < s_k k := Real.sqrt_pos.mpr (hsub k)
  let μ_prod : Measure (Fin d → ℝ) := Measure.pi fun k =>
    volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight (s_k k) x / s_k k)
  have (k : Fin d) : IsProbabilityMeasure
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight (s_k k) x / s_k k)) := by
    simpa only [Module.finrank_self, pow_one] using
      ProbabilityTheory.isProbabilityMeasure_gaussianWeight (E := ℝ) (s_k k) (hs_k_pos k)
  have hQ_meas : Measurable (Q.mulVecLin : (Fin d → ℝ) → Fin d → ℝ) :=
    (LinearMap.continuous_on_pi Q.mulVecLin).measurable
  refine ⟨μ_prod.map Q.mulVecLin,
    (Measure.isProbabilityMeasure_map_iff hQ_meas.aemeasurable).mpr inferInstance, fun w' => ?_⟩
  let z : Fin d → ℝ := Qᵀ *ᵥ w'
  have hz : Q *ᵥ z = w' := by rw [Matrix.mulVec_mulVec, hQ_mul, Matrix.one_mulVec]
  have hm_int : Measurable fun y : Fin d → ℝ => ENNReal.ofReal
      (gaussianWeight α (WithLp.toLp 2 (w' - y)) / α ^ d) := ENNReal.measurable_ofReal.comp
    (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp ((PiLp.continuous_toLp 2
      _).measurable.comp (measurable_const.sub measurable_id))).div_const _)
  have hR (δ : Fin d → ℝ) :
      ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - Q.mulVecLin δ)) / α ^ d) =
        ∏ k : Fin d, ENNReal.ofReal (gaussianWeight α (z k - δ k) / α) := by
    have hnorm : ‖WithLp.toLp 2 (w' - Q.mulVecLin δ)‖ ^ 2 = ∑ k : Fin d, (z k - δ k) ^ 2 := by
      rw [show w' - Q.mulVecLin δ = Q *ᵥ (z - δ) by simp [Matrix.mulVec_sub, hz],
        norm_sq_mulVec_eq_dotProduct_transpose, eigenvectorUnitary_transpose_mul_self A,
        Matrix.one_mulVec]
      simp [dotProduct, sq]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ =>
        div_nonneg (ProbabilityTheory.gaussianWeight_pos α _).le hα.le,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    simp only [ProbabilityTheory.gaussianWeight, hnorm, Real.norm_eq_abs, sq_abs, ← Real.exp_sum,
      Finset.mul_sum, Finset.sum_div]
  rw [lintegral_map hm_int hQ_meas, funext hR,
    MeasureTheory.lintegral_fintype_prod_eq_prod
      (f := fun k x => ENNReal.ofReal (gaussianWeight α (z k - x) / α)) fun k =>
        ENNReal.measurable_ofReal.comp
          (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
            (measurable_const.sub measurable_id)).div_const _),
    show gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')) / I₀ =
      ∏ k : Fin d, gaussianWeight (t_k k) (z k) / t_k k from by
      rw [← hz, gaussianWeight_mulVec_prod A hpos ht z, Finset.prod_div_distrib],
    ENNReal.ofReal_prod_of_nonneg fun k _ =>
      div_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le (lt_trans hα (ht_k_gt k)).le]
  refine Finset.prod_congr rfl fun k _ =>
    lintegral_normalized_gaussianWeight_conv (hs_k_pos k) hα (lt_trans hα (ht_k_gt k)) ?_ (z k)
  simpa only [s_k, Real.sq_sqrt (hsub k).le] using (sub_add_cancel (t_k k ^ 2) (α ^ 2)).symm

end Cslib.ForMathlib.ProbabilityTheory
