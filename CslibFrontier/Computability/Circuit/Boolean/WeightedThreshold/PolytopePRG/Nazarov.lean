/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Proof of Nazarov's Gaussian Anticoncentration Inequality

Formalizes the 1D reverse Mills inequality `gaussianPDFReal_le_mul_tail` and Nazarov's Gaussian
anticoncentration inequality for polytopes ([Nazarov2003];
[ChernozhukovChetverikovKato2017, Lemma A.1]):
`Pr_{G ~ N(0, I_n)}[0 < max_j (⟪w_j, G⟫ - θ_j) ≤ δ] ≤ δ * (√(2 * log m) + 2)`
(`measureReal_stdGaussian_max_inner_sub_mem_Ioc_le` and its `Measure.pi` form
`measureReal_pi_gaussianReal_max_sum_sub_mem_Ioc_le`).

## References

* [V. Chernozhukov, D. Chetverikov, K. Kato, *Central Limit Theorems and Bootstrap in High
  Dimensions*][ChernozhukovChetverikovKato2017]
* [F. Nazarov, *On the maximal perimeter of a convex set in `ℝⁿ` with respect to a Gaussian
  measure*][Nazarov2003]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

section Nazarov

/-- **1D reverse Mills ratio bound**: for every `u ≥ 0`,
`φ(u) ≤ (u + 1) * (gaussianReal 0 1).real (Set.Ioi u)`.
Proved directly by FTC on `F(x) = -φ(x) / (x + 1)`, whose derivative satisfies
`F'(x) = φ(x) * (x² + x + 1) / (x + 1)² ≤ φ(x)` for all `x ≥ 0`. -/
theorem gaussianPDFReal_le_mul_tail {u : ℝ} (hu : 0 ≤ u) :
    gaussianPDFReal 0 1 u ≤ (u + 1) * (gaussianReal 0 1).real (Set.Ioi u) := by
  have hu1 : 0 < u + 1 := by linarith
  rw [← div_le_iff₀' hu1]
  let φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
  let F (x : ℝ) : ℝ := -φ x / (x + 1)
  have hφ_def (x : ℝ) : φ x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    dsimp only [φ]
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
  have hφ_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
    have hfun : φ = fun y => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := funext hφ_def
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      refine this.congr_deriv ?_; ring
    have h2 := h1.exp.const_mul (√(2 * π))⁻¹
    refine h2.congr_deriv ?_
    ring
  have hF_deriv (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt F (φ x * (x ^ 2 + x + 1) / (x + 1) ^ 2) x := by
    have hx1 : x + 1 ≠ 0 := by linarith
    have hd := ((hφ_deriv x).neg).div ((hasDerivAt_id x).add_const 1) hx1
    refine hd.congr_deriv ?_
    dsimp only [id, Pi.neg_apply]
    field_simp [hx1]
    ring
  have hstep (R : ℝ) (hR : u ≤ R) :
      φ u / (u + 1) - φ R / (R + 1) ≤ (gaussianReal 0 1).real (Set.Ioi u) := by
    have hint_F : IntervalIntegrable (fun x => φ x * (x ^ 2 + x + 1) / (x + 1) ^ 2) volume u R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine ContinuousOn.div ?_ ?_ (fun x hx => by
        have : 0 < x + 1 := by linarith [hu, hx.1]
        positivity)
      · exact ((continuous_gaussianPDFReal 0 1).continuousOn).mul (by fun_prop)
      · exact (continuous_id.add continuous_const).continuousOn.pow 2
    have hF_ftc : ∫ x in u..R, φ x * (x ^ 2 + x + 1) / (x + 1) ^ 2 = F R - F u := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hint_F
      rw [Set.uIcc_of_le hR] at hx
      exact hF_deriv x (hu.trans hx.1)
    have hmono : ∫ x in u..R, φ x * (x ^ 2 + x + 1) / (x + 1) ^ 2 ≤ ∫ x in u..R, φ x := by
      refine intervalIntegral.integral_mono_on hR hint_F
        ((continuous_gaussianPDFReal 0 1).intervalIntegrable u R) fun x hx => ?_
      have hx0 : 0 ≤ x := hu.trans hx.1
      have hx1 : 0 < (x + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hx1]
      have hφ_nn : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
      have hpoly : x ^ 2 + x + 1 ≤ (x + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hpoly hφ_nn
    have hint_eq : ∫ x in u..R, φ x = (gaussianReal 0 1).real (Set.Ioc u R) := by
      rw [intervalIntegral.integral_of_le hR, Measure.real,
        gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
          fun x _ => gaussianPDFReal_nonneg 0 1 x)]
    have hsub : (gaussianReal 0 1).real (Set.Ioc u R) ≤ (gaussianReal 0 1).real (Set.Ioi u) :=
      measureReal_mono Set.Ioc_subset_Ioi_self
    have hFsub : F R - F u = φ u / (u + 1) - φ R / (R + 1) := by dsimp only [F]; ring
    linarith
  -- Let `R → ∞`: `0 ≤ φ R / (R + 1) ≤ (√(2π))⁻¹ / (R + 1) → 0`.
  by_contra hlt
  push Not at hlt
  set ε := φ u / (u + 1) - (gaussianReal 0 1).real (Set.Ioi u)
  have hε : 0 < ε := sub_pos.mpr hlt
  set R := max u (1 / ε)
  have hR_ge : u ≤ R := le_max_left _ _
  have hR_pos : 0 < R + 1 := by linarith [hu, hR_ge]
  have hφR_le : φ R ≤ 1 := by
    have h1 := gaussianPDFReal_le 0 1 R
    have h2 : (1 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    exact h1.trans (inv_le_one_of_one_le₀ h2)
  have hdiv_lt : φ R / (R + 1) < ε := by
    have hR2 : 1 / ε ≤ R := le_max_right _ _
    have h1 : 1 < ε * (R + 1) := by
      have := (div_le_iff₀ hε).mp hR2
      linarith
    rw [div_lt_iff₀ hR_pos]
    linarith
  linarith [hstep R hR_ge]

/-- Upper bound on the standard Gaussian PDF integral over `[a, b]` from a pointwise density cap. -/
private theorem integral_gaussianPDFReal_le_mul {a b c : ℝ} (hab : a ≤ b)
    (hbd : ∀ x ∈ Set.Icc a b, gaussianPDFReal 0 1 x ≤ c) :
    ∫ x in a..b, gaussianPDFReal 0 1 x ≤ (b - a) * c := by
  calc ∫ x in a..b, gaussianPDFReal 0 1 x
      ≤ ∫ _x in a..b, c :=
        intervalIntegral.integral_mono_on hab
          ((continuous_gaussianPDFReal 0 1).intervalIntegrable _ _)
          intervalIntegrable_const hbd
    _ = (b - a) * c := by simp [smul_eq_mul]

/-- 1D upward-closed slice bound under `gaussianReal 0 1`: if `S ⊆ ℝ` is measurable and
upward-closed (`∀ x ∈ S, ∀ t ≥ 0, x + t ∈ S`), then for every `a : ℝ`, `δ > 0`, and `R ≥ 0`,
`(gaussianReal 0 1).real (S ∩ Set.Ioc a (a + δ)) ≤
  δ * (gaussianPDFReal 0 1 R + (R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a))`. -/
private theorem measureReal_gaussianReal_upward_Ioc_le {S : Set ℝ} (_hSm : MeasurableSet S)
    (hSup : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → x + t ∈ S) (a : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    (gaussianReal 0 1).real (S ∩ Set.Ioc a (a + δ)) ≤
      δ * (gaussianPDFReal 0 1 R + (R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a)) := by
  have hrhs_nn : 0 ≤ δ * (gaussianPDFReal 0 1 R +
      (R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a)) := by
    have h1 := gaussianPDFReal_nonneg 0 1 R
    have h2 := measureReal_nonneg (μ := gaussianReal 0 1) (s := S ∩ Set.Ioi a)
    positivity
  rcases Set.eq_empty_or_nonempty (S ∩ Set.Ioc a (a + δ)) with hemp | hne
  · rw [hemp, measureReal_empty]; exact hrhs_nn
  set x₁ := sInf (S ∩ Set.Ioc a (a + δ))
  have hbdd : BddBelow (S ∩ Set.Ioc a (a + δ)) := ⟨a, fun _ hx => hx.2.1.le⟩
  have hx₁_ge : a ≤ x₁ := le_csInf hne fun _ hx => hx.2.1.le
  have hx₁_le : x₁ ≤ a + δ := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact (csInf_le hbdd hx₀).trans hx₀.2.2
  have hsub_Icc : S ∩ Set.Ioc a (a + δ) ⊆ Set.Icc x₁ (a + δ) := fun x hx =>
    ⟨csInf_le hbdd hx, hx.2.2⟩
  have hIoi_sub : Set.Ioi x₁ ⊆ S ∩ Set.Ioi a := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy
    have hyS : y ∈ S := by
      have := hSup x hx.1 (y - x) (sub_nonneg.mpr hxy.le)
      rwa [add_sub_cancel] at this
    exact ⟨hyS, hx.2.1.trans hxy⟩
  have hmeas_Icc : (gaussianReal 0 1).real (Set.Icc x₁ (a + δ)) =
      ∫ x in x₁..(a + δ), gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx₁_le,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hx₁_le
        fun x _ => gaussianPDFReal_nonneg 0 1 x)]
  have hle_int : (gaussianReal 0 1).real (S ∩ Set.Ioc a (a + δ)) ≤
      ∫ x in x₁..(a + δ), gaussianPDFReal 0 1 x :=
    (measureReal_mono hsub_Icc).trans_eq hmeas_Icc
  have htail_ge : (gaussianReal 0 1).real (Set.Ioi x₁) ≤
      (gaussianReal 0 1).real (S ∩ Set.Ioi a) :=
    measureReal_mono hIoi_sub
  have hlen : a + δ - x₁ ≤ δ := by linarith
  by_cases hneg : x₁ < 0
  · have hhalf : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioi x₁) := by
      have hIoi0 : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
        rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
          cdf_gaussianReal_zero_zero one_ne_zero]
        norm_num
      exact hIoi0 ▸ measureReal_mono (Set.Ioi_subset_Ioi hneg.le)
    have hpdf_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
        rw [NNReal.coe_one, mul_one]
        exact (Real.sqrt_sq zero_le_two).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
      exact (gaussianPDFReal_le 0 1 x).trans ((inv_anti₀ two_pos h2).trans_eq (by norm_num))
    have hint_bd := integral_gaussianPDFReal_le_mul hx₁_le fun x _ => hpdf_half x
    have hpdfR_nn : 0 ≤ gaussianPDFReal 0 1 R := gaussianPDFReal_nonneg 0 1 R
    have htail1 : (1 / 2 : ℝ) ≤ (R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a) := by
      have : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (S ∩ Set.Ioi a) := hhalf.trans htail_ge
      nlinarith
    have h1 := mul_le_mul hlen htail1 (by norm_num) hδ.le
    nlinarith
  · push Not at hneg
    have hpdf_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
        gaussianPDFReal 0 1 t ≤ gaussianPDFReal 0 1 s := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith) two_pos.le
    by_cases hleR : x₁ ≤ R
    · have hint_bd := integral_gaussianPDFReal_le_mul hx₁_le fun x hx => hpdf_anti hneg hx.1
      have h1 : gaussianPDFReal 0 1 x₁ ≤ (R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a) :=
        (gaussianPDFReal_le_mul_tail hneg).trans
          (mul_le_mul (by linarith) htail_ge measureReal_nonneg (by linarith))
      have h2 := mul_le_mul hlen h1 (gaussianPDFReal_nonneg 0 1 x₁) hδ.le
      have hpdfR_nn : 0 ≤ gaussianPDFReal 0 1 R := gaussianPDFReal_nonneg 0 1 R
      nlinarith
    · push Not at hleR
      have hint_bd := integral_gaussianPDFReal_le_mul hx₁_le fun x hx =>
        hpdf_anti hR (hleR.le.trans hx.1)
      have h2 := mul_le_mul_of_nonneg_right hlen (gaussianPDFReal_nonneg 0 1 R)
      have htail_nn : 0 ≤ (gaussianReal 0 1).real (S ∩ Set.Ioi a) := measureReal_nonneg
      have hnonneg : 0 ≤ δ * ((R + 1) * (gaussianReal 0 1).real (S ∩ Set.Ioi a)) := by positivity
      linarith


/-- Orthogonal decomposition independence under `stdGaussian E`: for any unit vector `w`
(`‖w‖ = 1`), the 1D projection `x ↦ ⟪w, x⟫` and orthogonal residual `x ↦ x - ⟪w, x⟫ • w` are
independent under `stdGaussian E`, with joint law
`(gaussianReal 0 1).prod ((stdGaussian E).map Y)`. -/
private theorem stdGaussian_map_proj_orth {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    let E := EuclideanSpace ℝ (Fin n)
    let X : E → ℝ := fun x => ⟪w, x⟫
    let Y : E → E := fun x => x - ⟪w, x⟫ • w
    (stdGaussian E).map (fun x => (X x, Y x)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map Y) := by
  intro E X Y
  let LX : E →L[ℝ] ℝ := innerSL ℝ w
  let LY : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ w).smulRight w
  have hXY_eq : (fun x => (X x, Y x)) = fun x => (LX x, LY x) := rfl
  have hlaw : HasGaussianLaw (fun x => (X x, Y x)) (stdGaussian E) := by
    rw [hXY_eq]
    exact IsGaussian.hasGaussianLaw_id.map_fun (LX.prod LY)
  have hind : IndepFun X Y (stdGaussian E) := by
    refine hlaw.indepFun_of_covariance_inner fun c y => ?_
    have h1 : (fun x : E => ⟪c, X x⟫) = innerSL ℝ (c • w) := by
      funext x
      simp only [X, RCLike.inner_apply, conj_trivial, innerSL_apply_apply, inner_smul_left]
      ring
    have h2 : (fun x : E => ⟪y, Y x⟫) = innerSL ℝ (y - ⟪y, w⟫ • w) := by
      funext x
      simp only [Y, innerSL_apply_apply, inner_sub_right, inner_sub_left, inner_smul_right,
        inner_smul_left, RCLike.conj_to_real]
      ring
    rw [h1, h2]
    have hcov := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id
      (c • w) (y - ⟪y, w⟫ • w)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at hcov
    change cov[fun u => ⟪c • w, u⟫, fun u => ⟪y - ⟪y, w⟫ • w, u⟫; stdGaussian E] = 0
    rw [← hcov, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, real_inner_comm y w]
    ring
  have hmX : Measurable X := LX.continuous.measurable
  have hmY : Measurable Y := LY.continuous.measurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hind,
    stdGaussian_map_inner]
  have hnn : ‖w‖₊ ^ 2 = 1 := by
    ext; simp only [NNReal.coe_pow, coe_nnNorm, hw, one_pow, NNReal.coe_one]
  rw [hnn]

/-- Measurability of the finite maximum `x ↦ max_j (⟪w j, x⟫ - θ j)` on `EuclideanSpace`. -/
private theorem measurable_max_inner_sub {n m : ℕ} (hm : 0 < m)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (θ : Fin m → ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => ⟪w j, x⟫ - θ j := by
  convert Finset.measurable_sup' (s := (univ : Finset (Fin m))) ⟨⟨0, hm⟩, mem_univ _⟩
      (f := fun j x => ⟪w j, x⟫ - θ j) fun j _ =>
      ((innerSL ℝ (w j)).continuous.measurable).sub measurable_const using 1
  ext x; exact (Finset.sup'_apply (f := fun j x => ⟪w j, x⟫ - θ j) ..).symm

/-- Fubini disintegration of a pulled-back event under a product law `(gaussianReal 0 1).prod νY`,
also recording integrability of the slice probability. -/
private theorem measureReal_preimage_prod_gaussian {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {νY : Measure β} [IsProbabilityMeasure νY]
    {f : α → ℝ × β} (hf : Measurable f) (hprod : μ.map f = (gaussianReal 0 1).prod νY)
    {A : Set (ℝ × β)} (hA : MeasurableSet A) :
    Integrable (fun y => (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' A)) νY ∧
      μ.real (f ⁻¹' A) = ∫ y, (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' A) ∂νY := by
  have hmeas_sec : Measurable fun y => (gaussianReal 0 1) ((fun z => (z, y)) ⁻¹' A) :=
    measurable_measure_prodMk_right hA
  have hint : Integrable (fun y => (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' A)) νY := by
    refine Integrable.of_bound hmeas_sec.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine ⟨hint, ?_⟩
  rw [← map_measureReal_apply hf hA, hprod, Measure.real, Measure.prod_apply_symm hA,
    ← ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg)]
  exact lintegral_congr fun y => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Single-facet Nazarov slice bound: for any measurable region `R` upward-closed along a unit
vector `w` on which `M x = ⟪w, x⟫ - θ`, conditioning on the orthogonal complement `x - ⟪w, x⟫ • w`
bounds the band probability by the 1D upward-closed slice inequality at cutoff `Rcut ≥ 0`. -/
private theorem nazarov_facet_slice_le {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (θ : ℝ) (M : EuclideanSpace ℝ (Fin n) → ℝ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (hR_meas : MeasurableSet R) (hM_on_R : ∀ {x}, x ∈ R → M x = ⟪w, x⟫ - θ)
    (hR_up : ∀ {x}, x ∈ R → ∀ {t : ℝ}, 0 ≤ t → x + t • w ∈ R)
    {δ Rcut : ℝ} (hδ : 0 < δ) (hRcut : 0 ≤ Rcut) :
    let E := EuclideanSpace ℝ (Fin n)
    (stdGaussian E).real (R ∩ {x : E | 0 < M x ∧ M x ≤ δ}) ≤
      δ * (gaussianPDFReal 0 1 Rcut +
        (Rcut + 1) * (stdGaussian E).real (R ∩ {x : E | 0 < M x})) := by
  intro E
  set μ := stdGaussian E
  let X : E → ℝ := fun x => ⟪w, x⟫
  let Y : E → E := fun x => x - ⟪w, x⟫ • w
  let νY : Measure E := μ.map Y
  have hprod : μ.map (fun x => (X x, Y x)) = (gaussianReal 0 1).prod νY :=
    stdGaussian_map_proj_orth w hw
  have hY_meas : Measurable Y :=
    (ContinuousLinearMap.id ℝ E - (innerSL ℝ w).smulRight w).continuous.measurable
  have hXY_meas : Measurable fun x => (X x, Y x) :=
    (innerSL ℝ w).continuous.measurable.prodMk hY_meas
  have hνY_prob : IsProbabilityMeasure νY :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).2 inferInstance
  have hrecon (x : E) : X x • w + Y x = x := by dsimp only [X, Y]; abel
  have hrecon_meas : Measurable fun p : ℝ × E => p.1 • w + p.2 :=
    (measurable_fst.smul_const w).add measurable_snd
  have hlin : Measurable fun p : ℝ × E => ⟪w, p.1 • w + p.2⟫ - θ :=
    (((innerSL ℝ w).continuous.measurable).comp hrecon_meas).sub measurable_const
  let A : Set (ℝ × E) := {p | p.1 • w + p.2 ∈ R ∧
    0 < ⟪w, p.1 • w + p.2⟫ - θ ∧ ⟪w, p.1 • w + p.2⟫ - θ ≤ δ}
  let B : Set (ℝ × E) := {p | p.1 • w + p.2 ∈ R ∧ 0 < ⟪w, p.1 • w + p.2⟫ - θ}
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (((fun p : ℝ × E => p.1 • w + p.2) ⁻¹' R) ∩
      ({p : ℝ × E | 0 < ⟪w, p.1 • w + p.2⟫ - θ} ∩ {p : ℝ × E | ⟪w, p.1 • w + p.2⟫ - θ ≤ δ}))
    exact (hR_meas.preimage hrecon_meas).inter
      ((measurableSet_lt measurable_const hlin).inter (measurableSet_le hlin measurable_const))
  have hB_meas : MeasurableSet B := by
    change MeasurableSet (((fun p : ℝ × E => p.1 • w + p.2) ⁻¹' R) ∩
      {p : ℝ × E | 0 < ⟪w, p.1 • w + p.2⟫ - θ})
    exact (hR_meas.preimage hrecon_meas).inter (measurableSet_lt measurable_const hlin)
  have hpreA : (fun x => (X x, Y x)) ⁻¹' A = R ∩ {x : E | 0 < M x ∧ M x ≤ δ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A, hrecon]
    exact ⟨fun ⟨hxR, h1, h2⟩ => ⟨hxR, by rwa [hM_on_R hxR], by rwa [hM_on_R hxR]⟩,
      fun ⟨hxR, h1, h2⟩ => ⟨hxR, by rwa [← hM_on_R hxR], by rwa [← hM_on_R hxR]⟩⟩
  have hpreB : (fun x => (X x, Y x)) ⁻¹' B = R ∩ {x : E | 0 < M x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, B, hrecon]
    exact ⟨fun ⟨hxR, h1⟩ => ⟨hxR, by rwa [hM_on_R hxR]⟩,
      fun ⟨hxR, h1⟩ => ⟨hxR, by rwa [← hM_on_R hxR]⟩⟩
  obtain ⟨hintA, hμA⟩ := measureReal_preimage_prod_gaussian hXY_meas hprod hA_meas
  obtain ⟨hintB, hμB⟩ := measureReal_preimage_prod_gaussian hXY_meas hprod hB_meas
  rw [hpreA] at hμA
  rw [hpreB] at hμB
  have hslice (y : E) :
      (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' A) ≤
        δ * (gaussianPDFReal 0 1 Rcut +
          (Rcut + 1) * (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' B)) := by
    let Sy : Set ℝ := {z : ℝ | z • w + y ∈ R}
    have hSy_meas : MeasurableSet Sy :=
      hR_meas.preimage ((measurable_id.smul_const w).add measurable_const)
    have hSy_up : ∀ z ∈ Sy, ∀ t : ℝ, 0 ≤ t → z + t ∈ Sy := fun z hz t ht => by
      change (z + t) • w + y ∈ R
      rw [add_smul, add_right_comm]
      exact hR_up hz ht
    set ay : ℝ := θ - ⟪w, y⟫
    have hself : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have hA_eq : ((fun z => (z, y)) ⁻¹' A) = Sy ∩ Set.Ioc ay (ay + δ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, A, Sy, ay,
        inner_add_right, inner_smul_right, hself, mul_one]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    have hB_eq : ((fun z => (z, y)) ⁻¹' B) = Sy ∩ Set.Ioi ay := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, B, Sy, ay,
        inner_add_right, inner_smul_right, hself, mul_one]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hA_eq, hB_eq]
    exact measureReal_gaussianReal_upward_Ioc_le hSy_meas hSy_up ay hδ hRcut
  rw [hμA, hμB]
  calc ∫ y, (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' A) ∂νY
      ≤ ∫ y, δ * (gaussianPDFReal 0 1 Rcut +
          (Rcut + 1) * (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' B)) ∂νY :=
        integral_mono hintA (((integrable_const _).add (hintB.const_mul _)).const_mul _) hslice
    _ = δ * (gaussianPDFReal 0 1 Rcut +
          (Rcut + 1) * ∫ y, (gaussianReal 0 1).real ((fun z => (z, y)) ⁻¹' B) ∂νY) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hintB.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Disjoint first-maximizer facet partition for `max_j (⟪w j, x⟫ - θ j)`: measurability,
disjointness, cover, evaluation identity, and upward closure along `+w j`. -/
private theorem nazarov_maximizer_regions {n m : ℕ} (hm : 0 < m)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (hw : ∀ j, ‖w j‖ = 1) (θ : Fin m → ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let M (x : E) : ℝ := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => ⟪w j, x⟫ - θ j
    let R (j : Fin m) : Set E :=
      {x : E | (∀ k : Fin m, ⟪w k, x⟫ - θ k ≤ ⟪w j, x⟫ - θ j) ∧
        (∀ k : Fin m, k < j → ⟪w k, x⟫ - θ k < ⟪w j, x⟫ - θ j)}
    (∀ j, MeasurableSet (R j)) ∧
    (Pairwise fun j₁ j₂ => Disjoint (R j₁) (R j₂)) ∧
    (∀ x : E, ∃ j : Fin m, x ∈ R j) ∧
    (∀ j {x : E}, x ∈ R j → M x = ⟪w j, x⟫ - θ j) ∧
    (∀ j {x : E}, x ∈ R j → ∀ {t : ℝ}, 0 ≤ t → x + t • w j ∈ R j) := by
  intro E M R
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
  · change MeasurableSet ({x : E | ∀ k : Fin m, ⟪w k, x⟫ - θ k ≤ ⟪w j, x⟫ - θ j} ∩
      {x : E | ∀ k : Fin m, k < j → ⟪w k, x⟫ - θ k < ⟪w j, x⟫ - θ j})
    refine MeasurableSet.inter ?_ ?_
    · rw [show {x : E | ∀ k : Fin m, ⟪w k, x⟫ - θ k ≤ ⟪w j, x⟫ - θ j} =
          ⋂ k : Fin m, {x : E | ⟪w k, x⟫ - θ k ≤ ⟪w j, x⟫ - θ j} by ext x; simp]
      exact MeasurableSet.iInter fun k => measurableSet_le
        (((innerSL ℝ (w k)).continuous.measurable).sub measurable_const)
        (((innerSL ℝ (w j)).continuous.measurable).sub measurable_const)
    · rw [show {x : E | ∀ k : Fin m, k < j → ⟪w k, x⟫ - θ k < ⟪w j, x⟫ - θ j} =
          ⋂ k : Fin m, ⋂ _ : k < j, {x : E | ⟪w k, x⟫ - θ k < ⟪w j, x⟫ - θ j} by ext x; simp]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt
        (((innerSL ℝ (w k)).continuous.measurable).sub measurable_const)
        (((innerSL ℝ (w j)).continuous.measurable).sub measurable_const)
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hx₁.1 j₂, hx₂.2 j₁ hlt]
    · linarith [hx₂.1 j₁, hx₁.2 j₂ hgt]
  · intro x
    have hne : (univ.filter fun j : Fin m => ⟪w j, x⟫ - θ j = M x).Nonempty := by
      obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => ⟪w j, x⟫ - θ j
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj.symm⟩⟩
    let j₀ := (univ.filter fun j : Fin m => ⟪w j, x⟫ - θ j = M x).min' hne
    have hj₀_eq : ⟪w j₀, x⟫ - θ j₀ = M x := (mem_filter.mp (min'_mem _ hne)).2
    refine ⟨j₀, fun k => ?_, fun k hk => ?_⟩
    · rw [hj₀_eq]; exact le_sup' (fun j => ⟪w j, x⟫ - θ j) (mem_univ k)
    · have hle : ⟪w k, x⟫ - θ k ≤ ⟪w j₀, x⟫ - θ j₀ := by
        rw [hj₀_eq]; exact le_sup' (fun j => ⟪w j, x⟫ - θ j) (mem_univ k)
      refine lt_of_le_of_ne hle fun heq => (not_le_of_gt hk) (min'_le _ k ?_)
      exact mem_filter.mpr ⟨mem_univ _, heq.trans hj₀_eq⟩
  · intro j x hx
    exact le_antisymm (sup'_le _ _ fun k _ => hx.1 k)
      (le_sup' (fun k => ⟪w k, x⟫ - θ k) (mem_univ j))
  · intro j x hx t ht
    have hcs (k : Fin m) : ⟪w k, w j⟫ ≤ 1 := by
      have h1 := real_inner_le_norm (w k) (w j)
      rw [hw k, hw j, mul_one] at h1; exact h1
    have hself : ⟪w j, w j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw j, one_pow]
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, hself, mul_one]
      nlinarith [hx.1 k, hcs k]
    · rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, hself, mul_one]
      nlinarith [hx.2 k hk, hcs k]

/-- **Nazarov's Gaussian Anticoncentration Inequality for Polytopes**
([Nazarov2003]; [ChernozhukovChetverikovKato2017, Lemma A.1]):
for `m ≥ 1` unit vectors `w : Fin m → EuclideanSpace ℝ (Fin n)` (`‖w j‖ = 1`), arbitrary offsets
`θ : Fin m → ℝ`, and `δ > 0`,
`(stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | 0 < max_j (⟪w j, x⟫ - θ j) ∧`
`  max_j (⟪w j, x⟫ - θ j) ≤ δ} ≤ δ * (√(2 * Real.log m) + 2)`. -/
theorem measureReal_stdGaussian_max_inner_sub_mem_Ioc_le {n m : ℕ} (hm : 0 < m)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (hw : ∀ j, ‖w j‖ = 1)
    (θ : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let E := EuclideanSpace ℝ (Fin n)
    let M (x : E) : ℝ := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => ⟪w j, x⟫ - θ j
    (stdGaussian E).real {x : E | 0 < M x ∧ M x ≤ δ} ≤
      δ * (√(2 * Real.log m) + 2) := by
  intro E M
  set μ := stdGaussian E
  obtain ⟨hR_meas, hR_disj, hR_cover, hM_on_R, hR_up⟩ := nazarov_maximizer_regions hm w hw θ
  let R (j : Fin m) : Set E :=
    {x : E | (∀ k : Fin m, ⟪w k, x⟫ - θ k ≤ ⟪w j, x⟫ - θ j) ∧
      (∀ k : Fin m, k < j → ⟪w k, x⟫ - θ k < ⟪w j, x⟫ - θ j)}
  set Rcut : ℝ := √(2 * Real.log m)
  have hRcut_nn : 0 ≤ Rcut := Real.sqrt_nonneg _
  have hfacet (j : Fin m) :
      μ.real (R j ∩ {x : E | 0 < M x ∧ M x ≤ δ}) ≤
        δ * (gaussianPDFReal 0 1 Rcut + (Rcut + 1) * μ.real (R j ∩ {x : E | 0 < M x})) :=
    nazarov_facet_slice_le (w j) (hw j) (θ j) M (R j) (hR_meas j)
      (hM_on_R j) (hR_up j) hδ hRcut_nn
  have hM_meas : Measurable M := measurable_max_inner_sub hm w θ
  have hband_meas : MeasurableSet {x : E | 0 < M x ∧ M x ≤ δ} :=
    (measurableSet_lt measurable_const hM_meas).inter (measurableSet_le hM_meas measurable_const)
  have hpos_meas : MeasurableSet {x : E | 0 < M x} := measurableSet_lt measurable_const hM_meas
  have hcover_inter (S : Set E) : S = ⋃ j ∈ (univ : Finset (Fin m)), (R j ∩ S) := by
    ext x; simp only [Set.mem_iUnion, mem_univ, Set.mem_inter_iff]
    exact ⟨fun hx => let ⟨j, hj⟩ := hR_cover x; ⟨j, trivial, hj, hx⟩, fun ⟨_, _, _, hx⟩ => hx⟩
  have hsum_band : μ.real {x : E | 0 < M x ∧ M x ≤ δ} =
      ∑ j : Fin m, μ.real (R j ∩ {x : E | 0 < M x ∧ M x ≤ δ}) := by
    conv_lhs => rw [hcover_inter {x : E | 0 < M x ∧ M x ≤ δ}]
    exact measureReal_biUnion_finset (fun j₁ _ j₂ _ hne =>
        (hR_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun j _ => (hR_meas j).inter hband_meas)
  have hsum_pos : ∑ j : Fin m, μ.real (R j ∩ {x : E | 0 < M x}) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun j₁ _ j₂ _ hne =>
        (hR_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun j _ => (hR_meas j).inter hpos_meas), ← hcover_inter {x : E | 0 < M x}]
    exact measureReal_le_one
  have hm_pdf : (m : ℝ) * gaussianPDFReal 0 1 Rcut ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hRsq : Rcut ^ 2 = 2 * Real.log m := Real.sq_sqrt (by positivity)
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, hRsq]
    rw [show -(2 * Real.log m) / 2 = -Real.log m by ring,
      Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < m)]
    have h1 : (m : ℝ) * ((√(2 * π))⁻¹ * ((m : ℝ)⁻¹)) = (√(2 * π))⁻¹ := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [h1]
    exact inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three])
  calc μ.real {x : E | 0 < M x ∧ M x ≤ δ}
      = ∑ j : Fin m, μ.real (R j ∩ {x : E | 0 < M x ∧ M x ≤ δ}) := hsum_band
    _ ≤ ∑ j : Fin m, δ * (gaussianPDFReal 0 1 Rcut +
          (Rcut + 1) * μ.real (R j ∩ {x : E | 0 < M x})) := sum_le_sum fun j _ => hfacet j
    _ = δ * ((m : ℝ) * gaussianPDFReal 0 1 Rcut +
          (Rcut + 1) * ∑ j : Fin m, μ.real (R j ∩ {x : E | 0 < M x})) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_sum]
    _ ≤ δ * (1 + (Rcut + 1) * 1) := by gcongr
    _ = δ * (Rcut + 2) := by ring

/-- Product-measure (`Measure.pi (fun _ : Fin n => gaussianReal 0 1)`) form of Nazarov's
inequality for unit vectors `v : Fin m → Fin n → ℝ` (`∑ i, v j i ^ 2 = 1`). -/
theorem measureReal_pi_gaussianReal_max_sum_sub_mem_Ioc_le {n m : ℕ} (hm : 0 < m)
    (v : Fin m → Fin n → ℝ) (hv : ∀ j, ∑ i : Fin n, v j i ^ 2 = 1)
    (θ : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let P := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let M (z : Fin n → ℝ) : ℝ :=
      univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => (∑ i : Fin n, v j i * z i) - θ j
    P.real {z : Fin n → ℝ | 0 < M z ∧ M z ≤ δ} ≤ δ * (√(2 * Real.log m) + 2) := by
  intro P M
  let E := EuclideanSpace ℝ (Fin n)
  let w (j : Fin m) : E := WithLp.toLp 2 (v j)
  have hw (j : Fin m) : ‖w j‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [w, Real.norm_eq_abs, sq_abs, hv j, Real.sqrt_one]
  let ME (x : E) : ℝ := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => ⟪w j, x⟫ - θ j
  have hME_eq (z : Fin n → ℝ) : ME (WithLp.toLp 2 z) = M z := by
    dsimp only [ME, M]
    refine Finset.sup'_congr ⟨⟨0, hm⟩, mem_univ _⟩ rfl fun j _ => ?_
    congr 1
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hME_meas : Measurable ME := measurable_max_inner_sub hm w θ
  have hS_meas : MeasurableSet {x : E | 0 < ME x ∧ ME x ≤ δ} :=
    (measurableSet_lt measurable_const hME_meas).inter (measurableSet_le hME_meas measurable_const)
  have hpre : {z : Fin n → ℝ | 0 < M z ∧ M z ≤ δ} =
      {z : Fin n → ℝ | WithLp.toLp 2 z ∈ {x : E | 0 < ME x ∧ ME x ≤ δ}} := by
    ext z
    change (0 < M z ∧ M z ≤ δ) ↔ (0 < ME (WithLp.toLp 2 z) ∧ ME (WithLp.toLp 2 z) ≤ δ)
    rw [hME_eq]
  rw [hpre, measureReal_pi_gaussianReal_eq hS_meas]
  exact measureReal_stdGaussian_max_inner_sub_mem_Ioc_le hm w hw θ hδ

end Nazarov

end Cslib.Circuits.Boolean.WeightedThreshold
