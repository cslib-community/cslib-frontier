/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexGradient
import CslibFrontier.Foundations.Probability.Gaussian.ConvexSmoothing
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.ProjectionShift
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian comparison for translated cutoff integrals

Split the cutoff expectation into its value under a matching Gaussian law
and a residual governed by the discrepancy on convex events. The residual
is bounded uniformly in the cutoff width. The translation cost of its
centered quadratic moment is inversely proportional to the noise scale.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {K : Set E} {δ s : ℝ}

private theorem dir_bound (μ : Measure E) [IsFiniteMeasure μ]
    (hK : Convex ℝ K) (ε t : ℝ) (z v : E) :
    let f := fun a => ∫ y, convexCutoff ε K (t • y + a) ∂μ
    ‖fderiv ℝ f z v‖ ≤ (Real.toNNReal (2 / ε) : ℝ) * μ.real univ * ‖v‖ := by
  intro f
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hy : AEStronglyMeasurable (fun y : E => t • y) μ := by fun_prop
  unfold f
  rw [(hasFDerivAt_integral_convexCutoff hK hy ε z).fderiv]
  exact norm_integral_le_of_norm_le_const
    (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_convexCutoff ε K))

/-- For two measures within `δ` on convex events, the centered quadratic
moment of their cutoff discrepancy has translation cost at most
`4δ‖u‖² / |s|` per unit shift at any nonzero noise scale `s`. -/
theorem abs_integral_cutoff_discrepancy_mul_centered_sq_le
    (h : ∀ U : Set E, Convex ℝ U → MeasurableSet U → |μ.real U - ν.real U| ≤ δ)
    (hK : Convex ℝ K) (ε t : ℝ) (hs : s ≠ 0) (a b u : E) :
    let f := fun z => (∫ y, convexCutoff ε K (t • y + z) ∂μ) -
      ∫ y, convexCutoff ε K (t • y + z) ∂ν
    |∫ x, (f (s • x + a) - f (s • x + b)) * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E| ≤
      4 * δ * ‖u‖ ^ 2 * (‖a - b‖ / |s|) := by
  intro f
  let F (P : Measure E) (z : E) := ∫ y, convexCutoff ε K (t • y + z) ∂P
  have hd (P : Measure E) [IsFiniteMeasure P] : Differentiable ℝ (F P) := by
    have hy : AEStronglyMeasurable (fun y : E => t • y) P := by fun_prop
    exact fun z => (hasFDerivAt_integral_convexCutoff hK hy ε z).differentiableAt
  have hb (z) : ‖f z‖ ≤ δ := by
    let T (y : E) := t • y + z
    have hm : Measurable T := by unfold T; fun_prop
    have hc := (lipschitzWith_convexCutoff ε K).continuous
    have hgap (U : Set E) (hu : IsClosed U) (hv : Convex ℝ U) :
        |(μ.map T).real U - (ν.map T).real U| ≤ δ := by
      rw [map_measureReal_apply hm hu.measurableSet, map_measureReal_apply hm hu.measurableSet]
      exact h _ ((hv.translate_preimage_left z).smul_preimage t) (hu.measurableSet.preimage hm)
    have hb := abs_integral_convexCutoff_sub_le hK ε hgap
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
      integral_map hm.aemeasurable hc.aestronglyMeasurable] at hb
    exact (Real.norm_eq_abs _).trans_le hb
  let D (z : E) := fderiv ℝ (F μ) z - fderiv ℝ (F ν) z
  let v := s⁻¹ • (a - b)
  let g (x : E) := f (s • x + b)
  let g' (x : E) := D (s • x + b) (a - b)
  have hf (z) : HasFDerivAt f (D z) z := ((hd μ z).hasFDerivAt).sub (hd ν z).hasFDerivAt
  have hg (x) : HasLineDerivAt ℝ g (g' x) x v := by
    have he (q : ℝ) : s • (x + q • v) + b = s • x + b + q • (a - b) := by
      rw [smul_add, smul_comm s q, show s • v = a - b from smul_inv_smul₀ hs _]
      abel
    simpa only [HasLineDerivAt, g, g', he] using (hf (s • x + b)).hasLineDerivAt (a - b)
  let L (P : Measure E) := (Real.toNNReal (2 / ε) : ℝ) * P.real univ * ‖a - b‖
  have hl (x) : ‖g' x‖ ≤ L μ + L ν :=
    (norm_sub_le _ _).trans (add_le_add (dir_bound μ hK ε t _ _) (dir_bound ν hK ε t _ _))
  have hc : Continuous g := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
    unfold g
    fun_prop
  have he (x : E) : s • (x + v) + b = s • x + a := by
    rw [smul_add, show s • v = a - b from smul_inv_smul₀ hs _]
    abel
  have hv : ‖v‖ = ‖a - b‖ / |s| := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
  simpa only [g, he, hv] using
    abs_integral_sub_mul_centered_sq_stdGaussian_le hc (fun _ => hb _) hg hl u

-- Moving one percent of the mass one unit costs at most 0.08 at noise
-- scale 1/2, uniformly over all convex sets and cutoff widths.
private example {K : Set ℝ} (hK : Convex ℝ K) (ε : ℝ) :
    let μ := Measure.dirac (0 : ℝ)
    let ν := (99 / 100 : NNReal) • μ + (1 / 100 : NNReal) • Measure.dirac (1 : ℝ)
    let f := fun z : ℝ => (∫ y, convexCutoff ε K (y + z) ∂μ) -
      ∫ y, convexCutoff ε K (y + z) ∂ν
    |∫ x, (f (x / 2 + 1) - f (x / 2)) * (x ^ 2 - 1) ∂stdGaussian ℝ| ≤ 2 / 25 := by
  intro μ ν f
  have hgap (U : Set ℝ) (_ : Convex ℝ U) (_ : MeasurableSet U) :
      |μ.real U - ν.real U| ≤ 1 / 100 := by
    unfold ν
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, abs_le]
    by_cases h₀ : (0 : ℝ) ∈ U <;> by_cases h₁ : (1 : ℝ) ∈ U <;>
      norm_num [μ, Set.indicator, h₀, h₁]
  have hb := abs_integral_cutoff_discrepancy_mul_centered_sq_le hgap hK ε 1
    (by norm_num : (1 / 2 : ℝ) ≠ 0) 1 0 1
  have he (x : ℝ) : (1 / 2 : ℝ) • x = x / 2 := by rw [smul_eq_mul]; ring
  simp only [one_smul, he, add_zero, Real.inner_apply, mul_one, one_mul, norm_one,
    sub_zero, one_pow] at hb
  exact hb.trans (by norm_num)

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {T : F →L[ℝ] E}

omit [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem cutoff_line (T : F →L[ℝ] E) (hK : Convex ℝ K) (ε : ℝ) (a : E) (u x : F) :
    HasLineDerivAt ℝ (fun y => convexCutoff ε K (T y + a))
      (fderiv ℝ (convexCutoff ε K) (T x + a) (T u)) x u := by
  simpa only [HasLineDerivAt, map_add, map_smul, add_right_comm (T x) (_ • T u) a] using
    (differentiable_convexCutoff hK ε (T x + a)).hasFDerivAt.hasLineDerivAt (T u)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_dir_eq (T : F →L[ℝ] E) (hK : Convex ℝ K) (ε : ℝ) (a : E) (u : F) :
    let f := fun z => ∫ y, convexCutoff ε K (T y + z) ∂stdGaussian F
    fderiv ℝ f a (T u) = ∫ y, convexCutoff ε K (T y + a) * ⟪u, y⟫ ∂stdGaussian F := by
  intro f
  let G := stdGaussian F
  let g (x : F) := convexCutoff ε K (T x + a)
  let D (x : F) := fderiv ℝ (convexCutoff ε K) (T x + a)
  have hm : AEStronglyMeasurable (fun x => T x + a) G := by fun_prop
  have hi : Integrable D G :=
    (integrable_const ((Real.toNNReal (2 / ε) : NNReal) : ℝ)).mono'
      ((lipschitzWith_fderiv_convexCutoff hK ε).continuous.comp_aestronglyMeasurable hm)
      (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_convexCutoff ε K))
  have hc : AEStronglyMeasurable g G :=
    (lipschitzWith_convexCutoff ε K).continuous.comp_aestronglyMeasurable hm
  have hb (x) : ‖g x‖ ≤ 1 := by
    have h := convexCutoff_mem_Icc ε K (T x + a)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hg : Integrable g G := (integrable_const (1 : ℝ)).mono' hc (.of_forall hb)
  have hv : Integrable (fun x => ⟪u, x⟫) G := IsGaussian.integrable_id.const_inner u
  unfold f
  rw [(hasFDerivAt_integral_convexCutoff hK T.continuous.aestronglyMeasurable ε a).fderiv,
    ContinuousLinearMap.integral_apply hi]
  exact (integral_mul_inner_stdGaussian (cutoff_line T hK ε a u) hg
    ((ContinuousLinearMap.apply ℝ ℝ (T u)).integrable_comp hi)
    (hv.bdd_mul hc (.of_forall hb))).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a cutoff smoothed by a nondegenerate Gaussian has a
Lipschitz bound independent of the width. A lift of the shift and a lift of
the test direction each cost at most a factor `1/r`. -/
theorem norm_fderiv_gaussian_convexCutoff_sub_le {r : ℝ} (hr : 0 < r)
    (hl : ∀ z, ∃ y, T y = z ∧ r * ‖y‖ ≤ ‖z‖) (hK : Convex ℝ K) (ε : ℝ) (a b : E) :
    let f := fun z => ∫ y, convexCutoff ε K (T y + z) ∂stdGaussian F
    ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ 2 * ‖a - b‖ / r ^ 2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective T.toLinearMap
    fun z => (hl z).imp fun _ hy => hy.1
  intro f
  obtain ⟨v, hv, hv'⟩ := hl (a - b)
  let g (x : F) := convexCutoff ε K (T x + b)
  have hc : Continuous g := (lipschitzWith_convexCutoff ε K).continuous.comp
    (by fun_prop : Continuous fun y => T y + b)
  have hb (x) : ‖g x‖ ≤ 1 := by
    have h := convexCutoff_mem_Icc ε K (T x + b)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hd (x : F) : ‖fderiv ℝ (convexCutoff ε K) (T x + b) (T v)‖ ≤
      (Real.toNNReal (2 / ε) : ℝ) * ‖T v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_convexCutoff ε K)) (norm_nonneg _))
  have he (x : F) : T (x + v) + b = T x + a := by rw [map_add, hv]; abel
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  obtain ⟨u, hu, hu'⟩ := hl z
  have hi (c : E) :
      Integrable (fun y => convexCutoff ε K (T y + c) * ⟪u, y⟫) (stdGaussian F) := by
    have hm : Continuous fun y => convexCutoff ε K (T y + c) :=
      (lipschitzWith_convexCutoff ε K).continuous.comp
        (by fun_prop : Continuous fun y => T y + c)
    refine (IsGaussian.integrable_id.const_inner u).bdd_mul (c := 1)
      hm.aestronglyMeasurable (.of_forall fun y => ?_)
    have h := convexCutoff_mem_Icc ε K (T y + c)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have h := abs_integral_sub_mul_inner_stdGaussian_le hc hb (cutoff_line T hK ε b v) hd u
  simp only [g, he, sub_mul, integral_sub (hi a) (hi b)] at h
  change ‖fderiv ℝ f a z - fderiv ℝ f b z‖ ≤ _
  unfold f
  rw [← hu, Real.norm_eq_abs,
    cutoff_dir_eq T hK ε a u, cutoff_dir_eq T hK ε b u]
  refine h.trans ?_
  rw [hu, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hu' hv' (by positivity) (norm_nonneg _)]

end Gaussian

end Cslib.ForMathlib.ProbabilityTheory
