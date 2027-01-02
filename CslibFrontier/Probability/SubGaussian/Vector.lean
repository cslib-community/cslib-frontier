/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Analysis.ChernoffParameter
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Norms of subgaussian vectors

We use the Gaussian change of measure from [PolyanskiyWu2025, Example 4.3].
Rescaling the linear score lets both the prior and posterior have identity covariance.
We first bound the probability of every closed upper tail strictly above the desired
threshold. This lets us optimize two positive parameters without assuming that either
optimum is attained. Continuity of measure then gives the open tail at the threshold.
-/

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix Real InformationTheory
open scoped MatrixOrder RealInnerProductSpace ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

local notation "E" => EuclideanSpace ℝ ι

private theorem shift_kl (v : E) :
    klDiv (multivariateGaussian v 1) (multivariateGaussian (0 : E) 1) =
      ENNReal.ofReal (‖v‖ ^ 2 / 2) := by
  have h := klDiv_multivariateGaussian v 0 (S := 1) (T := 1) PosSemidef.one PosDef.one
  apply EReal.coe_ennreal_injective
  rw [h, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  simp [ForMathlib.EuclideanSpace.dotProduct_self_eq_norm_sq]

private theorem mean_score (v x : E) (s : ℝ) (A : Matrix ι ι ℝ) :
    Integrable (fun θ : E => s * ⟪θ, x⟫ - s ^ 2 / 2 * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp))
        (multivariateGaussian v 1) ∧
    (∫ θ, s * ⟪θ, x⟫ - s ^ 2 / 2 * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) ∂multivariateGaussian v 1) =
      s * ⟪v, x⟫ - s ^ 2 / 2 * (A.trace + v.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
  let P := multivariateGaussian v 1
  have hi : MemLp id 2 P := IsGaussian.memLp_two_id
  have hl : Integrable (fun θ : E => ⟪θ, x⟫) P :=
    (hi.integrable (by norm_num)).inner_const x
  have hq : Integrable (fun θ : E => θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) P := by
    simp_rw [← inner_toEuclideanCLM]
    refine (hi.norm.integrable_mul ((
      toEuclideanCLM (𝕜 := ℝ) (n := ι) A |>.comp_memLp' hi).norm)).mono'
      (by fun_prop) (ae_of_all _ fun θ => ?_)
    exact norm_inner_le_norm _ _
  refine ⟨(hl.const_mul s).sub (hq.const_mul _), ?_⟩
  have h := integral_quadratic_multivariateGaussian v 0 (S := 1) PosSemidef.one A
  simp only [sub_zero, mul_one] at h
  rw [integral_sub (hl.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul,
    h]
  have he := integral_inner (𝕜 := ℝ) (hi.integrable (by norm_num)) x
  rw [show ∫ θ, id θ ∂P = v from integral_id_multivariateGaussian'] at he
  simp_rw [real_inner_comm x _]
  rw [show (∫ a, ⟪x, a⟫ ∂P) = ⟪x, v⟫ from he]

open scoped Matrix.Norms.L2Operator

private theorem score_bound {x : E} (hx : x ≠ 0) {t r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (h : (∫⁻ θ, ENNReal.ofReal (exp (t / √r * ⟪θ, x⟫ -
      (t / √r) ^ 2 / 2 * (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp))) ∂multivariateGaussian (0 : E) 1) <
        ENNReal.ofReal (1 / δ)) :
    t * ‖x‖ ≤ t ^ 2 * S.trace / 2 / r + r * (1 / 2) + t ^ 2 * ‖S‖ / 2 + log (1 / δ) := by
  let v := (√r / ‖x‖) • x
  have hx' := norm_pos_iff.mpr hx
  have hv : ‖v‖ = √r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_cancel₀ _ hx'.ne']
  have hvx : ⟪v, x⟫ = √r * ‖x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hq : v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ r * ‖S‖ := by
    rw [← inner_toEuclideanCLM]
    let A := toEuclideanCLM (𝕜 := ℝ) (n := ι) S
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg v)).trans_eq ?_
    rw [hv, show ‖A‖ = ‖S‖ from l2_opNorm_toEuclideanCLM S, mul_left_comm,
      ← sq, sq_sqrt hr.le, mul_comm]
  let Q := multivariateGaussian (0 : E) 1
  let g (θ : E) := t / √r * ⟪θ, x⟫ - (t / √r) ^ 2 / 2 * (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp)
  have hg : Measurable g := by
    simp only [g, ← inner_toEuclideanCLM]
    fun_prop
  have he : Integrable (fun θ => exp (g θ)) Q :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le)).mpr
      (h.trans ENNReal.ofReal_lt_top)⟩
  have he' : (∫ θ, exp (g θ) ∂Q) ≤ 1 / δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) he.1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h.le
  obtain ⟨hi, hm⟩ := mean_score v x (t / √r) S
  have hu := integral_le_toReal_klDiv_add_log_integral_exp
    (show klDiv (multivariateGaussian v 1) Q ≠ ⊤ by
      unfold Q
      rw [shift_kl]
      exact ENNReal.ofReal_ne_top) hi he
  have hb := hu.trans (add_le_add_right (log_le_log (integral_exp_pos he) he') _)
  dsimp only [Q] at hb
  rw [hm, shift_kl, ENNReal.toReal_ofReal (by positivity), hv, hvx, sq_sqrt hr.le,
    ← mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hr).ne', div_pow, sq_sqrt hr.le] at hb
  have hm' := mul_le_mul_of_nonneg_left hq (show 0 ≤ t ^ 2 / r / 2 by positivity)
  rw [mul_add] at hb
  rw [show t ^ 2 / r / 2 * (r * ‖S‖) = t ^ 2 * ‖S‖ / 2 by field_simp] at hm'
  linarith [show t ^ 2 / r / 2 * S.trace = t ^ 2 * S.trace / 2 / r by ring]

private theorem optimize_tail {a b c y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r →
      t * y ≤ t ^ 2 * a / 2 / r + r * (1 / 2) + t ^ 2 * b / 2 + c) :
    y ≤ √a + √(2 * b * c) := by
  have h₁ (t : ℝ) (ht : 0 < t) : t * y - t ^ 2 * b / 2 - c ≤ t * √a := by
    have ha : a ≤ √a ^ 2 := by rw [sq_sqrt']; exact le_max_left _ _
    have h' := Cslib.ForMathlib.Real.le_two_mul_sqrt_of_forall_le
      (x := t * y - t ^ 2 * b / 2 - c) (c := t ^ 2 * √a ^ 2 / 2) (d := 1 / 2)
      (by positivity) (by norm_num) (fun r hr => by
        have hle := div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg t))
            zero_le_two) hr.le
        linarith [h t ht r hr])
    rwa [show t ^ 2 * √a ^ 2 / 2 * (1 / 2) = (t / 2 * √a) ^ 2 by ring,
      sqrt_sq (by positivity), ← mul_assoc,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h'
  apply sub_le_iff_le_add'.mp
  rw [show √(2 * b * c) = 2 * √(c * (b / 2)) by
    rw [show 2 * b * c = 2 ^ 2 * (c * (b / 2)) by ring, sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]]
  refine Cslib.ForMathlib.Real.le_two_mul_sqrt_of_forall_le hc (by positivity) fun t ht => ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith [h₁ t ht]

/-- Norm concentration under the directional subgaussian moment bound of
[PolyanskiyWu2025, Example 4.3]. The matrix norm is the Euclidean operator norm.
The directional bound suffices without a symmetry or definiteness hypothesis. -/
public theorem measure_norm_gt_of_subgaussian {μ : Measure E} [IsProbabilityMeasure μ]
    (h : ∀ (θ : E) (s : ℝ), ∫⁻ x, ENNReal.ofReal (exp (s * ⟪θ, x⟫)) ∂μ ≤
      ENNReal.ofReal (exp (s ^ 2 / 2 * (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp))))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    μ {x | √S.trace + √(2 * ‖S‖ * log (1 / δ)) < ‖x‖} ≤ ENNReal.ofReal δ := by
  let R := √S.trace + √(2 * ‖S‖ * log (1 / δ))
  let A (y : Set.Ioi R) := {x : E | y.val ≤ ‖x‖}
  have ha : Antitone A := fun a b hxy _ hy => le_trans (show a.val ≤ b.val from hxy) hy
  have hu : {x : E | R < ‖x‖} = ⋃ y, A y := by
    ext x
    constructor
    · exact fun hx => Set.mem_iUnion.mpr ⟨⟨‖x‖, hx⟩, show ‖x‖ ≤ ‖x‖ from le_rfl⟩
    · intro hx
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
      exact y.property.trans_le hy
  change μ {x : E | R < ‖x‖} ≤ _
  rw [hu, ha.measure_iUnion]
  refine iSup_le fun y => ?_
  by_contra! hy
  apply y.property.not_ge
  have hc := log_nonneg ((one_le_div hδ).mpr hδ')
  apply optimize_tail (norm_nonneg _) hc
  intro t ht r hr
  let s := t / √r
  let F (x θ : E) := ENNReal.ofReal (exp (s * ⟪θ, x⟫ -
    s ^ 2 / 2 * (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp)))
  let Q := multivariateGaussian (0 : E) 1
  have hm : Measurable (Function.uncurry F) := by
    simp only [F, ← inner_toEuclideanCLM]
    fun_prop
  have hb (θ : E) : ∫⁻ x, F x θ ∂μ ≤ ENNReal.ofReal 1 := by
    simp only [F, sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_mul_const _ (by fun_prop)]
    refine (mul_le_mul_left (h θ s) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero]
  have hl := measure_ofReal_div_le_lintegral_le_of_measurable
    μ Q hm hb zero_lt_one hδ
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (fun hsub => hy.not_ge ((measure_mono hsub).trans hl))
  have hn : x ≠ 0 := norm_pos_iff.mp ((show 0 ≤ R by unfold R; positivity).trans_lt
    (y.property.trans_le hx))
  exact (mul_le_mul_of_nonneg_left hx ht.le).trans
    (score_bound (S := S) (t := t) hn hr hδ (lt_of_not_ge hx'))

/-- Mean and upper tail for a centered Gaussian vector [PolyanskiyWu2025, Example 4.3].
The mean bound uses the trace identity for the second moment. -/
public theorem norm_multivariateGaussian (hS : S.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let μ := multivariateGaussian 0 S
    (∫ x, ‖x‖ ∂μ) ≤ √S.trace ∧
    μ {x | √S.trace + √(2 * ‖S‖ * log (1 / δ)) < ‖x‖} ≤ ENNReal.ofReal δ := by
  intro μ
  constructor
  · have hq : (∫ x, ‖x‖ ^ 2 ∂μ) = S.trace := by
      have he := integral_quadratic_multivariateGaussian 0 0 hS 1
      simpa [ForMathlib.EuclideanSpace.dotProduct_self_eq_norm_sq] using he
    have hv := variance_eq_sub (IsGaussian.memLp_two_id (μ := μ)).norm
    change Var[fun x => ‖x‖; μ] = (∫ x, ‖x‖ ^ 2 ∂μ) - (∫ x, ‖x‖ ∂μ) ^ 2 at hv
    exact le_sqrt_of_sq_le (hq ▸ sub_nonneg.mp (hv ▸ variance_nonneg _ _))
  refine measure_norm_gt_of_subgaussian (S := S) (fun θ s => ?_) hδ hδ'
  have hp := measurePreserving_inner_multivariateGaussian (μ := 0) hS θ
  have he := lintegral_map (μ := μ) (f := fun u : ℝ => ENNReal.ofReal (exp (s * u)))
    (by fun_prop) hp.measurable
  rw [← he, hp.map_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  have hq : 0 ≤ θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp := by
    simpa using hS.dotProduct_mulVec_nonneg θ.ofLp
  have hm := congrFun (mgf_id_gaussianReal (μ := ⟪θ, (0 : E)⟫)
    (v := (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp).toNNReal)) s
  simp only [mgf, id_eq, Real.coe_toNNReal _ hq, inner_zero_right, zero_mul, zero_add] at hm
  rw [inner_zero_right, hm, show (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp) * s ^ 2 / 2 =
    s ^ 2 / 2 * (θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp) by ring]

end Cslib.Probability
