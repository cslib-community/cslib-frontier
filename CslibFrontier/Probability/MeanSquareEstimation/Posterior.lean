/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Mean squared deviation under a kernel

A square-integrable signal has integrable conditional squared deviation
from the conditional mean. This permits averaging the error over observations.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {μ : Measure S}

/-- A centered linear observation is integrable and has zero expectation. -/
theorem integral_inner_sub_mean (hi : MemLp id 2 P) (v : E) :
    let m := ∫ x, x ∂P
    Integrable (fun x => ⟪v, x - m⟫) P ∧ (∫ x, ⟪v, x - m⟫ ∂P) = 0 := by
  intro m
  have h : MemLp (fun x => x - m) 2 P := hi.sub (memLp_const m)
  refine ⟨(h.const_inner v).integrable (by norm_num), ?_⟩
  have hz := integral_sub_average P (fun x => x)
  rw [average_eq_integral] at hz
  rw [integral_inner (h.integrable (by norm_num)), hz, inner_zero_right]

/-- Squared deviation from the mean, averaged under the signal law. -/
@[expose] noncomputable def meanSquareDeviation (P : Measure E) : ℝ := ∫ x, ‖x - ∫ u, u ∂P‖ ^ 2 ∂P

/-- Pythagorean identity for a scalar multiple of a signal plus a fixed vector. -/
theorem integral_norm_smul_add_sq (hp : MemLp id 2 P) (c : ℝ) (v : E) :
    (∫ x, ‖c • x + v‖ ^ 2 ∂P) =
      c ^ 2 * meanSquareDeviation P + ‖c • (∫ x, x ∂P) + v‖ ^ 2 := by
  let m := ∫ x, x ∂P
  let w := c • m + v
  have he (x : E) : ‖c • x + v‖ ^ 2 =
      ‖w‖ ^ 2 + 2 * (c * ⟪w, x - m⟫) + c ^ 2 * ‖x - m‖ ^ 2 := by
    rw [show c • x + v = w + c • (x - m) by unfold w; rw [smul_sub]; abel,
      norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨hi, hz⟩ := integral_inner_sub_mean hp w
  rw [funext he]
  have hl := (hi.const_mul c).const_mul 2
  have hr := (hp.sub (memLp_const m)).norm.integrable_sq.const_mul (c ^ 2)
  erw [integral_add ((integrable_const _).add hl) hr, integral_add (integrable_const _) hl,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hz,
    integral_const_mul, mul_zero, mul_zero, add_zero, add_comm]
  rfl

variable [BorelSpace E]

/-- The posterior squared deviations are integrable for a square-integrable signal. -/
theorem integrable_meanSquareDeviation {K : Kernel S E} [IsMarkovKernel K]
    (hi : MemLp id 2 (K ∘ₘ μ)) : Integrable (fun y => meanSquareDeviation (K y)) μ := by
  have hm : Integrable (fun x => ‖x‖ ^ 2) (K ∘ₘ μ) := hi.norm.integrable_sq
  have h := Measure.integrable_integral_norm_of_integrable_comp hm
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at h
  refine h.mono' ?_ ?_
  · have he : Measurable (fun y => ∫ x, x ∂K y) :=
      (stronglyMeasurable_id.integral_kernel (κ := K)).measurable
    have hf : StronglyMeasurable (fun p : S × E => ‖p.2 - ∫ x, x ∂K p.1‖ ^ 2) := by
      exact ((measurable_snd.sub (he.comp measurable_fst)).norm.pow_const 2).stronglyMeasurable
    exact (hf.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
  filter_upwards [Measure.ae_integrable_of_integrable_comp hm] with y hy
  have hi' : MemLp id 2 (K y) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hy
  have he := integral_norm_smul_add_sq hi' 1 0
  simp only [one_smul, add_zero, one_pow, one_mul] at he
  rw [Real.norm_of_nonneg (show 0 ≤ meanSquareDeviation (K y) from
    integral_nonneg fun _ => sq_nonneg _), he]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Cslib.Probability
