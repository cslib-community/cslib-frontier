/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/Real.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear statistics of Gaussian vectors with independent coordinates

For a Gaussian vector `X` with independent coordinates `X k ∼ 𝓝(m k, v)`, that is for the law
`Measure.pi fun k => gaussianReal (m k) v` on `Fin d → ℝ`, the linear statistic
`⟨w, X⟩ = ∑ k, w k * X k` has every finite moment
(`ProbabilityTheory.memLp_linear_pi_gaussianReal`), mean `∑ k, w k * m k`
(`ProbabilityTheory.integral_linear_pi_gaussianReal`) and variance `v ∑ k, w k²`
(`ProbabilityTheory.variance_linear_pi_gaussianReal`).

## Main results

* `ProbabilityTheory.memLp_linear_pi_gaussianReal`: finite moments of a linear statistic.
* `ProbabilityTheory.integral_linear_pi_gaussianReal`: its mean.
* `ProbabilityTheory.variance_linear_pi_gaussianReal`: its variance.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A **linear statistic** of a Gaussian vector with independent coordinates has every finite
moment. -/
theorem memLp_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : Fin d → ℝ => ∑ k, w k * x k) p
      (Measure.pi fun k => gaussianReal (m k) v) :=
  memLp_finsetSum Finset.univ fun k _ =>
    (((memLp_id_gaussianReal' p hp).const_mul (w k)).comp_measurePreserving
      (measurePreserving_eval (fun k => gaussianReal (m k) v) k) :)

/-- The **mean of a linear statistic** of a Gaussian vector with independent coordinates of means
`m k` is `∑ k, w k * m k`. -/
theorem integral_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂(Measure.pi fun k => gaussianReal (m k) v) = ∑ k, w k * m k := by
  have hint (k : Fin d) : Integrable (fun x : Fin d → ℝ => w k * x k)
      (Measure.pi fun k => gaussianReal (m k) v) :=
    (integrable_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y => y)
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top))).const_mul _
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := integral_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y : ℝ => y)
    aestronglyMeasurable_id
  rw [integral_const_mul, h, integral_id_gaussianReal]

/-- The **variance of a linear statistic** of a Gaussian vector with independent coordinates of
variance `v` is `v ∑ k, w k²`, whatever the mean. -/
theorem variance_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    Var[fun x => ∑ k, w k * x k; Measure.pi fun k => gaussianReal (m k) v] =
      v * ∑ k, w k ^ 2 := by
  have h := variance_sum_pi (X := fun k y => w k * y) (μ := fun k => gaussianReal (m k) v)
    fun k => (memLp_id_gaussianReal' 2 (by simp)).const_mul (w k)
  have hf : (∑ k, fun x : Fin d → ℝ => w k * x k) = fun x => ∑ k, w k * x k := by
    funext x
    simp only [Finset.sum_apply]
  rw [hf] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal, mul_comm]

end ProbabilityTheory
