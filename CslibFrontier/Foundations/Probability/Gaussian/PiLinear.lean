/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/Real.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear statistics of Gaussian vectors with independent coordinates

For a Gaussian vector `X` with independent coordinates `X k ∼ 𝓝(m k, v)` indexed by a finite type
`ι`, that is for the law `Measure.pi fun k => gaussianReal (m k) v` on `ι → ℝ`, the linear
statistic `w ⬝ᵥ X = ∑ k, w k * X k` has every finite moment
(`ProbabilityTheory.memLp_dotProduct_pi_gaussianReal`), mean `w ⬝ᵥ m`
(`ProbabilityTheory.integral_dotProduct_pi_gaussianReal`) and variance `v ∑ k, w k²`
(`ProbabilityTheory.variance_dotProduct_pi_gaussianReal`). With `m = 0` and `v = 1` these are
statements about independent standard Gaussian coordinates; their law under the projection is
`ProbabilityTheory.pi_gaussianReal_map_dotProduct`.

## Main results

* `ProbabilityTheory.memLp_dotProduct_pi_gaussianReal`,
  `ProbabilityTheory.integrable_dotProduct_pi_gaussianReal`: finite moments of a linear
  statistic.
* `ProbabilityTheory.integral_dotProduct_pi_gaussianReal`: its mean.
* `ProbabilityTheory.variance_dotProduct_pi_gaussianReal`: its variance.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- A **linear statistic** `w ⬝ᵥ X` of a Gaussian vector with independent coordinates has every
finite moment. -/
theorem memLp_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ℝ≥0) (w : ι → ℝ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    MemLp (fun x : ι → ℝ => w ⬝ᵥ x) p (Measure.pi fun k => gaussianReal (m k) v) :=
  memLp_finsetSum Finset.univ fun k _ =>
    (((memLp_id_gaussianReal' p hp).const_mul (w k)).comp_measurePreserving
      (measurePreserving_eval (fun k => gaussianReal (m k) v) k) :)

/-- A linear statistic of a Gaussian vector with independent coordinates is integrable. -/
theorem integrable_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ℝ≥0) (w : ι → ℝ) :
    Integrable (fun x : ι → ℝ => w ⬝ᵥ x) (Measure.pi fun k => gaussianReal (m k) v) :=
  memLp_one_iff_integrable.1 (memLp_dotProduct_pi_gaussianReal m v w ENNReal.one_ne_top)

/-- The **mean of a linear statistic** of a Gaussian vector with independent coordinates of means
`m k` is `w ⬝ᵥ m`. -/
theorem integral_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ℝ≥0) (w : ι → ℝ) :
    ∫ x, w ⬝ᵥ x ∂(Measure.pi fun k => gaussianReal (m k) v) = w ⬝ᵥ m := by
  have hint (k : ι) : Integrable (fun x : ι → ℝ => w k * x k)
      (Measure.pi fun k => gaussianReal (m k) v) :=
    (integrable_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y => y)
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top))).const_mul _
  simp only [dotProduct]
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := integral_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y : ℝ => y)
    aestronglyMeasurable_id
  rw [integral_const_mul, h, integral_id_gaussianReal]

/-- The **variance of a linear statistic** of a Gaussian vector with independent coordinates of
variance `v` is `v ∑ k, w k²`, whatever the mean. -/
theorem variance_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ℝ≥0) (w : ι → ℝ) :
    Var[fun x => w ⬝ᵥ x; Measure.pi fun k => gaussianReal (m k) v] = v * ∑ k, w k ^ 2 := by
  have h := variance_sum_pi (X := fun k y => w k * y) (μ := fun k => gaussianReal (m k) v)
    fun k => (memLp_id_gaussianReal' 2 (by simp)).const_mul (w k)
  have hf : (∑ k, fun x : ι → ℝ => w k * x k) = fun x => w ⬝ᵥ x := by
    funext x
    simp only [Finset.sum_apply, dotProduct]
  rw [hf] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal, mul_comm]

end ProbabilityTheory
