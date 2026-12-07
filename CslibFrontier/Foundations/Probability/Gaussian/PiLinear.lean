/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Distributions/Gaussian/Pi.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear statistics of Gaussian vectors with independent coordinates

For a Gaussian vector `X` with independent coordinates `X k ∼ 𝓝(m k, v k)` indexed by a finite
type `ι`, that is for the law `Measure.pi fun k => gaussianReal (m k) (v k)` on `ι → ℝ`, the
linear statistic `w ⬝ᵥ X = ∑ k, w k * X k` has every finite moment
(`ProbabilityTheory.memLp_dotProduct_pi_gaussianReal`), mean `w ⬝ᵥ m`
(`ProbabilityTheory.integral_dotProduct_pi_gaussianReal`) and variance `∑ k, w k² v k`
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
theorem memLp_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    MemLp (fun x : ι → ℝ => w ⬝ᵥ x) p (Measure.pi fun k => gaussianReal (m k) (v k)) :=
  memLp_finsetSum Finset.univ fun k _ =>
    (((memLp_id_gaussianReal' p hp).const_mul (w k)).comp_measurePreserving
      (measurePreserving_eval (fun k => gaussianReal (m k) (v k)) k) :)

/-- A linear statistic of a Gaussian vector with independent coordinates is integrable. -/
theorem integrable_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) :
    Integrable (fun x : ι → ℝ => w ⬝ᵥ x) (Measure.pi fun k => gaussianReal (m k) (v k)) :=
  memLp_one_iff_integrable.1 (memLp_dotProduct_pi_gaussianReal m v w ENNReal.one_ne_top)

/-- The **mean of a linear statistic** of a Gaussian vector with independent coordinates of means
`m k` is `w ⬝ᵥ m`. -/
theorem integral_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) :
    ∫ x, w ⬝ᵥ x ∂(Measure.pi fun k => gaussianReal (m k) (v k)) = w ⬝ᵥ m := by
  have hint (k : ι) : Integrable (fun x : ι → ℝ => x k)
      (Measure.pi fun k => gaussianReal (m k) (v k)) :=
    integrable_eval (memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top))
  simp only [dotProduct]
  rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
  simp only [integral_const_mul, integral_eval, integral_id_gaussianReal]

/-- The **variance of a linear statistic** of a Gaussian vector with independent coordinates of
variances `v k` is `∑ k, w k² v k`, whatever the means. -/
theorem variance_dotProduct_pi_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) :
    Var[fun x => w ⬝ᵥ x; Measure.pi fun k => gaussianReal (m k) (v k)] =
      ∑ k, w k ^ 2 * v k := by
  have h := variance_sum_pi (X := fun k y => w k * y) (μ := fun k => gaussianReal (m k) (v k))
    fun k => (memLp_id_gaussianReal 2).const_mul (w k)
  have hf : (∑ k, fun x : ι → ℝ => w k * x k) = fun x => w ⬝ᵥ x := by
    funext x
    simp only [Finset.sum_apply, dotProduct]
  rw [hf] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal]

end ProbabilityTheory
