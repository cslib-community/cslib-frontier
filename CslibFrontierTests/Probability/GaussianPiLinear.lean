/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for linear statistics of Gaussian vectors)

import CslibFrontier.Foundations.Probability.Gaussian.PiLinear

/-!
# Linear statistics of Gaussian vectors: instances

Three independent coordinates `X k ∼ 𝓝(m k, 2)` with means `m = (1, 2, 3)`: the sum
`X 0 + X 1 + X 2` has mean `6`, and the difference `X 0 - X 1` has mean `-1` and variance `4`,
twice the noise variance, whatever the means.
-/

namespace Cslib.Probability.GaussianPiLinearTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The sum of three independent Gaussian coordinates with means `1`, `2`, `3` has mean `6`. -/
example : ∫ x, (fun _ => (1 : ℝ)) ⬝ᵥ x
    ∂(Measure.pi fun k : Fin 3 => gaussianReal (![1, 2, 3] k) 2) = 6 := by
  rw [integral_dotProduct_pi_gaussianReal]
  simp [dotProduct, Fin.sum_univ_three]
  norm_num

/-- The difference of two coordinates has mean `1 - 2 = -1`. -/
example : ∫ x, ![1, -1, 0] ⬝ᵥ x
    ∂(Measure.pi fun k : Fin 3 => gaussianReal (![1, 2, 3] k) 2) = -1 := by
  rw [integral_dotProduct_pi_gaussianReal]
  simp [dotProduct, Fin.sum_univ_three]
  norm_num

/-- The difference of two coordinates of variance `2` has variance `4`. -/
example : Var[fun x => ![1, -1, 0] ⬝ᵥ x;
    Measure.pi fun k : Fin 3 => gaussianReal (![1, 2, 3] k) 2] = 4 := by
  rw [variance_dotProduct_pi_gaussianReal]
  simp [Fin.sum_univ_three]
  norm_num

end Cslib.Probability.GaussianPiLinearTests
