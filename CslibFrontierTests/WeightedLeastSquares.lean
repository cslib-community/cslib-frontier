/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedLeastSquares

/-!
# Weighted least-squares rank-one update tests

One-dimensional `rankOneEstimate` witness with a nonsingular fixed observation, checking the
closed-form scalar estimate `2 * a / (1 + a)` and distinct endpoint estimates at `a = 0` and
`a = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WeightedLeastSquares

open Cslib.LeastSquares Matrix

/-- A fixed unit observation with response zero, followed by an observation with response two. -/
private theorem scalar_estimate {a : ℝ} (ha : 0 ≤ a) :
    rankOneEstimate (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ => 1) 2 a =
      fun _ => 2 * a / (1 + a) := by
  rw [rankOneEstimate_eq (by simpa using (PosDef.one :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)) _ _ _ ha]
  ext i
  simp only [inv_one, one_mulVec, mulVec_zero, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero, mul_one, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  ring

-- The two endpoint estimates differ: rounding is not a vacuous constant experiment.
example :
    rankOneEstimate (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ => 1) 2 0 = 0 ∧
    rankOneEstimate (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ => 1) 2 1 = 1 := by
  constructor
  · rw [scalar_estimate (by norm_num)]
    ext i
    norm_num
  · rw [scalar_estimate (by norm_num)]
    ext i
    norm_num

end CslibFrontierTests.WeightedLeastSquares
