/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LewisWeights

open Matrix Finset

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.LewisWeights

/-- Test lewisRowWeight on zero row. -/
example (p : ℝ) (w : Fin 1 → ℝ) : lewisRowWeight (0 : Fin 1 → Fin 1 → ℝ) p w 0 = 0 := by
  apply lewisRowWeight_of_eq_zero
  rfl

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.LewisWeights
