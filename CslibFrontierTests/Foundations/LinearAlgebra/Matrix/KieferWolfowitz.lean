/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KieferWolfowitz

open Matrix Finset

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.KieferWolfowitz

/-- Test designSimplex and convex_designSimplex on Fin 2. -/
example : Convex ℝ (designSimplex (Fin 2)) :=
  convex_designSimplex (Fin 2)

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.KieferWolfowitz
