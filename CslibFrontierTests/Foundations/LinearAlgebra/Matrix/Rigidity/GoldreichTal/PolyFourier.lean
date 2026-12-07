/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.GoldreichTal.PolyFourier

namespace CslibFrontierTests.GoldreichTalPolyFourier

open Cslib.GoldreichTalRigidity MvPolynomial

/-- Test total degree of zero polynomial. -/
example : (0 : MvPolynomial (Fin 1) (ZMod 2)).totalDegree = 0 := by
  rfl

/-- Test total degree bound preservation under shift polynomial addition. -/
example (P : MvPolynomial (Fin 1) (ZMod 2)) (h : P.totalDegree ≤ 1) (u : Fin 1 → ZMod 2) :
    (shiftPoly P u + P).totalDegree ≤ 0 := by
  exact totalDegree_shiftPoly_add_self P h u

end CslibFrontierTests.GoldreichTalPolyFourier
