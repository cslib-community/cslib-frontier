/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.SharedInterval

/-!
# Tests for Shared-Interval Multilinear Concentration

Concrete tests for `extractSubsetCoeff` and `sharedAltProd`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.SharedInterval

open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

/-- Test that `extractSubsetCoeff` on zero is zero. -/
theorem extractSubsetCoeff_zero_test :
    extractSubsetCoeff ({0} : Finset (Fin 2)) (Finsupp.single 0 1)
      (0 : MvPolynomial (Fin 2) ℚ) = 0 := by
  rfl

/-- Test `sharedAltProd` base case. -/
theorem sharedAltProd_nil_test :
    sharedAltProd (K := ℚ) (n := 2) (w := 1)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) [] =
      (1 : Matrix (Fin 1) (Fin 1) ℚ).map (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) := by
  rfl

end CslibFrontierTests.SumROABPPit.SharedInterval
