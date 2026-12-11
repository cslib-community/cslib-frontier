/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finsupp.Encodable

/-!
# Countability of polynomials over the naturals

A polynomial is determined by its finitely supported coefficients.
-/

public section

namespace Polynomial

/-- Natural polynomials form a countable type. -/
theorem countable_nat : Countable (Polynomial ℕ) :=
  Function.Injective.countable (f := fun p : Polynomial ℕ => p.coeff)
    fun _ _ h => AddMonoidAlgebra.ext h

end Polynomial
