/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Units of multivariate polynomials over a field

Over a field, a nonzero multivariate polynomial is a unit if and only if its total degree is zero.
-/

public section

namespace MvPolynomial

/-- Over a field, a nonzero multivariate polynomial is a unit if and only if its total degree is
zero. -/
theorem isUnit_iff_totalDegree_eq_zero_of_ne_zero {σ F : Type*} [Field F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    IsUnit p ↔ p.totalDegree = 0 := by
  rw [isUnit_iff_totalDegree_of_isReduced]
  exact ⟨And.right, fun hdeg =>
    ⟨(isUnit_iff_ne_zero.mpr fun h0 =>
      hp (by rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, h0, map_zero])), hdeg⟩⟩

end MvPolynomial
