/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial for a sum-to-one constraint

At an assignment `a : V → R`, `sumEqOnePoly s v` evaluates to zero exactly when
`∑ j ∈ s, a (v j) = 1`. Distinct indices with the same image under `v` contribute separately.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

variable {ι V R : Type*} [CommRing R]

/-- One minus the sum of the variables selected by `v` on `s`. -/
@[expose] noncomputable def sumEqOnePoly (s : Finset ι) (v : ι → V) : MvPolynomial V R :=
  1 - ∑ j ∈ s, X (v j)

/-- A sum-to-one polynomial has total degree at most one. -/
theorem totalDegree_sumEqOnePoly_le (s : Finset ι) (v : ι → V) :
    (sumEqOnePoly (R := R) s v).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans
    (max_le (by simp) (totalDegree_finsetSum_le fun j _ => totalDegree_X_le (v j)))

end Cslib.Logic.PL.Algebraic
