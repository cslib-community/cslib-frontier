/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, multivariate polynomial derivatives)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Total degree of a formal partial derivative

The degree drops by at least one. The bound holds for arbitrary commutative semirings,
including the zero polynomial and positive characteristic, where further terms can disappear.
Ported from `LeanCanny.Algebra.PartialDerivativeDegree` at lean-canny commit
`970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {ι R : Type*} [CommSemiring R]

/-- A formal partial derivative has total degree at most the original degree minus one. -/
theorem totalDegree_pderiv_le (p : MvPolynomial ι R) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => by
    simpa [coeff_pderiv, h] using MvPolynomial.mem_support_iff.mp hm
  have hd := le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)] at hd
  simp only [Finsupp.sum_single_index] at hd
  omega

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

variable {ι R : Type*} [CommSemiring R]

/-- A nonzero formal partial derivative strictly decreases `totalDegree`. -/
theorem totalDegree_pderiv_lt {g : MvPolynomial ι R} {i : ι} (hp : pderiv i g ≠ 0) :
    (pderiv i g).totalDegree < g.totalDegree := by
  have hpos : 0 < g.totalDegree := Nat.pos_of_ne_zero fun h0 => by
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    exact hp (by rw [h0, pderiv_C])
  exact Nat.lt_of_le_of_lt (Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le g i)
    (Nat.sub_lt hpos Nat.one_pos)

end MvPolynomial
