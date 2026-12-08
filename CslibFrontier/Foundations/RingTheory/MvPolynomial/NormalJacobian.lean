/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Algebra/MvPolynomial/PDeriv.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# First-order normal coordinates at a nonsingular point

Let `g i`, for `i` in a finite type `ι`, be polynomials in variables `σ` that vanish at a point
`x`, and suppose their partial Jacobian with respect to variables `e j` is invertible at `x`.
Moving `x` affinely along a polynomial parameter `T`, in a direction with coefficients in a
polynomial ring in new variables `y i`, makes each `g i` divisible by `T` with quotient
`y i + O(T)`: to first order, the equations become independent coordinates. The deformation is
`MvPolynomial.affineLineHom` through `x`, and the proof needs only its constant and linear
coefficients in `T` (`MvPolynomial.coeff_zero_affineLineHom`,
`MvPolynomial.coeff_one_affineLineHom`), so it holds in every characteristic.

## Main results

* `MvPolynomial.exists_jacobian_normal_deformation`: such a deformation exists.

## References

This is a step in the library's proof of the degree bound for a curve component with nonzero
Jacobian, which the source obtains from Bézout's theorem in the proof of Proposition 17.2
(Section 17.2, p. 70, "Its degree is at most `(d+2)^h`"). The argument here is not from the
source.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.2, proof of Proposition 17.2, p. 70][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

open Finset

variable {k A σ ι : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- **First-order normal coordinates.** If the polynomials `g i` vanish at `x` and their
partial Jacobian `(∂ g i / ∂ (e j))(x)` is invertible, there is a `k`-algebra map `φ` into
polynomials in `T` over `MvPolynomial ι A` whose constant coefficient is evaluation at `x`,
and which sends each `g i` to `T * u i` with `u i` having constant coefficient the variable
`X i`. -/
theorem exists_jacobian_normal_deformation [Fintype ι] [DecidableEq ι] {e : ι → σ}
    (x : σ → A) (g : ι → MvPolynomial σ k) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (e j) (g i))).det) :
    ∃ (φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial ι A))
      (u : ι → Polynomial (MvPolynomial ι A)),
      (∀ P, (φ P).coeff 0 = C (aeval x P)) ∧
      (∀ i, φ (g i) = Polynomial.X * u i) ∧ ∀ i, (u i).coeff 0 = X i := by
  classical
  let J := Matrix.of fun i j => aeval x (pderiv (e j) (g i))
  have hM : IsUnit (J.map (C : A →+* MvPolynomial ι A)) :=
    ((Matrix.isUnit_iff_isUnit_det J).mpr hJ).map (C : A →+* MvPolynomial ι A).mapMatrix
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (X : ι → MvPolynomial ι A)
  -- The line through `x` whose direction is `v j` in the variable `e j`.
  let φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial ι A) :=
    affineLineHom (C ∘ x) fun s => ∑ j with e j = s, v j
  have h0 (P : MvPolynomial σ k) : (φ P).coeff 0 = C (aeval x P) :=
    (coeff_zero_affineLineHom _ _ P).trans (aeval_C_comp_left x P)
  have hw (s : σ) (hs : s ∉ univ.image e) : ∑ j with e j = s, v j = 0 :=
    sum_eq_zero fun j hj => absurd ((mem_filter.mp hj).2 ▸ mem_image_of_mem e (mem_univ j)) hs
  have h1 (P : MvPolynomial σ k) : (φ P).coeff 1 = ∑ j, C (aeval x (pderiv (e j) P)) * v j := by
    rw [coeff_one_affineLineHom _ _ hw]
    refine sum_image' _ fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
  refine ⟨φ, fun i => (φ (g i)).divX, h0, fun i => ?_, fun i => ?_⟩
  · simpa [h0, hg] using (Polynomial.X_mul_divX_add (φ (g i))).symm
  · rw [Polynomial.coeff_divX, h1]
    simpa [J, Matrix.mulVec, dotProduct] using congrFun hv i

end MvPolynomial
