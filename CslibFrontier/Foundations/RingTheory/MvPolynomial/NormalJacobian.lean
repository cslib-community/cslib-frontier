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
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# First-order normal coordinates at a nonsingular point

Let `g i`, for `i` in a finite type `ι`, be polynomials in variables `σ` that vanish at a point
`x`, and suppose their partial Jacobian with respect to variables `e j` is invertible at `x`.
Moving `x` affinely along a polynomial parameter `T`, in a direction with coefficients in a
polynomial ring in new variables `y i`, makes each `g i` divisible by `T` with quotient
`y i + O(T)`: to first order, the equations become independent coordinates. The proof needs
only the constant and linear coefficients in `T`, so it holds in every characteristic.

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

variable {k A σ ι : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- The constant and linear coefficients of a polynomial along an affine line through `x` whose
direction is `v j` in the variable `e j`. -/
private theorem coeff_aeval_C_add_C_mul_X {B : Type*} [CommRing B] [Algebra k B] [Fintype ι]
    [DecidableEq σ] (e : ι → σ) (x : σ → B) (v : ι → B) (P : MvPolynomial σ k) :
    let f := aeval (R := k) fun s =>
      Polynomial.C (x s) + Polynomial.C (∑ j with e j = s, v j) * Polynomial.X
    (f P).coeff 0 = aeval x P ∧ (f P).coeff 1 = ∑ j, aeval x (pderiv (e j) P) * v j := by
  intro f
  induction P using MvPolynomial.induction_on with
  | C a => simp [f]
  | add P Q hP hQ => simp [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P s hP =>
    rw [map_mul, map_mul, aeval_X, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,
      hP.1, hP.2]
    simp only [map_add, map_mul, aeval_X, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, mul_zero, add_zero, zero_add, mul_one, Derivation.leibniz,
      smul_eq_mul, pderiv_X, add_mul, Finset.sum_add_distrib]
    refine ⟨trivial, ?_⟩
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · simp [Pi.single_apply, eq_comm]
    · ring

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
  let z (s : σ) : MvPolynomial ι A := C (x s)
  have hev (P : MvPolynomial σ k) : aeval z P = C (aeval x P) :=
    (comp_aeval_apply x (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) P).symm
  have hφ := coeff_aeval_C_add_C_mul_X (k := k) e z v
  set φ := aeval (R := k) fun s =>
    Polynomial.C (z s) + Polynomial.C (∑ j with e j = s, v j) * Polynomial.X
  refine ⟨φ, fun i => (φ (g i)).divX, fun P => (hφ P).1.trans (hev P), fun i => ?_,
    fun i => ?_⟩
  · simpa [(hφ _).1, hev, hg] using (Polynomial.X_mul_divX_add (φ (g i))).symm
  · rw [Polynomial.coeff_divX, (hφ _).2]
    simpa [hev, J, Matrix.mulVec, dotProduct] using congrFun hv i

end MvPolynomial
