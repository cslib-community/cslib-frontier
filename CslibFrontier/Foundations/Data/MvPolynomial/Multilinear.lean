/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd

/-!
# Multilinear polynomials from their coefficients

A table `c` of coefficients indexed by finite sets of variables gives the multilinear polynomial
`∑ S, c S * ∏ i ∈ S, X i`. This module defines its values and the polynomial itself. Its degree is
at most the size of the largest set with a nonzero coefficient, and its coefficients are the entries
of the table.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.multilinearEval`: the function `z ↦ ∑ S, c S * ∏ i ∈ S, z i`.
* `Cslib.ForMathlib.MvPolynomial.multilinearPolynomial`: the polynomial.
* `Cslib.ForMathlib.MvPolynomial.setExponent`: the exponent vector of `∏ i ∈ S, X i`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.eval_multilinearPolynomial`: values.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_multilinearPolynomial_le`: the total degree.
* `Cslib.ForMathlib.MvPolynomial.coeff_multilinearPolynomial`: coefficients.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.6
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.2
-/

@[expose] public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset _root_.MvPolynomial

variable {ι R : Type*} [CommSemiring R]

section Fintype

variable [Fintype ι]

/-- The value `∑ S, c S * ∏ i ∈ S, z i` at `z` of the formal multilinear polynomial with
coefficients `c` [O'Donnell, Definition 11.63][ODonnell2014]. -/
def multilinearEval (c : Finset ι → R) (z : ι → R) : R :=
  ∑ S, c S * ∏ i ∈ S, z i

theorem multilinearEval_def (c : Finset ι → R) (z : ι → R) :
    multilinearEval c z = ∑ S, c S * ∏ i ∈ S, z i := rfl

/-- The polynomial `∑ S, c S * X_S` of a table `c` of coefficients, for the monomials
`X_S = ∏ i ∈ S, X i` of [GuruswamiRudraSudan2025, Definition 13.2.2, p. 279]. -/
noncomputable def multilinearPolynomial (c : Finset ι → R) : MvPolynomial ι R :=
  ∑ S, C (c S) * ∏ i ∈ S, X i

@[simp] theorem eval_multilinearPolynomial (c : Finset ι → R) (z : ι → R) :
    eval z (multilinearPolynomial c) = multilinearEval c z := by
  simp [multilinearPolynomial, multilinearEval]

theorem totalDegree_multilinearPolynomial_le {c : Finset ι → R} {t : ℕ}
    (h : ∀ S, t < #S → c S = 0) : (multilinearPolynomial c).totalDegree ≤ t := by
  refine totalDegree_finsetSum_le fun S _ => ?_
  by_cases hS : t < #S
  · simp [h S hS]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((sum_le_card_nsmul S _ 1 fun i _ => totalDegree_X_le i).trans ?_)
    simpa using not_lt.mp hS

end Fintype

/-- The exponent vector of the monomial `∏ i ∈ S, X i`. -/
noncomputable def setExponent (S : Finset ι) : ι →₀ ℕ :=
  Finsupp.indicator S fun _ _ => 1

theorem setExponent_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    setExponent S i = if i ∈ S then 1 else 0 := by
  simp [setExponent, Finsupp.indicator_apply]

theorem setExponent_injective : Function.Injective (setExponent (ι := ι)) := fun S T h => by
  classical
  ext i
  have := DFunLike.congr_fun h i
  simp only [setExponent_apply] at this
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

theorem prod_X_eq_monomial_setExponent (S : Finset ι) :
    (∏ i ∈ S, X i : MvPolynomial ι R) = monomial (setExponent S) 1 := by
  classical
  rw [prod_X_eq_monomial]
  refine congrArg (fun d => monomial d 1) (Finsupp.ext fun i => ?_)
  simp [setExponent_apply, Finsupp.single_apply]

@[simp] theorem coeff_multilinearPolynomial [Fintype ι] (c : Finset ι → R) (S : Finset ι) :
    (multilinearPolynomial c).coeff (setExponent S) = c S := by
  classical
  simp [multilinearPolynomial, prod_X_eq_monomial_setExponent, coeff_C_mul, coeff_monomial,
    setExponent_injective.eq_iff]

end Cslib.ForMathlib.MvPolynomial
