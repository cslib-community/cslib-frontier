/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Affine substitutions

`Cslib.ForMathlib.MvPolynomial.affineSubst A b` is the substitution `f ↦ f (A x + b)` of the affine
forms `∑ j, A i j * X j + b i` for the variables. Its value at a point is the value of the
polynomial at the image of the point. It does not raise the total degree, and over a large enough
field some substitution keeps it.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.affineSubst`: the algebra homomorphism `f ↦ f (A x + b)`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.eval_affineSubst`: values.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_affineSubst_le`,
  `Cslib.ForMathlib.MvPolynomial.exists_totalDegree_affineSubst_eq`: the total degree.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.1
-/

@[expose] public section

open MvPolynomial

variable {σ τ R : Type*}

namespace Cslib.ForMathlib.MvPolynomial

section CommSemiring

variable [CommSemiring R] [Fintype τ]

/-- The affine substitution `f ↦ f (A x + b)`, replacing the variable `X i` by the affine form
`∑ j, A i j * X j + b i` [Guruswami, Rudra and Sudan, Definitions 13.1.1 and 13.1.2,
pp. 271–272][GuruswamiRudraSudan2025]. -/
noncomputable def affineSubst (A : Matrix σ τ R) (b : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => ∑ j, C (A i j) * X j + C (b i)

/-- Evaluating an affine substitution evaluates the polynomial at the image point. -/
@[simp] theorem eval_affineSubst (A : Matrix σ τ R) (b : σ → R) (z : τ → R)
    (p : MvPolynomial σ R) : eval z (affineSubst A b p) = eval (A.mulVec z + b) p := by
  rw [affineSubst, ← aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  refine congrArg (fun v => aeval v p) (funext fun i => ?_)
  simp [aeval_eq_eval, Matrix.mulVec, dotProduct]

/-- An affine substitution does not increase the total degree
[Guruswami, Rudra and Sudan, Proposition 13.1.3, p. 272][GuruswamiRudraSudan2025]. -/
theorem totalDegree_affineSubst_le (A : Matrix σ τ R) (b : σ → R) (p : MvPolynomial σ R) :
    (affineSubst A b p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le (fun i => (totalDegree_add _ _).trans (max_le ?_ (by simp))) p
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_le j

end CommSemiring

/-- Over a field with more elements than the total degree of `p`, some affine substitution, in any
positive number of variables, keeps the total degree of `p`. It is enough to restrict `p` to a line
[Guruswami, Rudra and Sudan, Exercise 13.1, p. 286][GuruswamiRudraSudan2025]. -/
theorem exists_totalDegree_affineSubst_eq [Field R] [Fintype R] [Finite σ] [Fintype τ] [Nonempty τ]
    (p : MvPolynomial σ R) (hp : p.totalDegree < Fintype.card R) :
    ∃ (A : Matrix σ τ R) (b : σ → R), (affineSubst A b p).totalDegree = p.totalDegree := by
  classical
  have := Fintype.ofFinite σ
  rcases eq_or_ne p 0 with rfl | h0
  · exact ⟨0, 0, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v, eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
    by_contra! h
    refine homogeneousComponent_totalDegree_ne_zero h0
      (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ) (fun i => ?_) fun x _ => h x)
    rw [Finset.card_univ]
    exact ((degreeOf_le_totalDegree _ i).trans
      (homogeneousComponent_isHomogeneous _ p).totalDegree_le).trans_lt hp
  let j₀ : τ := Classical.arbitrary τ
  refine ⟨Matrix.of fun i j => if j = j₀ then v i else 0, 0,
    (totalDegree_affineSubst_le _ _ _).antisymm ?_⟩
  let g : τ → Polynomial R := fun j => if j = j₀ then Polynomial.X else 0
  have hline : aeval g (affineSubst (Matrix.of fun i j => if j = j₀ then v i else 0) 0 p) =
      affineLineHom (R := R) 0 v p := by
    rw [affineSubst, comp_aeval_apply, affineLineHom]
    refine congrArg (fun w => aeval w p) (funext fun i => ?_)
    simp [g, Polynomial.C_eq_algebraMap]
  have hcoeff := coeff_affineLineHom_of_totalDegree_le 0 v p le_rfl
  rw [← hline, aeval_eq_eval] at hcoeff
  refine (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ hv)).trans ?_
  refine (natDegree_aeval_le_mul (k := 1) (fun j => ?_) _).trans_eq (mul_one _)
  by_cases h : j = j₀ <;> simp [g, h]

end Cslib.ForMathlib.MvPolynomial
