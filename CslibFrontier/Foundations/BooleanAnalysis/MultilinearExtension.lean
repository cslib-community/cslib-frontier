/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Tactic.TotalDegree

/-!
# Multilinear extensions of functions on the cube

Every function `g : (ι → Bool) → R` on a finite cube is the restriction of a multilinear
polynomial: the sum over the points `a` of the cube of `g a` times the indicator polynomial of `a`,
the product of `X i` over the coordinates where `a i` is true and of `1 - X i` over the others.
Its total degree is at most the dimension.

## Main definitions

* `Cslib.BitString.indicatorPoly`: the multilinear polynomial that is `1` at a point of the cube
  and `0` at every other point.
* `Cslib.BitString.multilinearExtension`: the multilinear extension of a function on the cube.
* `Cslib.BitString.eqPoly`: the multilinear equality indicator polynomial on `Fin s`.

## Main results

* `Cslib.BitString.eval_multilinearExtension`: the extension agrees with the function on the cube.
* `Cslib.BitString.eval_multilinearExtension_eq_sum`: the extension at any point, in the indicator
  basis.
* `Cslib.BitString.eval_multilinearExtension_fin_succ`: splitting off the first variable.
* `Cslib.BitString.totalDegree_multilinearExtension_le`: its total degree is at most the
  dimension.
* `Cslib.BitString.indicatorPoly_mem_restrictDegree`,
  `Cslib.BitString.multilinearExtension_mem_restrictDegree`: multilinear extensions have degree at
  most one in each variable.
* `Cslib.BitString.eval_eqPoly`, `Cslib.BitString.eval_eqPoly_bitPoint`,
  `Cslib.BitString.degreeOf_eqPoly_le_one`,
  `Cslib.BitString.degreeOf_multilinearExtension_le_one`: evaluation and degree-1 bounds for
  `eqPoly` and `multilinearExtension`.
* `Cslib.BitString.map_multilinearExtension`: mapping the coefficient ring maps cube values.
* `Cslib.BitString.rename_multilinearExtension`: renaming the coordinates along an equivalence
  gives the multilinear extension of the function read through the equivalence.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 1.2 for the indicator
  polynomials.
-/

@[expose] public section

open MvPolynomial

namespace Cslib.BitString

variable {ι κ R : Type*} [CommRing R]

/-- The indicator polynomial of a point `a` of the cube: the product of `X i` where `a i` is true
and of `1 - X i` where it is false. -/
noncomputable def indicatorPoly [Fintype ι] (a : ι → Bool) : MvPolynomial ι R :=
  ∏ i, if a i then X i else 1 - X i

/-- The multilinear extension of a function on the cube. -/
noncomputable def multilinearExtension [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R) :
    MvPolynomial ι R :=
  ∑ a, C (g a) * indicatorPoly a

/-- The value of an indicator polynomial at any point. -/
theorem eval_indicatorPoly_apply [Fintype ι] (a : ι → Bool) (z : ι → R) :
    eval z (indicatorPoly a : MvPolynomial ι R) = ∏ i, if a i then z i else 1 - z i := by
  simp [indicatorPoly, map_prod, apply_ite]

/-- On the cube, the indicator polynomial of `a` is `1` at `a` and `0` elsewhere. -/
theorem eval_indicatorPoly [Fintype ι] (a x : ι → Bool) :
    eval (fun i => bitVal R (x i)) (indicatorPoly a : MvPolynomial ι R) =
      if a = x then 1 else 0 := by
  rw [eval_indicatorPoly_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => by cases a i <;> simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by cases ha : a i <;> cases hx : x i <;> simp_all)

/-- The point of `R^ι` with the coordinates of the bit string `x`. -/
abbrev bitPoint (x : ι → Bool) : ι → R := fun i => bitVal R (x i)

/-- The multilinear extension at any point is the sum of the values of the function weighted by the
indicator polynomials. -/
theorem eval_multilinearExtension_eq_sum [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R)
    (z : ι → R) : eval z (multilinearExtension g) = ∑ a, g a * eval z (indicatorPoly a) := by
  simp [multilinearExtension]

/-- **Splitting off the first variable**: the multilinear extension in `n + 1` variables is the
combination, with weights `1 - y 0` and `y 0`, of the multilinear extensions of the two halves of
the function. -/
theorem eval_multilinearExtension_fin_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → R)
    (y : Fin (n + 1) → R) :
    eval y (multilinearExtension g) =
      (1 - y 0) * eval (Fin.tail y) (multilinearExtension fun z => g (Fin.cons false z)) +
        y 0 * eval (Fin.tail y) (multilinearExtension fun z => g (Fin.cons true z)) := by
  simp only [eval_multilinearExtension_eq_sum, eval_indicatorPoly_apply]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.prod_univ_succ, Finset.mul_sum, Fin.tail, mul_left_comm]

/-- The multilinear extension agrees with the function on the cube. -/
theorem eval_multilinearExtension [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R)
    (x : ι → Bool) : eval (fun i => bitVal R (x i)) (multilinearExtension g) = g x := by
  simp only [multilinearExtension, map_sum, map_mul, eval_C, eval_indicatorPoly, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An indicator polynomial has total degree at most the dimension. -/
theorem totalDegree_indicatorPoly_le [Fintype ι] (a : ι → Bool) :
    (indicatorPoly a : MvPolynomial ι R).totalDegree ≤ Fintype.card ι := by
  total_degree [indicatorPoly]

/-- The multilinear extension has total degree at most the dimension. -/
theorem totalDegree_multilinearExtension_le [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R) :
    (multilinearExtension g).totalDegree ≤ Fintype.card ι := by
  total_degree [multilinearExtension, totalDegree_indicatorPoly_le]

/-- An indicator polynomial has degree at most one in each variable. -/
theorem indicatorPoly_mem_restrictDegree [Fintype ι] (a : ι → Bool) :
    (indicatorPoly a : MvPolynomial ι R) ∈ restrictDegree ι R 1 := by
  classical
  nontriviality R
  rw [mem_restrictDegree]
  intro s hs j
  refine (degreeOf_le_iff.mp ?_) s hs
  refine (degreeOf_prod_le j _ _).trans ?_
  calc ∑ k, degreeOf j (if a k then X k else 1 - X k : MvPolynomial ι R)
      ≤ ∑ k, if j = k then 1 else 0 := Finset.sum_le_sum fun k _ => by
        have hX : degreeOf j (X k : MvPolynomial ι R) = if j = k then 1 else 0 := degreeOf_X j k
        by_cases hk : a k
        · simp only [hk, ite_true, hX, le_refl]
        · simp only [hk, Bool.false_eq_true, ite_false]
          refine (degreeOf_sub_le _ _ _).trans ?_
          rw [hX, ← C_1, degreeOf_C]
          simp
    _ = 1 := by simp

/-- The multilinear extension of a function on the cube has degree at most one in each
variable. -/
theorem multilinearExtension_mem_restrictDegree [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → R) : multilinearExtension g ∈ restrictDegree ι R 1 :=
  Submodule.sum_mem _ fun a _ => by
    rw [C_mul']
    exact Submodule.smul_mem _ _ (indicatorPoly_mem_restrictDegree a)

/-- Mapping the coefficient ring maps the values of the function being extended. -/
theorem map_multilinearExtension {S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (h : R →+* S) (g : (ι → Bool) → R) :
    MvPolynomial.map h (multilinearExtension g) = multilinearExtension (h ∘ g) := by
  simp only [multilinearExtension, indicatorPoly, map_sum, map_mul, map_C, map_prod,
    apply_ite (MvPolynomial.map h), map_X, map_sub, map_one, Function.comp_apply]

/-- Renaming the coordinates along an equivalence `e` turns the multilinear extension of `g` into
the multilinear extension of `g` read through `e`. -/
theorem rename_multilinearExtension [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (ι → Bool) → R) :
    rename e (multilinearExtension g) = multilinearExtension fun z => g (z ∘ e) := by
  simp only [multilinearExtension, indicatorPoly, map_sum, map_mul, rename_C, map_prod,
    apply_ite (rename e), rename_X, map_sub, map_one]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun a => ?_
  congr 1
  · simp [Equiv.arrowCongr, Function.comp_assoc]
  · exact Fintype.prod_equiv e _ _ fun i => by simp [Equiv.arrowCongr]

/-- The multilinear equality indicator polynomial on `Fin s`, taking value
`∏ i, (r i * z i + (1 - r i) * (1 - z i))`, which equals `1` at `bitPoint b = r` when both are
Boolean. -/
noncomputable def eqPoly {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R) :
    MvPolynomial (Fin s) R :=
  ∏ i : Fin s, (C (r i) * X i + C (1 - r i) * (1 - X i))

theorem eval_eqPoly {s : ℕ} {R : Type*} [CommRing R] (r z : Fin s → R) :
    MvPolynomial.eval z (eqPoly r) = ∏ i : Fin s, (r i * z i + (1 - r i) * (1 - z i)) := by
  simp only [eqPoly, map_prod, map_add, map_mul, map_sub, map_one, eval_C, eval_X]

theorem eval_eqPoly_bitPoint {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R)
    (b : Fin s → Bool) :
    MvPolynomial.eval (bitPoint b) (eqPoly r) = MvPolynomial.eval r (indicatorPoly b) := by
  rw [eval_eqPoly, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i <;> simp [bitPoint, bitVal, hbi]

/-- Every variable in `eqPoly r` has individual degree at most `1`. -/
theorem degreeOf_eqPoly_le_one {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R) (v : Fin s) :
    (eqPoly r).degreeOf v ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | _
  · simp [Subsingleton.elim (eqPoly r) 0]
  · unfold eqPoly
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans
      (le_trans (Finset.sum_le_sum (g := fun i => if i = v then 1 else 0) fun i _ => ?_)
        (by simp))
    have h1 : (C (r i) * (X i : MvPolynomial (Fin s) R)).degreeOf v ≤ if i = v then 1 else 0 :=
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X]
        simp [eq_comm])
    have h2 : (C (1 - r i) * (1 - X i : MvPolynomial (Fin s) R)).degreeOf v ≤
        if i = v then 1 else 0 :=
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add, sub_eq_add_neg]
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
        rw [MvPolynomial.degreeOf_one, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
        simp [eq_comm])
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le h1 h2)

/-- Every variable in `multilinearExtension f` has individual degree at most `1`. -/
theorem degreeOf_multilinearExtension_le_one {s : ℕ} {R : Type*} [CommRing R]
    (f : (Fin s → Bool) → R) (v : Fin s) :
    (multilinearExtension f).degreeOf v ≤ 1 :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
    (MvPolynomial.mem_restrictDegree _ _ _).mp (multilinearExtension_mem_restrictDegree f) m hm v

end Cslib.BitString
