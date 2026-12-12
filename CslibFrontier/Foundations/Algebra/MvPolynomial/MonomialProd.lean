/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Products of Variables as `MvPolynomial.monomial`

Small shared lemmas rewriting finite products of `MvPolynomial.X` and powers of `MvPolynomial.X`
into `MvPolynomial.monomial`, avoiding private duplication across combinatorics modules.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.MvPolynomial

open scoped BigOperators

universe u

/-- Any finite product of variables `∏ j ∈ s, X (g j)` is the unit-coefficient monomial whose
exponent is the sum of single-variable indicators `∑ j ∈ s, Finsupp.single (g j) 1`. -/
theorem prod_X_eq_monomial {R : Type u} [CommSemiring R] {ι σ : Type*}
    (s : Finset ι) (g : ι → σ) :
    (∏ j ∈ s, (MvPolynomial.X (g j) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (g j) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hX : (MvPolynomial.X (g a) : MvPolynomial σ R) =
        MvPolynomial.monomial (Finsupp.single (g a) 1) 1 := rfl
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Over a finite variable type `σ`, `∏ j ∈ s, X (g j)` is the unit-coefficient monomial whose
exponent at `a : σ` counts `{j ∈ s | g j = a}`. -/
theorem prod_X_eq_monomial_count {R : Type u} [CommSemiring R] {ι σ : Type*}
    [Finite σ] [DecidableEq σ] (s : Finset ι) (g : ι → σ) :
    (∏ j ∈ s, (MvPolynomial.X (g j) : MvPolynomial σ R)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : σ => (s.filter fun j => g j = a).card) 1 := by
  rw [prod_X_eq_monomial]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext a
  change (∑ j ∈ s, Finsupp.single (g j) 1) a = (s.filter fun j => g j = a).card
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Finsupp.add_apply, ih, Finset.filter_insert]
    by_cases hgb : g b = a
    · simp [hgb, Finset.card_insert_of_notMem, hb, add_comm]
    · simp [hgb]

/-- Over a finite variable type `σ`, `∏ i ∈ S, X i` is the squarefree monomial whose exponent is
the indicator function of `S`. -/
theorem prod_X_eq_monomial_indicator {R : Type u} [CommSemiring R] {σ : Type*}
    [Finite σ] [DecidableEq σ] (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i : σ => if i ∈ S then 1 else 0) 1 := by
  rw [prod_X_eq_monomial_count S (fun x => x)]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext a
  change (S.filter fun j => j = a).card = if a ∈ S then 1 else 0
  by_cases ha : a ∈ S
  · simp [Finset.filter_eq', ha]
  · simp [Finset.filter_eq', ha]

/-- Over a finite variable type `σ`, the unit-coefficient monomial with exponent vector `w : σ → ℕ`
equals `∏ i : σ, X i ^ w i`. -/
theorem monomial_equivFunOnFinite_eq_prod {R : Type u} [CommSemiring R] {σ : Type*}
    [Fintype σ] (w : σ → ℕ) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm w) (1 : R) =
      ∏ i : σ, (MvPolynomial.X i : MvPolynomial σ R) ^ w i := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · refine Finset.prod_congr rfl fun i _ => rfl
  · intro i _
    simp

end Cslib.MvPolynomial
