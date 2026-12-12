/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, derivatives and total degree of multivariate shifts)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Derivative values as coefficients of a shift

First and mixed second derivative values are coefficients of the existing `MvPolynomial.shift`.
The second-derivative formula includes factor two when the two coordinates coincide.
Shifting cannot increase total degree, including when the point has coordinates in an algebra
and coefficient specialization makes some coefficients vanish (`totalDegree_shift_le`); over a
commutative ring, subtracting the unshifted polynomial drops total degree by at least one
(`totalDegree_shift_sub_le`). Polynomials of total degree at most one evaluate as explicit affine
functions (`eval_eq_affine_of_totalDegree_le_one`).

The coefficient identities are adapted from
[lean-canny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/PolynomialTranslation.lean),
using the existing shift evaluation and derivative API.
-/

public section

namespace MvPolynomial

variable {ι R A : Type*} [CommSemiring R]

/-- A first derivative value is one coefficient of the shifted polynomial. -/
theorem first_derivative_translation_coeff (z : ι → R) (F : MvPolynomial ι R) (i : ι) :
    eval z (pderiv i F) = (shift z F).coeff (Finsupp.single i 1) := by
  classical
  simpa [← pderiv_shift, coeff_pderiv] using (coeff_zero_shift z (pderiv i F)).symm

/-- A second derivative is one shifted coefficient, including factor two for a repeated index. -/
theorem second_derivative_translation_coeff (z : ι → R) (F : MvPolynomial ι R) (i j : ι) :
    eval z (pderiv j (pderiv i F)) =
      (shift z F).coeff (Finsupp.single j 1 + Finsupp.single i 1) *
        ((Finsupp.single j 1 : ι →₀ ℕ) i + 1 : ℕ) := by
  rw [first_derivative_translation_coeff z (pderiv i F) j,
    ← pderiv_shift, coeff_pderiv, Nat.cast_add, Nat.cast_one]

/-- Shifting by a point in an algebra cannot increase total degree. -/
theorem totalDegree_shift_le [CommSemiring A] [Algebra R A]
    (z : ι → A) (F : MvPolynomial ι R) : (shift z F).totalDegree ≤ F.totalDegree := by
  have hshift : shift z F = aeval (R := A) (fun i => X i + C (z i)) (F.map (algebraMap R A)) := by
    simp only [shift, aeval_def, eval₂_map]
    rfl
  exact hshift ▸ (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
    (fun _ => by total_degree) _).trans (totalDegree_map_le _ _)

/-- Shifting a multivariate polynomial by a constant vector and subtracting the original drops its
total degree by at least one. -/
theorem totalDegree_shift_sub_le {ι R : Type*} [CommRing R] (z : ι → R) (F : MvPolynomial ι R) :
    (shift z F - F).totalDegree ≤ F.totalDegree - 1 := by
  classical
  have hpow (i : ι) (e : ℕ) :
      ((X i + C (z i)) ^ e - (X i : MvPolynomial ι R) ^ e).totalDegree ≤ e - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rcases e with _ | e
      · simp
      · have hid : (X i + C (z i)) ^ (e + 2) - (X i : MvPolynomial ι R) ^ (e + 2) =
            X i * ((X i + C (z i)) ^ (e + 1) - X i ^ (e + 1)) +
              C (z i) * (X i + C (z i)) ^ (e + 1) := by ring
        total_degree [hid]
  have hprod (s : ι →₀ ℕ) (T : Finset ι) :
      (∏ i ∈ T, (X i + C (z i)) ^ s i - ∏ i ∈ T, (X i : MvPolynomial ι R) ^ s i).totalDegree ≤
        (∑ i ∈ T, s i) - 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      set A : MvPolynomial ι R := (X a + C (z a)) ^ s a
      set B : MvPolynomial ι R := X a ^ s a
      set P : MvPolynomial ι R := ∏ i ∈ T, (X i + C (z i)) ^ s i
      set Qp : MvPolynomial ι R := ∏ i ∈ T, X i ^ s i
      have hid : A * P - B * Qp = (A - B) * P + B * (P - Qp) := by ring
      rw [hid]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
        · simp [A, B, h0]
        · have hAB : (A - B).totalDegree ≤ s a - 1 := hpow a (s a)
          total_degree
      · rcases Nat.eq_zero_or_pos (∑ i ∈ T, s i) with h0 | hpos
        · have hzero : ∀ i ∈ T, s i = 0 := fun i hi =>
            Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
          have hP1 : P = 1 := Finset.prod_eq_one fun i hi => by simp [hzero i hi]
          have hQ1 : Qp = 1 := Finset.prod_eq_one fun i hi => by simp [hzero i hi]
          simp [hP1, hQ1]
        · total_degree
  have hrewrite : shift z F - F = ∑ s ∈ F.support, C (F.coeff s) *
      (∏ i ∈ s.support, (X i + C (z i)) ^ s i -
        ∏ i ∈ s.support, (X i : MvPolynomial ι R) ^ s i) := by
    conv_lhs => rw [F.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [shift, aeval_monomial, monomial_eq]
    change C (F.coeff s) * _ - C (F.coeff s) * _ = _
    rw [Finsupp.prod, Finsupp.prod, mul_sub]
  rw [hrewrite]
  refine totalDegree_finsetSum_le fun s hs => ?_
  have hsub := (hprod s s.support).trans (Nat.sub_le_sub_right (le_totalDegree hs) 1)
  total_degree

/-- Every multivariate polynomial of total degree at most `1` evaluates as the affine function
`F.coeff 0 + ∑ i, F.coeff (Finsupp.single i 1) * x i`. -/
theorem eval_eq_affine_of_totalDegree_le_one {ι R : Type*} [Fintype ι] [CommSemiring R]
    {F : MvPolynomial ι R} (hF : F.totalDegree ≤ 1) (x : ι → R) :
    eval x F = F.coeff 0 + ∑ i : ι, F.coeff (Finsupp.single i 1) * x i := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  have hsub : F.support ⊆ insert 0 (Finset.univ.image fun i : ι => Finsupp.single i 1) := by
    intro s hs
    have hsum : (s.sum fun _ e => e) ≤ 1 := (le_totalDegree hs).trans hF
    rcases eq_or_ne s 0 with rfl | hs0
    · exact Finset.mem_insert_self 0 _
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      have hi1 : s i = 1 := le_antisymm
        ((Finset.single_le_sum (f := fun k => s k) (fun _ _ => Nat.zero_le _) hi).trans hsum)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      ext j
      by_cases hij : j = i
      · simp [hij, hi1]
      · rw [Finsupp.single_eq_of_ne hij]
        by_contra hne
        have h2 : s i + s j ≤ s.sum fun _ e => e := by
          rw [← Finset.sum_pair (Ne.symm hij)]
          refine Finset.sum_le_sum_of_subset fun k hk => ?_
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hi
          · rw [Finset.mem_singleton.mp hk']
            exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
        have hj1 : 1 ≤ s j := Nat.pos_of_ne_zero (Ne.symm hne)
        omega
  rw [Finset.sum_subset hsub fun s _ hns => by
        rw [notMem_support_iff.mp hns, map_zero, map_zero],
      Finset.sum_insert (by
        rintro h0
        rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
        simpa using congrArg (fun f : ι →₀ ℕ => f i) hi)]
  simp only [eval_monomial, Finsupp.prod_zero_index, mul_one]
  congr 1
  rw [Finset.sum_image fun a _ b _ hab => by
    by_contra hne
    simpa [Finsupp.single_eq_of_ne hne] using congrArg (fun f : ι →₀ ℕ => f a) hab]
  exact Finset.sum_congr rfl fun i _ => by simp

end MvPolynomial
