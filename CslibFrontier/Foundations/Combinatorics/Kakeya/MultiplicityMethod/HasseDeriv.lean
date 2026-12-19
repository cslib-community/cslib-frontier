/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Characteristic-Free Multivariate Hasse Derivatives

This module defines multivariate Hasse derivatives over any commutative semiring (in arbitrary
characteristic) via `MvPolynomial.shift` without factorial division, and establishes their core
algebraic identities: the Taylor-shift identity, linearity, Leibniz rule, coefficient and monomial
formulas, degree drop, composition rule, shift commutation, and compatibility with homogeneous
components [DvirKoppartySarafSudan2013].

## Main definitions

* `Cslib.Combinatorics.Kakeya.mvHasseDeriv`: multivariate Hasse derivative of order `α`.

## Main results

* `Cslib.Combinatorics.Kakeya.coeff_shift_eq_eval_mvHasseDeriv`: Taylor-shift identity.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_mul`: multivariate Hasse Leibniz rule.
* `Cslib.Combinatorics.Kakeya.coeff_mvHasseDeriv`: explicit coefficient formula.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_monomial`: explicit monomial formula.
* `Cslib.Combinatorics.Kakeya.totalDegree_mvHasseDeriv_le`: total-degree drop bound.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_mvHasseDeriv`: composition rule in all characteristics.
* `Cslib.Combinatorics.Kakeya.shift_mvHasseDeriv`: commutation with variable shifts.
* `Cslib.Combinatorics.Kakeya.homogeneousComponent_mvHasseDeriv`: compatibility with homogeneous
  components.

## References

* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
-/

public section

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset

section HasseDeriv

variable {σ R : Type*} [CommSemiring R]

/-- Multivariate Hasse derivative of order `α` over any commutative semiring (all characteristics),
defined via `MvPolynomial.shift` as the `α`-coefficient of `P(X + Y)`. -/
@[expose] noncomputable def mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P).coeff α

/-- Fundamental Taylor-shift identity: the `α`-coefficient of `MvPolynomial.shift a P` equals the
evaluation of `mvHasseDeriv α P` at `a`. -/
theorem coeff_shift_eq_eval_mvHasseDeriv (a : σ → R) (P : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (MvPolynomial.shift a P).coeff α = MvPolynomial.eval a (mvHasseDeriv α P) := by
  have h := MvPolynomial.map_shift (MvPolynomial.aeval a)
    (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P
  have hev : (MvPolynomial.aeval a : MvPolynomial σ R →ₐ[R] R).toRingHom = MvPolynomial.eval a :=
    MvPolynomial.ringHom_ext (fun _ => by simp) (fun _ => by simp)
  rw [mvHasseDeriv, ← MvPolynomial.coeff_map, ← hev]
  simpa only [AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X] using
    congrArg (fun q => q.coeff α) h.symm

@[simp]
theorem mvHasseDeriv_zero (α : σ →₀ ℕ) : mvHasseDeriv α (0 : MvPolynomial σ R) = 0 := by
  simp only [mvHasseDeriv, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

theorem mvHasseDeriv_add (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P + Q) = mvHasseDeriv α P + mvHasseDeriv α Q := by
  simp only [mvHasseDeriv, map_add, AddMonoidAlgebra.coeff_add, add_apply]

theorem mvHasseDeriv_smul (α : σ →₀ ℕ) (r : R) (P : MvPolynomial σ R) :
    mvHasseDeriv α (r • P) = r • mvHasseDeriv α P := by
  simp only [mvHasseDeriv, map_smul, AddMonoidAlgebra.coeff_smul, smul_apply]

@[simp]
theorem mvHasseDeriv_zero_order (P : MvPolynomial σ R) :
    mvHasseDeriv (0 : σ →₀ ℕ) P = P := by
  rw [mvHasseDeriv, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  exact RingHom.congr_fun
    (show (MvPolynomial.eval (0 : σ → MvPolynomial σ R)).comp
        (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R))).toRingHom =
        RingHom.id (MvPolynomial σ R) from
      MvPolynomial.ringHom_ext (fun _ => by simp [MvPolynomial.shift])
        (fun _ => by simp [MvPolynomial.shift_X])) P

/-- Multivariate Hasse Leibniz rule over any commutative semiring. -/
theorem mvHasseDeriv_mul [DecidableEq σ] (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P * Q) =
      ∑ x ∈ Finset.antidiagonal α, mvHasseDeriv x.fst P * mvHasseDeriv x.snd Q := by
  rw [mvHasseDeriv, map_mul, MvPolynomial.coeff_mul]
  rfl

private theorem support_subset_add_left (α β : σ →₀ ℕ) : α.support ⊆ (α + β).support :=
  fun _ hi => by
    simp only [Finsupp.mem_support_iff, add_apply] at hi ⊢
    omega

private theorem prod_choose_subset {α : σ →₀ ℕ} {s : Finset σ}
    (hs : α.support ⊆ s) (f : σ → ℕ) :
    ∏ i ∈ α.support, Nat.choose (f i) (α i) = ∏ i ∈ s, Nat.choose (f i) (α i) :=
  Finset.prod_subset hs fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.choose_zero_right]

private theorem prod_choose_pascal [DecidableEq σ] (j : σ) (γ α : σ →₀ ℕ) :
    (if j ∈ α.support then ∏ i ∈ (α - Finsupp.single j 1).support,
        Nat.choose (γ i + (α - Finsupp.single j 1 : σ →₀ ℕ) i)
          ((α - Finsupp.single j 1 : σ →₀ ℕ) i) else 0) +
      (if j ∈ γ.support then ∏ i ∈ α.support,
        Nat.choose ((γ - Finsupp.single j 1 : σ →₀ ℕ) i + α i) (α i) else 0) =
    if j ∈ (γ + α).support then ∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) else 0 := by
  set s := insert j α.support
  set Q := ∏ i ∈ s.erase j, Nat.choose (γ i + α i) (α i)
  have hfac (β δ : σ →₀ ℕ) (hβ : β.support ⊆ s) (h : ∀ i ∈ s.erase j, δ i = γ i ∧ β i = α i) :
      ∏ i ∈ β.support, Nat.choose (δ i + β i) (β i) = Nat.choose (δ j + β j) (β j) * Q := by
    rw [prod_choose_subset hβ, ← Finset.mul_prod_erase s _ (Finset.mem_insert_self j _)]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2])
  have h1 := hfac α γ (Finset.subset_insert j _) fun _ _ => ⟨rfl, rfl⟩
  have h2 := hfac (α - Finsupp.single j 1) γ (fun i hi =>
      Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr fun h0 => by
        simp [Finsupp.mem_support_iff, h0] at hi))
    fun i hi => ⟨rfl, by simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]⟩
  have h3 := hfac α (γ - Finsupp.single j 1) (Finset.subset_insert j _)
    fun i hi => ⟨by simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)], rfl⟩
  rw [h1, h2, h3]
  rcases hαj : α j with _ | a <;> rcases hγj : γ j with _ | g
  · simp [Finsupp.mem_support_iff, hαj, hγj]
  · simp [Finsupp.mem_support_iff, hαj, hγj]
  · simp [Finsupp.mem_support_iff, hαj, hγj]
  · simp only [Finsupp.mem_support_iff, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      hαj, hγj, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
      ← add_mul]
    rw [ite_eq_left (by omega : ¬ g + 1 + (a + 1) = 0),
      show g + 1 + a = g + a + 1 by omega, show g + (a + 1) = g + a + 1 by omega,
      show g + 1 + (a + 1) = g + a + 1 + 1 by omega]
    exact congrArg (· * Q) (Nat.choose_succ_succ (g + a + 1) a).symm

private theorem add_tsub_single_comm {j : σ} {γ α : σ →₀ ℕ} (h : α j ≠ 0) :
    γ + (α - Finsupp.single j 1) = γ + α - Finsupp.single j 1 := by
  classical
  ext i
  by_cases hi : i = j
  · subst hi
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hi]

/-- Coefficient formula for `mvHasseDeriv`. -/
theorem coeff_mvHasseDeriv (α γ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).coeff γ =
      ((∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) : ℕ) : R) * P.coeff (γ + α) := by
  classical
  induction P using MvPolynomial.induction_on generalizing α γ with
  | C r =>
    have hC : mvHasseDeriv α (MvPolynomial.C r) = if α = 0 then MvPolynomial.C r else 0 := by
      simp [mvHasseDeriv, MvPolynomial.shift, IsScalarTower.algebraMap_apply R (MvPolynomial σ R),
        MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    rw [hC, MvPolynomial.coeff_C]
    by_cases hα : α = 0
    · subst hα
      simp [MvPolynomial.coeff_C]
    · rw [ite_eq_right hα, ite_eq_right fun h => hα (add_eq_zero.mp h).2,
        AddMonoidAlgebra.coeff_zero, zero_apply, mul_zero]
  | add p q hp hq =>
    rw [mvHasseDeriv_add, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
      add_apply, hp, hq, mul_add]
  | mul_X p j hp =>
    have hstep : mvHasseDeriv α (p * MvPolynomial.X j) =
        (if j ∈ α.support then mvHasseDeriv (α - Finsupp.single j 1) p else 0) +
          mvHasseDeriv α p * MvPolynomial.X j := by
      rw [mvHasseDeriv, map_mul, MvPolynomial.shift_X, mul_add, AddMonoidAlgebra.coeff_add,
        add_apply, MvPolynomial.coeff_mul_X', mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, mul_comm]
      rfl
    rw [hstep, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_mul_X',
      MvPolynomial.coeff_mul_X']
    have h1 : (if j ∈ α.support then mvHasseDeriv (α - Finsupp.single j 1) p else 0).coeff γ =
        ((if j ∈ α.support then ∏ i ∈ (α - Finsupp.single j 1).support,
            Nat.choose (γ i + (α - Finsupp.single j 1 : σ →₀ ℕ) i)
              ((α - Finsupp.single j 1 : σ →₀ ℕ) i) else 0
          : ℕ) : R) * p.coeff (γ + α - Finsupp.single j 1) := by
      split_ifs with h
      · rw [hp, add_tsub_single_comm (Finsupp.mem_support_iff.mp h)]
      · simp
    have h2 : (if j ∈ γ.support then (mvHasseDeriv α p).coeff (γ - Finsupp.single j 1) else 0) =
        ((if j ∈ γ.support then ∏ i ∈ α.support,
            Nat.choose ((γ - Finsupp.single j 1 : σ →₀ ℕ) i + α i) (α i) else 0
          : ℕ) : R) * p.coeff (γ + α - Finsupp.single j 1) := by
      split_ifs with h
      · rw [hp, add_comm, add_tsub_single_comm (Finsupp.mem_support_iff.mp h), add_comm α γ]
      · simp
    rw [h1, h2, ← add_mul, ← Nat.cast_add, prod_choose_pascal]
    split_ifs <;> simp

/-- Explicit monomial formula for `mvHasseDeriv`. -/
theorem mvHasseDeriv_monomial (α β : σ →₀ ℕ) (r : R) :
    mvHasseDeriv α (MvPolynomial.monomial β r) =
      MvPolynomial.monomial (β - α)
        (((∏ i ∈ α.support, Nat.choose (β i) (α i) : ℕ) : R) * r) := by
  classical
  ext γ
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases h : β = γ + α
  · subst h
    simp [add_tsub_cancel_right]
  · rw [ite_eq_right (Ne.symm h), mul_zero]
    split_ifs with hsub
    · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
        by_contra hall
        push Not at hall
        exact h (Finsupp.ext fun i => by
          have := congrArg (fun f : σ →₀ ℕ => f i) hsub
          simp only [Finsupp.tsub_apply, add_apply] at this ⊢
          have := hall i
          omega)
      have hzero : ∏ j ∈ α.support, Nat.choose (β j) (α j) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega)) (Nat.choose_eq_zero_of_lt hi)
      rw [hzero, Nat.cast_zero, zero_mul]
    · rfl

/-- Degree bound for `mvHasseDeriv`: differentiating by `α` drops total degree by at least
`α.sum (fun _ k => k)`. -/
theorem totalDegree_mvHasseDeriv_le (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).totalDegree ≤ P.totalDegree - α.sum (fun _ k => k) := by
  refine Finset.sup_le fun γ hγ => ?_
  have hne : (mvHasseDeriv α P).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
  rw [coeff_mvHasseDeriv] at hne
  have hle :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
  omega

/-- If `P.totalDegree < α.sum (fun _ k => k)`, then `mvHasseDeriv α P = 0`. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {α : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < α.sum (fun _ k => k)) : mvHasseDeriv α P = 0 := by
  ext γ
  rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hnot : γ + α ∉ P.support := fun hmem => by
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

/-- Composition rule for multivariate Hasse derivatives (all characteristics). -/
theorem mvHasseDeriv_mvHasseDeriv (β α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv β (mvHasseDeriv α P) =
      ((∏ i ∈ (α + β).support, Nat.choose (α i + β i) (α i) : ℕ) : R) •
        mvHasseDeriv (α + β) P := by
  ext γ
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, coeff_mvHasseDeriv, ← mul_assoc, ← mul_assoc, add_assoc, add_comm β α]
  congr 1
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  rw [prod_choose_subset (add_comm α β ▸ support_subset_add_left β α),
    prod_choose_subset (support_subset_add_left α β),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_apply, add_apply, mul_comm (Nat.choose (γ i + β i) (β i))]
  have hcm := Nat.choose_mul (n := γ i + (α i + β i)) (k := α i + β i) (s := α i) (by omega)
  rw [show γ i + (α i + β i) - α i = γ i + β i by omega,
    show α i + β i - α i = β i by omega] at hcm
  rw [show γ i + β i + α i = γ i + (α i + β i) by omega, ← hcm, mul_comm]

/-- Shifting commutes with multivariate Hasse derivatives. -/
theorem shift_mvHasseDeriv (a : σ → R) (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.shift a (mvHasseDeriv α P) = mvHasseDeriv α (MvPolynomial.shift a P) := by
  ext γ
  rw [coeff_shift_eq_eval_mvHasseDeriv, mvHasseDeriv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, coeff_mvHasseDeriv, coeff_shift_eq_eval_mvHasseDeriv,
    add_comm γ α]
  congr 2
  rw [prod_choose_subset (support_subset_add_left α γ)]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

/-- The `(D - |α|)`-homogeneous component of `mvHasseDeriv α P` equals `mvHasseDeriv α` of the
`D`-homogeneous component of `P`. -/
theorem homogeneousComponent_mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) {D : ℕ}
    (hα : α.sum (fun _ k => k) ≤ D) :
    MvPolynomial.homogeneousComponent (D - α.sum (fun _ k => k)) (mvHasseDeriv α P) =
      mvHasseDeriv α (MvPolynomial.homogeneousComponent D P) := by
  ext γ
  rw [MvPolynomial.coeff_homogeneousComponent, coeff_mvHasseDeriv, coeff_mvHasseDeriv,
    MvPolynomial.coeff_homogeneousComponent]
  have hiff : γ.degree = D - α.sum (fun _ k => k) ↔ (γ + α).degree = D := by
    change γ.sum (fun _ k => k) = D - α.sum (fun _ k => k) ↔ (γ + α).sum (fun _ k => k) = D
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]

/-- If `P` is homogeneous of degree `D` and `α.sum = D`, then `mvHasseDeriv α P = C (P.coeff α)`. -/
theorem mvHasseDeriv_homogeneous_eq_C {D : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous D) {α : σ →₀ ℕ} (hα : α.sum (fun _ k => k) = D) :
    mvHasseDeriv α P = MvPolynomial.C (P.coeff α) := by
  have h := homogeneousComponent_mvHasseDeriv α P hα.le
  rw [MvPolynomial.homogeneousComponent_eq_self hP, hα, Nat.sub_self,
    MvPolynomial.homogeneousComponent_zero, coeff_mvHasseDeriv] at h
  simpa using h.symm

end HasseDeriv

end Cslib.Combinatorics.Kakeya
