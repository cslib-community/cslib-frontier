/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# Shared Internal Helpers for Punctured Grids and Bruen Blocking

Internal Hasse-vanishing, shift-based last-variable division, and field-level Schauz–Lasoń
helpers shared across the `PuncturedGridAndBruenBlocking` submodules. Sibling modules import this
module privately so clients of `PuncturedGridAndBruenBlocking` do not see these internal
declarations.
-/

public section

namespace Cslib.CombinatorialNullstellensatz.Internal

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open scoped BigOperators

/-! ### 1. Hasse vanishing order via shifted homogeneous components -/

/-- `VanishesToOrder P a m` holds iff every homogeneous component of `MvPolynomial.shift a P`
of degree strictly less than `m` vanishes. -/
theorem vanishesToOrder_iff_homogeneousComponent_shift {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    VanishesToOrder P a m ↔
      ∀ k < m, MvPolynomial.homogeneousComponent k (MvPolynomial.shift a P) = 0 := by
  constructor
  · intro h k hk
    ext α
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, zero_apply]
    split_ifs with hdeg
    · rw [coeff_shift_eq_eval_mvHasseDeriv]
      exact h α (by
        change α.degree < m
        omega)
    · rfl
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv]
    exact MvPolynomial.coeff_eq_zero_of_homogeneousComponent_eq_zero h hα

/-- Vanishing at `a` gives vanishing order at least `1`. -/
theorem vanishesToOrder_one_of_eval_eq_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {a : σ → R} (h : MvPolynomial.eval a P = 0) :
    VanishesToOrder P a 1 := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift]
  intro k hk
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_zero_shift, h, map_zero]

/-- Vanishing order is preserved under subtraction. -/
theorem vanishesToOrder_sub {σ R : Type*} [CommRing R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (hQ : VanishesToOrder Q a m) :
    VanishesToOrder (P - Q) a m := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at hP hQ ⊢
  intro k hk
  rw [map_sub, map_sub, hP k hk, hQ k hk, sub_zero]

/-- Vanishing orders add under polynomial multiplication. -/
theorem vanishesToOrder_mul {σ R : Type*} [CommSemiring R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m₁ m₂ : ℕ}
    (hP : VanishesToOrder P a m₁) (hQ : VanishesToOrder Q a m₂) :
    VanishesToOrder (P * Q) a (m₁ + m₂) := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at hP hQ ⊢
  intro k hk
  rw [map_mul, MvPolynomial.homogeneousComponent_mul_eq_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < m₁
  · rw [hP x.1 h1, zero_mul]
  · rw [hQ x.2 (by omega), mul_zero]

/-- Injective base change preserves Hasse vanishing order. -/
theorem vanishesToOrder_map_iff {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    VanishesToOrder (MvPolynomial.map φ P) (φ ∘ a) m ↔ VanishesToOrder P a m := by
  constructor
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv]
    have h0 := h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv, ← MvPolynomial.map_shift_ringHom,
      MvPolynomial.coeff_map] at h0
    exact hφ (h0.trans (map_zero φ).symm)
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv, ← MvPolynomial.map_shift_ringHom,
      MvPolynomial.coeff_map, coeff_shift_eq_eval_mvHasseDeriv, h α hα, map_zero]

private theorem vanishesToOrder_of_mul_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {g Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder (g * Q) a m) (hg : MvPolynomial.eval a g ≠ 0) :
    VanishesToOrder Q a m := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at h ⊢
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := h k hk
    rw [map_mul, Cslib.ForMathlib.MvPolynomial.homogeneousComponent_mul
      (fun j hj => ih j hj (hj.trans hk)), MvPolynomial.coeff_zero_shift] at h0
    exact (smul_eq_zero.mp h0).resolve_left hg

private theorem vanishesToOrder_of_X_sub_C_mul {σ R : Type*} [CommRing R]
    {i : σ} {Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder ((MvPolynomial.X i - MvPolynomial.C (a i)) * Q) a (m + 1)) :
    VanishesToOrder Q a m := by
  intro α hα
  have hshift : MvPolynomial.shift a (MvPolynomial.X i - MvPolynomial.C (a i)) =
      MvPolynomial.X i := by
    simp [MvPolynomial.shift_X]
  have hdeg : (α + Finsupp.single i 1).sum (fun _ k => k) < m + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  have h0 := h (α + Finsupp.single i 1) hdeg
  rw [← coeff_shift_eq_eval_mvHasseDeriv, map_mul, hshift, MvPolynomial.X,
    MvPolynomial.coeff_monomial_mul', one_mul, add_comm,
    ite_eq_left (le_self_add : Finsupp.single i 1 ≤ Finsupp.single i 1 + α),
    add_tsub_cancel_left, coeff_shift_eq_eval_mvHasseDeriv] at h0
  exact h0

/-! ### 2. Last-variable monic grid polynomial, shift identity, and division -/

/-- Univariate-in-last-variable vanishing polynomial `∏ b ∈ Z, (X (Fin.last m) - C b)`. -/
@[expose] noncomputable def prodLastSub {m : ℕ} {R : Type*} [CommRing R] (Z : Finset R) :
    MvPolynomial (Fin (m + 1)) R :=
  ∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)

/-- Cancelling `prodLastSub Z` at a point whose last coordinate is outside `Z` preserves order. -/
theorem vanishesToOrder_of_prodLastSub_mul_of_notMem {m t : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] {Z : Finset R} {Q : MvPolynomial (Fin (m + 1)) R} {a : Fin (m + 1) → R}
    (h : VanishesToOrder (prodLastSub Z * Q) a t) (ha : a (Fin.last m) ∉ Z) :
    VanishesToOrder Q a t := by
  refine vanishesToOrder_of_mul_ne_zero h ?_
  simp only [prodLastSub, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun heq => ha (heq ▸ hb)

/-- Cancelling `prodLastSub Z` at a point whose last coordinate lies in `Z` drops order by `1`. -/
theorem vanishesToOrder_of_prodLastSub_mul_of_mem {m t : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] {Z : Finset R} {Q : MvPolynomial (Fin (m + 1)) R}
    {a : Fin (m + 1) → R} (ht : 1 ≤ t) (h : VanishesToOrder (prodLastSub Z * Q) a t)
    (ha : a (Fin.last m) ∈ Z) :
    VanishesToOrder Q a (t - 1) := by
  classical
  have hfac : prodLastSub Z =
      prodLastSub (Z.erase (a (Fin.last m))) *
        (MvPolynomial.X (Fin.last m) - MvPolynomial.C (a (Fin.last m))) := by
    rw [mul_comm, prodLastSub, prodLastSub]
    exact (Finset.mul_prod_erase Z
      (fun b => MvPolynomial.X (Fin.last m) - MvPolynomial.C b) ha).symm
  rw [hfac, mul_assoc] at h
  have h1 := vanishesToOrder_of_prodLastSub_mul_of_notMem h (Finset.notMem_erase _ Z)
  rw [show t = (t - 1) + 1 by omega] at h1
  exact vanishesToOrder_of_X_sub_C_mul h1

/-- Isolating the last variable commutes with shifting by `Fin.snoc x' y`: prefix coordinates
shift coefficients via `shift x'`, and the last coordinate shifts the outer variable by `C y`. -/
theorem lastVariableEquiv_shift_snoc {m : ℕ} {R : Type*} [CommSemiring R]
    (x' : Fin m → R) (y : R) (Q : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc x' y) Q) =
      Polynomial.aeval (Polynomial.X + Polynomial.C (MvPolynomial.C y))
        ((MvPolynomial.lastVariableEquiv R m Q).map (MvPolynomial.shift x').toRingHom) := by
  have h : (MvPolynomial.lastVariableEquiv R m).toRingHom.comp
        (MvPolynomial.shift (Fin.snoc x' y)).toRingHom =
      ((Polynomial.aeval
          (Polynomial.X + Polynomial.C (MvPolynomial.C y) :
            Polynomial (MvPolynomial (Fin m) R))).toRingHom.comp
        (Polynomial.mapRingHom (MvPolynomial.shift x').toRingHom)).comp
        (MvPolynomial.lastVariableEquiv R m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.shift]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [MvPolynomial.shift_X]
  exact RingHom.congr_fun h Q

/-- Monomial coefficient lookup through `lastVariableEquiv`. -/
theorem coeff_coeff_lastVariableEquiv {m : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin (m + 1)) R) (k : ℕ) (α' : Fin m →₀ ℕ) :
    ((MvPolynomial.lastVariableEquiv R m Q).coeff k).coeff α' =
      Q.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc α' k)) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β r =>
    let β' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init β)
    have hmon : MvPolynomial.lastVariableEquiv R m (MvPolynomial.monomial β r) =
        Polynomial.C (MvPolynomial.monomial β' r) * Polynomial.X ^ β (Fin.last m) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_castSucc, ← mul_assoc, map_mul, map_mul, map_prod, map_pow,
        MvPolynomial.lastVariableEquiv_C, MvPolynomial.lastVariableEquiv_X_last]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_mul, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by simp [β', Fin.init]
    have hiff : Finsupp.equivFunOnFinite.symm (Fin.snoc α' k) = β ↔
        k = β (Fin.last m) ∧ α' = β' := by
      constructor
      · rintro rfl
        refine ⟨by simp, ?_⟩
        ext j
        simp [β']
      · rintro ⟨hk, rfl⟩
        ext i
        exact Fin.lastCases (by simp [hk]) (fun j => by simp [β', Fin.init]) i
    rw [hmon, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    split_ifs with hk h2 h2
    · rw [MvPolynomial.coeff_monomial, ite_eq_left (hiff.mp h2).2]
    · rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => h2 (hiff.mpr ⟨hk, h⟩)]
    · exact absurd (hiff.mp h2).1 hk
    · rfl
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, hp, hq]

private theorem vanishesToOrder_lagrangeLast {m t : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (P : MvPolynomial (Fin (m + 1)) K) {Z : Finset K} (S' : Fin m → Finset K)
    (hvan : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t)
    {x' : Fin m → K} (hx' : x' ∈ Fintype.piFinset S') (y : K) :
    VanishesToOrder ((MvPolynomial.lastVariableEquiv K m).symm
      (∑ b ∈ Z, Polynomial.C (MvPolynomial.specializeLast b P) *
        (Lagrange.basis Z id b).map MvPolynomial.C)) (Fin.snoc x' y) t := by
  intro α hα
  rw [← coeff_shift_eq_eval_mvHasseDeriv]
  let α' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init α)
  have hα_eq : α = Finsupp.equivFunOnFinite.symm (Fin.snoc α' (α (Fin.last m))) := by
    ext i
    exact Fin.lastCases (by simp) (fun j => by simp [α']) i
  have hα'_lt : α'.sum (fun _ c => c) < t := by
    have hsum : α.sum (fun _ c => c) = α'.sum (fun _ c => c) + α (Fin.last m) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_castSucc]
      rfl
    omega
  rw [hα_eq, ← coeff_coeff_lastVariableEquiv, lastVariableEquiv_shift_snoc,
    AlgEquiv.apply_symm_apply, Polynomial.map_sum, map_sum, Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hmap_C : ((Lagrange.basis Z id b).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)).map
      (MvPolynomial.shift x').toRingHom = (Lagrange.basis Z id b).map MvPolynomial.C := by
    rw [Polynomial.map_map]
    congr 1
    ext r
    simp [MvPolynomial.shift]
  have haeval_C : Polynomial.aeval
      (Polynomial.X + Polynomial.C (MvPolynomial.C y) : Polynomial (MvPolynomial (Fin m) K))
      ((Lagrange.basis Z id b).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)) =
      (Polynomial.aeval (Polynomial.X + Polynomial.C y) (Lagrange.basis Z id b)).map
        MvPolynomial.C := by
    induction Lagrange.basis Z id b using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
  rw [Polynomial.map_mul, Polynomial.map_C, hmap_C, map_mul, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, haeval_C, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    mul_comm, MvPolynomial.coeff_C_mul]
  have hspec0 : (MvPolynomial.shift x' (MvPolynomial.specializeLast b P)).coeff α' = 0 := by
    have hspec_eq : MvPolynomial.shift x' (MvPolynomial.specializeLast b P) =
        (MvPolynomial.lastVariableEquiv K m (MvPolynomial.shift (Fin.snoc x' b) P)).coeff 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have hhom : (MvPolynomial.shift x').toRingHom.comp (MvPolynomial.specializeLast b) =
          (Polynomial.evalRingHom 0).comp ((MvPolynomial.lastVariableEquiv K m).toRingHom.comp
            (MvPolynomial.shift (Fin.snoc x' b)).toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [MvPolynomial.shift, MvPolynomial.specializeLast_apply]
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i <;>
            simp [MvPolynomial.shift_X, MvPolynomial.specializeLast_apply]
      exact RingHom.congr_fun hhom P
    rw [hspec_eq, coeff_coeff_lastVariableEquiv, coeff_shift_eq_eval_mvHasseDeriv]
    apply hvan x' hx' b hb
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
    have hsum' : α'.sum (fun _ c => c) = ∑ j : Fin m, α' j :=
      Finsupp.sum_fintype α' (fun _ c => c) (fun _ => rfl)
    simpa [hsum'] using hα'_lt
  change _ * (MvPolynomial.shift x' (MvPolynomial.specializeLast b P)).coeff α' = 0
  rw [hspec0, mul_zero]

private theorem totalDegree_add_card_le_of_prodLastSub_mul_add {m : ℕ} {K : Type*} [Field K]
    {P Q Rem : MvPolynomial (Fin (m + 1)) K} {Z : Finset K}
    (hdiv : P = prodLastSub Z * Q + Rem) (hRem_empty : Z = ∅ → Rem = 0)
    (hRem_lt : Z.Nonempty → Rem.degreeOf (Fin.last m) < Z.card) (hQ : Q ≠ 0) :
    Q.totalDegree + Z.card ≤ P.totalDegree := by
  have hmonic : (MonomialOrder.degLex (σ := Fin (m + 1))).Monic (prodLastSub Z) :=
    MonomialOrder.Monic.prod fun b _ => MonomialOrder.degLex.monic_X_sub_C _ _
  have hdeg_g : (MonomialOrder.degLex (σ := Fin (m + 1))).degree (prodLastSub Z) =
      Finsupp.single (Fin.last m) Z.card := by
    rw [prodLastSub, MonomialOrder.degree_prod_of_regular fun b _ => by
      rw [(MonomialOrder.degLex.monic_X_sub_C (Fin.last m) b).leadingCoeff_eq_one]
      exact isRegular_one]
    simp [MonomialOrder.degLex.degree_X_sub_C, Finsupp.smul_single]
  have hreg : IsRegular ((MonomialOrder.degLex (σ := Fin (m + 1))).leadingCoeff (prodLastSub Z)) :=
    by
    rw [hmonic.leadingCoeff_eq_one]
    exact isRegular_one
  set α := (MonomialOrder.degLex (σ := Fin (m + 1))).degree (prodLastSub Z * Q) with hα_def
  have hα_eq : α = Finsupp.single (Fin.last m) Z.card +
      (MonomialOrder.degLex (σ := Fin (m + 1))).degree Q := by
    rw [hα_def, MonomialOrder.degree_mul_of_isRegular_left hreg hQ, hdeg_g]
  have hRem_α : Rem.coeff α = 0 := by
    by_cases hZ : Z.Nonempty
    · by_contra hne
      have hle := MvPolynomial.le_degreeOf_of_mem_support (Fin.last m)
        (MvPolynomial.mem_support_iff.mpr hne)
      have hα_last : α (Fin.last m) = Z.card +
          ((MonomialOrder.degLex (σ := Fin (m + 1))).degree Q) (Fin.last m) := by
        simp [hα_eq]
      have := hRem_lt hZ
      omega
    · rw [hRem_empty (Finset.not_nonempty_iff_eq_empty.mp hZ), AddMonoidAlgebra.coeff_zero,
        zero_apply]
  have hP_α : P.coeff α ≠ 0 := by
    rw [hdiv, AddMonoidAlgebra.coeff_add, add_apply, hRem_α, add_zero]
    have hg_ne : prodLastSub (m := m) Z ≠ 0 := fun h0 => one_ne_zero (by
      rw [← hmonic.leadingCoeff_eq_one, h0, MonomialOrder.leadingCoeff_zero])
    exact MonomialOrder.coeff_degree_ne_zero_iff.mpr (mul_ne_zero hg_ne hQ)
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_α)
  change α.degree ≤ P.totalDegree at hle
  rw [hα_eq, map_add, Finsupp.degree_single, MvPolynomial.degree_degLexDegree, add_comm] at hle
  exact hle

private theorem eq_lagrangeLast_of_specializeLast_eq {m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {P Rem : MvPolynomial (Fin (m + 1)) K} {Z : Finset K} (hZ : Z.Nonempty)
    (hRem_lt : Rem.degreeOf (Fin.last m) < Z.card)
    (hspec : ∀ b ∈ Z, MvPolynomial.specializeLast b Rem = MvPolynomial.specializeLast b P) :
    Rem = (MvPolynomial.lastVariableEquiv K m).symm
      (∑ b ∈ Z, Polynomial.C (MvPolynomial.specializeLast b P) *
        (Lagrange.basis Z id b).map MvPolynomial.C) := by
  let e := MvPolynomial.lastVariableEquiv K m
  let lagPoly : Polynomial (MvPolynomial (Fin m) K) :=
    ∑ b ∈ Z, Polynomial.C (MvPolynomial.specializeLast b P) *
      (Lagrange.basis Z id b).map MvPolynomial.C
  apply e.injective
  conv_rhs => rw [AlgEquiv.apply_symm_apply]
  have hbasis (b : K) (hb : b ∈ Z) := Lagrange.natDegree_basis (Set.injOn_id _) hb
  have hlag_deg : lagPoly.natDegree < Z.card := by
    have hpos : 0 < Z.card := Finset.card_pos.mpr hZ
    have hle : lagPoly.natDegree ≤ Z.card - 1 := by nat_degree [lagPoly]
    omega
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (ι := Z) (e Rem) lagPoly
    (f := fun b => MvPolynomial.C b.val)
    (fun a b hab => Subtype.ext (MvPolynomial.C_injective (Fin m) K hab))
    (fun ⟨b, hb⟩ => ?_) (by
      rw [Fintype.card_coe]
      exact max_lt ((MvPolynomial.natDegree_lastVariableEquiv Rem).symm ▸ hRem_lt) hlag_deg)
  change (e Rem).eval (MvPolynomial.C b) = lagPoly.eval (MvPolynomial.C b)
  rw [← MvPolynomial.specializeLast_apply, hspec b hb, Polynomial.eval_finsetSum,
    Finset.sum_eq_single_of_mem b hb]
  · have hself : Polynomial.eval b (Lagrange.basis Z id b) = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) hb
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, hself, map_one, mul_one]
  · intro b' _ hne
    have hne0 : Polynomial.eval b (Lagrange.basis Z id b') = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hne hb
    rw [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      hne0, map_zero, mul_zero]

/-- Monic last-variable division by `prodLastSub Z`: decomposes `P = prodLastSub Z * Q + Rem`
with `Rem` vanishing to order `t` on every slice `(x', y)` (`x' ∈ piFinset S'`) whenever `P`
vanishes to order `t` on `piFinset S' × Z`, and `Q.totalDegree + Z.card ≤ P.totalDegree` for
`Q ≠ 0`. -/
theorem exists_divByMonic_prodLastSub_vanishes {m t : ℕ} {K : Type*} [Field K]
    (P : MvPolynomial (Fin (m + 1)) K) (Z : Finset K) (S' : Fin m → Finset K)
    (hvan : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t) :
    ∃ (Q Rem : MvPolynomial (Fin (m + 1)) K),
      P = prodLastSub Z * Q + Rem ∧
      (∀ x' ∈ Fintype.piFinset S', ∀ y : K, VanishesToOrder Rem (Fin.snoc x' y) t) ∧
      (Q ≠ 0 → Q.totalDegree + Z.card ≤ P.totalDegree) := by
  classical
  let e := MvPolynomial.lastVariableEquiv K m
  let gp : Polynomial (MvPolynomial (Fin m) K) := e (prodLastSub Z)
  have hgp_eq : gp = ∏ b ∈ Z, (Polynomial.X - Polynomial.C (MvPolynomial.C b)) := by
    simp [gp, prodLastSub, e]
  have hgp_monic : gp.Monic :=
    hgp_eq ▸ Polynomial.monic_prod_of_monic Z _ fun b _ => Polynomial.monic_X_sub_C _
  have hgp_deg : gp.natDegree = Z.card := by
    rw [hgp_eq, Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C _)]
    simp
  let Q := e.symm ((e P) /ₘ gp)
  let Rem := e.symm ((e P) %ₘ gp)
  have hdiv : P = prodLastSub Z * Q + Rem := by
    apply e.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div (e P) gp).symm.trans (add_comm _ _)
  have hRem_deg : Z = ∅ → Rem = 0 := by
    rintro rfl
    have hgp1 : gp = 1 := by simp [hgp_eq]
    simp [Rem, hgp1]
  have hRem_lt : Z.Nonempty → Rem.degreeOf (Fin.last m) < Z.card := fun hZ => by
    rw [← MvPolynomial.natDegree_lastVariableEquiv]
    change (e (e.symm ((e P) %ₘ gp))).natDegree < Z.card
    rw [AlgEquiv.apply_symm_apply]
    by_cases hR0 : (e P) %ₘ gp = 0
    · rw [hR0, Polynomial.natDegree_zero]
      exact Finset.card_pos.mpr hZ
    · have hlt := Polynomial.degree_modByMonic_lt (e P) hgp_monic
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hgp_monic.ne_zero,
        hgp_deg] at hlt
      exact_mod_cast hlt
  refine ⟨Q, Rem, hdiv, fun x' hx' y => ?_,
    totalDegree_add_card_le_of_prodLastSub_mul_add hdiv hRem_deg hRem_lt⟩
  by_cases hZ : Z.Nonempty
  · have hRem_eq := eq_lagrangeLast_of_specializeLast_eq (P := P) hZ (hRem_lt hZ) fun b hb => by
      have hspec := congrArg (MvPolynomial.specializeLast b) hdiv
      have hg0 : MvPolynomial.specializeLast b (prodLastSub (m := m) Z) = 0 := by
        rw [MvPolynomial.specializeLast_apply, show e (prodLastSub Z) = gp from rfl, hgp_eq,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero hb (by simp)
      rw [map_add, map_mul, hg0, zero_mul, zero_add] at hspec
      exact hspec.symm
    rw [hRem_eq]
    exact vanishesToOrder_lagrangeLast P S' hvan hx' y
  · rw [hRem_deg (Finset.not_nonempty_iff_eq_empty.mp hZ)]
    intro α _
    simp

/-! ### 3. Field-level support-maximal Schauz–Lasoń grid coefficient formula -/

/-- Field-level support-maximal Schauz–Lasoń grid coefficient formula via univariate Lagrange
interpolation on each coordinate (Schauz 2008, Theorem 3.2; Lasoń 2010, Theorem 3). -/
theorem schauz_lason_grid_coeff {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (f : MvPolynomial (Fin n) K) (t : Fin n →₀ ℕ) (S : Fin n → Finset K)
    (hmax : ∀ m ∈ f.support, (∀ i : Fin n, t i ≤ m i) → m = t)
    (hcard : ∀ i : Fin n, (S i).card = t i + 1) :
    f.coeff t =
      ∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b) := by
  have h1d : ∀ (i : Fin n) (d : ℕ), d ≤ t i →
      (∑ x ∈ S i, x ^ d / ∏ b ∈ (S i).erase x, (x - b)) = if d = t i then 1 else 0 := by
    intro i d hd
    have hdeg : (Polynomial.X ^ d : Polynomial K).degree < (S i).card := by
      rw [Polynomial.degree_X_pow, hcard i]
      exact_mod_cast Nat.lt_succ_of_le hd
    have h := Lagrange.coeff_eq_sum (s := S i) (v := id) Function.injective_id.injOn hdeg
    rw [hcard i, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at h
    simpa only [id_eq, Polynomial.eval_pow, Polynomial.eval_X, eq_comm] using h.symm
  have hmon : ∀ m : Fin n →₀ ℕ,
      (∑ a ∈ Fintype.piFinset S,
        (∏ i : Fin n, a i ^ m i) / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) =
      ∏ i : Fin n, ∑ x ∈ S i, x ^ m i / ∏ b ∈ (S i).erase x, (x - b) := fun m => by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.prod_div_distrib _ _).symm
  have hrhs :
      (∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) =
      ∑ m ∈ f.support, f.coeff m *
        ∏ i : Fin n, ∑ x ∈ S i, x ^ m i / ∏ b ∈ (S i).erase x, (x - b) := by
    simp_rw [← hmon]
    sum_ring [MvPolynomial.eval_eq']
  rw [hrhs]
  have hterm : ∀ m ∈ f.support,
      f.coeff m * (∏ i : Fin n, ∑ x ∈ S i, x ^ m i / ∏ b ∈ (S i).erase x, (x - b)) =
        if m = t then f.coeff m else 0 := by
    intro m hm
    by_cases hmt : m = t
    · subst hmt
      rw [ite_eq_left rfl,
        Finset.prod_eq_one fun i _ => by rw [h1d i (m i) le_rfl, ite_eq_left rfl], mul_one]
    · rw [ite_eq_right hmt]
      have hnot : ¬ ∀ i : Fin n, t i ≤ m i := fun hle => hmt (hmax m hm hle)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hzero : (∏ j : Fin n, ∑ x ∈ S j, x ^ m j / ∏ b ∈ (S j).erase x, (x - b)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [h1d i (m i) (Nat.le_of_lt hi), ite_eq_right (Nat.ne_of_lt hi)]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with ht
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp ht

end Cslib.CombinatorialNullstellensatz.Internal
