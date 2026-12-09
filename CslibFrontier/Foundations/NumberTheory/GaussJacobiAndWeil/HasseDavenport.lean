/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.GaussJacobi
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic

/-!
# Davenport–Hasse Gauss-Sum and Jacobi-Sum Lifting Relations (`0 Real`, `0 Complex`)

Purely algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) proof of Davenport and Hasse's (1934/1935) finite-extension lifting
laws across every extension `E / F` of finite fields:

* Trace and norm lifts `liftFinAddChar` (`ψ ∘ Tr_{E/F}`) and `liftFinMulChar` (`χ ∘ N_{E/F}`),
  trace/norm surjectivity, nontriviality preservation, and exact order preservation.
* Gauss-sum lifting relation `-G_E(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-G_F(χ, ψ)) ^ [E : F]` via
  monic-polynomial Euler products modulo `X ^ (m + 1)`.
* Non-degenerate and homogeneous multi-variable Jacobi-sum lifting relations.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.liftFinAddChar`: trace lift `ψ ∘ Tr_{E/F}`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.liftFinMulChar`: norm lift `χ ∘ N_{E/F}`.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.trace_surjective_finField`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.norm_units_surjective_finField`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.liftFinAddChar_eq_one_iff`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.liftFinMulChar_eq_one_iff`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.orderOf_liftFinMulChar`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.hasse_davenport_gaussSum`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.hasse_davenport_jacobiSum_nondeg`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.hasse_davenport_jacobiSum_homog`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.hasse_davenport_jacobiSum_homog_init`.

## References

* H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. Reine Angew. Math. 172 (1935; submitted 1934), 151–182.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 11.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v w

/-! ### Character lifting along finite-field extensions `E / F` -/

/-- Additive character `ψ ∘ Tr_{E/F}` lifted along a finite-dimensional field extension `E / F`. -/
@[expose] noncomputable def liftFinAddChar (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Field E] [Algebra F E] [Field L]
    (ψ : Multiplicative F →* Lˣ) : Multiplicative E →* Lˣ where
  toFun x := ψ (Multiplicative.ofAdd (Algebra.trace F E (Multiplicative.toAdd x)))
  map_one' := by
    change ψ (Multiplicative.ofAdd (Algebra.trace F E 0)) = 1
    rw [map_zero, ofAdd_zero, map_one]
  map_mul' x y := by
    rw [toAdd_mul, map_add, ofAdd_add, map_mul]

/-- Multiplicative character `χ ∘ N_{E/F}` lifted along a field extension `E / F`. -/
@[expose] noncomputable def liftFinMulChar (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Field E] [Algebra F E] [Field L]
    (χ : Fˣ →* Lˣ) : Eˣ →* Lˣ :=
  χ.comp (Units.map (Algebra.norm F : E →* F))

/-- Surjectivity of `Algebra.trace F E` for every extension `E / F` of finite fields. -/
theorem trace_surjective_finField (F : Type u) (E : Type v)
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] :
    Function.Surjective (Algebra.trace F E) := by
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have hex_tr : ∃ b : E, Algebra.trace F E b ≠ 0 := by
    by_contra! hall
    have hnd := (traceForm_nondegenerate F E).left (1 : E)
    apply one_ne_zero (α := E)
    exact hnd fun b => by simpa only [Algebra.traceForm_apply, one_mul] using hall b
  rcases hex_tr with ⟨b, hb⟩
  intro c
  refine ⟨(c * (Algebra.trace F E b)⁻¹) • b, ?_⟩
  rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- Surjectivity of `Units.map (Algebra.norm F : E →* F)` for finite-field extensions `E / F`. -/
theorem norm_units_surjective_finField (F : Type u) (E : Type v)
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] :
    Function.Surjective (Units.map (Algebra.norm F : E →* F)) := by
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  exact FiniteField.unitsMap_norm_surjective F E

/-- `liftFinAddChar F E ψ = 1 ↔ ψ = 1` for every finite-field extension `E / F`. -/
theorem liftFinAddChar_eq_one_iff (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] [Field L]
    (ψ : Multiplicative F →* Lˣ) :
    liftFinAddChar F E ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h1
    refine MonoidHom.ext fun z => ?_
    rcases trace_surjective_finField F E (Multiplicative.toAdd z) with ⟨y, hy⟩
    have happ := congrArg (fun f : Multiplicative E →* Lˣ => f (Multiplicative.ofAdd y)) h1
    simpa only [liftFinAddChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hy,
      ofAdd_toAdd, MonoidHom.one_apply] using happ
  · rintro rfl; exact MonoidHom.ext fun _ => rfl

/-- `liftFinMulChar F E χ = 1 ↔ χ = 1` for every finite-field extension `E / F`. -/
theorem liftFinMulChar_eq_one_iff (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] [Field L]
    (χ : Fˣ →* Lˣ) :
    liftFinMulChar F E χ = 1 ↔ χ = 1 := by
  constructor
  · intro h1
    refine MonoidHom.ext fun u => ?_
    rcases norm_units_surjective_finField F E u with ⟨v, rfl⟩
    exact congrArg (fun f : Eˣ →* Lˣ => f v) h1
  · rintro rfl; exact MonoidHom.ext fun _ => rfl

/-- `liftFinMulChar F E` preserves exact character order across every finite extension `E / F`. -/
theorem orderOf_liftFinMulChar (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] [Field L]
    (χ : Fˣ →* Lˣ) :
    orderOf (liftFinMulChar F E χ) = orderOf χ := by
  have hnm_surj := norm_units_surjective_finField F E
  have hpow_iff : ∀ k : ℕ, (liftFinMulChar F E χ) ^ k = 1 ↔ χ ^ k = 1 := fun k =>
    ⟨fun hk => MonoidHom.ext fun u => by
        rcases hnm_surj u with ⟨v, rfl⟩
        exact congrArg (fun f : Eˣ →* Lˣ => f v) hk,
     fun hk => MonoidHom.ext fun v =>
        congrArg (fun f : Fˣ →* Lˣ => f (Units.map (Algebra.norm F : E →* F) v)) hk⟩
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((hpow_iff (orderOf χ)).mpr (pow_orderOf_eq_one χ))
  · exact orderOf_dvd_of_pow_eq_one
      ((hpow_iff (orderOf (liftFinMulChar F E χ))).mp (pow_orderOf_eq_one _))

/-! ### Monic-polynomial Euler product helpers -/

section HasseDavenportPolyHelpers

open Polynomial
open scoped IntermediateField

private noncomputable def monicOfTuple {F : Type u} [Field F] {r : ℕ} (v : Fin r → F) : F[X] :=
  X ^ r + ∑ i : Fin r, C (v i) * X ^ i.val

private theorem monicOfTuple_monic_and_deg {F : Type u} [Field F] {r : ℕ} (v : Fin r → F) :
    (monicOfTuple v).Monic ∧ (monicOfTuple v).natDegree = r ∧
      ∀ i : Fin r, (monicOfTuple v).coeff i.val = v i := by
  have hcoeff_sum : ∀ k : ℕ,
      (∑ i : Fin r, C (v i) * X ^ i.val).coeff k = if hk : k < r then v ⟨k, hk⟩ else 0 := by
    intro k
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    by_cases hk : k < r
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro j _ hjk
        have hjval : j.val ≠ k := fun heq => hjk (Fin.ext heq)
        simp only [coeff_C_mul, coeff_X_pow, ite_eq_right hjval.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [coeff_C_mul, coeff_X_pow, ite_eq_right (show k ≠ j.val by omega), mul_zero]
  by_cases hr : r = 0
  · subst hr
    refine ⟨?_, ?_, fun i => Fin.elim0 i⟩
    · unfold monicOfTuple
      simp only [pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, monic_one]
    · unfold monicOfTuple
      simp only [pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, natDegree_one]
  · have hdeg_lt : (∑ i : Fin r, C (v i) * X ^ i.val).degree < (r : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk; rw [hcoeff_sum k, dite_eq_right (by omega)]
    have hmonic : (monicOfTuple v).Monic := monic_X_pow_add hdeg_lt
    have hdeg : (monicOfTuple v).natDegree = r := by
      unfold monicOfTuple
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    refine ⟨hmonic, hdeg, fun i => ?_⟩
    unfold monicOfTuple
    rw [coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add, hcoeff_sum i.val,
      dite_eq_left i.isLt]

private noncomputable def monicFinset (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (r : ℕ) : Finset F[X] :=
  Finset.univ.image (monicOfTuple (F := F) (r := r))

private theorem mem_monicFinset_iff {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {g : F[X]} :
    g ∈ monicFinset F r ↔ g.Monic ∧ g.natDegree = r := by
  unfold monicFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact ⟨(monicOfTuple_monic_and_deg v).left, (monicOfTuple_monic_and_deg v).right.left⟩
  · rintro ⟨hmon, hdeg⟩
    refine ⟨fun i => g.coeff i.val, Finset.mem_univ _, ?_⟩
    ext k
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact (monicOfTuple_monic_and_deg (fun i : Fin r => g.coeff i.val)).right.right ⟨k, hlt⟩
    · subst heq
      have hm1 := (monicOfTuple_monic_and_deg (fun i : Fin k => g.coeff i.val)).left
      have hd1 := (monicOfTuple_monic_and_deg (fun i : Fin k => g.coeff i.val)).right.left
      have hl : (monicOfTuple fun i : Fin k => g.coeff i.val).coeff k = 1 := by
        have hm_c := hm1.coeff_natDegree; rwa [hd1] at hm_c
      have hg_c := hmon.coeff_natDegree; rw [hdeg] at hg_c
      rw [hl, hg_c]
    · have hd1 := (monicOfTuple_monic_and_deg (fun i : Fin r => g.coeff i.val)).right.left
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (monicOfTuple _).natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k)]

private theorem monicOfTuple_injective {F : Type u} [Field F] (r : ℕ) :
    Function.Injective (monicOfTuple (F := F) (r := r)) := fun v₁ v₂ hv => funext fun i => by
  have h1 := (monicOfTuple_monic_and_deg v₁).right.right i
  have h2 := (monicOfTuple_monic_and_deg v₂).right.right i
  rw [← h1, hv, h2]

private def monicPolyChar {F : Type u} {K : Type*} [Field F] [DecidableEq F] [Field K]
    (χ : Fˣ →* Kˣ) (ψ : Multiplicative F →* Kˣ) (g : F[X]) : K :=
  evalFinMulChar χ ((-1 : F) ^ g.natDegree * g.coeff 0) * evalFinAddChar ψ (-g.nextCoeff)

private theorem monicPolyChar_one {F : Type u} {K : Type*} [Field F] [DecidableEq F] [Field K]
    (χ : Fˣ →* Kˣ) (ψ : Multiplicative F →* Kˣ) :
    monicPolyChar χ ψ 1 = 1 := by
  unfold monicPolyChar
  have hn1 : (1 : F[X]).nextCoeff = 0 := by rw [← C_1, nextCoeff_C_eq_zero]
  have hc1 : (1 : F[X]).coeff 0 = 1 := by simp only [coeff_one, ↓reduceIte]
  rw [natDegree_one, pow_zero, one_mul, hc1, hn1, neg_zero, evalFinMulChar_one,
    evalFinAddChar_zero, mul_one]

private theorem monicPolyChar_mul {F : Type u} {K : Type*} [Field F] [DecidableEq F] [Field K]
    (χ : Fˣ →* Kˣ) (ψ : Multiplicative F →* Kˣ) {g h : F[X]}
    (hg : g.Monic) (hh : h.Monic) :
    monicPolyChar χ ψ (g * h) = monicPolyChar χ ψ g * monicPolyChar χ ψ h := by
  unfold monicPolyChar
  rw [hg.natDegree_mul hh, mul_coeff_zero, hg.nextCoeff_mul hh, pow_add]
  have hmul_arg : (-1 : F) ^ g.natDegree * (-1 : F) ^ h.natDegree * (g.coeff 0 * h.coeff 0) =
      ((-1 : F) ^ g.natDegree * g.coeff 0) * ((-1 : F) ^ h.natDegree * h.coeff 0) := by ring
  have hadd_arg : -(g.nextCoeff + h.nextCoeff) = -g.nextCoeff + -h.nextCoeff := by ring
  rw [hmul_arg, hadd_arg, evalFinMulChar_mul, evalFinAddChar_add]
  ring

private theorem sum_monicPolyChar_deg {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] {χ : Fˣ →* Kˣ} (hχ : χ ≠ 1) (ψ : Multiplicative F →* Kˣ) (r : ℕ) :
    ∑ g ∈ monicFinset F r, monicPolyChar χ ψ g =
      if r = 0 then 1 else if r = 1 then finGaussSum χ ψ else 0 := by
  unfold monicFinset
  rw [Finset.sum_image (fun _ _ _ _ h => monicOfTuple_injective r h)]
  rcases r with _ | _ | r'
  · simp only [↓reduceIte]
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → F)]
    · have h1 : monicOfTuple (Fin.elim0 : Fin 0 → F) = 1 := by
        unfold monicOfTuple
        simp only [pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [h1, monicPolyChar_one]
    · intro v hv; exact absurd (Subsingleton.elim v Fin.elim0) hv
  · simp only [Nat.succ_ne_zero, ↓reduceIte, finGaussSum_eq_sum_univ]
    let eqv1 : (Fin 1 → F) ≃ F :=
      { toFun := fun v => -(v 0), invFun := fun a _ => -a
        left_inv := fun v => funext fun i => by dsimp; rw [Fin.eq_zero i, neg_neg]
        right_inv := fun a => neg_neg a }
    rw [← Equiv.sum_comp eqv1.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold monicPolyChar
    have hd := (monicOfTuple_monic_and_deg (eqv1.symm a)).right.left
    have hc0 : (monicOfTuple (eqv1.symm a)).coeff 0 = (eqv1.symm a) 0 :=
      (monicOfTuple_monic_and_deg (eqv1.symm a)).right.right 0
    have hnc : (monicOfTuple (eqv1.symm a)).nextCoeff = -a := by
      rw [nextCoeff_of_natDegree_pos (by rw [hd]; omega), hd]; exact hc0
    rw [hd, pow_one, hc0, hnc]; simp only [eqv1, Equiv.coe_fn_symm_mk, neg_one_mul, neg_neg]
  · rw [ite_eq_right (show r' + 2 ≠ 0 by omega), ite_eq_right (show r' + 2 ≠ 1 by omega)]
    let eqvCons : F × (Fin (r' + 1) → F) ≃ (Fin (r' + 2) → F) :=
      { toFun := fun p => Fin.cons p.fst p.snd, invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun p => Prod.ext (by simp only [Fin.cons_zero]) (by simp only [Fin.tail_cons])
        right_inv := fun v => Fin.cons_self_tail v }
    rw [← Equiv.sum_comp eqvCons, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    let j₁ : Fin (r' + 1) := ⟨r', by omega⟩
    have hfactor : ∀ c : F, monicPolyChar χ ψ (monicOfTuple (eqvCons (c, w))) =
        evalFinMulChar χ ((-1 : F) ^ (r' + 2)) * evalFinAddChar ψ (-(w j₁)) *
          evalFinMulChar χ c := fun c => by
      unfold monicPolyChar
      have hd := (monicOfTuple_monic_and_deg (eqvCons (c, w))).right.left
      have hc0 := (monicOfTuple_monic_and_deg (eqvCons (c, w))).right.right 0
      have hc1 := (monicOfTuple_monic_and_deg (eqvCons (c, w))).right.right j₁.succ
      have hnc : (monicOfTuple (eqvCons (c, w))).nextCoeff = w j₁ := by
        rw [nextCoeff_of_natDegree_pos (by rw [hd]; omega), hd]
        change (monicOfTuple (eqvCons (c, w))).coeff j₁.succ.val = w j₁
        rw [hc1]; exact Fin.cons_succ (α := fun _ => F) c w j₁
      have hc0' : (monicOfTuple (eqvCons (c, w))).coeff 0 = c := by
        change (monicOfTuple (eqvCons (c, w))).coeff (0 : Fin (r' + 2)).val = c
        rw [hc0]; exact Fin.cons_zero (α := fun _ => F) c w
      rw [hd, hc0', hnc, evalFinMulChar_mul]; ring
    simp_rw [hfactor, ← Finset.mul_sum, sum_evalFinMulChar_ne_one hχ, mul_zero]

private theorem poly_eq_mod_X_pow_succ_mul {K : Type*} [CommRing K] {N : ℕ}
    {A₁ A₂ B₁ B₂ : K[X]}
    (hA : ∀ k ≤ N, A₁.coeff k = A₂.coeff k) (hB : ∀ k ≤ N, B₁.coeff k = B₂.coeff k) :
    ∀ k ≤ N, (A₁ * B₁).coeff k = (A₂ * B₂).coeff k := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.fst + p.snd = k := Finset.mem_antidiagonal.mp hp
  rw [hA p.fst (by omega), hB p.snd (by omega)]

private theorem poly_eq_mod_X_pow_succ_prod {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) {N : ℕ} (f g : ι → K[X])
    (hfg : ∀ i ∈ s, ∀ k ≤ N, (f i).coeff k = (g i).coeff k) :
    ∀ k ≤ N, (∏ i ∈ s, f i).coeff k = (∏ i ∈ s, g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; rfl
  | insert a s has ih =>
    intro k hk
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact poly_eq_mod_X_pow_succ_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)) k hk

private theorem prod_one_sub_zeta_pow_X {K : Type*} [Field K] {m : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m) :
    ∏ j : Fin m, (1 - C (ζ ^ j.val) * (X : K[X])) = 1 - (X : K[X]) ^ m := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hm_ne0 : m ≠ 0 := by omega
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hm_ne0
  let LHS : K[X] := ∏ j : Fin m, (1 - C (ζ ^ j.val) * X)
  let RHS : K[X] := 1 - X ^ m
  suffices hdiff : LHS - RHS = 0 from sub_eq_zero.mp hdiff
  by_contra hne
  have hdeg_lhs : LHS.natDegree ≤ m := by
    calc LHS.natDegree
      _ ≤ ∑ _j : Fin m, 1 := (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (natDegree_sub_le _ _).trans (max_le (by simp)
            (natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X]))))
      _ = m := by simp
  have hdeg_diff : (LHS - RHS).natDegree ≤ m := (natDegree_sub_le LHS RHS).trans
    (max_le hdeg_lhs ((natDegree_sub_le _ _).trans (by simp)))
  let pts : Fin (m + 1) → K := Fin.cons 0 (fun k : Fin m => (ζ ^ k.val)⁻¹)
  have hinj : Function.Injective pts := fun a b => by
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases (fun _ => rfl) (fun j h0 => ?_) b
      simp only [pts, Fin.cons_zero, Fin.cons_succ] at h0
      exact absurd h0.symm (inv_ne_zero (pow_ne_zero j.val hζ_ne0))
    · refine Fin.cases (fun h0 => ?_) (fun j hij => ?_) b
      · simp only [pts, Fin.cons_zero, Fin.cons_succ] at h0
        exact absurd h0 (inv_ne_zero (pow_ne_zero i.val hζ_ne0))
      · simp only [pts, Fin.cons_succ, inv_inj] at hij
        exact congrArg Fin.succ (Fin.ext (hζ.pow_inj i.isLt j.isLt hij))
  have hroot : ∀ idx : Fin (m + 1), (LHS - RHS).IsRoot (pts idx) := fun idx => by
    rw [IsRoot.def, eval_sub]
    refine Fin.cases ?_ (fun k => ?_) idx
    · simp only [pts, Fin.cons_zero, LHS, RHS, eval_prod, eval_sub, eval_one, eval_mul, eval_C,
        eval_X, mul_zero, sub_zero, Finset.prod_const_one, eval_pow, zero_pow hm_ne0, sub_self]
    · simp only [pts, Fin.cons_succ, LHS, RHS, eval_prod, eval_sub, eval_one, eval_mul, eval_C,
        eval_X, eval_pow]
      have hl0 : ∏ x : Fin m, (1 - ζ ^ x.val * (ζ ^ k.val)⁻¹) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k)
          (by rw [mul_inv_cancel₀ (pow_ne_zero k.val hζ_ne0), sub_self])
      have hr0 : 1 - ((ζ ^ k.val)⁻¹) ^ m = 0 := by
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one, sub_self]
      rw [hl0, hr0, sub_self]
  have hcard_le : (Finset.univ.image pts).card ≤ (LHS - RHS).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image pts).nodup).mpr fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨idx, _, rfl⟩
      exact (mem_roots hne).mpr (hroot idx))
  have hcard_pts : (Finset.univ.image pts).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hroots_le : (LHS - RHS).roots.card ≤ m := (card_roots' (LHS - RHS)).trans hdeg_diff
  omega

private theorem prod_one_sub_zeta_pow_mul {K : Type*} [Field K] {m : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m) (u : K[X]) :
    ∏ j : Fin m, (1 - C (ζ ^ j.val) * u) = 1 - u ^ m := by
  have haeval := congrArg (aeval u) (prod_one_sub_zeta_pow_X hζ hm)
  rw [map_prod, map_sub, map_one, map_pow, aeval_X] at haeval
  rw [← haeval]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X]; rfl

private theorem primRoot_pow_stride {K : Type*} [Field K] {m d : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m) :
    IsPrimitiveRoot (ζ ^ d) (m / Nat.gcd d m) := by
  set g := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
  set s := m / g
  have hms : s * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
  by_cases hd0 : d = 0
  · subst hd0
    have hs1 : s = 1 := by dsimp only [s, g]; rw [Nat.gcd_zero_left]; exact Nat.div_self hm
    rw [pow_zero, hs1]; exact IsPrimitiveRoot.one
  · refine IsPrimitiveRoot.iff_def (ζ ^ d) s |>.mpr ⟨?_, fun l hl => ?_⟩
    · rw [← pow_mul, show d * s = (d / g) * m from by
        have hd_eq : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
        nlinarith]
      rw [pow_mul', hζ.pow_eq_one, one_pow]
    · rw [← pow_mul, hζ.pow_eq_one_iff_dvd] at hl
      have hd_eq : d = (d / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left d m)).symm
      have hcop : Nat.Coprime s (d / g) :=
        Nat.coprime_comm.mp (Nat.coprime_div_gcd_div_gcd hg_pos)
      have hdvd_mul : s * g ∣ ((d / g) * l) * g := by
        rw [hms]
        have hmul_eq : (d / g * l) * g = d * l := by rw [mul_right_comm, ← hd_eq]
        rwa [hmul_eq]
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd_mul)

private theorem prod_one_sub_zeta_pow_stride {K : Type*} [Field K] {m d : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m) (c : K) :
    ∏ j : Fin m, (1 - C (c * (ζ ^ j.val) ^ d) * X ^ d) =
      (1 - C (c ^ (m / Nat.gcd d m)) * X ^ (d * (m / Nat.gcd d m))) ^ Nat.gcd d m := by
  set g := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
  set s := m / g
  have hms : s * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
  have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d m)) hg_pos
  have hζd : IsPrimitiveRoot (ζ ^ d) s := primRoot_pow_stride hζ hm
  let eqv : Fin g × Fin s ≃ Fin m :=
    { toFun := fun p => ⟨p.fst.val * s + p.snd.val, by
        have h1 := p.fst.isLt; have h2 := p.snd.isLt
        have : (p.fst.val + 1) * s ≤ g * s := Nat.mul_le_mul_right s (by omega)
        nlinarith⟩
      invFun := fun j => (⟨j.val / s, by
          rw [Nat.div_lt_iff_lt_mul hs_pos, mul_comm, hms]; exact j.isLt⟩,
        ⟨j.val % s, Nat.mod_lt _ hs_pos⟩)
      left_inv := fun p => by
        ext
        · dsimp; rw [mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt p.snd.isLt, add_zero]
        · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.snd.isLt]
      right_inv := fun j => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod j.val s) }
  rw [← Equiv.prod_comp eqv, Fintype.prod_prod_type]
  have hinner : ∀ q : Fin g,
      (∏ r : Fin s, (1 - C (c * (ζ ^ (eqv (q, r)).val) ^ d) * X ^ d)) =
        1 - C (c ^ s) * X ^ (d * s) := fun q => by
    have hrew : ∀ r : Fin s,
        (1 - C (c * (ζ ^ (eqv (q, r)).val) ^ d) * X ^ d : K[X]) =
          1 - C ((ζ ^ d) ^ r.val) * (C c * X ^ d) := fun r => by
      have hpow1 : (ζ ^ (eqv (q, r)).val) ^ d = (ζ ^ d) ^ r.val := by
        dsimp [eqv]
        rw [← pow_mul, mul_comm _ d, pow_mul, pow_add, mul_comm q.val s, pow_mul,
          hζd.pow_eq_one, one_pow, one_mul]
      rw [hpow1, map_mul]; ring
    simp_rw [hrew]
    rw [prod_one_sub_zeta_pow_mul hζd hs_pos (C c * X ^ d), mul_pow, ← map_pow, ← pow_mul]
  simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem norm_and_trace_of_minpoly_dvd {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (α : E) :
    let P := minpoly F α
    let d := P.natDegree
    let s := Module.finrank F E / d
    d ∣ Module.finrank F E ∧
      1 ≤ d ∧
      Algebra.norm F α = ((-1 : F) ^ d * P.coeff 0) ^ s ∧
      Algebra.trace F E α = s • (-P.nextCoeff) := by
  intro P d s
  have hx : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hd_eq : Module.finrank F F⟮α⟯ = d := IntermediateField.adjoin.finrank hx
  have hmul : Module.finrank F F⟮α⟯ * Module.finrank F⟮α⟯ E = Module.finrank F E :=
    Module.finrank_mul_finrank F F⟮α⟯ E
  have hd_pos : 1 ≤ d := hd_eq ▸ Module.finrank_pos
  have hd_dvd : d ∣ Module.finrank F E := ⟨Module.finrank F⟮α⟯ E, by rw [← hd_eq, ← hmul]⟩
  have hs_eq : Module.finrank F⟮α⟯ E = s := by
    dsimp [s]; rw [← hmul, hd_eq, Nat.mul_div_cancel_left _ hd_pos]
  have hnorm : Algebra.norm F α = ((-1 : F) ^ d * P.coeff 0) ^ s := by
    rw [Algebra.norm_eq_norm_adjoin F α, hs_eq]; congr 1
    let pb := IntermediateField.adjoin.powerBasis hx
    have hgen : IntermediateField.AdjoinSimple.gen F α = pb.gen :=
      (IntermediateField.adjoin.powerBasis_gen hx).symm
    have hdim : pb.dim = d := IntermediateField.adjoin.powerBasis_dim hx
    have hmp : minpoly F pb.gen = P := by rw [← hgen, IntermediateField.minpoly_gen F α]
    rw [hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hdim, hmp]
  exact ⟨hd_dvd, hd_pos, hnorm, by rw [trace_eq_trace_adjoin F α, hs_eq, trace_adjoinSimpleGen hx]⟩

/-! ### Split sub-lemmas for `hasse_davenport_gaussSum` -/

private noncomputable def irredMonicLe (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : Finset F[X] :=
  letI : DecidablePred (Irreducible : F[X] → Prop) := Classical.decPred _
  (Finset.range (m + 1)).biUnion fun d => (monicFinset F d).filter Irreducible

private theorem mem_irredMonicLe_iff {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {P : F[X]} :
    P ∈ irredMonicLe F m ↔ P.Monic ∧ P.natDegree ≤ m ∧ Irreducible P := by
  classical
  unfold irredMonicLe
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_monicFinset_iff]
  exact ⟨fun ⟨d, hd_lt, ⟨hmP, hdP⟩, hirr⟩ => ⟨hmP, by omega, hirr⟩,
    fun ⟨hmP, hd_le, hirr⟩ => ⟨P.natDegree, by omega, ⟨hmP, rfl⟩, hirr⟩⟩

private theorem deg_pos_of_mem_irredMonicLe {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {P : F[X]} (hP : P ∈ irredMonicLe F m) : 1 ≤ P.natDegree := by
  rcases mem_irredMonicLe_iff.mp hP with ⟨hmP, _, hirrP⟩
  exact Nat.one_le_iff_ne_zero.mpr fun hd0 =>
    hirrP.not_isUnit ((hmP.natDegree_eq_zero.mp hd0) ▸ isUnit_one)

private theorem ufd_exps_injective {F : Type u} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {e₁ e₂ : (P : F[X]) → P ∈ irredMonicLe F m → ℕ}
    (hprod_eq : ∏ P ∈ (irredMonicLe F m).attach, P.val ^ e₁ P.val P.prop =
      ∏ P ∈ (irredMonicLe F m).attach, P.val ^ e₂ P.val P.prop) : e₁ = e₂ := by
  let S_F := irredMonicLe F m
  let ms : ((P : F[X]) → P ∈ S_F → ℕ) → Multiset F[X] := fun e =>
    S_F.attach.val.bind fun P => Multiset.replicate (e P.val P.prop) P.val
  have hms_prod : ∀ e, (ms e).prod = ∏ P ∈ S_F.attach, P.val ^ e P.val P.prop := fun e => by
    simp only [ms, Multiset.prod_bind, Multiset.prod_replicate]; rfl
  have hms_nf : ∀ e, UniqueFactorizationMonoid.normalizedFactors (ms e).prod = ms e := fun e => by
    have hirr_ms : ∀ q ∈ ms e, Irreducible q := fun q hq => by
      rcases Multiset.mem_bind.mp hq with ⟨P, _, hrep⟩
      rw [Multiset.eq_of_mem_replicate hrep]; exact (mem_irredMonicLe_iff.mp P.prop).right.right
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq (ms e) hirr_ms]
    exact (Multiset.map_congr rfl fun q hq => by
      rcases Multiset.mem_bind.mp hq with ⟨P, _, hrep⟩
      rw [Multiset.eq_of_mem_replicate hrep]
      exact (mem_irredMonicLe_iff.mp P.prop).left.normalize_eq_self).trans (Multiset.map_id (ms e))
  have hms_eq : ms e₁ = ms e₂ := by rw [← hms_nf e₁, ← hms_nf e₂, hms_prod, hms_prod, hprod_eq]
  have hcount : ∀ (e : (P : F[X]) → P ∈ S_F → ℕ) (P : {x // x ∈ S_F}),
      Multiset.count P.val (ms e) = e P.val P.prop := fun e P => by
    simp only [ms, Multiset.count_bind]
    have hmap_eq : (S_F.attach.val.map fun Q : {x // x ∈ S_F} =>
        Multiset.count P.val (Multiset.replicate (e Q.val Q.prop) Q.val)).sum =
        ∑ Q ∈ S_F.attach, if P = Q then e Q.val Q.prop else 0 := by
      change (∑ Q ∈ S_F.attach,
        Multiset.count P.val (Multiset.replicate (e Q.val Q.prop) Q.val)) = _
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Multiset.count_replicate]
      by_cases hPQ : P = Q
      · subst hPQ; simp only [↓reduceIte]
      · have hv' : Q.val ≠ P.val := fun h => hPQ (Subtype.ext h.symm)
        simp only [hv', hPQ, ↓reduceIte]
    rw [hmap_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_attach S_F P)]
  funext P hP
  have hc := congrArg (Multiset.count P) hms_eq
  rwa [hcount e₁ ⟨P, hP⟩, hcount e₂ ⟨P, hP⟩] at hc

private theorem ufd_exps_surjective {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hk : k ≤ m) {g : F[X]} (hg : g ∈ monicFinset F k) :
    ∃ e ∈ ((irredMonicLe F m).pi fun _ => Finset.range (m + 1)).filter
        (fun e => ∑ P ∈ (irredMonicLe F m).attach, e P.val P.prop * P.val.natDegree = k),
      ∏ P ∈ (irredMonicLe F m).attach, P.val ^ e P.val P.prop = g := by
  set S_F := irredMonicLe F m
  rcases mem_monicFinset_iff.mp hg with ⟨hmon_g, hdeg_g⟩
  let nf := UniqueFactorizationMonoid.normalizedFactors g
  let e_g : (P : F[X]) → P ∈ S_F → ℕ := fun P _ => Multiset.count P nf
  have hnf_sub : ∀ q ∈ nf, q ∈ S_F := fun q hq => by
    rw [mem_irredMonicLe_iff]
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hmon_q : q.Monic :=
      (UniqueFactorizationMonoid.normalize_normalized_factor q hq) ▸ monic_normalize hirr.ne_zero
    have hdeg_le : q.natDegree ≤ m :=
      (natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
        hmon_g.ne_zero).trans (hdeg_g ▸ hk)
    exact ⟨hmon_q, hdeg_le, hirr⟩
  have hprod_g : ∏ P ∈ S_F.attach, P.val ^ e_g P.val P.prop = g := by
    have hg_nf : nf.prod = g := by
      have hlc := leadingCoeff_mul_prod_normalizedFactors g
      rwa [hmon_g.leadingCoeff, C_1, one_mul] at hlc
    rw [← hg_nf, Finset.prod_multiset_count nf]
    trans ∏ P ∈ S_F, P ^ Multiset.count P nf
    · exact Finset.prod_attach S_F fun P => P ^ Multiset.count P nf
    · symm
      refine Finset.prod_subset
        (fun q hq => hnf_sub q (Multiset.mem_toFinset.mp hq)) fun P _ hPn => ?_
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hPn), pow_zero]
  have hdeg_sum : ∑ P ∈ S_F.attach, e_g P.val P.prop * P.val.natDegree = k := by
    have hd := congrArg natDegree hprod_g
    rw [hdeg_g, natDegree_prod _ _ fun P _ => ((mem_irredMonicLe_iff.mp P.prop).left.pow _).ne_zero]
      at hd
    rw [← hd]
    exact Finset.sum_congr rfl fun P _ =>
      ((mem_irredMonicLe_iff.mp P.prop).left.natDegree_pow _).symm
  refine ⟨e_g, Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr fun P hP => ?_, hdeg_sum⟩, hprod_g⟩
  rw [Finset.mem_range]
  have hdP_pos := deg_pos_of_mem_irredMonicLe hP
  have hle_sum : e_g P hP * P.natDegree ≤
      ∑ Q ∈ S_F.attach, e_g Q.val Q.prop * Q.val.natDegree :=
    Finset.single_le_sum (f := fun Q : {x // x ∈ S_F} => e_g Q.val Q.prop * Q.val.natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach S_F ⟨P, hP⟩)
  nlinarith

private theorem monicPolyChar_prod_pow {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] (χ : Fˣ →* Kˣ) (ψ : Multiplicative F →* Kˣ)
    {m : ℕ} (e : (P : F[X]) → P ∈ irredMonicLe F m → ℕ) :
    monicPolyChar χ ψ (∏ P ∈ (irredMonicLe F m).attach, P.val ^ e P.val P.prop) =
      ∏ P ∈ (irredMonicLe F m).attach, (monicPolyChar χ ψ P.val) ^ e P.val P.prop := by
  have haux : ∀ s : Finset {x // x ∈ irredMonicLe F m},
      (∏ P ∈ s, P.val ^ e P.val P.prop).Monic ∧
        monicPolyChar χ ψ (∏ P ∈ s, P.val ^ e P.val P.prop) =
          ∏ P ∈ s, (monicPolyChar χ ψ P.val) ^ e P.val P.prop := fun s => by
    refine Finset.induction_on s ⟨monic_one, by rw [Finset.prod_empty, Finset.prod_empty,
      monicPolyChar_one]⟩ fun P s hPs ⟨hm_s, hch_s⟩ => ?_
    have hmP : P.val.Monic := (mem_irredMonicLe_iff.mp P.prop).left
    have hmPow : (P.val ^ e P.val P.prop).Monic := hmP.pow _
    refine ⟨by rw [Finset.prod_insert hPs]; exact hmPow.mul hm_s, ?_⟩
    rw [Finset.prod_insert hPs, Finset.prod_insert hPs, monicPolyChar_mul χ ψ hmPow hm_s, hch_s]
    congr 1; clear hPs hm_s hch_s hmPow
    induction (e P.val P.prop) with
    | zero => rw [pow_zero, pow_zero, monicPolyChar_one]
    | succ r ih => rw [pow_succ, pow_succ, monicPolyChar_mul χ ψ (hmP.pow r) hmP, ih]
  exact (haux (irredMonicLe F m).attach).right

private theorem euler_geom_prod_coeff_eq {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] {χK : Fˣ →* Kˣ} (hχK : χK ≠ 1)
    (ψK : Multiplicative F →* Kˣ) (m : ℕ) :
    ∀ k ≤ m,
      (∏ P ∈ irredMonicLe F m,
        ∑ e ∈ Finset.range (m + 1), (C (monicPolyChar χK ψK P) * X ^ P.natDegree) ^ e).coeff k =
      (1 + C (finGaussSum χK ψK) * X).coeff k := by
  let S_F := irredMonicLe F m
  intro k hk
  rw [Finset.prod_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  let goodExps := (S_F.pi fun _ => Finset.range (m + 1)).filter fun e =>
    ∑ P ∈ S_F.attach, e P.val P.prop * P.val.natDegree = k
  have hterm : ∀ e ∈ (S_F.pi fun _ => Finset.range (m + 1)),
      (∏ P ∈ S_F.attach, (C (monicPolyChar χK ψK P.val) * X ^ P.val.natDegree) ^
        e P.val P.prop) =
      C (∏ P ∈ S_F.attach, (monicPolyChar χK ψK P.val) ^ e P.val P.prop) *
        X ^ (∑ P ∈ S_F.attach, e P.val P.prop * P.val.natDegree) := fun e _ => by
    have h1 : ∀ P : {x // x ∈ S_F},
        (C (monicPolyChar χK ψK P.val) * X ^ P.val.natDegree) ^ e P.val P.prop =
          C ((monicPolyChar χK ψK P.val) ^ e P.val P.prop) *
            X ^ (e P.val P.prop * P.val.natDegree) := fun P => by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm P.val.natDegree]
    simp_rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun e =>
    ∑ P ∈ S_F.attach, e P.val P.prop * P.val.natDegree = k)]
  have hbad : (∑ e ∈ (S_F.pi fun _ => Finset.range (m + 1)).filter (fun e =>
      ¬ ∑ P ∈ S_F.attach, e P.val P.prop * P.val.natDegree = k),
      (∏ P ∈ S_F.attach, (C (monicPolyChar χK ψK P.val) * X ^ P.val.natDegree) ^
        e P.val P.prop).coeff k) = 0 := Finset.sum_eq_zero fun e he => by
    rcases Finset.mem_filter.mp he with ⟨he_pi, hne_k⟩
    rw [hterm e he_pi, coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne_k), mul_zero]
  rw [hbad, add_zero, Finset.sum_congr rfl fun e he => by
    rcases Finset.mem_filter.mp he with ⟨he_pi, heq_k⟩
    rw [hterm e he_pi, heq_k, coeff_C_mul, coeff_X_pow_self, mul_one]]
  have hbij_ufd : (∑ e ∈ goodExps,
      ∏ P ∈ S_F.attach, (monicPolyChar χK ψK P.val) ^ e P.val P.prop) =
      ∑ g ∈ monicFinset F k, monicPolyChar χK ψK g := by
    refine Finset.sum_bij (fun e _ => ∏ P ∈ S_F.attach, P.val ^ e P.val P.prop)
      (fun e he => ?_) (fun _ _ _ _ h => ufd_exps_injective h)
      (fun g hg => by
        rcases ufd_exps_surjective hk hg with ⟨e, he, hprod⟩; exact ⟨e, he, hprod⟩)
      (fun e _ => (monicPolyChar_prod_pow χK ψK e).symm)
    rcases Finset.mem_filter.mp he with ⟨_, hdeg_e⟩
    rw [mem_monicFinset_iff]
    refine ⟨monic_prod_of_monic _ _ fun P _ => (mem_irredMonicLe_iff.mp P.prop).left.pow _, ?_⟩
    rw [natDegree_prod _ _ fun P _ =>
      ((mem_irredMonicLe_iff.mp P.prop).left.pow _).ne_zero, ← hdeg_e]
    exact Finset.sum_congr rfl fun P _ => (mem_irredMonicLe_iff.mp P.prop).left.natDegree_pow _
  rw [hbij_ufd, sum_monicPolyChar_deg hχK ψK k]
  rcases k with _ | _ | k'
  · simp only [↓reduceIte, coeff_add, coeff_one, coeff_C_mul, coeff_X_zero, mul_zero, add_zero]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_add, coeff_one, coeff_C_mul, coeff_X_one,
      mul_one, zero_add]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), coeff_add, coeff_one,
      ite_eq_right (by omega), coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero, add_zero]

private theorem euler_prod_inv_mod_one {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] {χK : Fˣ →* Kˣ} (hχK : χK ≠ 1)
    (ψK : Multiplicative F →* Kˣ) (m : ℕ) :
    ∀ k ≤ m,
      ((1 + C (finGaussSum χK ψK) * X) *
        ∏ P ∈ irredMonicLe F m, (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree)).coeff k =
      (1 : K[X]).coeff k := by
  set S_F := irredMonicLe F m
  let geomP : F[X] → K[X] := fun P =>
    ∑ e ∈ Finset.range (m + 1), (C (monicPolyChar χK ψK P) * X ^ P.natDegree) ^ e
  let invFactor : K[X] := ∏ P ∈ S_F, (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree)
  have h1 := poly_eq_mod_X_pow_succ_mul (B₁ := invFactor) (B₂ := invFactor)
    (euler_geom_prod_coeff_eq hχK ψK m) (fun _ _ => rfl)
  have hfactor_one : ∀ P ∈ S_F, ∀ k ≤ m,
      (geomP P * (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree)).coeff k =
        (1 : K[X]).coeff k := fun P hP k hk => by
    rw [geom_sum_mul_neg (C (monicPolyChar χK ψK P) * X ^ P.natDegree) (m + 1),
      coeff_sub, mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow]
    have hdP_pos := deg_pos_of_mem_irredMonicLe hP
    rw [ite_eq_right (show k ≠ P.natDegree * (m + 1) by nlinarith), mul_zero, sub_zero]
  have h2 : ∀ k ≤ m, ((∏ P ∈ S_F, geomP P) * invFactor).coeff k = (1 : K[X]).coeff k := by
    rw [show (∏ P ∈ S_F, geomP P) * invFactor =
      ∏ P ∈ S_F, (geomP P * (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree)) from
      Finset.prod_mul_distrib.symm]
    simpa only [Finset.prod_const_one] using
      poly_eq_mod_X_pow_succ_prod S_F _ (fun _ => (1 : K[X])) hfactor_one
  intro k hk
  exact (h1 k hk).symm.trans (h2 k hk)

private theorem euler_stride_factor_mod {K : Type*} [CommRing K] {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (c : K) :
    ∀ k ≤ m,
      ((1 - C (c ^ (m / Nat.gcd d m)) * X ^ (d * (m / Nat.gcd d m))) ^ Nat.gcd d m).coeff k =
      (if d ∣ m then (1 : K[X]) - C ((d : K) * c ^ (m / d)) * X ^ m else (1 : K[X])).coeff k := by
  intro k hk
  by_cases hdvd : d ∣ m
  · rw [ite_eq_left hdvd, Nat.gcd_eq_left hdvd, Nat.mul_div_cancel' hdvd]
    have hpow_lin : ∀ (r : ℕ) (a : K), ∀ j ≤ m,
        (((1 : K[X]) - C a * X ^ m) ^ r).coeff j =
          ((1 : K[X]) - C ((r : K) * a) * X ^ m).coeff j := by
      intro r a
      induction r with
      | zero => intro _ _; simp only [pow_zero, Nat.cast_zero, zero_mul, map_zero, sub_zero]
      | succ r ih =>
        intro j hj
        rw [pow_succ, poly_eq_mod_X_pow_succ_mul (N := m) ih (fun _ _ => rfl) j hj]
        have hprod_expand : ((1 : K[X]) - C ((r : K) * a) * X ^ m) * ((1 : K[X]) - C a * X ^ m) =
            ((1 : K[X]) - C (((r + 1 : ℕ) : K) * a) * X ^ m) +
              C ((r : K) * a ^ 2) * X ^ (2 * m) := by
          push_cast; rw [two_mul, pow_add, add_mul, one_mul, C_add, C_mul, sq, C_mul, C_mul]; ring
        rw [hprod_expand, coeff_add, coeff_C_mul, coeff_X_pow,
          ite_eq_right (show j ≠ 2 * m by omega), mul_zero, add_zero]
    exact hpow_lin d (c ^ (m / d)) k hk
  · rw [ite_eq_right hdvd]
    set g := Nat.gcd d m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
    have hlt_g : g < d := lt_of_le_of_ne (Nat.gcd_le_left m hd)
      (fun heq => hdvd (heq ▸ Nat.gcd_dvd_right d m))
    have h1 : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
    have h2 : (m / g) * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
    have hf_ge2 : 2 ≤ d / g := by
      by_contra hlt2
      have hle1 : (d / g) * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hexp_gt : m < d * (m / g) := by
      have : d * (m / g) = (d / g) * m := by nlinarith
      nlinarith
    have hbase : ∀ j ≤ m, ((1 : K[X]) - C (c ^ (m / g)) * X ^ (d * (m / g))).coeff j =
        (1 : K[X]).coeff j := fun j hj => by
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero]
    have hpow : ∀ r : ℕ, ∀ j ≤ m,
        (((1 : K[X]) - C (c ^ (m / g)) * X ^ (d * (m / g))) ^ r).coeff j =
          (1 : K[X]).coeff j := fun r => by
      induction r with
      | zero => intro _ _; simp only [pow_zero]
      | succ r ih => intro j hj; rw [pow_succ]; simpa only [one_mul] using
          poly_eq_mod_X_pow_succ_mul ih hbase j hj
    exact hpow g k hk

private theorem euler_stride_prod_mod {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] (χK : Fˣ →* Kˣ) (ψK : Multiplicative F →* Kˣ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ k ≤ m,
      (∏ P ∈ irredMonicLe F m,
        (1 - C ((monicPolyChar χK ψK P) ^ (m / Nat.gcd P.natDegree m)) *
          X ^ (P.natDegree * (m / Nat.gcd P.natDegree m))) ^ Nat.gcd P.natDegree m).coeff k =
      ((1 : K[X]) - C (∑ P ∈ (irredMonicLe F m).filter (fun P : F[X] => P.natDegree ∣ m),
        (P.natDegree : K) * (monicPolyChar χK ψK P) ^ (m / P.natDegree)) * X ^ m).coeff k := by
  set S_F := irredMonicLe F m
  intro k hk
  rw [poly_eq_mod_X_pow_succ_prod S_F _ _
    (fun P hP => euler_stride_factor_mod hm (deg_pos_of_mem_irredMonicLe hP) _) k hk]
  rw [← Finset.prod_filter_mul_prod_filter_not S_F (fun P : F[X] => P.natDegree ∣ m)]
  have hnot1 : (∏ x ∈ S_F.filter (fun P : F[X] => ¬ P.natDegree ∣ m),
      if x.natDegree ∣ m then
        (1 : K[X]) - C ((x.natDegree : K) * (monicPolyChar χK ψK x) ^ (m / x.natDegree)) * X ^ m
      else (1 : K[X])) = 1 :=
    Finset.prod_eq_one fun x hx => ite_eq_right (Finset.mem_filter.mp hx).right
  rw [hnot1, mul_one, Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).right]
  generalize S_F.filter (fun P : F[X] => P.natDegree ∣ m) = T
  induction T using Finset.induction_on generalizing k with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, map_zero, zero_mul, sub_zero]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      poly_eq_mod_X_pow_succ_mul (N := m) (fun _ _ => rfl) (fun j hj => ih j hj) k hk]
    set c₁ := (a.natDegree : K) * (monicPolyChar χK ψK a) ^ (m / a.natDegree)
    set c₂ := ∑ x ∈ s, (x.natDegree : K) * (monicPolyChar χK ψK x) ^ (m / x.natDegree)
    have hexp2 : ((1 : K[X]) - C c₁ * X ^ m) * ((1 : K[X]) - C c₂ * X ^ m) =
        ((1 : K[X]) - C (c₁ + c₂) * X ^ m) + C (c₁ * c₂) * X ^ (2 * m) := by
      generalize c₁ = x₁; generalize c₂ = x₂; rw [two_mul, pow_add, map_add, map_mul]; ring
    rw [hexp2, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, add_zero]

private theorem minpoly_fiber_card {F : Type u} {E : Type v} [Field F] [Finite F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E]
    {P : F[X]} (hmonP : P.Monic) (hirrP : Irreducible P)
    (hd_dvd : P.natDegree ∣ Module.finrank F E) :
    (Finset.univ.filter fun α : E => minpoly F α = P).card = P.natDegree := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hfiber_eq : (Finset.univ.filter fun α : E => minpoly F α = P) =
      (P.map (algebraMap F E)).roots.toFinset := by
    ext α
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ α), Multiset.mem_toFinset,
      mem_roots (map_monic_ne_zero hmonP), IsRoot.def, eval_map, ← aeval_def]
    exact ⟨fun h => h ▸ minpoly.aeval F α,
      fun haev => (minpoly.eq_of_irreducible_of_monic hirrP haev hmonP).symm⟩
  let K_P := AdjoinRoot P
  have : Fact (Irreducible P) := ⟨hirrP⟩
  let pbP := AdjoinRoot.powerBasis hirrP.ne_zero
  have hfin_KP : Module.finrank F K_P = P.natDegree := by
    rw [Module.finrank_eq_card_basis pbP.basis, Fintype.card_fin]
    exact AdjoinRoot.powerBasis_dim hirrP.ne_zero
  obtain ⟨ι_hom⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (L := E) (hfin_KP.symm ▸ hd_dvd)
  let α₀ : E := ι_hom (AdjoinRoot.root P)
  have haev₀ : aeval α₀ P = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hmp₀ : minpoly F α₀ = P := (minpoly.eq_of_irreducible_of_monic hirrP haev₀ hmonP).symm
  have hsplits : (P.map (algebraMap F E)).Splits :=
    hmp₀ ▸ Normal.splits (inferInstance : Normal F E) α₀
  have hsep : (minpoly F α₀).Separable := Algebra.IsSeparable.isSeparable F α₀
  rw [hmp₀] at hsep
  have hsepP : (P.map (algebraMap F E)).Separable := hsep.map
  rw [hfiber_eq, Multiset.toFinset_card_of_nodup (nodup_roots hsepP),
    splits_iff_card_roots.mp hsplits, natDegree_map]

private theorem sum_div_deg_monicPolyChar_eq_gaussSum {F : Type u} {E : Type v} {K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    [Field K] (χK : Fˣ →* Kˣ) (ψK : Multiplicative F →* Kˣ) :
    (∑ P ∈ (irredMonicLe F (Module.finrank F E)).filter
        (fun P : F[X] => P.natDegree ∣ Module.finrank F E),
      (P.natDegree : K) * (monicPolyChar χK ψK P) ^ (Module.finrank F E / P.natDegree)) =
    finGaussSum (liftFinMulChar F E χK) (liftFinAddChar F E ψK) := by
  set m := Module.finrank F E
  have hm : 1 ≤ m := Module.finrank_pos
  rw [finGaussSum_eq_sum_univ]
  let T := (irredMonicLe F m).filter (fun P : F[X] => P.natDegree ∣ m)
  have hmin_mem : ∀ α : E, minpoly F α ∈ T := fun α => by
    have hx := Algebra.IsIntegral.isIntegral (R := F) α
    obtain ⟨hd_dvd, _, _, _⟩ := norm_and_trace_of_minpoly_dvd (F := F) α
    exact Finset.mem_filter.mpr ⟨mem_irredMonicLe_iff.mpr ⟨minpoly.monic hx,
      Nat.le_of_dvd (by omega) hd_dvd, minpoly.irreducible hx⟩, hd_dvd⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun α : E => minpoly F α)
    (fun α _ => hmin_mem α)]
  refine Finset.sum_congr rfl fun P hP => ?_
  rcases Finset.mem_filter.mp hP with ⟨hPS, hd_dvd⟩
  rcases mem_irredMonicLe_iff.mp hPS with ⟨hmonP, _, hirrP⟩
  have hval_fiber : ∀ α ∈ Finset.univ.filter (fun α : E => minpoly F α = P),
      evalFinMulChar (liftFinMulChar F E χK) α * evalFinAddChar (liftFinAddChar F E ψK) α =
        (monicPolyChar χK ψK P) ^ (m / P.natDegree) := fun α hα => by
    have hmp : minpoly F α = P := (Finset.mem_filter.mp hα).right
    obtain ⟨_, hd_pos, hnorm_α, htrace_α⟩ := norm_and_trace_of_minpoly_dvd (F := F) α
    simp only [hmp] at hnorm_α htrace_α hd_pos
    unfold monicPolyChar; rw [mul_pow]; congr 1
    · have hmul_norm : evalFinMulChar (liftFinMulChar F E χK) α =
          evalFinMulChar χK (Algebra.norm F α) := by
        by_cases hα0 : α = 0
        · subst hα0; rw [Algebra.norm_zero, evalFinMulChar_zero, evalFinMulChar_zero]
        · let u : Eˣ := Units.mk0 α hα0
          change evalFinMulChar (liftFinMulChar F E χK) u.val =
            evalFinMulChar χK (Units.map (Algebra.norm F : E →* F) u).val
          rw [evalFinMulChar_units, evalFinMulChar_units]; rfl
      rw [hmul_norm, hnorm_α]
      have hs_pos : 1 ≤ m / P.natDegree := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have hpow_eval : ∀ (x : F) (t : ℕ), 1 ≤ t →
          evalFinMulChar χK (x ^ t) = (evalFinMulChar χK x) ^ t := fun x t ht => by
        induction t with
        | zero => omega
        | succ t iht =>
          rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
          · rw [zero_add, pow_one, pow_one]
          · rw [pow_succ, pow_succ, evalFinMulChar_mul, iht ht_pos]
      exact hpow_eval _ _ hs_pos
    · unfold evalFinAddChar liftFinAddChar
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [htrace_α, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  rw [Finset.sum_congr rfl hval_fiber, Finset.sum_const, minpoly_fiber_card hmonP hirrP hd_dvd,
    nsmul_eq_mul]

private theorem bigProd_coeff_mod_one {F : Type u} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] {χK : Fˣ →* Kˣ} (hχK : χK ≠ 1) (ψK : Multiplicative F →* Kˣ)
    {m : ℕ} (hm : 1 ≤ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    let invFactor : K[X] :=
      ∏ P ∈ irredMonicLe F m, (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree)
    let bigProd : K[X] :=
      ∏ j : Fin m, aeval (C (ζ ^ j.val) * X) ((1 + C (finGaussSum χK ψK) * X) * invFactor)
    (∀ k ≤ m, bigProd.coeff k = (1 : K[X]).coeff k) ∧
      bigProd = (1 - C ((-finGaussSum χK ψK) ^ m) * X ^ m) *
        ∏ P ∈ irredMonicLe F m, (1 - C ((monicPolyChar χK ψK P) ^ (m / Nat.gcd P.natDegree m)) *
          X ^ (P.natDegree * (m / Nat.gcd P.natDegree m))) ^ Nat.gcd P.natDegree m := by
  intro invFactor bigProd
  have hprod_mod_one := euler_prod_inv_mod_one hχK ψK m
  have hscale : ∀ (j : Fin m) (k : ℕ) (Q : K[X]),
      (aeval (C (ζ ^ j.val) * X) Q).coeff k = Q.coeff k * (ζ ^ j.val) ^ k := fun j k Q => by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, coeff_add, coeff_add, ihp, ihq, add_mul]
    | monomial r c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
      change (C c * (C (ζ ^ j.val) * X) ^ r).coeff k = (C c * X ^ r).coeff k * (ζ ^ j.val) ^ k
      rw [mul_pow, ← map_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
        coeff_C_mul, coeff_X_pow]
      by_cases hrk : k = r
      · subst hrk; simp only [↓reduceIte, mul_one]
      · simp only [hrk, ↓reduceIte, mul_zero, zero_mul]
  have hsub_one : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∀ k ≤ m,
      (aeval (C (ζ ^ j.val) * X) ((1 + C (finGaussSum χK ψK) * X) * invFactor)).coeff k =
        (1 : K[X]).coeff k := fun j _ k hk => by
    rw [hscale, hprod_mod_one k hk, coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, pow_zero, mul_one]
    · simp only [hk0, ↓reduceIte, zero_mul]
  refine ⟨by simpa only [Finset.prod_const_one] using
      poly_eq_mod_X_pow_succ_prod Finset.univ _ (fun _ => (1 : K[X])) hsub_one, ?_⟩
  have h1 : ∀ j : Fin m,
      aeval (C (ζ ^ j.val) * X) ((1 + C (finGaussSum χK ψK) * X) * invFactor) =
        (1 - C (ζ ^ j.val) * (C (-finGaussSum χK ψK) * X)) *
          ∏ P ∈ irredMonicLe F m, (1 - C (monicPolyChar χK ψK P * (ζ ^ j.val) ^ P.natDegree) *
            X ^ P.natDegree) := fun j => by
    rw [map_mul, map_add, map_one, map_mul, aeval_C, aeval_X]
    congr 1
    · change 1 + C (finGaussSum χK ψK) * (C (ζ ^ j.val) * X) = _; rw [map_neg]; ring
    · unfold invFactor; rw [map_prod]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [map_sub, map_one, map_mul, aeval_C, map_pow, aeval_X]
      change 1 - C (monicPolyChar χK ψK P) * (C (ζ ^ j.val) * X) ^ P.natDegree = _
      rw [mul_pow, ← map_pow, ← mul_assoc, ← C_mul]
  unfold bigProd; simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  · rw [prod_one_sub_zeta_pow_mul hζ hm (C (-finGaussSum χK ψK) * X), mul_pow, ← map_pow]
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun P _ => prod_one_sub_zeta_pow_stride hζ hm _

end HasseDavenportPolyHelpers

/-! ### Davenport–Hasse Gauss-sum and Jacobi-sum lifting theorems -/

/-- **H. Davenport & H. Hasse's Gauss-Sum Lifting Relation (1934):** for every finite field `F`
(prime or non-prime, odd or even characteristic), every finite extension `E / F` of degree
`m = Module.finrank F E ≥ 1`, every characteristic-`0` field `L`, every nontrivial `χ`, and every
additive character `ψ`, `-G_E(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-G_F(χ, ψ)) ^ m`. -/
theorem hasse_davenport_gaussSum (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    [Field L] [CharZero L]
    {χ : Fˣ →* Lˣ} (hχ : χ ≠ 1) (ψ : Multiplicative F →* Lˣ) :
    -finGaussSum (liftFinMulChar F E χ) (liftFinAddChar F E ψ) =
      (-finGaussSum χ ψ) ^ Module.finrank F E := by
  open Polynomial in
  let K := AlgebraicClosure L
  let φ : L →+* K := algebraMap L K
  let χK : Fˣ →* Kˣ := mapMulChar φ χ
  let ψK : Multiplicative F →* Kˣ := (Units.map φ.toMonoidHom).comp ψ
  have hχK : χK ≠ 1 := mapMulChar_ne_one φ χ hχ
  have hmap_G_F : φ (finGaussSum χ ψ) = finGaussSum χK ψK := by
    unfold finGaussSum; rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_mul]; rfl
  have hmap_G_E : φ (finGaussSum (liftFinMulChar F E χ) (liftFinAddChar F E ψ)) =
      finGaussSum (liftFinMulChar F E χK) (liftFinAddChar F E ψK) := by
    unfold finGaussSum; rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_mul]; rfl
  apply φ.injective
  rw [map_neg, map_pow, map_neg, hmap_G_F, hmap_G_E]
  set m := Module.finrank F E
  have hm : 1 ≤ m := Module.finrank_pos
  obtain ⟨ζ, hζ⟩ := exists_primRoot_of_isAlgClosed (L := K) hm (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨hbig_one, hbig_split⟩ := bigProd_coeff_mod_one hχK ψK hm hζ
  have hSF_mod := euler_stride_prod_mod χK ψK hm
  have hsum_GE := sum_div_deg_monicPolyChar_eq_gaussSum (E := E) χK ψK
  have hm_coeff : (∏ j : Fin m, aeval (C (ζ ^ j.val) * X) ((1 + C (finGaussSum χK ψK) * X) *
      ∏ P ∈ irredMonicLe F m, (1 - C (monicPolyChar χK ψK P) * X ^ P.natDegree))).coeff m =
      -(((-finGaussSum χK ψK) ^ m +
        finGaussSum (liftFinMulChar F E χK) (liftFinAddChar F E ψK))) := by
    rw [hbig_split, poly_eq_mod_X_pow_succ_mul (N := m) (fun _ _ => rfl) hSF_mod m (le_refl m),
      hsum_GE]
    set a₁ := (-finGaussSum χK ψK) ^ m
    set a₂ := finGaussSum (liftFinMulChar F E χK) (liftFinAddChar F E ψK)
    have hexp : ((1 : K[X]) - C a₁ * X ^ m) * ((1 : K[X]) - C a₂ * X ^ m) =
        ((1 : K[X]) - C (a₁ + a₂) * X ^ m) + C (a₁ * a₂) * X ^ (2 * m) := by
      rw [two_mul, pow_add, map_add, map_mul]; ring
    rw [hexp, coeff_add, coeff_sub, coeff_one, ite_eq_right (show m ≠ 0 by omega),
      coeff_C_mul, coeff_X_pow_self, mul_one, zero_sub,
      coeff_C_mul, coeff_X_pow, ite_eq_right (show m ≠ 2 * m by omega), mul_zero, add_zero]
  have hzero_sum := (hbig_one m (le_refl m)).symm.trans hm_coeff
  rw [coeff_one, ite_eq_right (show m ≠ 0 by omega)] at hzero_sum
  linear_combination -hzero_sum

private theorem prod_neg_finGaussSum_nondeg {F : Type*} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] {k : ℕ} (hk : 1 ≤ k)
    {χ : Fin k → (Fˣ →* Kˣ)} (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1)
    (ψ : Multiplicative F →* Kˣ) :
    ∏ i : Fin k, (-finGaussSum (χ i) ψ) =
      (-finGaussSum (∏ i : Fin k, χ i) ψ) * ((-1 : K) ^ (k - 1) * finJacobiSum χ) := by
  have hp : ∏ i : Fin k, (-finGaussSum (χ i) ψ) =
      (-1 : K) ^ k * ∏ i : Fin k, finGaussSum (χ i) ψ := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hsign_k : (-1 : K) ^ k = -((-1 : K) ^ (k - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_neg_one]
  rw [hp, prod_finGaussSum_eq_mul_finJacobiSum hk hnt hprod ψ, hsign_k]
  ring

/-- **Hasse–Davenport Lifted Jacobi-Sum Relation (Non-Degenerate `k`-Tuples):** for `1 ≤ k`,
each `χ i ≠ 1`, and `∏ χ i ≠ 1`,
`(-1) ^ (k - 1) * J_E(χ ∘ N_{E/F}) = ((-1) ^ (k - 1) * J_F(χ)) ^ (Module.finrank F E)`. -/
theorem hasse_davenport_jacobiSum_nondeg (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    [Field L] [CharZero L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    (-1 : L) ^ (k - 1) * finJacobiSum (fun i => liftFinMulChar F E (χ i)) =
      ((-1 : L) ^ (k - 1) * finJacobiSum χ) ^ Module.finrank F E := by
  let K := AlgebraicClosure L
  let φ : L →+* K := algebraMap L K
  let χK : Fin k → (Fˣ →* Kˣ) := fun i => mapMulChar φ (χ i)
  obtain ⟨hntK, hprodK⟩ := mapMulChar_tuple_nondeg φ hnt hprod
  obtain ⟨ψ, hψ⟩ := exists_finAddChar_ne_one F K
  set m := Module.finrank F E
  set ψE := liftFinAddChar F E ψ
  have hψE : ψE ≠ 1 := mt (liftFinAddChar_eq_one_iff F E ψ).mp hψ
  let χKE : Fin k → (Eˣ →* Kˣ) := fun i => liftFinMulChar F E (χK i)
  have hntKE : ∀ i : Fin k, χKE i ≠ 1 := fun i =>
    mt (liftFinMulChar_eq_one_iff F E (χK i)).mp (hntK i)
  have hprodKE_eq : ∏ i : Fin k, χKE i = liftFinMulChar F E (∏ i : Fin k, χK i) :=
    MonoidHom.ext fun u => by simp only [χKE, liftFinMulChar, MonoidHom.comp_apply,
      MonoidHom.finsetProd_apply]
  have hprodKE : ∏ i : Fin k, χKE i ≠ 1 := by
    rw [hprodKE_eq]; exact mt (liftFinMulChar_eq_one_iff F E _).mp hprodK
  have hidF := prod_neg_finGaussSum_nondeg hk hntK hprodK ψ
  have hidE := prod_neg_finGaussSum_nondeg hk hntKE hprodKE ψE
  have hhd_each : ∏ i : Fin k, (-finGaussSum (χKE i) ψE) =
      (∏ i : Fin k, (-finGaussSum (χK i) ψ)) ^ m := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hasse_davenport_gaussSum F E (hntK i) ψ
  have hhd_prod : -finGaussSum (∏ i : Fin k, χKE i) ψE =
      (-finGaussSum (∏ i : Fin k, χK i) ψ) ^ m := by
    rw [hprodKE_eq]; exact hasse_davenport_gaussSum F E hprodK ψ
  have hGE_ne0 : -finGaussSum (∏ i : Fin k, χKE i) ψE ≠ 0 := neg_ne_zero.mpr fun h0 => by
    have hnorm := finGaussSum_mul_inv hprodKE hψE
    rw [h0, zero_mul] at hnorm
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hnorm.symm
  have hK_res : (-1 : K) ^ (k - 1) * finJacobiSum χKE =
      ((-1 : K) ^ (k - 1) * finJacobiSum χK) ^ m :=
    mul_left_cancel₀ hGE_ne0 (by rw [← hidE, hhd_each, hidF, mul_pow, ← hhd_prod])
  apply φ.injective
  unfold finJacobiSum at hK_res ⊢
  rw [map_mul, map_pow, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one,
    map_finJacobiSumAt φ 1 χ, map_finJacobiSumAt φ 1 (fun i => liftFinMulChar F E (χ i))]
  have hcomm_lift : (fun i => mapMulChar φ (liftFinMulChar F E (χ i))) = χKE :=
    funext fun _ => MonoidHom.ext fun _ => rfl
  rwa [hcomm_lift]

/-- **Hasse–Davenport Lifted Jacobi-Sum Relation (Reduced `n`-Tuple of Homogeneous `(n+1)`-Tuple):**
for `1 ≤ n`, each `χ i ≠ 1`, and `∏ χ i = 1`,
`(-1) ^ (n - 1) * J_E((init χ) ∘ N_{E/F}) = ((-1) ^ (n - 1) * J_F(init χ)) ^ m`. -/
theorem hasse_davenport_jacobiSum_homog_init (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n) {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    (-1 : L) ^ (n - 1) * finJacobiSum (fun i => liftFinMulChar F E (Fin.init χ i)) =
      ((-1 : L) ^ (n - 1) * finJacobiSum (Fin.init χ)) ^ Module.finrank F E := by
  obtain ⟨hinit_nt, _, hinit_prod_ne⟩ := fin_init_mulChar_nondeg hnt hprod
  exact hasse_davenport_jacobiSum_nondeg F E hn hinit_nt hinit_prod_ne

/-- **Hasse–Davenport Lifted Jacobi-Sum Relation (Homogeneous `(n + 1)`-Tuples):** for `1 ≤ n`,
each `χ i ≠ 1`, and `∏ i : Fin (n + 1), χ i = 1`,
`(-1) ^ n * J_E(χ ∘ N_{E/F}) = ((-1) ^ n * J_F(χ)) ^ (Module.finrank F E)`. -/
theorem hasse_davenport_jacobiSum_homog (F : Type u) (E : Type v) {L : Type w}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n) {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    (-1 : L) ^ n * finJacobiSum (fun i => liftFinMulChar F E (χ i)) =
      ((-1 : L) ^ n * finJacobiSum χ) ^ Module.finrank F E := by
  have hsecond := hasse_davenport_jacobiSum_homog_init F E hn hnt hprod
  set m := Module.finrank F E
  have hrelF := finJacobiSum_eq_neg_mul_init hnt hprod
  let χE : Fin (n + 1) → (Eˣ →* Lˣ) := fun i => liftFinMulChar F E (χ i)
  have hntE : ∀ i : Fin (n + 1), χE i ≠ 1 := fun i =>
    mt (liftFinMulChar_eq_one_iff F E (χ i)).mp (hnt i)
  have hprodE : ∏ i : Fin (n + 1), χE i = 1 := MonoidHom.ext fun u => by
    simp only [χE, liftFinMulChar, MonoidHom.comp_apply, MonoidHom.finsetProd_apply,
      MonoidHom.one_apply]
    rw [← MonoidHom.finsetProd_apply, hprod, MonoidHom.one_apply]
  have hrelE := finJacobiSum_eq_neg_mul_init hntE hprodE
  have hnorm_neg1 : Units.map (Algebra.norm F : E →* F) (-1 : Eˣ) = (-1 : Fˣ) ^ m := by
    apply Units.ext
    have hval_l : (Units.map (Algebra.norm F : E →* F) (-1 : Eˣ)).val =
        Algebra.norm F (-1 : E) := rfl
    have hmap_m1 : (-1 : E) = algebraMap F E (-1 : F) := by rw [map_neg, map_one]
    rw [hval_l, hmap_m1, Algebra.norm_algebraMap, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  have hchi_neg1 : (χE (Fin.last n) (-1)).val = ((χ (Fin.last n) (-1)).val) ^ m := by
    simp only [χE, liftFinMulChar, MonoidHom.comp_apply, hnorm_neg1, map_pow,
      Units.val_pow_eq_pow_val]
  have hsign_n : (-1 : L) ^ n = -((-1 : L) ^ (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_neg_one]
  have hinit_eq : Fin.init χE = (fun i => liftFinMulChar F E (Fin.init χ i)) := rfl
  rw [hrelE, hrelF, hchi_neg1, hinit_eq, hsign_n]
  have hlhs_simp : -(-1 : L) ^ (n - 1) *
      (-((χ (Fin.last n) (-1)).val) ^ m *
        finJacobiSum (fun i => liftFinMulChar F E (Fin.init χ i))) =
      ((χ (Fin.last n) (-1)).val) ^ m *
        ((-1 : L) ^ (n - 1) * finJacobiSum (fun i => liftFinMulChar F E (Fin.init χ i))) := by
    ring
  have hrhs_simp : (-(-1 : L) ^ (n - 1) *
      (-(χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ))) ^ m =
      ((χ (Fin.last n) (-1)).val) ^ m *
        ((-1 : L) ^ (n - 1) * finJacobiSum (Fin.init χ)) ^ m := by
    rw [show -(-1 : L) ^ (n - 1) * (-(χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ)) =
      (χ (Fin.last n) (-1)).val * ((-1 : L) ^ (n - 1) * finJacobiSum (Fin.init χ)) from by ring,
      mul_pow]
  rw [hlhs_simp, hrhs_simp, hsecond]

end Cslib.NumberTheory.GaussJacobiAndWeil

end
