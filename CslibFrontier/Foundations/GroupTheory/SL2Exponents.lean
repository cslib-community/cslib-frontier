/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
import CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group-Theoretic Exponent and Isomorphism Facts for `SL₂(F)`, `PSL₂(F)`, and Central Extensions

Pure finite-group exponent, central-extension, and isomorphism results:

1. **Exact exponents of `SL₂(F)` and `PSL₂(F)` over odd finite fields** (`exponent_sl2_odd`,
   `exponent_psl2_odd`, `exponent_psl2_odd_eq_half`, `sl2_odd_two_exponent_drop`).
2. **Isomorphism `PSL₂(𝔽₅) ≃* A₅`** (`psl2_zmod5_mulEquiv_alternating5`).
3. **Central-extension exponent-drop families** (`dihedral_two_exponent_drop`,
   `prod_zmod_exponent_drop`, `exponent_sl2_eq_psl2_of_char_two`).

Intended downstream consumers include bounded-generation Barrington group-program upper bounds and
central-extension separations (`Computability.BranchingProgram.BoundedGenBarrington`).
-/

public section

namespace Cslib.GroupTheory.SL2Exponents

open scoped Matrix

/-! ### 1. Exact exponents of `SL₂(F)` and `PSL₂(F)` over odd finite fields -/

private theorem sl2_pow_order_dvd_odd {F : Type*} [Field F] [Fintype F]
    (hodd : ringChar F ≠ 2) (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    A ^ Nat.lcm (ringChar F) (Nat.lcm (Fintype.card F - 1) (Fintype.card F + 1)) = 1 := by
  let : DecidableEq F := Classical.decEq F
  set q := Fintype.card F
  set p := ringChar F
  set L := Nat.lcm p (Nat.lcm (q - 1) (q + 1))
  have : CharP F p := ringChar.charP F
  obtain ⟨n, hp, hq_pow⟩ := FiniteField.card F p
  have hq_pow' : q = p ^ (n : ℕ) := hq_pow
  have : Fact p.Prime := ⟨hp⟩
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  set M : Matrix (Fin 2) (Fin 2) F := A.val
  set t : F := M.trace
  set Δ : F := t ^ 2 - 4
  have hCH : M ^ 2 = t • M - 1 := by
    have hch := Matrix.aeval_self_charpoly M
    simp only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_mul] at hch
    rw [A.property, map_one, ← Algebra.smul_def] at hch
    exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp (by rw [← hch]; abel))
  have pow_eq_one_of_dvd : ∀ {m : ℕ}, m ∣ L → M ^ m = 1 → A ^ L = 1 := by
    intro m ⟨k, hk⟩ hMm
    apply Subtype.ext
    rw [hk, Matrix.SpecialLinearGroup.coe_pow, pow_mul, hMm, one_pow,
      Matrix.SpecialLinearGroup.coe_one]
  set J : Matrix (Fin 2) (Fin 2) F := (2 : F) • M - t • 1
  have hJ2 : J ^ 2 = Δ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    dsimp only [J, Δ]
    rw [sq, sub_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← sq M, hCH, smul_sub,
      show t * (2 : F) = 2 * t by ring, show (2 : F) * 2 = 4 by ring, ← sq t, sub_smul]
    module
  have hM_decomp : M = (t / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + (2⁻¹ : F) • J := by
    dsimp only [J]
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2ne, one_smul, div_eq_inv_mul,
      mul_comm (2⁻¹ : F) t]
    exact (add_sub_cancel ((t * 2⁻¹) • (1 : Matrix (Fin 2) (Fin 2) F)) M).symm
  have hcomm : Commute ((t / 2) • (1 : Matrix (Fin 2) (Fin 2) F)) ((2⁻¹ : F) • J) := by
    simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      mul_comm (t / 2)]
  by_cases hΔ0 : Δ = 0
  · have hJp : J ^ p = 0 := by
      rw [← Nat.add_sub_of_le hp.two_le, pow_add, hJ2, hΔ0, zero_smul, zero_mul]
    have hs2 : (t / 2) ^ 2 = 1 := by
      rw [div_pow, show (2 : F) ^ 2 = 4 by ring, sub_eq_zero.mp hΔ0,
        div_self (by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne)]
    have hMp : M ^ p = (t / 2) ^ p • (1 : Matrix (Fin 2) (Fin 2) F) := by
      conv_lhs => rw [hM_decomp, add_pow_char_of_commute p hcomm, smul_pow, smul_pow, one_pow, hJp,
        smul_zero, add_zero]
    have hM2p : M ^ (2 * p) = 1 := by
      rw [mul_comm, pow_mul, hMp, smul_pow, one_pow, ← pow_mul, mul_comm, pow_mul, hs2, one_pow,
        one_smul]
    have hcop2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
        hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have h2_dvd : 2 ∣ L :=
      dvd_trans ⟨(q - 1) / 2, by omega⟩
        (dvd_trans (Nat.dvd_lcm_left (q - 1) (q + 1)) (Nat.dvd_lcm_right p _))
    exact pow_eq_one_of_dvd (hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd (Nat.dvd_lcm_left p _)) hM2p
  · set m := q / 2
    have hJq : J ^ q = Δ ^ m • J := by
      rw [show q = 2 * m + 1 by omega, pow_succ, pow_mul, hJ2, smul_pow, one_pow,
        smul_mul_assoc, one_mul]
    have hMq_gen :
        M ^ q = (t / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + (2⁻¹ : F) • (Δ ^ m • J) := by
      conv_lhs => rw [hM_decomp, hq_pow', add_pow_char_pow_of_commute p (n : ℕ) hcomm, ← hq_pow',
        smul_pow, smul_pow, one_pow, FiniteField.pow_card, FiniteField.pow_card, hJq]
    rcases FiniteField.pow_dichotomy hodd hΔ0 with hΔ1 | hΔm1
    · have hAq : A ^ q = A := Subtype.ext <| by
        rw [Matrix.SpecialLinearGroup.coe_pow, hMq_gen, hΔ1, one_smul]
        exact hM_decomp.symm
      have hAq1 : A ^ (q - 1) = 1 := mul_right_cancel (b := A) <| by
        rw [← pow_succ, show q - 1 + 1 = q by omega, hAq, one_mul]
      exact pow_eq_one_of_dvd
        (dvd_trans (Nat.dvd_lcm_left (q - 1) (q + 1)) (Nat.dvd_lcm_right p _))
        (by rw [← Matrix.SpecialLinearGroup.coe_pow, hAq1, Matrix.SpecialLinearGroup.coe_one])
    · have hMq : M ^ q = t • 1 - M := by
        rw [hMq_gen, hΔm1, neg_one_smul]
        dsimp only [J]
        rw [div_eq_inv_mul, smul_neg, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2ne,
          one_smul, neg_sub]
        have hsum : (2⁻¹ * t) • (1 : Matrix (Fin 2) (Fin 2) F) +
            ((2⁻¹ * t) • (1 : Matrix (Fin 2) (Fin 2) F) - M) = (2 * 2⁻¹ * t) • 1 - M := by
          module
        rwa [mul_inv_cancel₀ h2ne, one_mul] at hsum
      exact pow_eq_one_of_dvd
        (dvd_trans (Nat.dvd_lcm_right (q - 1) (q + 1)) (Nat.dvd_lcm_right p _))
        (by rw [pow_succ, hMq, sub_mul, smul_mul_assoc, one_mul, ← sq, hCH, sub_sub_cancel])

private theorem exists_sl2_order_dvd_card_add_one {F : Type*} [Field F] [Fintype F]
    (hodd : ringChar F ≠ 2) :
    Fintype.card F + 1 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : DecidableEq F := Classical.decEq F
  set q := Fintype.card F
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hodd
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  let b := QuadraticAlgebra.basis d (0 : F)
  let : Fintype (QuadraticAlgebra F d 0) :=
    Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd d 0).symm
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (QuadraticAlgebra F d 0)ˣ)
  have hord_u : orderOf u = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units,
      Fintype.card_congr (QuadraticAlgebra.equivProd d 0), Fintype.card_prod, sq]
  let v : (QuadraticAlgebra F d 0)ˣ := u ^ (q - 1)
  have hdet_u : (Algebra.leftMulMatrix b u.val).det = u.val.norm := by
    have hlin : (Algebra.lmul F (QuadraticAlgebra F d 0) u.val :
        QuadraticAlgebra F d 0 →ₗ[F] QuadraticAlgebra F d 0) =
        DistribSMul.toLinearMap F (QuadraticAlgebra F d 0) u.val := rfl
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix b, hlin,
      QuadraticAlgebra.det_toLinearMap_eq_norm]
  have hdet_v : (Algebra.leftMulMatrix b v.val).det = 1 := by
    have hv_eq : v.val = u.val ^ (q - 1) := Units.val_pow_eq_pow_val u (q - 1)
    rw [hv_eq, map_pow, Matrix.det_pow, hdet_u]
    exact FiniteField.pow_card_sub_one_eq_one u.val.norm
      ((QuadraticAlgebra.norm_eq_zero_iff_eq_zero).not.mpr u.ne_zero)
  let B : Matrix.SpecialLinearGroup (Fin 2) F := ⟨Algebra.leftMulMatrix b v.val, hdet_v⟩
  set e := Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)
  have hve : v ^ e = 1 := Units.ext <| Algebra.leftMulMatrix_injective b <| by
    have h1 := congrArg Subtype.val (Monoid.pow_exponent_eq_one B)
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at h1
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one]
    exact h1
  have hdvd_mul : q ^ 2 - 1 ∣ (q - 1) * e :=
    hord_u ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hve)
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hfac : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [Nat.one_le_of_lt hq_gt1, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [← hfac] at hdvd_mul
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd_mul

/-- Exact exponent of `SL₂(F)` over any finite field `F` of odd characteristic:
`exp(SL₂(F)) = lcm(ringChar F, lcm(card F - 1, card F + 1))`. -/
theorem exponent_sl2_odd {F : Type*} [Field F] [Fintype F] (hodd : ringChar F ≠ 2) :
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) =
      Nat.lcm (ringChar F) (Nat.lcm (Fintype.card F - 1) (Fintype.card F + 1)) := by
  let : DecidableEq F := Classical.decEq F
  set q := Fintype.card F
  set p := ringChar F
  set e := Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)
  have : CharP F p := ringChar.charP F
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one (sl2_pow_order_dvd_odd hodd)
  · refine Nat.lcm_dvd ?_ (Nat.lcm_dvd ?_ (exists_sl2_order_dvd_card_add_one hodd))
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      let U := Matrix.SpecialLinearGroup.transvection h01 (1 : F)
      have hUpow : ∀ k : ℕ, U ^ k = Matrix.SpecialLinearGroup.transvection h01 (k : F) := by
        intro k; induction k with
        | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        | succ k ih =>
          rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add, Nat.cast_add,
            Nat.cast_one]
      have hUe := congrFun (congrFun (congrArg Subtype.val
        (hUpow e ▸ Monoid.pow_exponent_eq_one U)) 0) 1
      simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne h01, Matrix.single_apply_same,
        zero_add] at hUe
      exact (CharP.cast_eq_zero_iff F p e).mp hUe
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord_g : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      let D := Matrix.SpecialLinearGroup.diag2 (g : F) g.ne_zero
      have hDe := congrFun (congrFun (congrArg Subtype.val (Monoid.pow_exponent_eq_one D)) 0) 0
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.diag2_coe,
        Matrix.diagonal_pow, Matrix.SpecialLinearGroup.coe_one, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq] at hDe
      exact hord_g ▸ orderOf_dvd_of_pow_eq_one (Units.ext hDe)

/-- For every field `F` with `ringChar F ≠ 2`, `2 * exp(PSL₂(F)) = exp(SL₂(F))`. -/
theorem exponent_psl2_odd_eq_half {F : Type*} [Field F] (hodd : ringChar F ≠ 2) :
    2 * Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  have hpow_iff : ∀ (A : Matrix.SpecialLinearGroup (Fin 2) F) (k : ℕ),
      (π A) ^ k = 1 ↔ A ^ (2 * k) = 1 := fun A k => by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk',
      Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_neg_one,
      ← Cslib.RepresentationTheory.SL2CentralInvolution.eq_one_or_neg_one_of_sq_eq_one
        (Ring.two_ne_zero hodd), ← pow_mul, mul_comm k 2]
  have h2_dvd : 2 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
    have hord : orderOf (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 2 :=
      Cslib.RepresentationTheory.SL2CentralInvolution.orderOf_sl2_neg_one F (Ring.two_ne_zero hodd)
    have hd := Monoid.order_dvd_exponent (-1 : Matrix.SpecialLinearGroup (Fin 2) F)
    rwa [hord] at hd
  rcases h2_dvd with ⟨m, hm⟩
  have hpsl_dvd : Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∣ m := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective Z x
    exact (hpow_iff A m).mpr (hm ▸ Monoid.pow_exponent_eq_one A)
  have hsl_dvd :
      Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) ∣
        2 * Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun A => ?_
    exact (hpow_iff A _).mp (Monoid.pow_exponent_eq_one (π A))
  exact Nat.dvd_antisymm (hm ▸ Nat.mul_dvd_mul_left 2 hpsl_dvd) hsl_dvd

/-- Exact exponent of `PSL₂(F)` over any finite field `F` of odd characteristic:
`exp(PSL₂(F)) = lcm(ringChar F, lcm(card F - 1, card F + 1) / 2)`. -/
theorem exponent_psl2_odd {F : Type*} [Field F] [Fintype F] (hodd : ringChar F ≠ 2) :
    Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.lcm (ringChar F) (Nat.lcm (Fintype.card F - 1) (Fintype.card F + 1) / 2) := by
  set p := ringChar F
  set q := Fintype.card F
  have : CharP F p := ringChar.charP F
  obtain ⟨_, hp, _⟩ := FiniteField.card F p
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have h2_lcm : 2 ∣ Nat.lcm (q - 1) (q + 1) :=
    dvd_trans ⟨(q - 1) / 2, by omega⟩ (Nat.dvd_lcm_left (q - 1) (q + 1))
  rcases h2_lcm with ⟨m, hm⟩
  rw [hm, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  have hcop : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hlcm_half : 2 * Nat.lcm p m = Nat.lcm p (2 * m) := by
    by_cases hm0 : m = 0
    · exfalso
      have h1q : 1 < q := Fintype.one_lt_card
      have hlcm_ne : Nat.lcm (q - 1) (q + 1) ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
      rw [hm, hm0, mul_zero] at hlcm_ne
      exact hlcm_ne rfl
    · have hgcd : Nat.gcd p (2 * m) = Nat.gcd p m := hcop.symm.gcd_mul_left_cancel_right m
      apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left m hp.pos)
      calc
        2 * Nat.lcm p m * Nat.gcd p m = 2 * (Nat.lcm p m * Nat.gcd p m) := by ring
        _ = p * (2 * m) := by rw [Nat.lcm_mul_gcd]; ring
        _ = Nat.lcm p (2 * m) * Nat.gcd p (2 * m) := (Nat.lcm_mul_gcd p (2 * m)).symm
        _ = Nat.lcm p (2 * m) * Nat.gcd p m := by rw [hgcd]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [exponent_psl2_odd_eq_half hodd, exponent_sl2_odd hodd, hm, hlcm_half]

/-- For every odd finite field `F`, the `2`-adic valuation of `exp(SL₂(F))` is at least `2`
and strictly drops by `1` in `PSL₂(F)`. -/
theorem sl2_odd_two_exponent_drop {F : Type*} [Field F] [Finite F] (hodd : ringChar F ≠ 2) :
    let a := padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F))
    let b := padicValNat 2 (Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))
    2 ≤ a ∧ b + 1 = a := by
  let : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have h4_dvd : 2 ^ 2 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [exponent_sl2_odd hodd]
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with hm1 | hm3
    · exact dvd_trans ⟨q / 4, by omega⟩
        (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
    · exact dvd_trans ⟨q / 4 + 1, by omega⟩
        (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
  have ha2 : 2 ≤ padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)) := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide)
      Monoid.exponent_ne_zero_of_finite]
    exact h4_dvd
  have hdrop :
      padicValNat 2 (Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) + 1 =
        padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)) := by
    rw [← exponent_psl2_odd_eq_half hodd, Nat.padicValNat_def, Nat.padicValNat_def,
      multiplicity_base_mul (by decide : 1 < 2) Monoid.exponent_ne_zero_of_finite]
  exact ⟨ha2, hdrop⟩

/-! ### 2. Elementary isomorphism `PSL₂(ZMod 5) ≃* alternatingGroup (Fin 5)` -/

private lemma simple_card60_index5_mulEquiv_a5 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hcardG : Nat.card G = 60) {N : Subgroup G} (hN_ind : N.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hN_ne_top : N ≠ ⊤ := fun htop => by
    have := Subgroup.index_eq_one.mpr htop; omega
  let φ : G →* Equiv.Perm (G ⧸ N) := MulAction.toPermHom G (G ⧸ N)
  have hker_le : φ.ker ≤ N := fun g hg => by
    have hfix : g • ((1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) :=
      Equiv.Perm.ext_iff.mp hg ((1 : G) : G ⧸ N)
    change ((g * 1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) at hfix
    rwa [mul_one, QuotientGroup.mk_eq_one_iff] at hfix
  have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp <|
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop =>
      hN_ne_top (top_unique (htop ▸ hker_le))
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)
  have hcardQ : Fintype.card (G ⧸ N) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN_ind]
  let sgnφ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hsgn_top : sgnφ.ker = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal sgnφ.ker).resolve_left fun hbot => by
      have hle := Nat.card_le_card_of_injective sgnφ ((MonoidHom.ker_eq_bot_iff sgnφ).mp hbot)
      have h2 : Fintype.card ℤˣ = 2 := by decide
      rw [hcardG, Nat.card_eq_fintype_card, h2] at hle; omega
  let φA : G →* alternatingGroup (G ⧸ N) :=
    φ.codRestrict (alternatingGroup (G ⧸ N)) fun g => by
      rw [Equiv.Perm.mem_alternatingGroup]
      exact (MonoidHom.mem_ker (f := sgnφ)).mp (hsgn_top.symm ▸ Subgroup.mem_top g)
  let eQ : (G ⧸ N) ≃ Fin 5 := Fintype.equivFinOfCardEq hcardQ
  let ψ : G →* alternatingGroup (Fin 5) := (Equiv.altCongrHom eQ).toMonoidHom.comp φA
  have hψ_inj : Function.Injective ψ :=
    (Equiv.altCongrHom eQ).injective.comp fun _ _ h => hφ_inj (congrArg Subtype.val h)
  let : Fintype G := Fintype.ofFinite G
  have hcard_eq : Fintype.card G = Fintype.card (alternatingGroup (Fin 5)) := by
    rw [← Nat.card_eq_fintype_card, hcardG, card_alternatingGroup]; decide
  exact ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr
    ⟨hψ_inj, hcard_eq⟩)⟩

private lemma exists_klein4_closure_card {G : Type*} [Group G] {s d : G}
    (hss : s * s = 1) (hdd : d * d = 1) (hds : d * s = s * d)
    (hs_ne : s ≠ 1) (hd_ne : d ≠ 1) (hsd_ne : s * d ≠ 1) :
    Nat.card (Subgroup.closure ({s, d} : Set G)) = 4 := by
  have hsd_mul_s : s * d * s = d := by rw [mul_assoc, hds, ← mul_assoc, hss, one_mul]
  have hs_mul_sd : s * (s * d) = d := by rw [← mul_assoc, hss, one_mul]
  have hsd_mul_d : s * d * d = s := by rw [mul_assoc, hdd, mul_one]
  have hd_mul_sd : d * (s * d) = s := by rw [← mul_assoc, hds, mul_assoc, hdd, mul_one]
  have hsd_sq : s * d * (s * d) = 1 := by rw [← mul_assoc, hsd_mul_s, hdd]
  let H₀ : Subgroup G :=
    { carrier := {x | x = 1 ∨ x = s ∨ x = d ∨ x = s * d}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, mul_one, one_mul, hss, hdd, hds, hs_mul_sd, hd_mul_sd,
            hsd_mul_s, hsd_mul_d, hsd_sq, true_or, or_true]
      inv_mem' := by
        rintro _ (rfl | rfl | rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hss))
        · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hdd)))
        · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right hsd_sq))) }
  have hcl : Subgroup.closure ({s, d} : Set G) = H₀ := by
    refine le_antisymm ((Subgroup.closure_le H₀).mpr ?_) ?_
    · rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro x hx
      rcases hx with rfl | rfl | rfl | hsd
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
      · rw [hsd]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl))
  have hsd_ne_s : s * d ≠ s := fun h => hd_ne (mul_left_cancel (h.trans (mul_one s).symm))
  have hsd_ne_d : s * d ≠ d := fun h => hs_ne (mul_right_cancel (h.trans (one_mul d).symm))
  have hs_ne_d : s ≠ d := fun h => hsd_ne (by rw [h, hdd])
  let : DecidableEq G := Classical.decEq G
  let eH : Fin 4 ≃ Subgroup.closure ({s, d} : Set G) :=
    { toFun := fun
        | 0 => ⟨1, Subgroup.one_mem _⟩
        | 1 => ⟨s, Subgroup.subset_closure (Or.inl rfl)⟩
        | 2 => ⟨d, Subgroup.subset_closure (Or.inr rfl)⟩
        | 3 => ⟨s * d, Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
            (Subgroup.subset_closure (Or.inr rfl))⟩
      invFun := fun x =>
        if x.val = 1 then 0 else if x.val = s then 1 else if x.val = d then 2 else 3
      left_inv := fun i => by
        fin_cases i <;> simp [hs_ne, hd_ne, hs_ne_d.symm, hsd_ne, hsd_ne_s, hsd_ne_d]
      right_inv := fun x => by
        have hx : x.val = 1 ∨ x.val = s ∨ x.val = d ∨ x.val = s * d :=
          (SetLike.ext_iff.mp hcl x.val).mp x.property
        rcases hx with h | h | h | h <;>
          exact Subtype.ext (by simp [h, hs_ne, hd_ne, hs_ne_d.symm, hsd_ne, hsd_ne_s, hsd_ne_d]) }
  rw [← Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma mem_normalizer_of_conj_closure_le {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {c : G} (hc_map : H.map (MulAut.conj c).toMonoidHom ≤ H) :
    c ∈ Subgroup.normalizer (H : Set G) := by
  have hcard_map : Nat.card (H.map (MulAut.conj c).toMonoidHom) = Nat.card H :=
    (Nat.card_congr
      (Subgroup.equivMapOfInjective H (MulAut.conj c).toMonoidHom
        (MulAut.conj c).injective).toEquiv).symm
  have hfin : H.map (MulAut.conj c).toMonoidHom = H :=
    Subgroup.eq_of_le_of_card_ge hc_map hcard_map.ge
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact hfin ▸ ⟨h, hh, rfl⟩
  · intro hcm
    obtain ⟨y, hy, hyc⟩ := hfin.symm ▸ hcm
    exact (MulAut.conj c).injective hyc ▸ hy

private lemma zmod5_ne_facts :
    (0 : ZMod 5) ≠ 1 ∧ (0 : ZMod 5) ≠ -1 ∧
    (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 ∧
    (-3 : ZMod 5) ≠ 0 ∧ (1 : ZMod 5) ≠ 0 := by decide

private lemma psl2_zmod5_klein4_witness :
    ∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)),
      Nat.card H = 4 ∧
      ∃ c ∈ Subgroup.normalizer (H : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5))),
        orderOf c = 3 := by
  let SL5 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)
  let mkSL : ∀ a b c d : ZMod 5, a * d - b * c = 1 → SL5 :=
    fun a b c d h => ⟨!![a, b; c, d], by rwa [Matrix.det_fin_two_of]⟩
  have sl5_eq : ∀ {A B : SL5},
      A.val 0 0 = B.val 0 0 → A.val 0 1 = B.val 0 1 →
      A.val 1 0 = B.val 1 0 → A.val 1 1 = B.val 1 1 → A = B := fun {A B} h00 h01 h10 h11 => by
    apply Subtype.ext
    rw [Matrix.eta_fin_two A.val, Matrix.eta_fin_two B.val, h00, h01, h10, h11]
  let S : SL5 := mkSL 0 (-1) 1 0 (by decide)
  let D : SL5 := mkSL 2 0 0 3 (by decide)
  let C : SL5 := mkSL 1 1 2 3 (by decide)
  have hSS : S * S = -1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hDD : D * D = -1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hDS : D * S = -(S * D) := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hCD : C * D = (-S) * C := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hCS : C * S = (-(S * D)) * C := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hC3 : C ^ 3 = 1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)
  let Z := Subgroup.center SL5
  let π : SL5 →* G := QuotientGroup.mk' Z
  have hm1 : π (-1 : SL5) = 1 :=
    (MonoidHom.mem_ker (f := π)).mp
      (QuotientGroup.ker_mk' Z ▸
        (Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_neg_one
          (ZMod 5) (-1)).mpr (Or.inr rfl))
  have hπ_neg : ∀ A : SL5, π (-A) = π A := fun A => by
    rw [show (-A : SL5) = (-1 : SL5) * A by rw [neg_mul, one_mul], map_mul, hm1, one_mul]
  have hmk_ne : ∀ {A : SL5},
      (A.val 0 0 ≠ 1 ∨ A.val 0 1 ≠ 0) ∧ (A.val 0 0 ≠ -1 ∨ A.val 0 1 ≠ 0) → π A ≠ 1 := by
    intro A ⟨h1, hm⟩ hpi
    have hZ : A ∈ Z := QuotientGroup.ker_mk' Z ▸ (MonoidHom.mem_ker (f := π)).mp hpi
    rcases (Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_neg_one
      (ZMod 5) A).mp hZ with rfl | rfl
    · exact h1.elim (fun h => h rfl) (fun h => h rfl)
    · exact hm.elim
        (fun h => h (by simp only [Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq]))
        (fun h => h (by simp only [Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_ne
            (by decide : (0 : Fin 2) ≠ 1), neg_zero]))
  let s := π S; let d := π D; let c := π C
  have hss : s * s = 1 := by rw [← map_mul, hSS, hm1]
  have hdd : d * d = 1 := by rw [← map_mul, hDD, hm1]
  have hds : d * s = s * d := by rw [← map_mul, hDS, hπ_neg, map_mul]
  let H : Subgroup G := Subgroup.closure ({s, d} : Set G)
  obtain ⟨h01, h0m1, h21, h2m1, hm30, h10⟩ := zmod5_ne_facts
  have hS_ne : s ≠ 1 := hmk_ne ⟨Or.inl (by change (0 : ZMod 5) ≠ 1; exact h01),
    Or.inl (by change (0 : ZMod 5) ≠ -1; exact h0m1)⟩
  have hD_ne : d ≠ 1 := hmk_ne ⟨Or.inl (by change (2 : ZMod 5) ≠ 1; exact h21),
    Or.inl (by change (2 : ZMod 5) ≠ -1; exact h2m1)⟩
  have hSD_ne : s * d ≠ 1 :=
    map_mul π S D ▸ hmk_ne ⟨Or.inr (by change (-3 : ZMod 5) ≠ 0; exact hm30),
      Or.inr (by change (-3 : ZMod 5) ≠ 0; exact hm30)⟩
  have hcardH : Nat.card H = 4 := exists_klein4_closure_card hss hdd hds hS_ne hD_ne hSD_ne
  have hc_mem_N : c ∈ Subgroup.normalizer (H : Set G) := by
    refine mem_normalizer_of_conj_closure_le
      (Subgroup.map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr ?_))
    rintro x (rfl | rfl)
    · have hconj_s : c * s * c⁻¹ = s * d := by
        rw [mul_inv_eq_iff_eq_mul, ← map_mul, hCS, map_mul, hπ_neg, map_mul]
      change c * s * c⁻¹ ∈ H; rw [hconj_s]
      exact H.mul_mem (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
    · have hconj_d : c * d * c⁻¹ = s := by
        rw [mul_inv_eq_iff_eq_mul, ← map_mul, hCD, map_mul, hπ_neg]
      change c * d * c⁻¹ ∈ H; rw [hconj_d]
      exact Subgroup.subset_closure (Or.inl rfl)
  have hC_ne : c ≠ 1 := hmk_ne ⟨Or.inr (by change (1 : ZMod 5) ≠ 0; exact h10),
    Or.inr (by change (1 : ZMod 5) ≠ 0; exact h10)⟩
  have hord_c : orderOf c = 3 :=
    orderOf_eq_prime (by rw [← map_pow, hC3, map_one]) hC_ne
  exact ⟨H, hcardH, c, hc_mem_N, hord_c⟩

/-- `PSL₂(𝔽₅)` is isomorphic to the alternating group `A₅`. -/
theorem psl2_zmod5_mulEquiv_alternating5 :
    Nonempty
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃* alternatingGroup (Fin 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)
  have hcardG : Nat.card G = 60 := by
    have hchar5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have hc := (Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2 (ZMod 5)).right
    simp only [hchar5, ↓reduceIte, ZMod.card] at hc; exact hc
  have : IsSimpleGroup G :=
    (Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy (ZMod 5)).left.mpr
      (by simp only [ZMod.card]; decide)
  obtain ⟨H, hcardH, c, hc_mem_N, hord_c⟩ := psl2_zmod5_klein4_witness
  have h4_dvd_N : 4 ∣ Nat.card (Subgroup.normalizer (H : Set G)) :=
    hcardH ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have h3_dvd_N : 3 ∣ Nat.card (Subgroup.normalizer (H : Set G)) := by
    rw [← hord_c, ← Subgroup.orderOf_mk c hc_mem_N]
    exact orderOf_dvd_natCard (⟨c, hc_mem_N⟩ : Subgroup.normalizer (H : Set G))
  have h12_dvd_N : 12 ∣ Nat.card (Subgroup.normalizer (H : Set G)) :=
    (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4_dvd_N h3_dvd_N
  have hN_ne_top : Subgroup.normalizer (H : Set G) ≠ ⊤ := fun htop => by
    have : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | hHtop
    · rw [hbot, Subgroup.card_bot] at hcardH; omega
    · rw [hHtop, Subgroup.card_top, hcardG] at hcardH; omega
  have hN_ind : (Subgroup.normalizer (H : Set G)).index = 5 := by
    have hmul := Subgroup.card_mul_index (Subgroup.normalizer (H : Set G))
    rw [hcardG] at hmul; rcases h12_dvd_N with ⟨k, hk⟩; rw [hk] at hmul
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨k, by linarith⟩).resolve_left
      (mt Subgroup.index_eq_one.mp hN_ne_top)
  exact simple_card60_index5_mulEquiv_a5 hcardG hN_ind

/-! ### 3. Concrete central-extension exponent-drop families -/

/-- For every `k ≥ 3`, the dihedral group `D_{2 ^ (k - 1)}` has `2`-adic exponent valuation `k - 1`
(with `2 ^ (k - 1) ≥ 4`), which strictly drops in the central quotient `D_{2 ^ (k - 1)} ⧸ Z`. -/
theorem dihedral_two_exponent_drop {k : ℕ} (hk : 3 ≤ k) :
    let G := DihedralGroup (2 ^ (k - 1))
    let Z := Subgroup.center G
    padicValNat 2 (Monoid.exponent G) = k - 1 ∧
      4 ≤ 2 ^ (k - 1) ∧
      padicValNat 2 (Monoid.exponent (G ⧸ Z)) < k - 1 := by
  set G := DihedralGroup (2 ^ (k - 1))
  set Z := Subgroup.center G
  have h4 : 4 ≤ 2 ^ (k - 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have : NeZero (2 ^ (k - 1)) := ⟨by omega⟩
  have hvalG : padicValNat 2 (Monoid.exponent G) = k - 1 := by
    have hexpG : Monoid.exponent G = 2 ^ (k - 1) := by
      rw [DihedralGroup.exponent]
      change Nat.lcm (2 ^ (k - 1)) 2 = 2 ^ (k - 1)
      exact Nat.lcm_eq_left (dvd_pow_self 2 (show k - 1 ≠ 0 by omega))
    rw [hexpG, Nat.padicValNat_def, multiplicity_base_pow (by decide : 1 < 2)]
  have hZ_eq : Z = Subgroup.zpowers (DihedralGroup.r (2 ^ (k - 2) : ℕ)) := by
    have hstep : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have hdiv : 2 ^ (k - 1) / 2 = 2 ^ (k - 2) := by
      rw [hstep, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [← hdiv]
    exact DihedralGroup.center_eq_closure_of_even_ne_two
      ⟨2 ^ (k - 2), by rw [← two_mul, ← hstep]⟩ (by omega)
  have hdvdQ : Monoid.exponent (G ⧸ Z) ∣ 2 ^ (k - 2) := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z x
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    cases g with
    | r i =>
        rw [hZ_eq, DihedralGroup.r_pow]
        refine ⟨(i.val : ℤ), ?_⟩
        dsimp only; rw [DihedralGroup.r_zpow, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    | sr i =>
        rcases dvd_pow_self 2 (show k - 2 ≠ 0 by omega) with ⟨m, hm⟩
        rw [hm, pow_mul, sq, DihedralGroup.sr_mul_self, one_pow]; exact Z.one_mem
  have hle : padicValNat 2 (Monoid.exponent (G ⧸ Z)) ≤ k - 2 := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (dvd_trans (pow_multiplicity_dvd 2 _) hdvdQ)
  exact ⟨hvalG, h4, lt_of_le_of_lt hle (by omega)⟩

/-- For any prime `p`, exponent `a`, and finite group `H` with
`padicValNat p (Monoid.exponent H) < a`, the direct product
`G := Multiplicative (ZMod (p ^ a)) × H` with central subgroup `Z := ⊤ × ⊥` has `p`-adic exponent
valuation `a` in `G` and `padicValNat p (Monoid.exponent (G ⧸ Z)) < a`. -/
theorem prod_zmod_exponent_drop {p a : ℕ} {H : Type*} [Group H] [Finite H]
    (hp : p.Prime) (hH : padicValNat p (Monoid.exponent H) < a) :
    let G := Multiplicative (ZMod (p ^ a)) × H
    let Z : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod (p ^ a)))).prod ⊥
    Z ≤ Subgroup.center G ∧
      padicValNat p (Monoid.exponent G) = a ∧
      padicValNat p (Monoid.exponent (G ⧸ Z)) < a := by
  set G := Multiplicative (ZMod (p ^ a)) × H
  set Z : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod (p ^ a)))).prod ⊥
  have hZ_center : Z ≤ Subgroup.center G := by
    rintro ⟨x, y⟩ hxy
    have hy : y = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hxy).right
    rw [Subgroup.mem_center_iff]
    rintro ⟨u, v⟩
    exact Prod.ext (mul_comm u x) (by change v * y = y * v; rw [hy, mul_one, one_mul])
  have hp_pow_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have : NeZero (p ^ a) := ⟨hp_pow_ne⟩
  have hexpZ : Monoid.exponent (Multiplicative (ZMod (p ^ a))) = p ^ a := by
    rw [Monoid.exponent_multiplicative, ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]
  have hvalG : padicValNat p (Monoid.exponent G) = a := by
    have hprod : Monoid.exponent G = Nat.lcm (p ^ a) (Monoid.exponent H) := by
      rw [Monoid.exponent_prod, hexpZ]; rfl
    rw [hprod, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      Nat.factorization_lcm hp_pow_ne Monoid.exponent_ne_zero_of_finite, Finsupp.sup_apply,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      multiplicity_base_pow hp.one_lt, ← Nat.padicValNat_def]
    exact max_eq_left (Nat.le_of_lt hH)
  have hZ_ker : Z = (MonoidHom.snd (Multiplicative (ZMod (p ^ a))) H).ker :=
    MonoidHom.ker_snd.symm
  have hquot_exp : Monoid.exponent (G ⧸ Z) = Monoid.exponent H := by
    let e := QuotientGroup.quotientKerEquivOfRightInverse
      (MonoidHom.snd (Multiplicative (ZMod (p ^ a))) H) (fun h => (1, h)) (fun _ => rfl)
    have hcongr : (G ⧸ Z) ≃* H := (QuotientGroup.quotientMulEquivOfEq hZ_ker).trans e
    exact Monoid.exponent_eq_of_mulEquiv hcongr
  exact ⟨hZ_center, hvalG, hquot_exp.symm ▸ hH⟩

/-- Over any finite field of characteristic `2`, `Z(SL₂(F)) = ⊥`, so `SL₂(F)` and `PSL₂(F)` have
identical group exponents. -/
theorem exponent_sl2_eq_psl2_of_char_two {F : Type*} [Field F] [Finite F]
    (hc2 : ringChar F = 2) :
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) =
      Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  have : Fintype F := Fintype.ofFinite F
  let SL := Matrix.SpecialLinearGroup (Fin 2) F
  let PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
  have hcard := (Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2 F).left
  simp only [hc2, ↓reduceIte] at hcard
  have hZ_bot : Subgroup.center SL = ⊥ := Subgroup.card_eq_one.mp hcard
  let e : SL ≃* PSL :=
    ((QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hZ_bot.symm))
  exact Monoid.exponent_eq_of_mulEquiv e

end Cslib.GroupTheory.SL2Exponents
