/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group-Theoretic Exponent and Isomorphism Facts for `SL₂(F)`, `PSL₂(F)`, and Central Extensions

Elementary finite-group exponent, central-extension, and isomorphism facts for
`BoundedGenBarrington`:

1. **Center and unique involution in `SL₂(F)`** (`sl2_center_eq_pair`, `sl2_sq_eq_one_iff`).
2. **Exact exponents of `SL₂(F)` and `PSL₂(F)` over odd finite fields** (`exponent_sl2_odd`,
   `exponent_psl2_odd`, `exponent_psl2_odd_eq_half`, `sl2_odd_two_exponent_drop`).
3. **Isomorphism `PSL₂(𝔽₅) ≃* A₅`** (`psl2_zmod5_mulEquiv_alternating5`).
4. **Central-extension exponent-drop families** (`dihedral_two_exponent_drop`,
   `prod_zmod_exponent_drop`).
-/

public section

namespace Cslib.BranchingPrograms.BoundedGenBarrington

open scoped Matrix

/-! ### 1. Center and unique involution in `SL₂(F)` -/

private theorem fin2_mat_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hodd : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa only [Nat.cast_ofNat] using h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
  · exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [hz, zero_dvd_iff] at hdvd; omega

private theorem sl2_cayley_hamilton {F : Type*} [CommRing F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    A.val ^ 2 = (A.val 0 0 + A.val 1 1) • A.val - 1 := by
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  apply fin2_mat_ext <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private theorem negOneSL_eq_neg_one (F : Type*) [CommRing F] :
    Cslib.RepresentationTheory.SL2CentralInvolution.negOneSL F = -1 := by
  apply Subtype.ext
  rw [Cslib.RepresentationTheory.SL2CentralInvolution.negOneSL_val,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]

/-- Over any field `F`, the center of `SL₂(F)` consists precisely of `1` and `-1`. -/
theorem sl2_center_eq_pair {F : Type*} [Field F] (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ A = 1 ∨ A = -1 := by
  rw [Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_negOneSL,
    negOneSL_eq_neg_one]

/-- Over any field `F` with `ringChar F ≠ 2`, the solutions to `A ^ 2 = 1` in `SL₂(F)` are
precisely `1` and `-1`, so `-1` is the unique involution. -/
theorem sl2_sq_eq_one_iff {F : Type*} [Field F] (hodd : ringChar F ≠ 2)
    (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    A ^ 2 = 1 ↔ A = 1 ∨ A = -1 := by
  rw [Cslib.RepresentationTheory.SL2CentralInvolution.eq_one_or_negOneSL_of_sq_eq_one
    (two_ne_zero_of_ringChar_ne_two hodd), negOneSL_eq_neg_one]

/-! ### 2. Exact exponents of `SL₂(F)` and `PSL₂(F)` over odd finite fields -/

private theorem charP_matrix_fin_two (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    CharP (Matrix (Fin 2) (Fin 2) F) p := by
  refine ⟨fun k => ⟨fun hk => ?_, fun hd => ?_⟩⟩
  · have h00 := congrFun (congrFun hk 0) 0
    simp only [Matrix.natCast_apply, Matrix.zero_apply, ↓reduceIte] at h00
    exact (CharP.cast_eq_zero_iff F p k).mp h00
  · have hk0 : (k : F) = 0 := (CharP.cast_eq_zero_iff F p k).mpr hd
    ext i j
    simp only [Matrix.natCast_apply, Matrix.zero_apply]
    split_ifs <;> simp only [hk0, Nat.cast_zero]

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
  have : CharP (Matrix (Fin 2) (Fin 2) F) p := charP_matrix_fin_two F p
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hodd
  set M : Matrix (Fin 2) (Fin 2) F := A.val
  set t : F := M 0 0 + M 1 1
  set Δ : F := t ^ 2 - 4
  have hCH : M ^ 2 = t • M - 1 := sl2_cayley_hamilton A
  have pow_eq_one_of_dvd : ∀ {m : ℕ}, m ∣ L → M ^ m = 1 → A ^ L = 1 := by
    intro m hm hMm
    rcases hm with ⟨k, hk⟩
    apply Subtype.ext
    rw [hk, Matrix.SpecialLinearGroup.coe_pow, pow_mul, hMm, one_pow,
      Matrix.SpecialLinearGroup.coe_one]
  set J : Matrix (Fin 2) (Fin 2) F := (2 : F) • M + (-t) • 1
  have hJ2 : J ^ 2 = Δ • 1 := by
    dsimp only [J]
    rw [sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      show M * M = M ^ 2 from (sq M).symm, hCH, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul]
    ext i j
    simp only [Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hM_decomp : M = (t / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + (2⁻¹ : F) • J := by
    ext i j
    simp only [J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      div_eq_inv_mul]
    split_ifs
    · calc M i j = 2⁻¹ * 2 * M i j := by rw [inv_mul_cancel₀ h2ne, one_mul]
           _ = 2⁻¹ * t * 1 + 2⁻¹ * (2 * M i j + -t * 1) := by ring
    · calc M i j = 2⁻¹ * 2 * M i j := by rw [inv_mul_cancel₀ h2ne, one_mul]
           _ = 2⁻¹ * t * 0 + 2⁻¹ * (2 * M i j + -t * 0) := by ring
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
        ext i j
        simp only [J, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, div_eq_inv_mul]
        split_ifs
        · calc 2⁻¹ * t * 1 + 2⁻¹ * -(2 * M i j + -t * 1) = (2⁻¹ * 2) * (t - M i j) := by ring
               _ = t * 1 - M i j := by rw [inv_mul_cancel₀ h2ne, one_mul, mul_one]
        · calc 2⁻¹ * t * 0 + 2⁻¹ * -(2 * M i j + -t * 0) = -(2⁻¹ * 2) * M i j := by ring
               _ = t * 0 - M i j := by rw [inv_mul_cancel₀ h2ne, mul_zero, zero_sub, neg_one_mul]
      exact pow_eq_one_of_dvd
        (dvd_trans (Nat.dvd_lcm_right (q - 1) (q + 1)) (Nat.dvd_lcm_right p _))
        (by rw [pow_succ, hMq, sub_mul, smul_mul_assoc, one_mul, ← sq, hCH, sub_sub_cancel])

private def quadMat {F : Type*} [CommRing F] (d a b : F) : Matrix (Fin 2) (Fin 2) F :=
  !![a, d * b; b, a]

private theorem quadMat_mul {F : Type*} [CommRing F] (d a₁ b₁ a₂ b₂ : F) :
    quadMat d a₁ b₁ * quadMat d a₂ b₂ = quadMat d (a₁ * a₂ + d * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  apply fin2_mat_ext <;> simp [quadMat] <;> ring

private theorem quadMat_det_ne_zero {F : Type*} [Field F] {d : F} (hd : ¬ IsSquare d)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : (quadMat d a b).det ≠ 0 := by
  have hdet : (quadMat d a b).det = a ^ 2 - d * b ^ 2 := by
    simp only [quadMat, Matrix.det_fin_two_of]; ring
  rw [hdet]
  intro h0
  by_cases hb : b = 0
  · rw [hb, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
    exact hab.elim (fun ha => ha (sq_eq_zero_iff.mp h0)) (fun hb' => hb' hb)
  · apply hd
    refine ⟨a / b, ?_⟩
    calc
      d = (d * b ^ 2) / b ^ 2 := (mul_div_cancel_right₀ d (pow_ne_zero 2 hb)).symm
      _ = a ^ 2 / b ^ 2 := by rw [sub_eq_zero.mp h0]
      _ = (a / b) * (a / b) := by rw [← sq, div_pow]

private theorem exists_sl2_order_dvd_card_add_one {F : Type*} [Field F] [Fintype F]
    (hodd : ringChar F ≠ 2) :
    Fintype.card F + 1 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : DecidableEq F := Classical.decEq F
  set q := Fintype.card F
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hodd
  let Q : Subring (Matrix (Fin 2) (Fin 2) F) :=
    { carrier := {M | ∃ a b : F, M = quadMat d a b}
      one_mem' := ⟨1, 0, by apply fin2_mat_ext <;> simp [quadMat]⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, quadMat_mul d a₁ b₁ a₂ b₂⟩
      zero_mem' := ⟨0, 0, by apply fin2_mat_ext <;> simp [quadMat]⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by apply fin2_mat_ext <;> simp [quadMat, mul_add]⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨-a, -b, by apply fin2_mat_ext <;> simp [quadMat]⟩ }
  let : CommRing Q :=
    { (inferInstance : Ring Q) with
      mul_comm := fun x y => by
        rcases x.property with ⟨a₁, b₁, hx⟩; rcases y.property with ⟨a₂, b₂, hy⟩
        apply Subtype.ext; change x.val * y.val = y.val * x.val
        rw [hx, hy, quadMat_mul, quadMat_mul]; congr 1 <;> ring }
  have hdet_ne : ∀ x : Q, x ≠ 0 → x.val.det ≠ 0 := by
    intro x hx
    rcases x.property with ⟨a, b, hxeq⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0
      apply hx; apply Subtype.ext; rw [hxeq, h0.left, h0.right]
      apply fin2_mat_ext <;> simp [quadMat]
    rw [hxeq]; exact quadMat_det_ne_zero hd hab
  have : Nontrivial Q := ⟨⟨1, 0, fun h => by
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Matrix.one_apply_eq,
      Matrix.zero_apply, one_ne_zero] at h00⟩⟩
  have : NoZeroDivisors Q := ⟨fun {x y} hxy => by
    by_contra hne; push Not at hne
    have hmul : (x * y).val.det = x.val.det * y.val.det := Matrix.det_mul x.val y.val
    rw [hxy, ZeroMemClass.coe_zero, Matrix.det_zero] at hmul
    exact mul_ne_zero (hdet_ne x hne.left) (hdet_ne y hne.right) hmul.symm⟩
  have : IsDomain Q := NoZeroDivisors.to_isDomain Q
  let eQ : F × F ≃ Q :=
    { toFun := fun p => ⟨quadMat d p.fst p.snd, ⟨p.fst, p.snd, rfl⟩⟩
      invFun := fun x => (x.val 0 0, x.val 1 0)
      left_inv := fun p => by simp [quadMat]
      right_inv := fun x => by
        rcases x.property with ⟨a, b, hx⟩
        apply Subtype.ext; simp only [hx]; apply fin2_mat_ext <;> simp [quadMat] }
  let : Fintype Q := Fintype.ofEquiv (F × F) eQ
  let : DecidableEq Q := Classical.decEq Q
  let : Field Q := (Finite.isField_of_domain Q).toField
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Qˣ)
  have hord_u : orderOf u = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units,
      Fintype.card_congr eQ.symm, Fintype.card_prod, sq]
  let v : Qˣ := u ^ (q - 1)
  have hdet_v : v.val.val.det = 1 := by
    have hv_eq : v.val.val = u.val.val ^ (q - 1) := by
      change ((u ^ (q - 1) : Qˣ) : Q).val = u.val.val ^ (q - 1)
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
    rw [hv_eq, Matrix.det_pow]
    exact FiniteField.pow_card_sub_one_eq_one u.val.val.det (hdet_ne u.val u.ne_zero)
  let B : Matrix.SpecialLinearGroup (Fin 2) F := ⟨v.val.val, hdet_v⟩
  set e := Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)
  have hve : v ^ e = 1 := Units.ext <| Subtype.ext <| by
    have h1 := congrArg Subtype.val (Monoid.pow_exponent_eq_one B)
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at h1
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, Units.val_one, OneMemClass.coe_one]
    exact h1
  have hdvd_mul : q ^ 2 - 1 ∣ (q - 1) * e :=
    hord_u ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hve)
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hfac : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [Nat.one_le_of_lt hq_gt1, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [← hfac] at hdvd_mul
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd_mul

private lemma sl2_pow_upper_tri {F : Type*} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) (f : ℕ → Matrix (Fin 2) (Fin 2) F)
    (h0 : f 0 = 1) (hsucc : ∀ k, f k * A.val = f (k + 1)) (k : ℕ) :
    (A ^ k).val = f k := by
  induction k with
  | zero => rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, h0]
  | succ k ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hsucc]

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
    · let U : Matrix.SpecialLinearGroup (Fin 2) F :=
        ⟨!![1, 1; 0, 1], by simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]⟩
      have hUe : ((U ^ e).val 0 1) = (1 : Matrix (Fin 2) (Fin 2) F) 0 1 :=
        congrFun (congrFun (congrArg Subtype.val (Monoid.pow_exponent_eq_one U)) 0) 1
      rw [sl2_pow_upper_tri U (fun k => !![1, (k : F); 0, 1]) (by apply fin2_mat_ext <;> simp)
          (fun k => by apply fin2_mat_ext <;> simp [U, add_comm]) e] at hUe
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Matrix.one_apply_ne hne01, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hUe
      exact (CharP.cast_eq_zero_iff F p e).mp hUe
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord_g : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      let D : Matrix.SpecialLinearGroup (Fin 2) F :=
        ⟨!![(g : F), 0; 0, (g⁻¹ : Fˣ)], by
          simp only [Matrix.det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩
      have hDe : ((D ^ e).val 0 0) = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 :=
        congrFun (congrFun (congrArg Subtype.val (Monoid.pow_exponent_eq_one D)) 0) 0
      rw [sl2_pow_upper_tri D (fun k => !![((g ^ k : Fˣ) : F), 0; 0, ((g⁻¹ ^ k : Fˣ) : F)])
          (by apply fin2_mat_ext <;> simp)
          (fun k => by apply fin2_mat_ext <;> simp [D, pow_succ]) e] at hDe
      simp only [Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Fin.isValue] at hDe
      exact hord_g ▸ orderOf_dvd_of_pow_eq_one (Units.ext hDe)

/-- For every field `F` with `ringChar F ≠ 2`, `2 * exp(PSL₂(F)) = exp(SL₂(F))`. -/
theorem exponent_psl2_odd_eq_half {F : Type*} [Field F] (hodd : ringChar F ≠ 2) :
    2 * Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  have hpow_iff : ∀ (A : Matrix.SpecialLinearGroup (Fin 2) F) (k : ℕ),
      (π A) ^ k = 1 ↔ A ^ (2 * k) = 1 := fun A k => by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', sl2_center_eq_pair,
      ← sl2_sq_eq_one_iff hodd, ← pow_mul, mul_comm k 2]
  have h2_dvd : 2 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
    have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := fun h => by
      have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact two_ne_zero_of_ringChar_ne_two hodd
        (by calc (2 : F) = 1 + 1 := by ring
                 _ = -1 + 1 := by rw [h00]
                 _ = 0 := neg_add_cancel 1)
    have hord : orderOf (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 2 :=
      orderOf_eq_prime (by rw [sq, neg_mul_neg, one_mul]) hne
    have hd := Monoid.order_dvd_exponent (-1 : Matrix.SpecialLinearGroup (Fin 2) F)
    rwa [hord] at hd
  apply Nat.dvd_antisymm
  · rcases h2_dvd with ⟨m, hm⟩
    rw [hm]
    refine mul_dvd_mul_left 2 (Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_)
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective Z x
    exact (hpow_iff A m).mpr (hm ▸ Monoid.pow_exponent_eq_one A)
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun A =>
      (hpow_iff A _).mp (Monoid.pow_exponent_eq_one (π A))

/-- Exact exponent of `PSL₂(F)` over any finite field `F` of odd characteristic:
`exp(PSL₂(F)) = lcm(ringChar F, lcm((card F - 1) / 2, (card F + 1) / 2))`. -/
theorem exponent_psl2_odd {F : Type*} [Field F] [Fintype F] (hodd : ringChar F ≠ 2) :
    Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.lcm (ringChar F)
        (Nat.lcm ((Fintype.card F - 1) / 2) ((Fintype.card F + 1) / 2)) := by
  set q := Fintype.card F
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨_, hp, _⟩ := FiniteField.card F p
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have hcop : Nat.Coprime p 2 :=
    (hp.coprime_iff_not_dvd).mpr fun hd =>
      hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  set m := Nat.lcm ((q - 1) / 2) ((q + 1) / 2)
  have hlcm_half : 2 * Nat.lcm p m = Nat.lcm p (Nat.lcm (q - 1) (q + 1)) := by
    have h2m : 2 * m = Nat.lcm (q - 1) (q + 1) := by
      rw [← show 2 * ((q - 1) / 2) = q - 1 by omega, ← show 2 * ((q + 1) / 2) = q + 1 by omega,
        Nat.lcm_mul_left]
    rw [← h2m]
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left m hp.pos)
    calc
      2 * Nat.lcm p m * Nat.gcd p m = 2 * (Nat.lcm p m * Nat.gcd p m) := by ring
      _ = p * (2 * m) := by rw [Nat.lcm_mul_gcd]; ring
      _ = Nat.lcm p (2 * m) * Nat.gcd p (2 * m) := (Nat.lcm_mul_gcd p (2 * m)).symm
      _ = Nat.lcm p (2 * m) * Nat.gcd p m := by rw [hcop.symm.gcd_mul_left_cancel_right m]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [exponent_psl2_odd_eq_half hodd, exponent_sl2_odd hodd, hlcm_half]

/-- For every odd finite field `F`, the `2`-adic valuation of `exp(SL₂(F))` is at least `2`
(hence `2 ^ a ≥ 4`) and drops by exactly `1` in the central quotient `PSL₂(F)`. -/
theorem sl2_odd_two_exponent_drop {F : Type*} [Field F] [Finite F] (hodd : ringChar F ≠ 2) :
    let a := padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F))
    let b := padicValNat 2 (Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))
    2 ≤ a ∧ 4 ≤ 2 ^ a ∧ b + 1 = a := by
  let : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hq_mod2 : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hodd
  have h4_dvd : 2 ^ 2 ∣ Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [exponent_sl2_odd hodd]
    rcases (by omega : 4 ∣ q - 1 ∨ 4 ∣ q + 1) with h | h
    · exact dvd_trans h (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
    · exact dvd_trans h (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
  have ha2 : 2 ≤ padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)) := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide)
      Monoid.exponent_ne_zero_of_finite]
    exact h4_dvd
  have h4pow : 4 ≤ 2 ^ padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
  have hdrop :
      padicValNat 2 (Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) + 1 =
        padicValNat 2 (Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) F)) := by
    rw [← exponent_psl2_odd_eq_half hodd, Nat.padicValNat_def, Nat.padicValNat_def,
      multiplicity_base_mul (by decide : 1 < 2) Monoid.exponent_ne_zero_of_finite]
  exact ⟨ha2, h4pow, hdrop⟩

/-! ### 3. Elementary isomorphism `PSL₂(ZMod 5) ≃* alternatingGroup (Fin 5)` -/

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

private lemma exists_klein4_subgroup {G : Type*} [Group G] {s d : G}
    (hss : s * s = 1) (hdd : d * d = 1) (hds : d * s = s * d)
    (hs_ne : s ≠ 1) (hd_ne : d ≠ 1) (hsd_ne : s * d ≠ 1) :
    ∃ H : Subgroup G, (H : Set G) = {x | x = 1 ∨ x = s ∨ x = d ∨ x = s * d} ∧ Nat.card H = 4 := by
  have hsd_mul_s : s * d * s = d := by rw [mul_assoc, hds, ← mul_assoc, hss, one_mul]
  have hs_mul_sd : s * (s * d) = d := by rw [← mul_assoc, hss, one_mul]
  have hsd_mul_d : s * d * d = s := by rw [mul_assoc, hdd, mul_one]
  have hd_mul_sd : d * (s * d) = s := by rw [← mul_assoc, hds, mul_assoc, hdd, mul_one]
  have hsd_sq : s * d * (s * d) = 1 := by rw [← mul_assoc, hsd_mul_s, hdd]
  let H : Subgroup G :=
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
  have hsd_ne_s : s * d ≠ s := fun h => hd_ne (mul_left_cancel (h.trans (mul_one s).symm))
  have hsd_ne_d : s * d ≠ d := fun h => hs_ne (mul_right_cancel (h.trans (one_mul d).symm))
  have hs_ne_d : s ≠ d := fun h => hsd_ne (by rw [h, hdd])
  let : DecidableEq G := Classical.decEq G
  let eH : Fin 4 ≃ H :=
    { toFun := fun
        | 0 => ⟨1, Or.inl rfl⟩ | 1 => ⟨s, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨d, Or.inr (Or.inr (Or.inl rfl))⟩ | 3 => ⟨s * d, Or.inr (Or.inr (Or.inr rfl))⟩
      invFun := fun x =>
        if x.val = 1 then 0 else if x.val = s then 1 else if x.val = d then 2 else 3
      left_inv := fun i => by
        fin_cases i <;> simp [hs_ne, hd_ne, hs_ne_d.symm, hsd_ne, hsd_ne_s, hsd_ne_d]
      right_inv := fun x => by
        rcases x.property with h | h | h | h <;>
          exact Subtype.ext (by simp [h, hs_ne, hd_ne, hs_ne_d.symm, hsd_ne, hsd_ne_s, hsd_ne_d]) }
  exact ⟨H, rfl, by rw [← Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- `PSL₂(𝔽₅)` is isomorphic to the alternating group `A₅`. -/
theorem psl2_zmod5_mulEquiv_alternating5 :
    Nonempty
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃* alternatingGroup (Fin 5)) := by
  let SL5 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)
  let mkSL : ∀ a b c d : ZMod 5, a * d - b * c = 1 → SL5 :=
    fun a b c d h => ⟨!![a, b; c, d], by rwa [Matrix.det_fin_two_of]⟩
  have sl5_eq : ∀ {A B : SL5},
      A.val 0 0 = B.val 0 0 → A.val 0 1 = B.val 0 1 →
      A.val 1 0 = B.val 1 0 → A.val 1 1 = B.val 1 1 → A = B :=
    fun h00 h01 h10 h11 => Subtype.ext (fin2_mat_ext h00 h01 h10 h11)
  let S : SL5 := mkSL 0 (-1) 1 0 (by decide)
  let D : SL5 := mkSL 2 0 0 3 (by decide)
  let C : SL5 := mkSL 1 1 2 3 (by decide)
  have hSS : S * S = -1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hDD : D * D = -1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hDS : D * S = -(S * D) := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hCD : C * D = (-S) * C := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hCS : C * S = (-(S * D)) * C := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hCSD : C * (S * D) = D * C := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hC3 : C ^ 3 = 1 := sl5_eq (by decide) (by decide) (by decide) (by decide)
  have hS_ne : (S.val 0 0 ≠ 1 ∨ S.val 0 1 ≠ 0) ∧ (S.val 0 0 ≠ -1 ∨ S.val 0 1 ≠ 0) := by decide
  have hD_ne : (D.val 0 0 ≠ 1 ∨ D.val 0 1 ≠ 0) ∧ (D.val 0 0 ≠ -1 ∨ D.val 0 1 ≠ 0) := by decide
  have hSD_ne : ((S * D).val 0 0 ≠ 1 ∨ (S * D).val 0 1 ≠ 0) ∧
      ((S * D).val 0 0 ≠ -1 ∨ (S * D).val 0 1 ≠ 0) := by decide
  have hC_ne : (C.val 0 0 ≠ 1 ∨ C.val 0 1 ≠ 0) ∧ (C.val 0 0 ≠ -1 ∨ C.val 0 1 ≠ 0) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)
  let Z := Subgroup.center SL5
  let π : SL5 →* G := QuotientGroup.mk' Z
  have hcardG : Nat.card G = 60 := by
    have hchar5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have hc := (Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2 (ZMod 5)).right
    simp only [hchar5, ↓reduceIte, ZMod.card] at hc; exact hc
  have : IsSimpleGroup G :=
    (Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy (ZMod 5)).left.mpr
      (by simp only [ZMod.card]; decide)
  have hm1 : π (-1 : SL5) = 1 :=
    (MonoidHom.mem_ker (f := π)).mp
      (QuotientGroup.ker_mk' Z ▸ (sl2_center_eq_pair (-1)).mpr (Or.inr rfl))
  have hπ_neg : ∀ A : SL5, π (-A) = π A := fun A => by
    rw [show (-A : SL5) = (-1 : SL5) * A by rw [neg_mul, one_mul], map_mul, hm1, one_mul]
  have hmk_ne : ∀ {A : SL5},
      (A.val 0 0 ≠ 1 ∨ A.val 0 1 ≠ 0) ∧ (A.val 0 0 ≠ -1 ∨ A.val 0 1 ≠ 0) → π A ≠ 1 := by
    intro A ⟨h1, hm⟩ hpi
    have hZ : A ∈ Z := QuotientGroup.ker_mk' Z ▸ (MonoidHom.mem_ker (f := π)).mp hpi
    rcases (sl2_center_eq_pair A).mp hZ with rfl | rfl
    · exact h1.elim (fun h => h rfl) (fun h => h rfl)
    · exact hm.elim
        (fun h => h (by simp only [Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq]))
        (fun h => h (by simp only [Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]))
  let s : G := π S; let d : G := π D; let c : G := π C
  obtain ⟨H, hH_car, hcardH⟩ := exists_klein4_subgroup
    (by rw [← map_mul, hSS, hm1] : s * s = 1) (by rw [← map_mul, hDD, hm1] : d * d = 1)
    (by rw [← map_mul, hDS, hπ_neg, map_mul] : d * s = s * d)
    (hmk_ne hS_ne) (hmk_ne hD_ne) (by rw [← map_mul]; exact hmk_ne hSD_ne)
  have hconj_d : c * d * c⁻¹ = s := by
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, hCD, map_mul, hπ_neg]
  have hconj_s : c * s * c⁻¹ = s * d := by
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, hCS, map_mul, hπ_neg, map_mul]
  have hconj_sd : c * (s * d) * c⁻¹ = d := by
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, hCSD, map_mul]
  let N := Subgroup.normalizer (H : Set G)
  have hc_mem_N : c ∈ N := by
    rw [Subgroup.mem_normalizer_iff_conj_image_eq, hH_car]
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, MulAut.conj_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, (rfl | rfl | rfl | rfl), rfl⟩
      · exact Or.inl (by rw [mul_one, mul_inv_cancel])
      · exact Or.inr (Or.inr (Or.inr hconj_s))
      · exact Or.inr (Or.inl hconj_d)
      · exact Or.inr (Or.inr (Or.inl hconj_sd))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, by rw [mul_one, mul_inv_cancel]⟩
      · exact ⟨d, Or.inr (Or.inr (Or.inl rfl)), hconj_d⟩
      · exact ⟨s * d, Or.inr (Or.inr (Or.inr rfl)), hconj_sd⟩
      · exact ⟨s, Or.inr (Or.inl rfl), hconj_s⟩
  have h4_dvd_N : 4 ∣ Nat.card N := hcardH ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have h3_dvd_N : 3 ∣ Nat.card N := by
    have hord_c : orderOf c = 3 := orderOf_eq_prime (by rw [← map_pow, hC3, map_one]) (hmk_ne hC_ne)
    rw [← hord_c, ← Subgroup.orderOf_mk c hc_mem_N]
    exact orderOf_dvd_natCard (⟨c, hc_mem_N⟩ : N)
  have h12_dvd_N : 12 ∣ Nat.card N :=
    (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4_dvd_N h3_dvd_N
  have hN_ne_top : N ≠ ⊤ := fun htop => by
    have : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | hHtop
    · rw [hbot, Subgroup.card_bot] at hcardH; omega
    · rw [hHtop, Subgroup.card_top, hcardG] at hcardH; omega
  have hN_ind : N.index = 5 := by
    have hmul := Subgroup.card_mul_index N
    rw [hcardG] at hmul; rcases h12_dvd_N with ⟨k, hk⟩; rw [hk] at hmul
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨k, by linarith⟩).resolve_left
      (mt Subgroup.index_eq_one.mp hN_ne_top)
  exact simple_card60_index5_mulEquiv_a5 hcardG hN_ind

/-! ### 4. Concrete central-extension exponent-drop families -/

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

/-- For any prime `p`, `a` with `3 ≤ p ^ a`, and finite group `H` with
`padicValNat p (Monoid.exponent H) < a`, the direct product `G := Multiplicative (ZMod (p ^ a)) × H`
with central subgroup `Z := ⊤ × ⊥` has `p`-adic exponent valuation `a` in `G` and `< a` in
`G ⧸ Z`. -/
theorem prod_zmod_exponent_drop {p a : ℕ} {H : Type*} [Group H] [Finite H]
    (hp : p.Prime) (hpa : 3 ≤ p ^ a)
    (hH : padicValNat p (Monoid.exponent H) < a) :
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
  have hexpZ : Monoid.exponent (Multiplicative (ZMod (p ^ a))) = p ^ a := by
    rw [Monoid.exponent_multiplicative, ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]
  have hvalG : padicValNat p (Monoid.exponent G) = a := by
    have hprod : Monoid.exponent G = Nat.lcm (p ^ a) (Monoid.exponent H) := by
      rw [Monoid.exponent_prod, hexpZ]; rfl
    rw [hprod, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      Nat.factorization_lcm (by omega) Monoid.exponent_ne_zero_of_finite, Finsupp.sup_apply,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      multiplicity_base_pow hp.one_lt, ← Nat.padicValNat_def]
    exact max_eq_left (Nat.le_of_lt hH)
  let φ : G ⧸ Z →* H :=
    QuotientGroup.lift Z (MonoidHom.snd (Multiplicative (ZMod (p ^ a))) H) fun g hg =>
      Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hg).right
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hq => by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := QuotientGroup.mk'_surjective Z q₁
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := QuotientGroup.mk'_surjective Z q₂
    have hy : y₁ = y₂ := hq
    exact QuotientGroup.eq.mpr <| Subgroup.mem_prod.mpr
      ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr (by change y₁⁻¹ * y₂ = 1; rw [hy, inv_mul_cancel])⟩
  have hvalQ : padicValNat p (Monoid.exponent (G ⧸ Z)) < a := by
    have hle : padicValNat p (Monoid.exponent (G ⧸ Z)) ≤ padicValNat p (Monoid.exponent H) := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def,
        ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one Monoid.exponent_ne_zero_of_finite]
      exact dvd_trans (pow_multiplicity_dvd p _) (Monoid.exponent_dvd_of_monoidHom φ hφ_inj)
    exact lt_of_le_of_lt hle hH
  exact ⟨hZ_center, hvalG, hvalQ⟩

/-- Over any finite field of characteristic `2`, `Z(SL₂(F)) = 1`, so `SL₂(F)` and `PSL₂(F)` have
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
  let π := QuotientGroup.mk' (Subgroup.center SL)
  have hinj : Function.Injective π :=
    (MonoidHom.ker_eq_bot_iff π).mp ((QuotientGroup.ker_mk' _).trans hZ_bot)
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun A =>
      hinj (by rw [map_pow, map_one]; exact Monoid.pow_exponent_eq_one (π A))
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by
      obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ x
      rw [← map_pow, Monoid.pow_exponent_eq_one A, map_one]

end Cslib.BranchingPrograms.BoundedGenBarrington
