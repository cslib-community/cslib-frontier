/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian

/-!
# Weil (1949) Diagonal Hypersurface Point-Count Bounds

This module proves Weil's (1949) exponential-sum bound for the number of solutions to a diagonal
equation `∑ i : Fin n, a i * x i ^ d i = b` over an arbitrary finite field `F`, covering both the
inhomogeneous case `b ≠ 0` and the homogeneous case `b = 0`.

## Main results

* `Cslib.NumberTheory.abs_card_diagonal_hypersurface_sub_le`: combined inhomogeneous (`b ≠ 0`) and
  homogeneous (`b = 0`) Weil (1949) diagonal hypersurface point-count bound.

## Implementation notes

The cyclic structure of `Fˣ` (`zmodCyclicMulEquiv`) produces the `e = gcd(d, |F| - 1)` characters
trivial on `d`-th powers directly inside `MulChar F ℂ` (`exists_pow_char_gauss_expansion`, kept
`private`). Character orthogonality reduces both `b ≠ 0` and `b = 0` to `Fintype.piFinset` sums of
products of `n` Gauss sums, where `b = 0` additionally forces the product of the `n` characters to
be trivial (eliminating one coordinate `j`).

## References

* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

universe u

section DiagonalHypersurface

variable (F : Type u) [Field F] [Fintype F]

private theorem exists_pow_char_gauss_expansion {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset (MulChar F ℂ),
      #S = Nat.gcd d (Fintype.card F - 1) - 1 ∧
      (∀ χ ∈ S, χ ≠ 1) ∧
      ∀ {c : F}, c ≠ 0 →
        (∑ x : F, ψ (c * x ^ d)) = ∑ χ ∈ S, χ⁻¹ c * gaussSum χ ψ := by
  classical
  let e := Nat.gcd d (Fintype.card F - 1)
  let N := Nat.card Fˣ
  have hN_eq : N = Fintype.card F - 1 := by
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hN_pos : 0 < N := by
    have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have he_eq : e = Nat.gcd d N := by rw [hN_eq]
  have he_dvd_d : e ∣ d := Nat.gcd_dvd_left d (Fintype.card F - 1)
  have he_dvd_N : e ∣ N := he_eq ▸ Nat.gcd_dvd_right d N
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_right d (hN_eq ▸ hN_pos)
  have : NeZero e := ⟨he_pos.ne'⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  -- Phase 1: construct the `e` characters of `Fˣ` factoring through `ZMod N →+* ZMod e`.
  let e_cyc : Multiplicative (ZMod N) ≃* Fˣ := zmodCyclicMulEquiv (inferInstance : IsCyclic Fˣ)
  let proj : ZMod N →+* ZMod e := ZMod.castHom he_dvd_N (ZMod e)
  let mkUnitHom (k : ZMod e) : Fˣ →* ℂˣ :=
    { toFun := fun u =>
        Units.mk0 (ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u))))
          (by
            have hnorm : ‖ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u)))‖ = 1 :=
              by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
            intro h0
            rw [h0, norm_zero] at hnorm
            exact zero_ne_one hnorm)
      map_one' := by simp
      map_mul' := fun u v => by
        ext
        simp [mul_add, ZMod.stdAddChar.map_add_eq_mul] }
  let χ_of (k : ZMod e) : MulChar F ℂ := MulChar.ofUnitHom (mkUnitHom k)
  have hχ_apply : ∀ (k : ZMod e) (u : Fˣ),
      χ_of k (u : F) = ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u))) :=
    fun k u => MulChar.ofUnitHom_coe (mkUnitHom k) u
  have hχ_inj : Function.Injective χ_of := by
    intro k₁ k₂ hk
    have hu := congrArg (fun χ : MulChar F ℂ => χ (e_cyc (Multiplicative.ofAdd 1) : F)) hk
    simp only [hχ_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_one, mul_one] at hu
    exact ZMod.injective_stdAddChar hu
  have hχ_zero : χ_of 0 = 1 := by
    ext u
    rw [hχ_apply, zero_mul, ZMod.stdAddChar.map_zero_eq_one, MulChar.one_apply_coe]
  let S : Finset (MulChar F ℂ) := (univ.erase (0 : ZMod e)).image χ_of
  have hS_card : #S = e - 1 := by
    rw [card_image_of_injective _ hχ_inj, card_erase_of_mem (mem_univ (0 : ZMod e)),
      card_univ, ZMod.card]
  have hS_ne1 : ∀ χ ∈ S, χ ≠ 1 := by
    intro χ hχ h1
    obtain ⟨k, hk_mem, rfl⟩ := mem_image.mp hχ
    exact (mem_erase.mp hk_mem).1 (hχ_inj (h1.trans hχ_zero.symm))
  -- Phase 2: characterize `d`-th powers in `Fˣ` by vanishing of `proj`, and express fiber counts.
  have hrange_iff : ∀ u : Fˣ,
      (∃ x : Fˣ, x ^ d = u) ↔ proj (Multiplicative.toAdd (e_cyc.symm u)) = 0 := by
    intro u
    constructor
    · rintro ⟨x, rfl⟩
      rw [map_pow, toAdd_pow, map_nsmul, nsmul_eq_mul]
      have hd0 : ((d : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff d e).mpr he_dvd_d
      rw [hd0, zero_mul]
    · intro hz0
      let z : ZMod N := Multiplicative.toAdd (e_cyc.symm u)
      have hz_proj : ((z.val : ℕ) : ZMod e) = 0 := by
        rw [← map_natCast proj z.val, ZMod.natCast_zmod_val z]
        exact hz0
      obtain ⟨q_div, hq_div⟩ := (ZMod.natCast_eq_zero_iff z.val e).mp hz_proj
      have hbez : (e : ℤ) = (d : ℤ) * Nat.gcdA d N + (N : ℤ) * Nat.gcdB d N := by
        rw [he_eq]
        exact Nat.gcd_eq_gcd_ab d N
      let sZ : ZMod N := (Nat.gcdA d N : ZMod N) * (q_div : ZMod N)
      refine ⟨e_cyc (Multiplicative.ofAdd sZ), ?_⟩
      apply e_cyc.symm.injective
      apply Multiplicative.toAdd.injective
      rw [map_pow, MulEquiv.symm_apply_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      have hbez_mod : (e : ZMod N) = (d : ZMod N) * (Nat.gcdA d N : ZMod N) := by
        have h := congrArg (Int.castRingHom (ZMod N)) hbez
        have hN0 : ((N : ℕ) : ZMod N) = 0 := CharP.cast_eq_zero (ZMod N) N
        simpa [hN0] using h
      calc (d : ZMod N) * sZ
          = ((d : ZMod N) * (Nat.gcdA d N : ZMod N)) * (q_div : ZMod N) := by
              dsimp only [sZ]
              ring
        _ = (e : ZMod N) * (q_div : ZMod N) := by rw [← hbez_mod]
        _ = ((e * q_div : ℕ) : ZMod N) := by rw [Nat.cast_mul]
        _ = z := by rw [← hq_div, ZMod.natCast_zmod_val z]
  have hfiber_sum : ∀ u : Fˣ,
      ((#{x : Fˣ | x ^ d = u} : ℕ) : ℂ) = ∑ k : ZMod e, χ_of k (u : F) := by
    intro u
    have hchar_sum : (∑ k : ZMod e, χ_of k (u : F)) =
        if proj (Multiplicative.toAdd (e_cyc.symm u)) = 0 then (e : ℂ) else 0 := by
      simp_rw [hχ_apply]
      let w := proj (Multiplicative.toAdd (e_cyc.symm u))
      have hsh : (∑ k : ZMod e, ZMod.stdAddChar (k * w)) =
          ∑ k : ZMod e, (ZMod.stdAddChar.mulShift w) k :=
        sum_congr rfl fun k _ => by rw [AddChar.mulShift_apply, mul_comm]
      rw [hsh]
      split_ifs with hw0
      · have hw0' : w = 0 := hw0
        rw [hw0', AddChar.mulShift_zero, AddChar.sum_eq_card_of_eq_one rfl, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar e) hw0)
    rw [hchar_sum]
    split_ifs with hw0
    · obtain ⟨x₀, rfl⟩ := (hrange_iff u).mpr hw0
      have hker_card : Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker = e := by
        rw [IsCyclic.card_powMonoidHom_ker (G := Fˣ) d, he_eq, Nat.gcd_comm]
      have hbij : #{x : Fˣ | x ^ d = x₀ ^ d} =
          Fintype.card (powMonoidHom d : Fˣ →* Fˣ).ker := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.val * x₀⁻¹, by
              change (x.val * x₀⁻¹) ^ d = 1
              rw [mul_pow, (mem_filter.mp x.property).2, inv_pow, mul_inv_cancel]⟩
            invFun := fun y => ⟨y.val * x₀, mem_filter.mpr ⟨mem_univ _, by
              have hy : y.val ^ d = 1 := y.property
              rw [mul_pow, hy, one_mul]⟩⟩
            left_inv := fun x => Subtype.ext (inv_mul_cancel_right x.val x₀)
            right_inv := fun y => Subtype.ext (mul_inv_cancel_right y.val x₀) }
      rw [hbij, ← Nat.card_eq_fintype_card, hker_card]
    · have hempty : ({x : Fˣ | x ^ d = u} : Finset Fˣ) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hxd => hw0 ((hrange_iff u).mp ⟨x, hxd⟩)
      rw [hempty, card_empty, Nat.cast_zero]
  -- Phase 3: substitute the character fiber expansion and cancel the `x = 0` and `k = 0` terms.
  refine ⟨S, hS_card, hS_ne1, fun {c} hc => ?_⟩
  have hd_ne : d ≠ 0 := by omega
  have hsplit0 : (∑ x : F, ψ (c * x ^ d)) = ψ (c * (0 : F) ^ d) + ∑ u : Fˣ, ψ (c * (u : F) ^ d) :=
    eq_add_of_sub_eq' (sum_units_eq_sum_sub_zero (fun x => ψ (c * x ^ d))).symm
  rw [hsplit0, zero_pow hd_ne, mul_zero, ψ.map_zero_eq_one]
  have hgroup : (∑ x : Fˣ, ψ (c * (x : F) ^ d)) =
      ∑ u : Fˣ, ((#{x : Fˣ | x ^ d = u} : ℕ) : ℂ) * ψ (c * (u : F)) := by
    have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset Fˣ)) (t := (univ : Finset Fˣ))
      (g := fun x : Fˣ => x ^ d) (f := fun x : Fˣ => ψ (c * (x : F) ^ d))
      (fun _ _ => mem_univ _)
    rw [← hpart]
    refine sum_congr rfl fun u _ => ?_
    have hcongr : ∀ x ∈ ({x : Fˣ | x ^ d = u} : Finset Fˣ),
        ψ (c * (x : F) ^ d) = ψ (c * (u : F)) := by
      intro x hx
      have hxu : x ^ d = u := (mem_filter.mp hx).2
      rw [← Units.val_pow_eq_pow_val, hxu]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [hfiber_sum, sum_mul]
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ (0 : ZMod e))]
  have hk0 : (1 : ℂ) + ∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F)) = 0 := by
    rw [hχ_zero]
    have h1 : (∑ u : Fˣ, (1 : MulChar F ℂ) (u : F) * ψ (c * (u : F))) =
        ∑ u : Fˣ, ψ (c * (u : F)) :=
      sum_congr rfl fun u _ => by rw [MulChar.one_apply_coe, one_mul]
    rw [h1, sum_units_eq_sum_sub_zero (fun z => ψ (c * z)),
      sum_addChar_mul_left_eq_zero hψ hc,
      mul_zero, ψ.map_zero_eq_one, zero_sub, add_neg_cancel]
  have hassoc :
      (1 : ℂ) + ((∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F))) +
        ∑ k ∈ univ.erase (0 : ZMod e), ∑ u : Fˣ, χ_of k (u : F) * ψ (c * (u : F))) =
      ((1 : ℂ) + ∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F))) +
        ∑ k ∈ univ.erase (0 : ZMod e), ∑ u : Fˣ, χ_of k (u : F) * ψ (c * (u : F)) :=
    (add_assoc _ _ _).symm
  rw [hassoc, hk0, zero_add, sum_image (fun _ _ _ _ h => hχ_inj h)]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [gaussSum]
  rw [mul_sum]
  have hsub_u := sum_units_eq_sum_sub_zero (fun x => (χ_of k)⁻¹ c * (χ_of k x * ψ x))
  rw [(χ_of k).map_zero, zero_mul, mul_zero, sub_zero] at hsub_u
  rw [← hsub_u]
  refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 c hc)) _ _ fun u => ?_
  change χ_of k u * ψ (c * (u : F)) =
    (χ_of k)⁻¹ c * (χ_of k (c * (u : F)) * ψ (c * (u : F)))
  rw [map_mul (χ_of k)]
  have hinv_c : (χ_of k)⁻¹ c * χ_of k c = 1 := by
    rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply (IsUnit.mk0 c hc)]
  calc χ_of k u * ψ (c * (u : F))
      = 1 * χ_of k u * ψ (c * (u : F)) := by ring
    _ = ((χ_of k)⁻¹ c * χ_of k c) * χ_of k u * ψ (c * (u : F)) := by rw [hinv_c]
    _ = (χ_of k)⁻¹ c * (χ_of k c * χ_of k u * ψ (c * (u : F))) := by ring

private theorem norm_prod_inv_mul_gaussSum_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (χv : Fin n → MulChar F ℂ)
    (hχ : ∀ i, χv i ≠ 1) :
    ‖(∏ i : Fin n, (χv i)⁻¹ (a i)) * ∏ i : Fin n, gaussSum (χv i) ψ‖ =
      (Real.sqrt (Fintype.card F)) ^ n := by
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), ‖(χv i)⁻¹ (a i)‖ = 1 :=
    fun i _ => mulChar_unit_norm_one (χv i)⁻¹ (Units.mk0 (a i) (ha i))
  have h2 : ∀ i ∈ (univ : Finset (Fin n)), ‖gaussSum (χv i) ψ‖ = Real.sqrt (Fintype.card F) :=
    fun i _ => ((gaussSum_norm_sq hψ (χv i)).2 (hχ i)).2
  rw [prod_congr rfl h1, prod_const_one, one_mul, prod_congr rfl h2, prod_const, card_univ,
    Fintype.card_fin]

section DiagonalHelpers

variable [DecidableEq F]

private theorem sum_units_diag_factor (ψ : AddChar F ℂ) (b : F) {n : ℕ}
    (a : Fin n → F) (χv : Fin n → MulChar F ℂ) :
    (∑ t : Fˣ, ψ (-b * (t : F)) *
        ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
          ∏ i, gaussSum (χv i) ψ)) =
      ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
        ∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹) (t : F)) := by
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

private theorem diagonal_hypersurface_orthogonality {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    (a : Fin n → F) (d : Fin n → ℕ) (target : F) :
    (Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
        (Fintype.card F : ℂ) ^ n =
      ∑ t : Fˣ, ψ (-target * (t : F)) *
        ∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i) := by
  let q := Fintype.card F
  have htotal :
      (∑ t : F, ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
        (q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) := by
    have hprod_expand : ∀ t : F,
        ψ (-target * t) * (∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
          ∑ x : Fin n → F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target)) := by
      intro t
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hprod_psi : (∏ i : Fin n, ψ (t * a i * (x i) ^ d i)) =
          ψ (∑ i : Fin n, t * a i * (x i) ^ d i) := by
        have h := map_prod ψ.toMonoidHom
          (fun i : Fin n => Multiplicative.ofAdd (t * a i * (x i) ^ d i)) univ
        rw [← ofAdd_sum] at h
        exact h.symm
      rw [hprod_psi, ← ψ.map_add_eq_mul]
      congr 1
      rw [mul_sub]
      have htsum : t * ∑ i : Fin n, a i * (x i) ^ d i = ∑ i : Fin n, t * a i * (x i) ^ d i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [htsum]
      ring
    simp_rw [hprod_expand]
    rw [sum_comm]
    have hinner : ∀ x : Fin n → F,
        (∑ t : F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target))) =
          if ∑ i : Fin n, a i * x i ^ d i = target then (q : ℂ) else 0 := by
      intro x
      rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero]
      exact if_congr sub_eq_zero rfl rfl
    simp_rw [hinner]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have ht0 : ψ (-target * 0) * (∏ _i : Fin n, ∑ _x : F, ψ (0 * a _i * _x ^ d _i)) =
      (q : ℂ) ^ n := by
    simp [q, ψ.map_zero_eq_one]
  have hsplit := sum_units_eq_sum_sub_zero
    (fun t : F => ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i))
  rw [htotal, ht0] at hsplit
  exact hsplit.symm

omit [DecidableEq F] in
private theorem prod_pow_sum_eq_piFinset {ψ : AddChar F ℂ} {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_exp : ∀ (i : Fin n) {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (t : Fˣ) :
    (∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
      ∑ χv ∈ Fintype.piFinset S,
        (∏ i : Fin n, (χv i)⁻¹ (a i)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F)) *
          ∏ i : Fin n, gaussSum (χv i) ψ := by
  classical
  have hstep : ∀ i : Fin n,
      (∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
        ∑ χ : ↥(S i), (χ.val)⁻¹ ((t : F) * a i) * gaussSum χ.val ψ := by
    intro i
    rw [hS_exp i (mul_ne_zero t.ne_zero (ha i)), ← sum_coe_sort (S i)]
  simp_rw [hstep]
  rw [Fintype.prod_sum]
  have hbij :
      (∑ χv : ∀ i : Fin n, ↥(S i),
          ∏ i : Fin n, ((χv i).val)⁻¹ ((t : F) * a i) * gaussSum (χv i).val ψ) =
        ∑ χv ∈ Fintype.piFinset S,
          ∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ := by
    refine sum_bij (fun χv _ i => (χv i).val) ?_ ?_ ?_ ?_
    · intro χv _
      rw [Fintype.mem_piFinset]
      exact fun i => (χv i).property
    · intro u₁ _ u₂ _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro χv hχv
      exact ⟨fun i => ⟨χv i, Fintype.mem_piFinset.mp hχv i⟩, mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  refine sum_congr rfl fun χv _ => ?_
  have h1 : (∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ) =
      (∏ i : Fin n, (χv i)⁻¹ (a i)) * (∏ i : Fin n, (χv i)⁻¹ (t : F)) *
        ∏ i : Fin n, gaussSum (χv i) ψ := by
    simp_rw [map_mul]
    rw [prod_mul_distrib, prod_mul_distrib]
    ring
  rw [h1]
  have hprod_eval : (∏ i : Fin n, (χv i)⁻¹ (t : F)) = (∏ i : Fin n, (χv i)⁻¹) (t : F) := by
    symm
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [MulChar.one_apply_coe]
    | insert k s hk ih =>
      rw [prod_insert hk, prod_insert hk, MulChar.mul_apply, ih]
  rw [hprod_eval]

private theorem norm_diagonal_count_error_eq {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → F) (d : Fin n → ℕ) (target : F) :
    ‖(Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
        (Fintype.card F : ℂ) ^ n‖ =
      (Fintype.card F : ℝ) *
        |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| := by
  let q := Fintype.card F
  have hpow_n : (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow_n, ← mul_sub, norm_mul, Complex.norm_natCast]
  congr 1
  have hcast_eq :
      ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) - (q : ℂ) ^ (n - 1) =
        (((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
          (q : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs]

private theorem sqrt_pow_eq_mul_rpow {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (Real.sqrt q) ^ k = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  calc (Real.sqrt q) ^ k
      = ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    _ = (q : ℝ) ^ ((1 : ℝ) + ((k : ℝ) - 2) / 2) := by
          rw [← Real.rpow_mul hq_pos.le]
          congr 1
          ring
    _ = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]

private theorem abs_card_diagonal_hypersurface_ne_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    {b : F} (hb : b ≠ 0) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let TupSet : Finset (Fin n → MulChar F ℂ) := Fintype.piFinset S
  -- Phase 1: bound the inner character sum over `t : Fˣ` by `√q` for every tuple `χv`.
  have hsum_t_bound : ∀ χv ∈ TupSet,
      ‖∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖ ≤ Real.sqrt q := by
    intro χv _
    let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
    have hrew : (∑ t : Fˣ, ψ (-b * (t : F)) * χ_tot (t : F)) =
        gaussSum χ_tot (ψ.mulShift (-b)) := by
      dsimp only [gaussSum]
      have hu := sum_units_eq_sum_sub_zero (fun x => χ_tot x * (ψ.mulShift (-b)) x)
      rw [χ_tot.map_zero, zero_mul, sub_zero] at hu
      rw [← hu]
      exact sum_congr rfl fun t _ => by rw [AddChar.mulShift_apply, mul_comm]
    rw [hrew]
    have hψb : ψ.mulShift (-b) ≠ 1 :=
      (AddChar.IsPrimitive.of_ne_one hψ) (neg_ne_zero.mpr hb)
    by_cases hχ1 : χ_tot = 1
    · rw [(gaussSum_norm_sq hψb χ_tot).1 hχ1, norm_neg, norm_one]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hq_pos)
    · exact le_of_eq (((gaussSum_norm_sq hψb χ_tot).2 hχ1).2)
  -- Phase 2: apply the triangle inequality across all `χv ∈ TupSet` and divide by `q`.
  have hmain_norm :
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℕ) : ℂ) -
          (q : ℂ) ^ n‖ ≤
        (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
    rw [diagonal_hypersurface_orthogonality F hψ a d b]
    simp_rw [prod_pow_sum_eq_piFinset F a ha d S hS_exp, mul_sum]
    rw [sum_comm]
    calc ‖∑ χv ∈ TupSet, ∑ t : Fˣ,
            ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)‖
        ≤ ∑ χv ∈ TupSet, ‖∑ t : Fˣ,
            ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _χv ∈ TupSet, (Real.sqrt q) ^ (n + 1) := by
          refine sum_le_sum fun χv hχv => ?_
          rw [sum_units_diag_factor F ψ b a χv, norm_mul,
            norm_prod_inv_mul_gaussSum_eq F hψ a ha χv
              (fun i => hS_ne1 i (χv i) ((Fintype.mem_piFinset.mp hχv) i)),
            pow_succ]
          exact mul_le_mul_of_nonneg_left (hsum_t_bound χv hχv) (by positivity)
      _ = (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
          rw [sum_const, nsmul_eq_mul]
  have hcard_Tup : (#TupSet : ℝ) =
      ∏ i : Fin n, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
    simp only [TupSet, Fintype.card_piFinset, Nat.cast_prod, hS_card]
    rfl
  have hrhs_pow1 : (Real.sqrt q) ^ (n + 1) = (q : ℝ) * (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    have hexp : (((n + 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 1) / 2 := by
      push_cast
      ring
    rw [sqrt_pow_eq_mul_rpow hq_pos (n + 1), hexp]
  rw [norm_diagonal_count_error_eq F hn a d b, hcard_Tup, hrhs_pow1] at hmain_norm
  rw [mul_left_comm] at hmain_norm
  exact le_of_mul_le_mul_left hmain_norm hq_real_pos

private theorem abs_card_diagonal_hypersurface_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (j : Fin n) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      ((Fintype.card F - 1 : ℕ) : ℝ) *
        (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let TupSet : Finset (Fin n → MulChar F ℂ) := Fintype.piFinset S
  -- Phase 1: filter to character tuples whose product is trivial and bound `#GoodTup`.
  let GoodTup := TupSet.filter fun χv => (∏ i : Fin n, (χv i)⁻¹) = 1
  have hsum_t_zero : ∀ χv ∈ TupSet,
      (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))) =
        if (∏ i : Fin n, (χv i)⁻¹) = 1 then ((q - 1 : ℕ) : ℂ) else 0 := by
    intro χv _
    simp only [neg_zero, zero_mul, ψ.map_zero_eq_one, one_mul]
    split_ifs with h1
    · rw [h1]
      simp only [MulChar.one_apply_coe, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_units]
      rfl
    · let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
      change (∑ t : Fˣ, χ_tot (t : F)) = 0
      rw [sum_units_eq_sum_sub_zero χ_tot, MulChar.sum_eq_zero_of_ne_one h1,
        χ_tot.map_zero, sub_zero]
  have hgood_card : #GoodTup ≤ ∏ i ∈ univ.erase j, (Nat.gcd (d i) (q - 1) - 1) := by
    have hinj : Set.InjOn (fun (χv : ∀ i : Fin n, MulChar F ℂ) (i : Fin n) =>
        if i = j then 1 else χv i) ↑GoodTup := by
      intro χ₁ h₁ χ₂ h₂ heq
      have hp₁ : (∏ i : Fin n, (χ₁ i)⁻¹) = 1 := (mem_filter.mp h₁).2
      have hp₂ : (∏ i : Fin n, (χ₂ i)⁻¹) = 1 := (mem_filter.mp h₂).2
      have hrest_eq : ∀ i ∈ univ.erase j, χ₁ i = χ₂ i := by
        intro i hi
        have hij : i ≠ j := (mem_erase.mp hi).1
        have h := congrFun heq i
        simpa only [hij, ↓reduceIte] using h
      funext i
      by_cases hij : i = j
      · subst hij
        rw [← mul_prod_erase univ (fun k => (χ₁ k)⁻¹) (mem_univ i)] at hp₁
        rw [← mul_prod_erase univ (fun k => (χ₂ k)⁻¹) (mem_univ i)] at hp₂
        have hpr_eq : (∏ k ∈ univ.erase i, (χ₁ k)⁻¹) = ∏ k ∈ univ.erase i, (χ₂ k)⁻¹ :=
          prod_congr rfl fun k hk => by rw [hrest_eq k hk]
        rw [hpr_eq] at hp₁
        have hinv_eq : (χ₁ i)⁻¹ = (χ₂ i)⁻¹ := mul_right_cancel (hp₁.trans hp₂.symm)
        exact inv_injective hinv_eq
      · exact hrest_eq i (mem_erase.mpr ⟨hij, mem_univ i⟩)
    have hmaps : ∀ χv ∈ GoodTup,
        (fun (i : Fin n) => if i = j then (1 : MulChar F ℂ) else χv i) ∈
          Fintype.piFinset (fun i : Fin n =>
            if i = j then ({1} : Finset (MulChar F ℂ)) else S i) := by
      intro χv hχv
      rw [Fintype.mem_piFinset]
      intro i
      split_ifs with hij
      · exact mem_singleton_self 1
      · exact (Fintype.mem_piFinset.mp (mem_filter.mp hχv).1) i
    let updFn : (Fin n → MulChar F ℂ) → (Fin n → MulChar F ℂ) :=
      fun χv i => if i = j then (1 : MulChar F ℂ) else χv i
    have himg_sub : GoodTup.image updFn ⊆
        Fintype.piFinset (fun i : Fin n =>
          if i = j then ({1} : Finset (MulChar F ℂ)) else S i) :=
      image_subset_iff.mpr hmaps
    have hle : #GoodTup ≤ #(Fintype.piFinset fun i : Fin n =>
        if i = j then ({1} : Finset (MulChar F ℂ)) else S i) := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card himg_sub
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j)] at hle
    simp only [↓reduceIte, card_singleton, one_mul] at hle
    refine hle.trans (le_of_eq ?_)
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (mem_erase.mp hi).1
    rw [ite_eq_right hij, hS_card i]
  -- Phase 2: evaluate the filtered sum over `GoodTup` and apply the triangle inequality.
  have hmain_norm :
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℕ) : ℂ) -
          (q : ℂ) ^ n‖ ≤
        ((q - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
          (Real.sqrt q) ^ n := by
    rw [diagonal_hypersurface_orthogonality F hψ a d 0]
    simp_rw [prod_pow_sum_eq_piFinset F a ha d S hS_exp, mul_sum]
    rw [sum_comm]
    have hfilter_eq :
        (∑ χv ∈ TupSet, ∑ t : Fˣ,
            ψ (-(0 : F) * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)) =
          ∑ χv ∈ GoodTup,
            ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) := by
      have hcongr : ∀ χv ∈ TupSet,
          (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) *
              ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                ∏ i, gaussSum (χv i) ψ)) =
            if (∏ i : Fin n, (χv i)⁻¹) = 1 then
              ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)
            else 0 := by
        intro χv hχv
        rw [sum_units_diag_factor F ψ 0 a χv, hsum_t_zero χv hχv]
        split_ifs <;> ring
      rw [sum_congr rfl hcongr, sum_ite, sum_const_zero, add_zero]
    rw [hfilter_eq]
    calc ‖∑ χv ∈ GoodTup,
            ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖
        ≤ ∑ χv ∈ GoodTup,
            ‖((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖ :=
          norm_sum_le _ _
      _ = (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) := by
          have hterm : ∀ χv ∈ GoodTup,
              ‖((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖ =
                ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by
            intro χv hχv
            have hmem : χv ∈ TupSet := (mem_filter.mp hχv).1
            rw [norm_mul, Complex.norm_natCast,
              norm_prod_inv_mul_gaussSum_eq F hψ a ha χv
                (fun i => hS_ne1 i (χv i) ((Fintype.mem_piFinset.mp hmem) i))]
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      _ ≤ ((q - 1 : ℕ) : ℝ) *
            (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
            (Real.sqrt q) ^ n := by
          have hcast_le : (#GoodTup : ℝ) ≤
              ∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hgood_card
          have hnn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by positivity
          calc (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n)
              ≤ (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
                  (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) :=
                mul_le_mul_of_nonneg_right hcast_le hnn
            _ = _ := by ring
  rw [norm_diagonal_count_error_eq F hn a d 0, sqrt_pow_eq_mul_rpow hq_pos n] at hmain_norm
  rw [mul_left_comm] at hmain_norm
  exact le_of_mul_le_mul_left hmain_norm hq_real_pos

/-- Weil's (1949) diagonal hypersurface point-count bound over every finite field `F` for both
`b ≠ 0` and `b = 0`. -/
theorem abs_card_diagonal_hypersurface_sub_le
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (b : F) :
    (b ≠ 0 →
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2)) ∧
    (b = 0 → ∀ j : Fin n,
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2)) := by
  classical
  obtain ⟨ψ, hψ⟩ := Cslib.Fourier.exists_addChar_ne_one F
  choose S hS_card hS_ne1 hS_exp using
    fun i : Fin n => exists_pow_char_gauss_expansion F hψ (hd i)
  exact
    ⟨fun hb =>
      abs_card_diagonal_hypersurface_ne_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp hb,
     fun hb0 j =>
      hb0 ▸ abs_card_diagonal_hypersurface_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp j⟩

end DiagonalHelpers

end DiagonalHypersurface

end Cslib.NumberTheory
