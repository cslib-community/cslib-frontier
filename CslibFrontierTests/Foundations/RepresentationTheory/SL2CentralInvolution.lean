/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity and Axiom Tests for `SL₂(𝔽_p)` Order and Central Involution `{-I, +I}`

Strict `module` client checks verifying:
* strictly zero `Real` and zero `Complex` dependency (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete checks for `p ∈ {2, 3, 5, 7}` (`ZMod p`), `ℚ`-valued central-twist parity projections,
  and both even (trivial `ℚ`) and faithful odd (defining `2`-dimensional `𝔽₅`) irreducible
  representation witnesses.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.RepresentationTheory.SL2CentralInvolution

open Cslib.RepresentationTheory.SL2CentralInvolution

/-! ### 1. Concrete `p ∈ {2, 3, 5, 7}` order, unique involution, and subgroup checks -/

example :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
    3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    negOneSL (ZMod 2) = 1 ∧
    negOneSL (ZMod 2) ∈ (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) ∧
    (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)),
      H ⊔ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊤ → H = ⊤) := by
  have hcard : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [card_sl2_zmod 2]
    norm_num
  have heven : 2 ∣ Nat.card (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) := by
    rw [Nat.card_congr (Subgroup.topEquiv).toEquiv, Nat.card_eq_fintype_card, hcard]
    decide
  refine ⟨hcard, three_dvd_card_sl2 (ZMod 2), ?_,
    negOneSL_mem_of_even_card ⊤ heven,
    fun H hsup => eq_top_of_sup_center_eq_top H hsup⟩
  by_contra hne
  exact (negOneSL_ne_one_iff (ZMod 2)).mp hne (by decide)

example :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
    24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    orderOf (negOneSL (ZMod 3)) = 2 ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
      g ^ 2 = 1 ↔ g = 1 ∨ g = negOneSL (ZMod 3)) ∧
    (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)),
      H ⊔ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = ⊤ → H = ⊤) := by
  have hrc : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, twentyFour_dvd_card_sl2_of_ringChar_ne_two (ZMod 3) hrc,
    orderOf_negOneSL (ZMod 3) h2,
    fun g => eq_one_or_negOneSL_of_sq_eq_one h2 g,
    fun H hsup => eq_top_of_sup_center_eq_top H hsup⟩
  rw [card_sl2_zmod 3]
  norm_num

example :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
    24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    orderOf (negOneSL (ZMod 5)) = 2 ∧
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) =
      Subgroup.zpowers (negOneSL (ZMod 5))) ∧
    ((⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) ⊓
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊥) ∧
    (∀ N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)), N.Normal →
      N = ⊥ ∨ N = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∨ N = ⊤) := by
  have hrc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h4 : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, twentyFour_dvd_card_sl2_of_ringChar_ne_two (ZMod 5) hrc,
    orderOf_negOneSL (ZMod 5) h2,
    center_sl2_eq_zpowers_negOneSL (ZMod 5), ?_,
    fun N _ => normal_subgroup_sl2_trichotomy h4 N⟩
  · rw [card_sl2_zmod 5]; norm_num
  · rw [disjoint_center_iff_not_two_dvd_card h2 (⊥ : Subgroup _)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique]
    decide

example :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) = 336 ∧
    24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ∧
    orderOf (negOneSL (ZMod 7)) = 2 ∧
    (∀ φ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) →*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 7),
      Function.Injective φ ↔ φ (negOneSL (ZMod 7)) ≠ 1) := by
  have hrc : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have h4 : 4 ≤ Fintype.card (ZMod 7) := by rw [ZMod.card]; decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, twentyFour_dvd_card_sl2_of_ringChar_ne_two (ZMod 7) hrc,
    orderOf_negOneSL (ZMod 7) h2,
    fun φ => injective_iff_apply_negOneSL_ne_one h4 hrc φ⟩
  rw [card_sl2_zmod 7]
  norm_num

/-! ### 2. Concrete central-twist projection and representation parity witnesses -/

example :
    let u₅ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
      ⟨!![1, 1; 0, 1], by decide⟩
    u₅ ^ 2 ≠ 1 ∧
    negOneSL (ZMod 5) ^ 2 = 1 ∧
    (negOneSL (ZMod 5))⁻¹ = negOneSL (ZMod 5) ∧
    negOneSL (ZMod 5) ≠ 1 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  refine ⟨?_, negOneSL_sq (ZMod 5), negOneSL_inv (ZMod 5),
    (negOneSL_ne_one_iff (ZMod 5)).mpr h2⟩
  intro hsq
  have h01 := congrFun (congrFun (congrArg Subtype.val hsq) 0) 1
  revert h01
  decide

example (f : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) → ℚ)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) :
    centralEvenPart (negOneSL (ZMod 5)) f + centralOddPart (negOneSL (ZMod 5)) f = f ∧
    centralEvenPart (negOneSL (ZMod 5)) f (negOneSL (ZMod 5) * g) =
      centralEvenPart (negOneSL (ZMod 5)) f g ∧
    centralOddPart (negOneSL (ZMod 5)) f (negOneSL (ZMod 5) * g) =
      -centralOddPart (negOneSL (ZMod 5)) f g ∧
    centralOddPart (negOneSL (ZMod 5)) f ∈
      Cslib.GroupTheory.groupAugSpace ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    ∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
      centralEvenPart (negOneSL (ZMod 5)) f g *
        centralOddPart (negOneSL (ZMod 5)) f g = 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  exact ⟨centralEvenPart_add_centralOddPart h2 (negOneSL (ZMod 5)) f,
    centralEvenPart_mul_left (negOneSL_sq (ZMod 5)) f g,
    centralOddPart_mul_left (negOneSL_sq (ZMod 5)) f g,
    centralOddPart_mem_groupAugSpace (negOneSL (ZMod 5)) f,
    centralEvenPart_orthog_centralOddPart h2 (negOneSL_sq (ZMod 5)) f f⟩

example :
    let ρ₀ : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ℚ :=
      Representation.trivial ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ℚ
    IsCompl (evenSubrep ρ₀) (oddSubrep ρ₀) ∧
    (ρ₀ (negOneSL (ZMod 5)) = LinearMap.id ∨
      ρ₀ (negOneSL (ZMod 5)) = -LinearMap.id) ∧
    ¬ Function.Injective ⇑ρ₀ := by
  have hrc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h4 : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have h2Q : (2 : ℚ) ≠ 0 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ρ₀ : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ℚ :=
    Representation.trivial ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ℚ
  have hirr : Representation.IsIrreducible ρ₀ := by
    have : Nontrivial (Subrepresentation ρ₀) := ⟨⟨⊥, ⊤, fun h => by
      have h1 : (1 : ℚ) ∈ (⊥ : Subrepresentation ρ₀) := h.symm ▸ trivial
      have h10 : (1 : ℚ) = 0 := (Submodule.mem_bot ℚ).mp h1
      norm_num at h10⟩⟩
    refine ⟨fun S => ?_⟩
    by_cases h0 : S = ⊥
    · exact Or.inl h0
    · right
      have hne : S.toSubmodule ≠ ⊥ := fun hb => h0 (Subrepresentation.toSubmodule_injective hb)
      obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊤ : Submodule ℚ ℚ)
      rw [eq_top_iff]
      intro x _
      have hx : (x * c⁻¹) • c = x := by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      exact hx ▸ S.toSubmodule.smul_mem (x * c⁻¹) hcS
  refine ⟨isCompl_evenSubrep_oddSubrep h2Q ρ₀,
    isIrreducible_negOneSL_eq_id_or_neg_id h2Q ρ₀ hirr, ?_⟩
  rw [isIrreducible_injective_iff_negOneSL_eq_neg_id h4 hrc h2Q ρ₀ hirr]
  intro heq
  have h1 := LinearMap.congr_fun heq (1 : ℚ)
  change (1 : ℚ) = -1 at h1
  norm_num at h1

example :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ ρ : Representation (ZMod 5) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → ZMod 5),
      Representation.IsIrreducible ρ ∧
      IsCompl (evenSubrep ρ) (oddSubrep ρ) ∧
      ρ (negOneSL (ZMod 5)) = -LinearMap.id ∧
      Function.Injective ⇑ρ := by
  have hu : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 := by decide
  have hw : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 := by decide
  have hrc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h4 : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hwe0_mat : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 5)).mulVec ![1, 0] = ![0, 1] := by
    decide
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 1; 0, 1], hu⟩
  let w : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![0, -1; 1, 0], hw⟩
  let ρ : Representation (ZMod 5) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → ZMod 5) :=
    { toFun := fun g => Matrix.mulVecLin g.val
      map_one' := by
        simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mulVecLin_one, Module.End.one_eq_id]
      map_mul' := fun g h => by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVecLin_mul]
        rfl }
  have hirr : Representation.IsIrreducible ρ := by
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h => by
      have h1 : (![1, 0] : Fin 2 → ZMod 5) ∈ (⊥ : Subrepresentation ρ) := h.symm ▸ trivial
      have h0 : (![1, 0] : Fin 2 → ZMod 5) 0 = 0 :=
        congrFun ((Submodule.mem_bot (ZMod 5)).mp h1) 0
      exact (by decide : (![1, 0] : Fin 2 → ZMod 5) 0 ≠ 0) h0⟩⟩
    refine ⟨fun S => ?_⟩
    by_cases h0 : S = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hb => h0 (Subrepresentation.toSubmodule_injective hb))
      have he0 : (![1, 0] : Fin 2 → ZMod 5) ∈ S.toSubmodule := by
        by_cases hv1 : v 1 = 0
        · have hv0' : v 0 ≠ 0 := fun ha => hv0 (by
            ext i; match i with | 0 => exact ha | 1 => exact hv1)
          have hvec : (v 0)⁻¹ • v = ![1, 0] := by
            ext i
            match i with
            | 0 => simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv0',
                Matrix.cons_val_zero]
            | 1 => simp only [Pi.smul_apply, smul_eq_mul, hv1, mul_zero, Matrix.cons_val_one,
                Matrix.cons_val_zero]
          exact hvec ▸ S.toSubmodule.smul_mem (v 0)⁻¹ hvS
        · have hsub : ρ u v - v ∈ S.toSubmodule :=
            S.toSubmodule.sub_mem (S.apply_mem_toSubmodule u hvS) hvS
          have hvec : (v 1)⁻¹ • (ρ u v - v) = ![1, 0] := by
            ext i
            match i with
            | 0 =>
              simp only [ρ, u, MonoidHom.coe_mk, OneHom.coe_mk, Pi.smul_apply, Pi.sub_apply,
                Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
                add_sub_cancel_left, smul_eq_mul, inv_mul_cancel₀ hv1]
            | 1 =>
              simp only [ρ, u, MonoidHom.coe_mk, OneHom.coe_mk, Pi.smul_apply, Pi.sub_apply,
                Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
                zero_add, sub_self, smul_eq_mul, mul_zero]
          exact hvec ▸ S.toSubmodule.smul_mem (v 1)⁻¹ hsub
      have he1 : (![0, 1] : Fin 2 → ZMod 5) ∈ S.toSubmodule :=
        hwe0_mat ▸ S.apply_mem_toSubmodule w he0
      apply Subrepresentation.toSubmodule_injective
      refine eq_top_iff.mpr fun x _ => ?_
      have hx : x 0 • (![1, 0] : Fin 2 → ZMod 5) + x 1 • (![0, 1] : Fin 2 → ZMod 5) = x := by
        ext i
        match i with
        | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            mul_one, mul_zero, add_zero]
        | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero, mul_one, zero_add]
      exact hx ▸ S.toSubmodule.add_mem (S.toSubmodule.smul_mem (x 0) he0)
        (S.toSubmodule.smul_mem (x 1) he1)
  have hneg : ρ (negOneSL (ZMod 5)) = -LinearMap.id := by
    apply LinearMap.ext; intro v
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVecLin_apply, negOneSL_val,
      Matrix.neg_mulVec, Matrix.one_mulVec, LinearMap.neg_apply, LinearMap.id_apply]
  exact ⟨ρ, hirr, isCompl_evenSubrep_oddSubrep h2 ρ, hneg,
    (isIrreducible_injective_iff_negOneSL_eq_neg_id h4 hrc h2 ρ hirr).mpr hneg⟩

end CslibFrontierTests.Foundations.RepresentationTheory.SL2CentralInvolution
