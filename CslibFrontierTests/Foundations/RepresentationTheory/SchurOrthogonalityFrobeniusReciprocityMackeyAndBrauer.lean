/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RepresentationTheory.SchurOrthogonalityFrobeniusReciprocityMackeyAndBrauer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum

/-!
# Multi-characteristic client tests for character theory, Mackey, and Brauer

Strict `module` client checks verifying:
* strictly zero `Real` and zero `Complex` dependency (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* concrete binder-free non-conjunct-discarding witnesses across `ℚ`, `ZMod 2` (modular
  `char K ∣ |G|`), `AlgebraicClosure ℚ` (`char 0`), and `AlgebraicClosure (ZMod 5)` (coprime
  positive char `5 ∤ 8`), including a non-vacuous proper-subgroup `C_4 < D_8` Mackey irreducibility
  witness, full Frobenius–Schur bilinear-form characterizations, `DihedralGroup 4` vs
  `QuaternionGroup 2` separation, and the `|G| = 1, V = 0` Burnside–Brauer edge case.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey.Tests

open Cslib.RepresentationTheory.CharactersAndMackey

/-! ### 1. Concrete binder-free witnesses across `ℚ`, `ZMod 2`, `AlgebraicClosure ℚ`, and
`AlgebraicClosure (ZMod 5)` -/

-- Product, pi, and tensor-power character laws on `QuaternionGroup 2` over `ℚ`.
example :
    let ρt := Representation.trivial ℚ (QuaternionGroup 2) ℚ
    (ρt.prod ρt).character (QuaternionGroup.xa 0) = 2 ∧
    (piGroupRep (fun _ : Fin 3 => ρt)).character (QuaternionGroup.a 1) = 3 ∧
    tensorPowRep ρt 0 = ρt ∧
    tensorPowRep ρt 2 = Representation.tprod ρt (tensorPowRep ρt 1) ∧
    (tensorPowRep (ρt.prod ρt) 3).character (QuaternionGroup.a 0) = 8 := by
  intro ρt
  have htriv : ∀ g : QuaternionGroup 2, ρt.character g = 1 := fun _ => by
    change LinearMap.trace ℚ ℚ LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  have hprod := character_prod ρt ρt (QuaternionGroup.xa 0)
  have hpi := character_pi (fun _ : Fin 3 => ρt) (QuaternionGroup.a 1)
  obtain ⟨h0, hsucc, _⟩ := tensorPowRep_zero_succ_and_character ρt (QuaternionGroup.a 0) 1
  obtain ⟨_, _, hpow3⟩ :=
    tensorPowRep_zero_succ_and_character (ρt.prod ρt) (QuaternionGroup.a 0) 3
  refine ⟨?_, ?_, h0, hsucc, ?_⟩
  · rw [hprod, htriv]; norm_num
  · rw [hpi]; simp [htriv]
  · rw [hpow3, character_prod, htriv]; norm_num

-- Coprime positive characteristic (`AlgebraicClosure (ZMod 5)`, `5 ∤ 8`):
-- ALL conjuncts of `exists_completeIrrepSystem` and
-- `schur_second_orthogonality_and_class_functions` on `QuaternionGroup 2`.
example :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let K := AlgebraicClosure (ZMod 5)
    ∃ (r : ℕ) (d : Fin r → ℕ) (S : CompleteIrrepSystem K (QuaternionGroup 2) r d),
      (∀ i : Fin r, 1 ≤ d i ∧ (d i : K) ≠ 0) ∧
      (∑ i : Fin r, d i ^ 2 = 8) ∧
      r = Nat.card (ConjClasses (QuaternionGroup 2)) ∧
      (∑ i : Fin r, (S.rep i).character (QuaternionGroup.a 1) *
        (S.rep i).character (QuaternionGroup.a 3)⁻¹ =
        ((Finset.univ.filter fun x : QuaternionGroup 2 =>
          x * QuaternionGroup.a 1 = QuaternionGroup.a 1 * x).card : K)) ∧
      (∑ i : Fin r, (S.rep i).character (QuaternionGroup.a 1) *
        (S.rep i).character (QuaternionGroup.xa 0)⁻¹ = 0) ∧
      LinearIndependent K (fun i : Fin r => (S.rep i).character) ∧
      (∀ g : QuaternionGroup 2, (1 : K) =
        ∑ i : Fin r, charInner (fun _ => (1 : K)) (S.rep i).character * (S.rep i).character g) := by
  intro _ K
  have h5_ne : (8 : ZMod 5) ≠ 0 := by decide
  have hcardK : (Fintype.card (QuaternionGroup 2) : K) ≠ 0 := by
    change (8 : K) ≠ 0
    intro h0
    have hmap : algebraMap (ZMod 5) K (8 : ZMod 5) = 0 := by rw [map_ofNat]; exact h0
    exact h5_ne ((map_eq_zero_iff (algebraMap (ZMod 5) K) (algebraMap (ZMod 5) K).injective).mp
      hmap)
  obtain ⟨r, d, ⟨S⟩⟩ := exists_completeIrrepSystem (K := K) (G := QuaternionGroup 2) hcardK
  obtain ⟨hd, hsum_sq, hr_eq, hcol, hlin, hfour⟩ :=
    schur_second_orthogonality_and_class_functions hcardK S
  have hconj : IsConj (QuaternionGroup.a 1 : QuaternionGroup 2) (QuaternionGroup.a 3) :=
    isConj_iff.mpr ⟨QuaternionGroup.xa 0, by decide⟩
  have hnot_conj : ¬ IsConj (QuaternionGroup.a 1 : QuaternionGroup 2) (QuaternionGroup.xa 0) := by
    intro hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    revert u hu; decide
  refine ⟨r, d, S, hd, hsum_sq, hr_eq,
    (hcol (QuaternionGroup.a 1) (QuaternionGroup.a 3)).left hconj,
    (hcol (QuaternionGroup.a 1) (QuaternionGroup.xa 0)).right hnot_conj,
    hlin, hfour (fun _ => (1 : K)) (fun _ _ => rfl)⟩

-- Modular characteristic (`ZMod 2`, `char = 2 ∣ 8 = |DihedralGroup 4|`):
-- characteristic-free coinduced dimension, BOTH left & right Frobenius reciprocity specs,
-- and BOTH conjuncts of Mackey double-coset decomposition.
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let H : Subgroup (DihedralGroup 4) := ⊥
    have : DecidablePred (· ∈ H) := Classical.decPred _
    let L : Subgroup (DihedralGroup 4) := ⊤
    let ρW := Representation.trivial (ZMod 2) H (ZMod 2)
    let ρV := Representation.trivial (ZMod 2) (DihedralGroup 4) (ZMod 2)
    Module.finrank (ZMod 2) (Representation.coindV H.subtype ρW) = 8 ∧
    (∀ (T : (Representation.coind H.subtype ρW).IntertwiningMap ρV) (w : ZMod 2),
      (frobeniusReciprocityLeft H ρW ρV T).toLinearMap w =
        T.toLinearMap (coindUnitMap H ρW w)) ∧
    (∀ (T : ρV.IntertwiningMap (Representation.coind H.subtype ρW)) (v : ZMod 2),
      (frobeniusReciprocityRight H ρV ρW T).toLinearMap v = (T.toLinearMap v).val 1) ∧
    (∃ (k : ℕ) (s : Fin k → DihedralGroup 4), IsDoubleCosetTransversal L H s) ∧
    (let J : Fin 1 → Subgroup L := fun _ => (H.map (MulAut.conj (1 : DihedralGroup 4))).subgroupOf L
     Nonempty (Representation.Equiv ((Representation.coind H.subtype ρW).comp L.subtype)
      (piGroupRep
        (V := fun i : Fin 1 => Representation.coindV (J i).subtype (conjTwistRep H L 1 ρW))
        fun i : Fin 1 => Representation.coind (J i).subtype (conjTwistRep H L 1 ρW)))) := by
  intro _ H instDecH L ρW ρV
  have hind := (@coind_finrank_and_character (ZMod 2) (DihedralGroup 4) (ZMod 2) _ _ _ _ _ _
    H instDecH ρW).left
  have hidx : H.index = 8 := by
    have h := Subgroup.index_mul_card H
    have hcardH : Nat.card H = 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique
    have hcardD : Nat.card (DihedralGroup 4) = 8 := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    rw [hcardH, mul_one, hcardD] at h; exact h
  have hfin : Module.finrank (ZMod 2) (Representation.coindV H.subtype ρW) = 8 := by
    rw [hind, hidx, Module.finrank_self, mul_one]
  obtain ⟨hleft, hright, _⟩ := frobenius_reciprocity_spec_and_charInner H ρW ρV
  obtain ⟨hex_trans, hmack⟩ := mackey_double_coset_decomposition L H ρW
  have htrans : IsDoubleCosetTransversal L H (fun _ : Fin 1 => (1 : DihedralGroup 4)) :=
    ⟨fun g => ⟨0, ⟨g, Subgroup.mem_top g⟩, ⟨1, Subgroup.one_mem H⟩, by simp⟩,
     fun i j _ _ _ _ _ => Subsingleton.elim i j⟩
  exact ⟨hfin, hleft, hright, hex_trans, hmack (fun _ : Fin 1 => (1 : DihedralGroup 4)) htrans⟩

-- Coprime positive characteristic (`AlgebraicClosure (ZMod 5)`):
-- ALL conjuncts of `coind_finrank_and_character` (incl. induced character formula) and
-- `frobenius_reciprocity_spec_and_charInner` (incl. character inner product adjunction),
-- PLUS NON-VACUOUS proper-subgroup `C_4 < D_8` Mackey irreducibility (`mackey_irreducibility_iff`,
-- BOTH intertwiner-vanishing AND disjoint-subrepresentation forms).
example :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let K := AlgebraicClosure (ZMod 5)
    let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)
    ∃ (ρW : Representation K H K),
      Module.finrank K (Representation.coindV H.subtype ρW) = 2 ∧
      ((Representation.coind H.subtype ρW).character (DihedralGroup.r 1) =
        (Fintype.card H : K)⁻¹ * ∑ g : DihedralGroup 4,
          if hmem : g * DihedralGroup.r 1 * g⁻¹ ∈ H then
            ρW.character ⟨g * DihedralGroup.r 1 * g⁻¹, hmem⟩
          else 0) ∧
      (charInner (Representation.coind H.subtype ρW).character
          (Representation.trivial K (DihedralGroup 4) K).character =
        charInner ρW.character
          (Representation.character
            ((Representation.trivial K (DihedralGroup 4) K).comp H.subtype))) ∧
      (Representation.coind H.subtype ρW).IsIrreducible ∧
      (∀ s : DihedralGroup 4, s ∉ H →
        let I : Subgroup H := (H.map (MulAut.conj s)).subgroupOf H
        ∀ (U₁ U₂ : Submodule K K)
          (hU₁ : ∀ k : I, ∀ u ∈ U₁, (ρW.comp I.subtype) k u ∈ U₁),
          (∀ k : I, ∀ u ∈ U₂, (conjTwistRep H H s ρW) k u ∈ U₂) →
          U₁ ≠ ⊥ →
          ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (k : I) (u : U₁),
            (e ⟨(ρW.comp I.subtype) k u.val, hU₁ k u.val u.property⟩).val =
              (conjTwistRep H H s ρW) k (e u).val) := by
  intro _ K H
  let instDecH : DecidablePred (· ∈ H) := Classical.decPred _
  have hcardK : (Fintype.card (DihedralGroup 4) : K) ≠ 0 := by
    rw [DihedralGroup.card]
    intro h0
    have hmap : algebraMap (ZMod 5) K (8 : ZMod 5) = 0 := by rw [map_ofNat]; exact h0
    exact (by decide : (8 : ZMod 5) ≠ 0)
      ((map_eq_zero_iff (algebraMap (ZMod 5) K) (algebraMap (ZMod 5) K).injective).mp hmap)
  -- `2 : ZMod 5` has square `4 = -1` in `ZMod 5`, giving a faithful character `χ : C_4 →* K`.
  let ι : K := algebraMap (ZMod 5) K 2
  have hι_sq : ι ^ 2 = -1 := by
    have h5 : (2 : ZMod 5) ^ 2 = -1 := by decide
    have hm := congrArg (algebraMap (ZMod 5) K) h5
    simpa [ι] using hm
  have hι_ne_neg : ι ≠ -ι := by
    intro h
    have h5 : (2 : ZMod 5) ≠ -(2 : ZMod 5) := by decide
    exact h5 ((algebraMap (ZMod 5) K).injective (by simpa [ι] using h))
  have hH_mem_iff : ∀ g : DihedralGroup 4, g ∈ H ↔ ∃ a : ZMod 4, g = DihedralGroup.r a := by
    intro g
    constructor
    · intro hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine ⟨(k : ZMod 4), ?_⟩
      rw [DihedralGroup.r_zpow]; simp
    · rintro ⟨a, rfl⟩
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨(a.val : ℤ), ?_⟩
      rw [DihedralGroup.r_zpow]; simp
  have hH_card : Fintype.card H = 4 := by
    have hsub : (Finset.univ.filter fun g : DihedralGroup 4 => g ∈ H) =
        {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hH_mem_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
        rcases hc with rfl | rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    rw [Fintype.card_of_subtype (Finset.univ.filter fun g : DihedralGroup 4 => g ∈ H)
      (fun g => by simp), hsub]
    decide
  have hH_card_K : (Fintype.card H : K) ≠ 0 := by
    rw [hH_card]
    intro h0
    have hmap : algebraMap (ZMod 5) K (4 : ZMod 5) = 0 := by rw [map_ofNat]; exact h0
    exact (by decide : (4 : ZMod 5) ≠ 0)
      ((map_eq_zero_iff (algebraMap (ZMod 5) K) (algebraMap (ZMod 5) K).injective).mp hmap)
  have hH_idx : H.index = 2 := by
    have h := Subgroup.index_mul_card H
    rw [Nat.card_eq_fintype_card, hH_card, Nat.card_eq_fintype_card, DihedralGroup.card] at h
    omega
  -- Define `χ : H →* K` sending `r a ↦ ι ^ a.val`.
  have hι_pow4 : ι ^ 4 = 1 := by
    calc ι ^ 4 = (ι ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hι_sq]
      _ = 1 := by norm_num
  have hι_mod : ∀ n : ℕ, ι ^ (n % 4) = ι ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, hι_pow4, one_pow, one_mul]
  let χVal : DihedralGroup 4 → K
    | DihedralGroup.r a => ι ^ a.val
    | DihedralGroup.sr _ => 0
  let ρW : Representation K H K :=
    { toFun := fun h => χVal h.val • LinearMap.id
      map_one' := by
        change χVal (DihedralGroup.r 0) • LinearMap.id = 1
        dsimp only [χVal]
        rw [ZMod.val_zero, pow_zero, one_smul]
        rfl
      map_mul' := fun h₁ h₂ => by
        obtain ⟨a, ha⟩ := (hH_mem_iff h₁.val).mp h₁.property
        obtain ⟨b, hb⟩ := (hH_mem_iff h₂.val).mp h₂.property
        apply LinearMap.ext; intro x
        change χVal (h₁.val * h₂.val) * x = χVal h₁.val * (χVal h₂.val * x)
        rw [ha, hb, DihedralGroup.r_mul_r]
        dsimp only [χVal]
        rw [ZMod.val_add, hι_mod, pow_add, mul_assoc] }
  have hρW_irred : ρW.IsIrreducible := by
    have : Nontrivial (Subrepresentation ρW) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hmem : (1 : K) ∈ (⊥ : Subrepresentation ρW) :=
          h.symm ▸ (trivial : (1 : K) ∈ (⊤ : Subrepresentation ρW))
        exact one_ne_zero ((Submodule.mem_bot K).mp hmem)⟩⟩
    refine ⟨fun S => ?_⟩
    have hle : Module.finrank K S.toSubmodule ≤ 1 := by
      have h := Submodule.finrank_le S.toSubmodule
      rwa [Module.finrank_self] at h
    by_cases h0 : Module.finrank K S.toSubmodule = 0
    · left
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      have : Nontrivial S.toSubmodule := ⟨⟨⟨v, hv⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
      have hpos : 0 < Module.finrank K S.toSubmodule := Module.finrank_pos
      omega
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
  have hno_inter : ∀ s : DihedralGroup 4, s ∉ H →
      Subsingleton (Representation.IntertwiningMap
        (ρW.comp ((H.map (MulAut.conj s)).subgroupOf H).subtype)
        (conjTwistRep H H s ρW)) := by
    intro s hs
    have hs_sr : ∃ b : ZMod 4, s = DihedralGroup.sr b := by
      rcases s with a | b
      · exact absurd ((hH_mem_iff _).mpr ⟨a, rfl⟩) hs
      · exact ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := hs_sr
    have hinv : (DihedralGroup.sr b)⁻¹ = DihedralGroup.sr b :=
      inv_eq_of_mul_eq_one_right (by rw [DihedralGroup.sr_mul_sr, sub_self]; rfl)
    have hr1_H : DihedralGroup.r (1 : ZMod 4) ∈ H := (hH_mem_iff _).mpr ⟨1, rfl⟩
    have hr1_conj : DihedralGroup.r (1 : ZMod 4) ∈ H.map (MulAut.conj (DihedralGroup.sr b)) := by
      rw [Subgroup.mem_map]
      refine ⟨DihedralGroup.r 3, (hH_mem_iff _).mpr ⟨3, rfl⟩, ?_⟩
      change DihedralGroup.sr b * DihedralGroup.r 3 * (DihedralGroup.sr b)⁻¹ = DihedralGroup.r 1
      rw [hinv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; exact (by decide : ∀ x : ZMod 4, x - (x + 3) = 1) b
    let k1 : (H.map (MulAut.conj (DihedralGroup.sr b))).subgroupOf H :=
      ⟨⟨DihedralGroup.r 1, hr1_H⟩, hr1_conj⟩
    refine ⟨fun T₁ T₂ => Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
    have hcomm := LinearMap.congr_fun ((T₁ - T₂).isIntertwining' k1) x
    have hconj_eq : (DihedralGroup.sr b)⁻¹ * DihedralGroup.r 1 * DihedralGroup.sr b =
        DihedralGroup.r 3 := by
      rw [hinv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; exact (by decide : ∀ x : ZMod 4, x - (x + 1) = 3) b
    have hL : (T₁ - T₂).toLinearMap
        ((ρW.comp ((H.map (MulAut.conj (DihedralGroup.sr b))).subgroupOf H).subtype) k1 x) =
        ι * (T₁ - T₂).toLinearMap x := by
      have h1 : (ρW.comp ((H.map (MulAut.conj (DihedralGroup.sr b))).subgroupOf H).subtype) k1 x =
          ι • x := by
        change χVal (DihedralGroup.r 1) • x = ι • x
        dsimp only [χVal]; rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
      rw [h1, map_smul, smul_eq_mul]
    have hR : (conjTwistRep H H (DihedralGroup.sr b) ρW) k1 ((T₁ - T₂).toLinearMap x) =
        -ι * (T₁ - T₂).toLinearMap x := by
      change χVal ((DihedralGroup.sr b)⁻¹ * DihedralGroup.r 1 * DihedralGroup.sr b) * _ = _
      rw [hconj_eq]
      dsimp only [χVal]
      have h3 : ι ^ (3 : ZMod 4).val = -ι := by
        rw [show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hι_sq,
          neg_mul, one_mul]
      rw [h3]; rfl
    have hdiff : (ι - -ι) * (T₁ - T₂).toLinearMap x = 0 := by
      have h' : ι * (T₁ - T₂).toLinearMap x = -ι * (T₁ - T₂).toLinearMap x := by
        rw [← hL, ← hR]; exact hcomm
      linear_combination h'
    have h0 : (T₁ - T₂).toLinearMap x = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hι_ne_neg)
    exact sub_eq_zero.mp h0
  obtain ⟨hfin_coind, hchar_coind⟩ := coind_finrank_and_character H ρW
  obtain ⟨_, _, hchar_adj⟩ :=
    frobenius_reciprocity_spec_and_charInner H ρW (Representation.trivial K (DihedralGroup 4) K)
  obtain ⟨hmackL, hmackR⟩ := mackey_irreducibility_iff hcardK H ρW
  have hind_irred : (Representation.coind H.subtype ρW).IsIrreducible :=
    hmackL.mpr ⟨hρW_irred, hno_inter⟩
  have hsub_disj := (hmackR.mp hind_irred).right
  refine ⟨ρW, ?_, hchar_coind hH_card_K (DihedralGroup.r 1), hchar_adj hcardK, hind_irred,
    hsub_disj⟩
  rw [hfin_coind, hH_idx, Module.finrank_self, mul_one]

-- Characteristic 0 (`AlgebraicClosure ℚ`):
-- ALL conjuncts of `schur_matrix_coeff_and_first_orthogonality`,
-- `nonempty_equiv_iff_character_eq_and_isIrreducible_iff`, `frobenius_irred_finrank_dvd_card`,
-- `frobenius_schur_indicator_and_involution_count` (BOTH `.left` and `.right`!),
-- and `dihedral8_vs_quat8_frobenius_schur_separation` (ALL 18 conjuncts preserved!).
example :
    let K := AlgebraicClosure ℚ
    Fintype.card (DihedralGroup 4) = 8 ∧
    Fintype.card (QuaternionGroup 2) = 8 ∧
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    ∃ (SD : CompleteIrrepSystem K (DihedralGroup 4) 5 ![1, 1, 1, 1, 2])
      (SQ : CompleteIrrepSystem K (QuaternionGroup 2) 5 ![1, 1, 1, 1, 2])
      (e : ConjClasses (DihedralGroup 4) ≃ ConjClasses (QuaternionGroup 2)),
      (∀ C, Nat.card (e C).carrier = Nat.card C.carrier) ∧
      (∀ idx C g h, g ∈ C.carrier → h ∈ (e C).carrier →
        (SD.rep idx).character g = (SQ.rep idx).character h) ∧
      frobeniusSchurInd (SD.rep 4) = 1 ∧
      frobeniusSchurInd (SQ.rep 4) = -1 ∧
      ((Module.finrank K (Fin 2 → K) : K) ≠ 0) ∧
      ((Fintype.card (Fin 2) : K) *
        (∑ g : DihedralGroup 4,
          LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) (SD.rep 4 g) 0 0 *
          LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) (SD.rep 4 g⁻¹) 0 0) =
        8) ∧
      (∑ g : DihedralGroup 4,
        LinearMap.toMatrix (Pi.basisFun K (Fin 1)) (Pi.basisFun K (Fin 1)) (SD.rep 0 g) 0 0 *
        LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) (SD.rep 4 g⁻¹) 0 0 = 0) ∧
      charInner (SD.rep 4).character (SD.rep 4).character = 1 ∧
      charInner (SD.rep 0).character (SD.rep 4).character = 0 ∧
      (Nonempty ((SD.rep 4).Equiv (SD.rep 4)) ↔
        ∀ g : DihedralGroup 4, (SD.rep 4).character g = (SD.rep 4).character g) ∧
      ((SD.rep 4).IsIrreducible ↔ charInner (SD.rep 4).character (SD.rep 4).character = 1) ∧
      (∀ g : DihedralGroup 4, IsIntegral ℤ
        ((Nat.card (ConjClasses.mk g).carrier : K) * (SD.rep 4).character g /
          (Module.finrank K (Fin 2 → K) : K))) ∧
      (2 ∣ 8) ∧
      (∃ B : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K,
        B ≠ 0 ∧ IsGInvBilin (SD.rep 4) B ∧ LinearMap.IsSymm B) ∧
      (∃ B : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K,
        B ≠ 0 ∧ IsGInvBilin (SQ.rep 4) B ∧ LinearMap.IsAlt B) ∧
      Even (Module.finrank K (Fin 2 → K)) ∧
      Nonempty ((SD.rep 4).Equiv (SD.rep 4).dual) ∧
      (∑ i : Fin 5,
        frobeniusSchurInd (SD.rep i) * ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) i : K) = 6) ∧
      (∑ i : Fin 5,
        frobeniusSchurInd (SQ.rep i) * ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) i : K) = 2) := by
  intro K
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hcardD : (Fintype.card (DihedralGroup 4) : K) ≠ 0 := by rw [DihedralGroup.card]; norm_num
  have hcardQ : (Fintype.card (QuaternionGroup 2) : K) ≠ 0 := by
    rw [show Fintype.card (QuaternionGroup 2) = 8 from by decide]; norm_num
  obtain ⟨hD8, hQ8, _, _, _, _, _, _, hinvD, hinvQ, hnoIso,
    SD, SQ, e, he_card, hchar_eq, hfsD, hfsQ⟩ :=
    dihedral8_vs_quat8_frobenius_schur_separation (K := K) h2
  obtain ⟨hfin_ne, hmat_same, _, hchar_same, _⟩ := schur_matrix_coeff_and_first_orthogonality hcardD
    (SD.rep 4) (SD.rep 4) (SD.irred 4) (SD.irred 4)
    (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2))
  obtain ⟨_, _, hmat_diff, _, hchar_diff⟩ := schur_matrix_coeff_and_first_orthogonality hcardD
    (SD.rep 0) (SD.rep 4) (SD.irred 0) (SD.irred 4)
    (Pi.basisFun K (Fin 1)) (Pi.basisFun K (Fin 2))
  obtain ⟨hiso_iff, hirr_iff⟩ :=
    nonempty_equiv_iff_character_eq_and_isIrreducible_iff (SD.rep 4) (SD.rep 4)
  obtain ⟨hcent_int, hdiv⟩ := frobenius_irred_finrank_dvd_card (SD.rep 4) (SD.irred 4)
  rw [Module.finrank_pi, Fintype.card_fin, DihedralGroup.card] at hdiv
  obtain ⟨hfsD_all, hfsD_cnt⟩ := frobenius_schur_indicator_and_involution_count.{0, 0, 0} hcardD
  obtain ⟨_, hsym_iff, _, _, hzero_iff⟩ := hfsD_all h2 (SD.rep 4) (SD.irred 4)
  obtain ⟨hfsQ_all, hfsQ_cnt⟩ := frobenius_schur_indicator_and_involution_count.{0, 0, 0} hcardQ
  obtain ⟨_, _, halt_iff, heven_imp, _⟩ := hfsQ_all h2 (SQ.rep 4) (SQ.irred 4)
  have hms := hmat_same 0 0 0 0
  rw [ite_eq_left ⟨rfl, rfl⟩, DihedralGroup.card] at hms
  have hSD_selfdual : Nonempty ((SD.rep 4).Equiv (SD.rep 4).dual) := by
    by_contra hnot
    have h0 := hzero_iff.mpr hnot
    rw [hfsD] at h0
    exact one_ne_zero h0
  refine ⟨hD8, hQ8, hnoIso, SD, SQ, e, he_card, hchar_eq, hfsD, hfsQ, hfin_ne,
    hms.trans (by norm_num), hmat_diff (SD.pairwise_noniso 0 4 (by decide)) 0 0 0 0,
    hchar_same ⟨Representation.Equiv.refl _⟩, hchar_diff (SD.pairwise_noniso 0 4 (by decide)),
    hiso_iff, hirr_iff, hcent_int, hdiv, hsym_iff.mp hfsD, halt_iff.mp hfsQ, heven_imp hfsQ,
    hSD_selfdual, ?_, ?_⟩
  · rw [hfsD_cnt SD, hinvD]; norm_num
  · rw [hfsQ_cnt SQ, hinvQ]; norm_num

-- Coprime positive characteristic `AlgebraicClosure (ZMod 5)`: `D_8` vs `Q_8` separation.
example :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let K := AlgebraicClosure (ZMod 5)
    ∃ (SD : CompleteIrrepSystem K (DihedralGroup 4) 5 ![1, 1, 1, 1, 2])
      (SQ : CompleteIrrepSystem K (QuaternionGroup 2) 5 ![1, 1, 1, 1, 2])
      (e : ConjClasses (DihedralGroup 4) ≃ ConjClasses (QuaternionGroup 2)),
      (∀ C, Nat.card (e C).carrier = Nat.card C.carrier) ∧
      (∀ idx C g h, g ∈ C.carrier → h ∈ (e C).carrier →
        (SD.rep idx).character g = (SQ.rep idx).character h) ∧
      frobeniusSchurInd (SD.rep 4) = 1 ∧ frobeniusSchurInd (SQ.rep 4) = -1 := by
  intro _ K
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have hmap : algebraMap (ZMod 5) K (2 : ZMod 5) = 0 := by rw [map_ofNat]; exact h0
    exact (by decide : (2 : ZMod 5) ≠ 0)
      ((map_eq_zero_iff (algebraMap (ZMod 5) K) (algebraMap (ZMod 5) K).injective).mp hmap)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, SD, SQ, e, he_card, hchar_eq, hfsD, hfsQ⟩ :=
    dihedral8_vs_quat8_frobenius_schur_separation (K := K) h2
  exact ⟨SD, SQ, e, he_card, hchar_eq, hfsD, hfsQ⟩

-- Burnside–Brauer faithful tensor power (BOTH conjuncts!) on `QuaternionGroup 2`
-- AND on the `|G| = 1, V = 0` (`PUnit`, `Fin 0 → K`, `r = 1`, `k = 0`) edge case.
example :
    let K := AlgebraicClosure ℚ
    let ρreg : Representation K (QuaternionGroup 2) (QuaternionGroup 2 → K) :=
      { toFun := fun g =>
          { toFun := fun f x => f (g⁻¹ * x)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_one' := by
          apply LinearMap.ext; intro f; funext x; change f (1⁻¹ * x) = f x; rw [inv_one, one_mul]
        map_mul' := fun g h => by
          apply LinearMap.ext; intro f; funext x
          change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x)); rw [mul_inv_rev, mul_assoc] }
    let ρ0 : Representation K PUnit.{1} (Fin 0 → K) :=
      { toFun := fun _ => LinearMap.id, map_one' := rfl, map_mul' := fun _ _ => rfl }
    ((∀ g : QuaternionGroup 2, ρreg.character g = ρreg.character 1 ↔ g = 1) ∧
      ∃ k : ℕ, k < 2 ∧
        charInner (tensorPowRep ρreg k).character
          (Representation.trivial K (QuaternionGroup 2) K).character ≠ 0 ∧
        ∃ T : (Representation.trivial K (QuaternionGroup 2) K).IntertwiningMap
            (tensorPowRep ρreg k),
          Function.Injective T.toLinearMap) ∧
    ((∀ g : PUnit.{1}, ρ0.character g = ρ0.character 1 ↔ g = 1) ∧
      ∃ k : ℕ, k < 1 ∧
        charInner (tensorPowRep ρ0 k).character
          (Representation.trivial K PUnit.{1} K).character ≠ 0 ∧
        ∃ T : (Representation.trivial K PUnit.{1} K).IntertwiningMap (tensorPowRep ρ0 k),
          Function.Injective T.toLinearMap) := by
  intro K ρreg ρ0
  have hfaith : Function.Injective ρreg := by
    intro g₁ g₂ h
    have hv := LinearMap.congr_fun h (Pi.single (1 : QuaternionGroup 2) (1 : K))
    have h1 := congrFun hv g₁
    change (Pi.single (1 : QuaternionGroup 2) (1 : K) : QuaternionGroup 2 → K) (g₁⁻¹ * g₁) =
      (Pi.single (1 : QuaternionGroup 2) (1 : K) : QuaternionGroup 2 → K) (g₂⁻¹ * g₁) at h1
    rw [inv_mul_cancel, Pi.single_eq_same] at h1
    by_contra hne
    have hinv : g₂⁻¹ * g₁ ≠ 1 := fun heq => hne (inv_mul_eq_one.mp heq).symm
    rw [Pi.single_eq_of_ne hinv] at h1
    exact one_ne_zero h1
  have hvals : ∀ g : QuaternionGroup 2,
      ∃ j : Fin 2, ρreg.character g = (![8, 0] : Fin 2 → K) j := by
    intro g
    let b := Pi.basisFun K (QuaternionGroup 2)
    have htr : ρreg.character g = if g = 1 then 8 else 0 := by
      dsimp only [Representation.character]
      rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
      have hdiag : ∀ x : QuaternionGroup 2,
          (LinearMap.toMatrix b b (ρreg g)) x x = if g = 1 then 1 else 0 := by
        intro x
        rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
        change (Pi.single x (1 : K) : QuaternionGroup 2 → K) (g⁻¹ * x) = if g = 1 then 1 else 0
        by_cases hg : g = 1
        · subst hg; simp
        · have hne : g⁻¹ * x ≠ x :=
            fun h => hg (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul x).symm)))
          rw [Pi.single_eq_of_ne hne, ite_eq_right hg]
      simp_rw [Matrix.diag_apply, hdiag]
      by_cases hg : g = 1
      · simp only [hg, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [show Fintype.card (QuaternionGroup 2) = 8 from by decide]; norm_num
      · simp [hg]
    by_cases hg : g = 1
    · exact ⟨0, by rw [htr, hg]; simp⟩
    · exact ⟨1, by rw [htr]; simp [hg]⟩
  have htriv_irred : ∀ (G : Type) [Group G], (Representation.trivial K G K).IsIrreducible := by
    intro G _
    have : Nontrivial (Subrepresentation (Representation.trivial K G K)) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hmem : (1 : K) ∈ (⊥ : Subrepresentation (Representation.trivial K G K)) :=
          h.symm ▸ (trivial : (1 : K) ∈ (⊤ : Subrepresentation (Representation.trivial K G K)))
        exact one_ne_zero ((Submodule.mem_bot K).mp hmem)⟩⟩
    refine ⟨fun S => ?_⟩
    have hle : Module.finrank K S.toSubmodule ≤ 1 := by
      have h := Submodule.finrank_le S.toSubmodule; rwa [Module.finrank_self] at h
    by_cases h0 : Module.finrank K S.toSubmodule = 0
    · left
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      have : Nontrivial S.toSubmodule := ⟨⟨⟨v, hv⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
      have hpos : 0 < Module.finrank K S.toSubmodule := Module.finrank_pos
      omega
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
  have hfaith0 : Function.Injective ρ0 := fun a b _ => Subsingleton.elim a b
  have hvals0 : ∀ g : PUnit.{1}, ∃ j : Fin 1, ρ0.character g = (![0] : Fin 1 → K) j := fun _ =>
    ⟨0, by
      change LinearMap.trace K (Fin 0 → K) LinearMap.id = 0
      rw [LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin]; simp⟩
  exact ⟨burnside_brauer_faithful_tensor_power ρreg hfaith (![8, 0] : Fin 2 → K) hvals
      (Representation.trivial K (QuaternionGroup 2) K) (htriv_irred (QuaternionGroup 2)),
    burnside_brauer_faithful_tensor_power ρ0 hfaith0 (![0] : Fin 1 → K) hvals0
      (Representation.trivial K PUnit.{1} K) (htriv_irred PUnit.{1})⟩

end Cslib.RepresentationTheory.CharactersAndMackey.Tests
