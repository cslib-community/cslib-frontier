/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# Witness and Axiom-Guard Tests for `SL2CentralInvolution`

Strict `module` client checks verifying:
* `assert_not_exists Real` and `assert_not_exists Complex` (`0` real/complex dependencies);
* characteristic-2 boundary behavior (`SL₂(𝔽₂)`, where `Z = ⊥` and `-1 = 1` with complement `⊤`);
* ordinary-import parity projection identity over `ℚ` and faithful defining `𝔽₅`
  representation witnesses (`isCompl_evenSubrep_oddSubrep` and
  `isIrreducible_injective_iff_neg_one_eq_neg_id`).
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.RepresentationTheory.SL2CentralInvolution

open Cslib.RepresentationTheory.SL2CentralInvolution

/-! ### 1. Characteristic-2 boundary witness (`SL₂(𝔽₂)`) -/

example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 1 ∧
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊥ ∧
    3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)),
      H ⊔ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊤ → H = ⊤) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 1 := by
    by_contra hne
    exact (sl2_neg_one_ne_one_iff (ZMod 2)).mp hne (ZMod.natCast_self 2)
  have hZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rcases (mem_center_sl2_iff_eq_one_or_neg_one (ZMod 2) g).mp hg with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact Subgroup.mem_bot.mpr h1
  exact ⟨h1, hZ, three_dvd_card_sl2 (ZMod 2), fun H hsup => eq_top_of_sup_center_eq_top H hsup⟩

/-! ### 2. `ℚ`-valued central-twist parity decomposition witness -/

example (h2 : (2 : ℚ) ≠ 0 := by norm_num) :
    ∀ g : ℤˣ,
      centralEvenPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) g +
        centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) g =
          (if g = 1 then (3 : ℚ) else 1) ∧
      centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) 1 +
        centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) (-1) = 0 := by
  intro g
  have hsum := congrFun (centralEvenPart_add_centralOddPart h2 (-1 : ℤˣ)
    (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1)) g
  have h0 := sum_centralOddPart_eq_zero (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1)
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have h2z : ∑ u : ℤˣ, centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) u =
      centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) 1 +
        centralOddPart (-1 : ℤˣ) (fun u : ℤˣ => if u = 1 then (3 : ℚ) else 1) (-1) := by
    rw [huniv, Finset.sum_pair (by decide)]
  exact ⟨hsum, h2z.symm.trans h0⟩

/-! ### 3. Faithful irreducible defining `𝔽₅`-representation witness -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ ρ : Representation (ZMod 5) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → ZMod 5),
      Representation.IsIrreducible ρ ∧
      IsCompl (evenSubrep ρ) (oddSubrep ρ) ∧
      ρ (-1) = -LinearMap.id ∧
      Function.Injective ⇑ρ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h4 : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have h2 : (2 : ZMod 5) ≠ 0 := Ring.two_ne_zero hrc
  let u : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1
  let w : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
    ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩
  let ρ : Representation (ZMod 5) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (Fin 2 → ZMod 5) :=
    { toFun := fun g => Matrix.mulVecLin g.val
      map_one' := by
        simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mulVecLin_one, Module.End.one_eq_id]
      map_mul' := fun g h => by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVecLin_mul]; rfl }
  have hirr : Representation.IsIrreducible ρ := by
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h => by
      have h1 : (Pi.single 0 (1 : ZMod 5) : Fin 2 → ZMod 5) ∈ (⊥ : Subrepresentation ρ) :=
        h.symm ▸ trivial
      have h0 := congrFun ((Submodule.mem_bot (ZMod 5)).mp h1) 0
      simp only [Pi.single_eq_same, Pi.zero_apply] at h0
      exact (by norm_num : (1 : ZMod 5) ≠ 0) h0⟩⟩
    refine ⟨fun S => ?_⟩
    by_cases h0 : S = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hb => h0 (Subrepresentation.toSubmodule_injective hb))
      let e0 : Fin 2 → ZMod 5 := Pi.single 0 1
      let e1 : Fin 2 → ZMod 5 := Pi.single 1 1
      have he0 : e0 ∈ S.toSubmodule := by
        by_cases hv1 : v 1 = 0
        · have hv0' : v 0 ≠ 0 := fun ha => hv0 (by ext i; fin_cases i <;> assumption)
          have hvec : (v 0)⁻¹ • v = e0 := by
            ext i; fin_cases i <;> simp [e0, inv_mul_cancel₀ hv0', hv1]
          exact hvec ▸ S.toSubmodule.smul_mem (v 0)⁻¹ hvS
        · have hsub : ρ u v - v ∈ S.toSubmodule :=
            S.toSubmodule.sub_mem (S.apply_mem_toSubmodule u hvS) hvS
          have hvec : (v 1)⁻¹ • (ρ u v - v) = e0 := by
            have hu_mul : ρ u v = v + Pi.single 0 (v 1) := by
              ext i; fin_cases i <;>
                simp [ρ, u, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mulVec, dotProduct]
            ext i; fin_cases i
            · simp [e0, hu_mul, inv_mul_cancel₀ hv1]
            · simp [e0, hu_mul]
          exact hvec ▸ S.toSubmodule.smul_mem (v 1)⁻¹ hsub
      have he1 : e1 ∈ S.toSubmodule := by
        have hwe : ρ w e0 = e1 := by
          ext i; fin_cases i <;> simp [ρ, w, e0, e1, Matrix.mulVec, dotProduct]
        exact hwe ▸ S.apply_mem_toSubmodule w he0
      apply Subrepresentation.toSubmodule_injective
      refine eq_top_iff.mpr fun x _ => ?_
      have hx : x 0 • e0 + x 1 • e1 = x := by
        ext i; fin_cases i <;> simp [e0, e1]
      exact hx ▸ S.toSubmodule.add_mem (S.toSubmodule.smul_mem (x 0) he0)
        (S.toSubmodule.smul_mem (x 1) he1)
  have hneg : ρ (-1) = -LinearMap.id := by
    ext v i; simp [ρ]
  exact ⟨ρ, hirr, isCompl_evenSubrep_oddSubrep h2 ρ, hneg,
    (isIrreducible_injective_iff_neg_one_eq_neg_id h4 hrc h2 ρ hirr).mpr hneg⟩

end CslibFrontierTests.Foundations.RepresentationTheory.SL2CentralInvolution
