/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
import CslibFrontier.Foundations.GroupTheory.SL2F4
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith

/-!
# Tests for `HallSubgroupsAndPSL2Dichotomy`

Concrete non-vacuous finite-group and finite-field witnesses (`0 import all`, `0 native_decide`,
`0 sorry`, strictly zero `Real` verified via top-level `assert_not_exists Real`) exercising every
public declaration in `CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy`:

1. **Elementary-abelian Schur–Zassenhaus existence & `N`-conjugacy:** rank-2 Klein four-group
   `V₄ ⊴ alternatingGroup (Fin 4)` (`|V₄| = 4`, index `3`, `p = 2`) with two distinct order-`3`
   complements `H₁ ≠ H₂` proved `V₄`-conjugate via
   `Cslib.GroupTheory.HallAndPSL2.exists_and_conj_complement_of_normal_elemAbelian`.
2. **P. Hall `π`-subgroups & `A₅` sharpness:** Hall `{2}`-subgroup existence and coprimality
   (`Cslib.GroupTheory.HallAndPSL2.exists_isHallSubgroup`,
   `Cslib.GroupTheory.HallAndPSL2.IsHallSubgroup.coprime_card_index`), conjugacy of distinct
   order-`8` dihedral Hall `{2}`-subgroups `D₁ ≠ D₂`
   (`Cslib.GroupTheory.HallAndPSL2.isHallSubgroup_conjugate`), and non-trivial domination of an
   order-`2` subgroup `K ≰ D₁` (`Cslib.GroupTheory.HallAndPSL2.exists_conj_le_isHallSubgroup`) in
   `Equiv.Perm (Fin 4)` (`S₄`, order `24`), contrasted with Hall `{3, 5}`- and `{2, 5}`-failures
   and the order-`12` Hall `{2, 3}`-witness in `alternatingGroup (Fin 5)`
   (`Cslib.GroupTheory.HallAndPSL2.alternatingGroup_fin5_hall_failure_and_witness`).
3. **Finite-field `Z(SL₂(F))` / `PSL₂(F)` cardinalities and 5-way dichotomy:** concrete checks of
   `Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2` and
   `Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy` across `ZMod 2` (`q = 2`,
   `char = 2`), `ZMod 3` (`q = 3`, `char = 3`), `Cslib.GF4` (`q = 4`, `char = 2`), `ZMod 5`
   (`q = 5`, `char = 5`), and `ZMod 7` (`q = 7`, `char = 7`).
-/

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.GroupTheory.HallAndPSL2

open Cslib.GroupTheory.HallAndPSL2

/-! ### 1. Elementary-abelian complement existence & `V₄`-conjugacy in `A₄` -/

private def kleinFourA4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {x : alternatingGroup (Fin 4) | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    revert a b
    decide
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, ha, inv_one]

private instance : DecidablePred (· ∈ kleinFourA4) :=
  fun x => inferInstanceAs (Decidable (x ^ 2 = 1))

private instance : kleinFourA4.Normal where
  conj_mem n hn g := by
    have hn' : n ^ 2 = 1 := hn
    have hn2 : n * n = 1 := by simpa only [sq] using hn'
    change (g * n * g⁻¹) ^ 2 = 1
    calc
      (g * n * g⁻¹) ^ 2 = g * (n * (g⁻¹ * (g * n))) * g⁻¹ := by simp only [sq, mul_assoc]
      _ = 1 := by simp only [inv_mul_cancel_left, hn2, mul_one, mul_inv_cancel]

example :
    let c₀ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let c₁ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let H₁ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c₀
    let H₂ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c₁
    H₁ ≠ H₂ ∧
    (∃ H : Subgroup (alternatingGroup (Fin 4)),
      Disjoint H kleinFourA4 ∧ H ⊔ kleinFourA4 = ⊤ ∧ Nat.card H = 3) ∧
    (∃ a ∈ kleinFourA4, H₂ = H₁.map (MulAut.conj a).toMonoidHom) := by
  intro c₀ c₁ H₁ H₂
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]; decide
  have hcardV4 : Nat.card kleinFourA4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hindV4 : kleinFourA4.index = 3 := by
    have hm := Subgroup.card_mul_index kleinFourA4
    rw [hcardV4, hcardA4] at hm
    omega
  have hcomm : ∀ x ∈ kleinFourA4, ∀ y ∈ kleinFourA4, x * y = y * x := fun x hx y hy => by
    have hinv (z : alternatingGroup (Fin 4)) (hz : z ^ 2 = 1) : z⁻¹ = z :=
      inv_eq_of_mul_eq_one_right (by simpa only [sq] using hz)
    calc x * y = (x * y)⁻¹ := (hinv _ (kleinFourA4.mul_mem hx hy)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv x hx, hinv y hy]
  obtain ⟨⟨H, hDH, hSH, hcardH⟩, hconj⟩ :=
    exists_and_conj_complement_of_normal_elemAbelian (N := kleinFourA4) Nat.prime_two hcomm
      (fun _ hx => hx) (by rw [hindV4]; decide)
  have hne : H₁ ≠ H₂ := fun heq => by
    let S3 : Subgroup (alternatingGroup (Fin 4)) :=
      MulAction.stabilizer (alternatingGroup (Fin 4)) (3 : Fin 4)
    have hc₀_S3 : c₀ ∈ S3 := by change (c₀.val : Equiv.Perm (Fin 4)) 3 = 3; decide
    have hc₁_H₁ : c₁ ∈ H₁ := heq.symm ▸ Subgroup.mem_zpowers c₁
    have hc₁_S3 : c₁ ∈ S3 := (Subgroup.zpowers_le.mpr hc₀_S3) hc₁_H₁
    exact (by decide : (c₁.val : Equiv.Perm (Fin 4)) 3 ≠ 3) hc₁_S3
  have hcardH₁ : Nat.card H₁ = 3 :=
    (Nat.card_zpowers c₀).trans (orderOf_eq_prime (by decide) (by decide))
  have hcardH₂ : Nat.card H₂ = 3 :=
    (Nat.card_zpowers c₁).trans (orderOf_eq_prime (by decide) (by decide))
  have hdisj (K : Subgroup (alternatingGroup (Fin 4))) (hK : Nat.card K = 3) :
      Disjoint K kleinFourA4 :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hK, hcardV4]; decide)
  have hsup (K : Subgroup (alternatingGroup (Fin 4))) (hK : Nat.card K = 3) :
      K ⊔ kleinFourA4 = ⊤ := Subgroup.eq_top_of_card_eq _ <| hcardA4.symm ▸ Nat.le_antisymm
    (hcardA4 ▸ Nat.card_le_card_of_injective _ (K ⊔ kleinFourA4).subtype_injective)
    (Nat.le_of_dvd Nat.card_pos <| (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd
      (by have h := Subgroup.card_dvd_of_le (le_sup_left : K ≤ K ⊔ kleinFourA4); rwa [hK] at h)
      (by have h := Subgroup.card_dvd_of_le (le_sup_right : kleinFourA4 ≤ K ⊔ kleinFourA4)
          rwa [hcardV4] at h))
  exact ⟨hne, ⟨H, hDH, hSH, hcardH.trans hindV4⟩,
    hconj H₁ H₂ (hdisj H₁ hcardH₁) (hsup H₁ hcardH₁) (hdisj H₂ hcardH₂) (hsup H₂ hcardH₂)⟩

/-! ### 2. Hall `π`-subgroups (existence, coprimality, conjugacy, domination) in `S₄` vs. `A₅` -/

example : ∃ H : Subgroup (Equiv.Perm (Fin 4)),
    IsHallSubgroup (fun p => p == 2) H ∧
    Nat.card H = 8 ∧ H.index = 3 ∧
    Nat.Coprime (Nat.card H) H.index := by
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    Equiv.Perm.isSolvable (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_rfl])
  obtain ⟨H, hH⟩ := exists_isHallSubgroup (Equiv.Perm (Fin 4)) (fun p => p == 2)
  have hmul : Nat.card H * H.index = 24 := by
    have hc : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    exact hc ▸ Subgroup.card_mul_index H
  have hcop := hH.coprime_card_index
  have h2_not_ind : ¬ 2 ∣ H.index := fun hd =>
    Bool.false_ne_true (hH.right 2 Nat.prime_two hd)
  have h8_dvd : 8 ∣ Nat.card H := by
    have hcop8 : Nat.Coprime 8 H.index :=
      (Nat.prime_two.coprime_pow_of_not_dvd (m := 3) h2_not_ind).symm
    exact hcop8.dvd_of_dvd_mul_right (hmul ▸ (by decide : 8 ∣ 24))
  have h3_not_card : ¬ 3 ∣ Nat.card H := fun hd =>
    Bool.false_ne_true (hH.left 3 (by decide) hd)
  have h3_dvd : 3 ∣ H.index := by
    have hcop3 : Nat.Coprime 3 (Nat.card H) :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr h3_not_card
    exact hcop3.dvd_of_dvd_mul_left (hmul ▸ (by decide : 3 ∣ 24))
  have hcard8 : Nat.card H = 8 := by
    have hge8 : 8 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h8_dvd
    have hge3 : 3 ≤ H.index := Nat.le_of_dvd Subgroup.index_pos h3_dvd
    nlinarith
  have hind3 : H.index = 3 := by
    rw [hcard8] at hmul
    omega
  exact ⟨H, hH, hcard8, hind3, hcop⟩

private def dih8First : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g : Equiv.Perm (Fin 4) |
    g * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * g}
  one_mem' := by simp only [Set.mem_ofPred_eq, one_mul, mul_one]
  mul_mem' {a b} ha hb := by
    change a * (Equiv.swap 0 1 * Equiv.swap 2 3) = _ at ha
    change b * (Equiv.swap 0 1 * Equiv.swap 2 3) = _ at hb
    change (a * b) * _ = _ * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a * (Equiv.swap 0 1 * Equiv.swap 2 3) = _ at ha
    change a⁻¹ * _ = _ * a⁻¹
    calc
      a⁻¹ * (Equiv.swap 0 1 * Equiv.swap 2 3)
          = a⁻¹ * ((Equiv.swap 0 1 * Equiv.swap 2 3) * a) * a⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = a⁻¹ * (a * (Equiv.swap 0 1 * Equiv.swap 2 3)) * a⁻¹ := by rw [← ha]
      _ = (Equiv.swap 0 1 * Equiv.swap 2 3) * a⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel_left]

private def dih8Second : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g : Equiv.Perm (Fin 4) |
    g * (Equiv.swap 0 2 * Equiv.swap 1 3) = (Equiv.swap 0 2 * Equiv.swap 1 3) * g}
  one_mem' := by simp only [Set.mem_ofPred_eq, one_mul, mul_one]
  mul_mem' {a b} ha hb := by
    change a * (Equiv.swap 0 2 * Equiv.swap 1 3) = _ at ha
    change b * (Equiv.swap 0 2 * Equiv.swap 1 3) = _ at hb
    change (a * b) * _ = _ * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a * (Equiv.swap 0 2 * Equiv.swap 1 3) = _ at ha
    change a⁻¹ * _ = _ * a⁻¹
    calc
      a⁻¹ * (Equiv.swap 0 2 * Equiv.swap 1 3)
          = a⁻¹ * ((Equiv.swap 0 2 * Equiv.swap 1 3) * a) * a⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = a⁻¹ * (a * (Equiv.swap 0 2 * Equiv.swap 1 3)) * a⁻¹ := by rw [← ha]
      _ = (Equiv.swap 0 2 * Equiv.swap 1 3) * a⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel_left]

private instance : DecidablePred (· ∈ dih8First) :=
  fun g => inferInstanceAs
    (Decidable (g * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * g))

private instance : DecidablePred (· ∈ dih8Second) :=
  fun g => inferInstanceAs
    (Decidable (g * (Equiv.swap 0 2 * Equiv.swap 1 3) = (Equiv.swap 0 2 * Equiv.swap 1 3) * g))

private theorem isHallSubgroup_of_card8_index3 {H : Subgroup (Equiv.Perm (Fin 4))}
    (hc : Nat.card H = 8) (hi : H.index = 3) : IsHallSubgroup (fun p => p == 2) H := by
  refine ⟨?_, ?_⟩
  · rw [hc]
    intro p hp hd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd))
    rw [hp2]
    decide
  · rw [hi]
    intro p hp hd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd
    rw [hp3]
    decide

/-- Concrete conjugacy and domination witnesses in `Equiv.Perm (Fin 4)`: two distinct order-`8`
dihedral Hall `{2}`-subgroups `dih8First ≠ dih8Second` are conjugate via `isHallSubgroup_conjugate`,
and the order-`2` subgroup `K = Subgroup.zpowers (Equiv.swap 0 2)` (`¬ K ≤ dih8First`) conjugates
into `dih8First` via `exists_conj_le_isHallSubgroup`. -/
example :
    let K : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap 0 2)
    dih8First ≠ dih8Second ∧
    ¬ K ≤ dih8First ∧
    (∃ g : Equiv.Perm (Fin 4), dih8Second = dih8First.map (MulAut.conj g).toMonoidHom) ∧
    (∃ g : Equiv.Perm (Fin 4), ∀ k ∈ K, g * k * g⁻¹ ∈ dih8First) := by
  intro K
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    Equiv.Perm.isSolvable (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_rfl])
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hc1 : Nat.card dih8First = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hc2 : Nat.card dih8Second = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hi1 : dih8First.index = 3 := by
    have hm := Subgroup.card_mul_index dih8First
    rw [hc1, hcardS4] at hm; omega
  have hi2 : dih8Second.index = 3 := by
    have hm := Subgroup.card_mul_index dih8Second
    rw [hc2, hcardS4] at hm; omega
  have hH1 : IsHallSubgroup (fun p => p == 2) dih8First := isHallSubgroup_of_card8_index3 hc1 hi1
  have hH2 : IsHallSubgroup (fun p => p == 2) dih8Second := isHallSubgroup_of_card8_index3 hc2 hi2
  have hne : dih8First ≠ dih8Second := fun heq => by
    have hm1 : Equiv.swap (0 : Fin 4) 1 ∈ dih8First := by decide
    have hm2 : Equiv.swap (0 : Fin 4) 1 ∉ dih8Second := by decide
    exact hm2 (heq ▸ hm1)
  have hnot_le : ¬ K ≤ dih8First := fun hle => by
    have hm : Equiv.swap (0 : Fin 4) 2 ∉ dih8First := by decide
    exact hm (hle (Subgroup.mem_zpowers _))
  have hcardK : Nat.card K = 2 :=
    (Nat.card_zpowers (Equiv.swap (0 : Fin 4) 2)).trans (orderOf_eq_prime (by decide) (by decide))
  have hpiK : IsPiNat (fun p => p == 2) (Nat.card K) := by
    rw [hcardK]
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]
    decide
  exact ⟨hne, hnot_le, isHallSubgroup_conjugate hH1 hH2, exists_conj_le_isHallSubgroup hH1 hpiK⟩

example :
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 3 || p == 5) H) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 5) H) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 3) H ∧ Nat.card H = 12) :=
  alternatingGroup_fin5_hall_failure_and_witness

/-! ### 3. Finite-field `Z(SL₂(F))` and `PSL₂(F)` cardinalities and 5-way dichotomy -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) = 1 ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
    Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    ¬ IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ≠ ⊤ ∧
    commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) ≠ ⊤ := by
  have hc := card_center_sl2_and_psl2 (ZMod 2)
  have hd := psl2_and_sl2_finite_field_dichotomy (ZMod 2)
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨?_, ?_, hd.right.left.mpr (by omega), hd.right.right.left.mpr (by omega),
    fun hs => by have := hd.left.mp hs; omega,
    fun hp => by have := hd.right.right.right.left.mp hp; omega,
    fun hp => by have := hd.right.right.right.right.mp hp; omega⟩
  · have hz := hc.left
    rw [hchar] at hz
    exact hz
  · have hp : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) =
        if ringChar (ZMod 2) = 2 then Fintype.card (ZMod 2) * (Fintype.card (ZMod 2) ^ 2 - 1)
        else Fintype.card (ZMod 2) * (Fintype.card (ZMod 2) ^ 2 - 1) / 2 := hc.right
    rw [hchar, hq] at hp
    exact hp

example :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = 2 ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) = 12 ∧
    Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    ¬ IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ≠ ⊤ ∧
    commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) ≠ ⊤ := by
  have hc := card_center_sl2_and_psl2 (ZMod 3)
  have hd := psl2_and_sl2_finite_field_dichotomy (ZMod 3)
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨?_, ?_, hd.right.left.mpr (by omega), hd.right.right.left.mpr (by omega),
    fun hs => by have := hd.left.mp hs; omega,
    fun hp => by have := hd.right.right.right.left.mp hp; omega,
    fun hp => by have := hd.right.right.right.right.mp hp; omega⟩
  · have hz := hc.left
    rw [hchar] at hz
    exact hz
  · have hp : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) =
        if ringChar (ZMod 3) = 2 then Fintype.card (ZMod 3) * (Fintype.card (ZMod 3) ^ 2 - 1)
        else Fintype.card (ZMod 3) * (Fintype.card (ZMod 3) ^ 2 - 1) / 2 := hc.right
    rw [hchar, hq] at hp
    exact hp

example :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) Cslib.GF4)) = 1 ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) Cslib.GF4) = 60 ∧
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) Cslib.GF4) ∧
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) Cslib.GF4) ∧
    ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) Cslib.GF4) ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) Cslib.GF4) = ⊤ ∧
    commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) Cslib.GF4) = ⊤ := by
  have hc := card_center_sl2_and_psl2 Cslib.GF4
  have hd := psl2_and_sl2_finite_field_dichotomy Cslib.GF4
  have hq : Fintype.card Cslib.GF4 = 4 := by decide
  have hchar : ringChar Cslib.GF4 = 2 := by
    have h2 : ((2 : ℕ) : Cslib.GF4) = 0 := by decide
    have hdvd : ringChar Cslib.GF4 ∣ 2 := (ringChar.spec Cslib.GF4 2).mp h2
    rcases CharP.char_is_prime_or_zero Cslib.GF4 (ringChar Cslib.GF4) with hp | hz
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    · rw [hz, zero_dvd_iff] at hdvd
      omega
  refine ⟨?_, ?_, hd.left.mpr (by omega),
    fun hs => by have := hd.right.left.mp hs; omega,
    fun hs => by have := hd.right.right.left.mp hs; omega,
    hd.right.right.right.left.mpr (by omega),
    hd.right.right.right.right.mpr (by omega)⟩
  · have hz := hc.left
    rw [hchar] at hz
    exact hz
  · have hp : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) Cslib.GF4) =
        if ringChar Cslib.GF4 = 2 then Fintype.card Cslib.GF4 * (Fintype.card Cslib.GF4 ^ 2 - 1)
        else Fintype.card Cslib.GF4 * (Fintype.card Cslib.GF4 ^ 2 - 1) / 2 := hc.right
    rw [hchar, hq] at hp
    exact hp

example :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = 2 ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = 60 ∧
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ ∧
    commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ := by
  have hc := card_center_sl2_and_psl2 (ZMod 5)
  have hd := psl2_and_sl2_finite_field_dichotomy (ZMod 5)
  have hchar : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
  have hq : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  refine ⟨?_, ?_, hd.left.mpr (by omega),
    fun hs => by have := hd.right.left.mp hs; omega,
    fun hs => by have := hd.right.right.left.mp hs; omega,
    hd.right.right.right.left.mpr (by omega),
    hd.right.right.right.right.mpr (by omega)⟩
  · have hz := hc.left
    rw [hchar] at hz
    exact hz
  · have hp : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) =
        if ringChar (ZMod 5) = 2 then Fintype.card (ZMod 5) * (Fintype.card (ZMod 5) ^ 2 - 1)
        else Fintype.card (ZMod 5) * (Fintype.card (ZMod 5) ^ 2 - 1) / 2 := hc.right
    rw [hchar, hq] at hp
    exact hp

example :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7))) = 2 ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 ∧
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ∧
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ∧
    ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) = ⊤ ∧
    commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = ⊤ := by
  have hc := card_center_sl2_and_psl2 (ZMod 7)
  have hd := psl2_and_sl2_finite_field_dichotomy (ZMod 7)
  have hchar : ringChar (ZMod 7) = 7 := ZMod.ringChar_zmod_n 7
  have hq : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  refine ⟨?_, ?_, hd.left.mpr (by omega),
    fun hs => by have := hd.right.left.mp hs; omega,
    fun hs => by have := hd.right.right.left.mp hs; omega,
    hd.right.right.right.left.mpr (by omega),
    hd.right.right.right.right.mpr (by omega)⟩
  · have hz := hc.left
    rw [hchar] at hz
    exact hz
  · have hp : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) =
        if ringChar (ZMod 7) = 2 then Fintype.card (ZMod 7) * (Fintype.card (ZMod 7) ^ 2 - 1)
        else Fintype.card (ZMod 7) * (Fintype.card (ZMod 7) ^ 2 - 1) / 2 := hc.right
    rw [hchar, hq] at hp
    exact hp

end CslibFrontierTests.Foundations.GroupTheory.HallAndPSL2
