/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.JordanHolderSchreierSchurZassenhausAndFitting
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Tests for `JordanHolderSchreierSchurZassenhausAndFitting`

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
concrete binder-free witnesses exercising every theorem on nontrivial inputs:
- Trivial group `Unit`: length-`0` composition series and Fitting self-centralizer.
- `QuaternionGroup 2` (`Q_8`): nontrivial `zassenhausButterflyEquiv_apply` mapping a non-identity
  coset to a non-identity coset across distinct quotients `(Hj ⊔ Hi) ⧸ Hj ≃* Hi ⧸ Z`, sharp Fitting
  class-`1 + 1 = 2` bound, `fittingSubgrp` characteristicity, and non-coprime Schur–Zassenhaus
  counterexample (no proper nontrivial subgroup of `Q_8` admits a complement).
- `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 6)`: non-coprime `ZMod 4` counterexample and
  two DISTINCT composition series (`⊥ ⊴ ⟨2⟩ ⊴ ⊤` vs. `⊥ ⊴ ⟨3⟩ ⊴ ⊤`) compared via
  `jordan_holder_uniqueness`.
- `Equiv.Perm (Fin 3)` (`S_3`) and `S_3 × C_5`: `schreier_subnormal_refinement` preserving BOTH
  `IsRefinement` conjuncts, `schur_zassenhaus_conjugate` on explicit distinct complements `H₁ ≠ H₂`
  and on non-abelian solvable `N ≃* S_3` (`Or.inl`), prime-cyclic composition characterizations, and
  Fitting self-centralizer.
- `alternatingGroup (Fin 5)` (`A_5`) and `A_5 × C_7`: general simple non-solvable
  `fittingSubgrp = ⊥` and centralizer failure, length-`1` composition series, and
  `schur_zassenhaus_conjugate` on non-solvable `N ≃* A_5` with solvable quotient `C_7` (`Or.inr`).
- `Equiv.Perm (Fin 4)` (`S_4`) and `Q_8 × C_3`: nontrivial `O_2(S_4) ≠ ⊥`, Fitting `iSup`
  decomposition, and nontrivial elementwise commutativity between `O_2(Q_8 × C_3) ≠ ⊥` and
  `O_3(Q_8 × C_3) ≠ ⊥`.
- Exhaustive `#guard_msgs #print axioms` guards for all 39 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.Tests

open Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

/-! ### 1. Trivial group `Unit` -/

/-- Witness on `Unit`: length-`0` composition series, solvability, and Fitting self-centralizer. -/
example :
    (∃ S : SubnormalChain Unit, S.IsComposition ∧ S.series.length = 0) ∧
      Group.IsSolvable Unit ∧
      Subgroup.centralizer (fittingSubgrp Unit : Set Unit) ≤ fittingSubgrp Unit := by
  obtain ⟨S, hS⟩ := exists_composition_subnormalChain Unit
  have h0 : S.series.length = 0 :=
    (SubnormalChain.length_eq_zero_iff_subsingleton hS).mpr inferInstance
  have hsolv : Group.IsSolvable Unit := Group.isSolvable_of_comm fun a b => Subsingleton.elim _ _
  exact ⟨⟨S, hS, h0⟩, hsolv, fitting_centralizer_le_of_isSolvable Unit⟩

/-! ### 2. `QuaternionGroup 2` (`Q_8`): nontrivial butterfly, sharp Fitting, non-coprime failure -/

private theorem q8_hi_mem (x : QuaternionGroup 2) :
    x ∈ Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ↔
      x = .a 0 ∨ x = .a 1 ∨ x = .a 2 ∨ x = .a 3 := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h4 : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (4 : ℤ) = 1 := rfl
    have hdiv : k = 4 * (k / 4) + k % 4 := by omega
    rw [hdiv, zpow_add, zpow_mul, h4, one_zpow, one_mul]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (Subgroup.zpowers _).one_mem
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private theorem q8_hj_mem (x : QuaternionGroup 2) :
    x ∈ Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) ↔
      x = .a 0 ∨ x = .xa 0 ∨ x = .a 2 ∨ x = .xa 2 := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h4 : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ (4 : ℤ) = 1 := rfl
    have hdiv : k = 4 * (k / 4) + k % 4 := by omega
    rw [hdiv, zpow_add, zpow_mul, h4, one_zpow, one_mul]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (Subgroup.zpowers _).one_mem
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private theorem q8_center_mem (x : QuaternionGroup 2) :
    x ∈ Subgroup.center (QuaternionGroup 2) ↔ x = .a 0 ∨ x = .a 2 := by
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    cases x with
    | a i =>
      fin_cases i
      · exact Or.inl rfl
      · exfalso; have h := hx (QuaternionGroup.xa 0)
        exact (by decide : (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.a 1 ≠
          QuaternionGroup.a 1 * QuaternionGroup.xa 0) h
      · exact Or.inr rfl
      · exfalso; have h := hx (QuaternionGroup.xa 0)
        exact (by decide : (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.a 3 ≠
          QuaternionGroup.a 3 * QuaternionGroup.xa 0) h
    | xa i =>
      exfalso; have h := hx (QuaternionGroup.a 1)
      fin_cases i <;> revert h <;> decide
  · rintro (rfl | rfl)
    · exact (Subgroup.center _).one_mem
    · rw [Subgroup.mem_center_iff]
      intro g
      cases g with
      | a i => fin_cases i <;> decide
      | xa i => fin_cases i <;> decide

private theorem q8_hi_normal :
    (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).Normal := by
  constructor; intro a ha g
  rw [q8_hi_mem] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl <;>
    cases g with | a i => fin_cases i <;> decide | xa i => fin_cases i <;> decide

private theorem q8_hj_normal :
    (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2)).Normal := by
  constructor; intro a ha g
  rw [q8_hj_mem] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl <;>
    cases g with | a i => fin_cases i <;> decide | xa i => fin_cases i <;> decide

/-- Witness on `QuaternionGroup 2` (`Q_8`):
1. **Nontrivial Zassenhaus Butterfly**: `A₀ = Hj ⊴ A = ⊤` and `B₀ = Z ⊴ B = Hi` give distinct
   upper subgroups `Hj ⊔ Hi = ⊤ ≠ Hi = Z ⊔ Hi`, and `zassenhausButterflyEquiv_apply` evaluates
   at non-identity `a = xa 0 ∈ Hj`, `b = a 2 ∈ Z`, `x = a 1 ∈ ⊤ ⊓ Hi` to a NON-IDENTITY coset
   `[b * x] ≠ 1` in the nontrivial quotient `Hi ⧸ Z`.
2. Sharp Fitting class-`1 + 1 = 2` bound (`fitting_sup_lowerCentralSeries_eq_bot`,
   `fitting_sup_isNilpotent`), `Subgroup.Characteristic` on `fittingSubgrp (QuaternionGroup 2)`,
   and `fittingSubgrp (QuaternionGroup 2) = ⊤`.
3. Non-coprime Schur–Zassenhaus counterexample: no proper nontrivial subgroup of `Q_8` (in
   particular `Z(Q_8)` of card `2`, index `4`, gcd `2`) admits a complement. -/
example :
    Fintype.card (QuaternionGroup 2) = 8 ∧
      (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 ∧
      (let Hi : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
       let Hj : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.xa 0)
       let Z : Subgroup (QuaternionGroup 2) := Subgroup.center (QuaternionGroup 2)
       haveI : (Hj.subgroupOf ⊤).Normal := q8_hj_normal.comap _
       haveI : (Z.subgroupOf Hi).Normal := (inferInstance : Z.Normal).comap _
       have hZ_le_Hi : Z ≤ Hi := fun x hx => by
         rcases (q8_center_mem x).mp hx with rfl | rfl
         · exact Hi.one_mem
         · exact (q8_hi_mem (.a 2)).mpr (Or.inr (Or.inr (Or.inl rfl)))
       letI := zassenhaus_butterfly_normal_left Hj ⊤ Z Hi le_top hZ_le_Hi
       letI := zassenhaus_butterfly_normal_right Hj ⊤ Z Hi le_top hZ_le_Hi
       have ha : (QuaternionGroup.xa 0 : QuaternionGroup 2) ∈ Hj :=
         (q8_hj_mem (.xa 0)).mpr (Or.inr (Or.inl rfl))
       have hb : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ Z :=
         (q8_center_mem (.a 2)).mpr (Or.inr rfl)
       have hx : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ (⊤ : Subgroup _) ⊓ Hi :=
         ⟨Subgroup.mem_top _, (q8_hi_mem (.a 1)).mpr (Or.inr (Or.inl rfl))⟩
       zassenhausButterflyEquiv Hj ⊤ Z Hi le_top hZ_le_Hi
           (QuotientGroup.mk
             ⟨QuaternionGroup.xa 0 * QuaternionGroup.a 1,
               Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hx)⟩) =
         QuotientGroup.mk
           ⟨QuaternionGroup.a 2 * QuaternionGroup.a 1,
             Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ ∧
       (QuotientGroup.mk
           ⟨QuaternionGroup.a 2 * QuaternionGroup.a 1,
             Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ :
           ↥(Z ⊔ (⊤ ⊓ Hi)) ⧸ (Z ⊔ (Hj ⊓ Hi)).subgroupOf (Z ⊔ (⊤ ⊓ Hi))) ≠ 1) ∧
      (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ⊔
          Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) = ⊤) ∧
      Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(Subgroup.zpowers
          (QuaternionGroup.a 1 : QuaternionGroup 2) ⊔
          Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2))) 2 = ⊥ ∧
      Group.IsNilpotent (QuaternionGroup 2) ∧
      fittingSubgrp (QuaternionGroup 2) = ⊤ ∧
      (fittingSubgrp (QuaternionGroup 2)).Characteristic ∧
      (¬ ∃ H : Subgroup (QuaternionGroup 2),
        (Subgroup.center (QuaternionGroup 2)).IsComplement' H) ∧
      (∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → K ≠ ⊤ →
        ¬ ∃ H : Subgroup (QuaternionGroup 2), IsCompl K H) := by
  let Hi : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
  let Hj : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.xa 0)
  let Z : Subgroup (QuaternionGroup 2) := Subgroup.center (QuaternionGroup 2)
  have hHi_norm : Hi.Normal := q8_hi_normal
  have hHj_norm : Hj.Normal := q8_hj_normal
  have hZ_le_Hi : Z ≤ Hi := fun x hx => by
    rcases (q8_center_mem x).mp hx with rfl | rfl
    · exact Hi.one_mem
    · exact (q8_hi_mem (.a 2)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hHj_inf_Hi : Hj ⊓ Hi = Z := by
    ext x
    rw [Subgroup.mem_inf, q8_hj_mem, q8_hi_mem, q8_center_mem]
    cases x with
    | a i => fin_cases i <;> decide
    | xa i => fin_cases i <;> decide
  have hbut_ne_one :
      letI : (Hj.subgroupOf ⊤).Normal := hHj_norm.comap _
      letI : (Z.subgroupOf Hi).Normal := (inferInstance : Z.Normal).comap _
      letI := zassenhaus_butterfly_normal_right Hj ⊤ Z Hi le_top hZ_le_Hi
      (QuotientGroup.mk
        ⟨QuaternionGroup.a 2 * QuaternionGroup.a 1,
          Subgroup.mul_mem _
            (Subgroup.mem_sup_left ((q8_center_mem (.a 2)).mpr (Or.inr rfl)))
            (Subgroup.mem_sup_right
              ⟨Subgroup.mem_top _, (q8_hi_mem (.a 1)).mpr (Or.inr (Or.inl rfl))⟩)⟩ :
        ↥(Z ⊔ (⊤ ⊓ Hi)) ⧸ (Z ⊔ (Hj ⊓ Hi)).subgroupOf (Z ⊔ (⊤ ⊓ Hi))) ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff] at h1
    change QuaternionGroup.a 2 * QuaternionGroup.a 1 ∈ Z ⊔ (Hj ⊓ Hi) at h1
    rw [hHj_inf_Hi, sup_idem, q8_center_mem] at h1
    rcases h1 with h | h <;> exact absurd h (by decide)
  have hsup_top : Hi ⊔ Hj = ⊤ := by
    apply le_antisymm le_top
    intro x _
    cases x with
    | a i => exact Subgroup.mem_sup_left (by fin_cases i <;> rw [q8_hi_mem] <;> decide)
    | xa i =>
      fin_cases i
      · exact Subgroup.mem_sup_right ((q8_hj_mem (.xa 0)).mpr (Or.inr (Or.inl rfl)))
      · change QuaternionGroup.xa (1 : ZMod 4) ∈ Hi ⊔ Hj
        have : (QuaternionGroup.xa 1 : QuaternionGroup 2) =
            QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
        rw [this]
        exact Subgroup.mul_mem _
          (Subgroup.mem_sup_right ((q8_hj_mem (.xa 0)).mpr (Or.inr (Or.inl rfl))))
          (Subgroup.mem_sup_left ((q8_hi_mem (.a 1)).mpr (Or.inr (Or.inl rfl))))
      · exact Subgroup.mem_sup_right ((q8_hj_mem (.xa 2)).mpr (Or.inr (Or.inr (Or.inr rfl))))
      · change QuaternionGroup.xa (3 : ZMod 4) ∈ Hi ⊔ Hj
        have : (QuaternionGroup.xa 3 : QuaternionGroup 2) =
            QuaternionGroup.xa 2 * QuaternionGroup.a 1 := by decide
        rw [this]
        exact Subgroup.mul_mem _
          (Subgroup.mem_sup_right ((q8_hj_mem (.xa 2)).mpr (Or.inr (Or.inr (Or.inr rfl)))))
          (Subgroup.mem_sup_left ((q8_hi_mem (.a 1)).mpr (Or.inr (Or.inl rfl))))
  have hHi_lcs1 : Subgroup.lowerCentralSeries (⊤ : Subgroup Hi) 1 = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro ⟨x, hx⟩ _ ⟨y, hy⟩ _
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    change x * y * x⁻¹ * y⁻¹ = 1
    rw [q8_hi_mem] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hHj_lcs1 : Subgroup.lowerCentralSeries (⊤ : Subgroup Hj) 1 = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro ⟨x, hx⟩ _ ⟨y, hy⟩ _
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    change x * y * x⁻¹ * y⁻¹ = 1
    rw [q8_hj_mem] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hsup_lcs2 : Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(Hi ⊔ Hj)) 2 = ⊥ :=
    fitting_sup_lowerCentralSeries_eq_bot Hi Hj hHi_lcs1 hHj_lcs1
  have hsup_nilp : Group.IsNilpotent ↥(Hi ⊔ Hj) :=
    fitting_sup_isNilpotent Hi Hj
      (Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨1, hHi_lcs1⟩)
      (Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨1, hHj_lcs1⟩)
  have hQ8_nilp : Group.IsNilpotent (QuaternionGroup 2) := by
    rw [hsup_top] at hsup_nilp
    exact Group.nilpotent_of_mulEquiv Subgroup.topEquiv
  have hF_top : fittingSubgrp (QuaternionGroup 2) = ⊤ := by
    apply le_antisymm le_top
    have htop_nilp : Group.IsNilpotent (⊤ : Subgroup (QuaternionGroup 2)) :=
      Group.nilpotent_of_mulEquiv Subgroup.topEquiv.symm
    exact (le_fittingSubgrp_iff_isNilpotent Subgroup.normal_top).mp htop_nilp
  -- Non-coprime Schur–Zassenhaus counterexample on `Q_8`:
  have ha2_mem : ∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → QuaternionGroup.a 2 ∈ K := by
    intro K hKne
    have hex : ∃ x ∈ K, x ≠ (1 : QuaternionGroup 2) := by
      by_contra hall
      push Not at hall
      apply hKne
      apply le_antisymm ?_ bot_le
      intro x hx
      exact Subgroup.mem_bot.mpr (hall x hx)
    obtain ⟨x, hxK, hx1⟩ := hex
    cases x with
    | a i =>
      fin_cases i
      · exact absurd rfl hx1
      · exact K.mul_mem hxK hxK
      · exact hxK
      · exact K.mul_mem hxK hxK
    | xa i =>
      have hsq : QuaternionGroup.xa i * QuaternionGroup.xa i = QuaternionGroup.a 2 := by
        fin_cases i <;> decide
      exact hsq ▸ K.mul_mem hxK hxK
  have hall_no : ∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → K ≠ ⊤ →
      ¬ ∃ H : Subgroup (QuaternionGroup 2), IsCompl K H := by
    rintro K hKbot hKtop ⟨H, hH⟩
    have hHbot : H ≠ ⊥ := fun hbot => hKtop (by simpa [hbot] using hH.sup_eq_top)
    have hmem : QuaternionGroup.a 2 ∈ K ⊓ H := ⟨ha2_mem K hKbot, ha2_mem H hHbot⟩
    rw [disjoint_iff.mp hH.disjoint, Subgroup.mem_bot] at hmem
    exact (by decide : QuaternionGroup.a (2 : ZMod 4) ≠ (1 : QuaternionGroup 2)) hmem
  have hZ_ne_bot : Z ≠ ⊥ := fun hbot =>
    (by decide : QuaternionGroup.a (2 : ZMod 4) ≠ (1 : QuaternionGroup 2))
      (Subgroup.mem_bot.mp (hbot ▸ (q8_center_mem (.a 2)).mpr (Or.inr rfl)))
  have hZ_ne_top : Z ≠ ⊤ := fun htop => by
    have hmem : QuaternionGroup.a 1 ∈ Z := htop.symm ▸ Subgroup.mem_top _
    rcases (q8_center_mem (.a 1)).mp hmem with h | h <;> exact absurd h (by decide)
  refine ⟨QuaternionGroup.card, by decide, ⟨?_, hbut_ne_one⟩, hsup_top, hsup_lcs2, hQ8_nilp,
    hF_top, inferInstance, fun ⟨H, hH⟩ => hall_no Z hZ_ne_bot hZ_ne_top ⟨H, hH.isCompl⟩, hall_no⟩
  exact zassenhausButterflyEquiv_apply Hj ⊤ Z Hi le_top hZ_le_Hi
    ((q8_hj_mem (.xa 0)).mpr (Or.inr (Or.inl rfl)))
    ((q8_center_mem (.a 2)).mpr (Or.inr rfl))
    ⟨Subgroup.mem_top _, (q8_hi_mem (.a 1)).mpr (Or.inr (Or.inl rfl))⟩

/-! ### 3. `ZMod 4` non-coprime counterexample & two DISTINCT composition series in `ZMod 6` -/

/-- Non-coprime Schur–Zassenhaus counterexample on `Multiplicative (ZMod 4)` (moved from library)
and two DISTINCT composition series of `Multiplicative (ZMod 6)` (`⊥ ⊴ ⟨2⟩ ⊴ ⊤` vs. `⊥ ⊴ ⟨3⟩ ⊴ ⊤`)
verified equivalent via `jordan_holder_uniqueness`. -/
example :
    (let N4 : Subgroup (Multiplicative (ZMod 4)) :=
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4));
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), N4.IsComplement' H) ∧
      (∃ (S₁ S₂ : SubnormalChain (Multiplicative (ZMod 6)))
          (h1 : S₁.series.length = 2) (h2 : S₂.series.length = 2),
        S₁.IsComposition ∧ S₂.IsComposition ∧
          S₁.series ⟨1, by omega⟩ ≠ S₂.series ⟨1, by omega⟩ ∧
          S₁.IsEquivalent S₂) := by
  constructor
  · dsimp only
    let N4 : Subgroup (Multiplicative (ZMod 4)) :=
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    rintro ⟨H, hH⟩
    have hZ4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 4
    have hN4_card : Nat.card N4 = 2 := by
      have h2_mem : ∀ x : Multiplicative (ZMod 4),
          x ∈ N4 ↔ x = .ofAdd 0 ∨ x = .ofAdd 2 := fun x => by
        constructor
        · intro hx
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          have hdiv : k = 2 * (k / 2) + k % 2 := by omega
          have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := rfl
          rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
          rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h]
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact N4.one_mem
          · exact Subgroup.mem_zpowers _
      let e : N4 ≃ Bool :=
        { toFun := fun ⟨x, _⟩ => decide (x = Multiplicative.ofAdd (2 : ZMod 4))
          invFun := fun b =>
            if b then ⟨Multiplicative.ofAdd (2 : ZMod 4), Subgroup.mem_zpowers _⟩
            else ⟨1, N4.one_mem⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases (h2_mem x).mp hx with rfl | rfl <;> apply Subtype.ext <;> rfl
          right_inv := fun b => by cases b <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
    have hidx : N4.index = 2 := by have := N4.card_mul_index; rw [hN4_card, hZ4] at this; omega
    have hHcard : Nat.card H = 2 := by rw [← hH.symm.index_eq_card, hidx]
    have hHnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hxH⟩, hx_ne⟩ := exists_ne (1 : H)
    have hx_ne1 : x ≠ 1 := fun h => hx_ne (Subtype.ext h)
    have hmem2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ H := by
      generalize ha_eq : Multiplicative.toAdd x = a
      have ha0 : a ≠ 0 := fun h0 => hx_ne1 (Multiplicative.toAdd.injective (ha_eq.trans h0))
      fin_cases a
      · exact absurd rfl ha0
      · have hx_eq : x = Multiplicative.ofAdd (1 : ZMod 4) := Multiplicative.toAdd.injective ha_eq
        exact (show x * x = Multiplicative.ofAdd (2 : ZMod 4) by rw [hx_eq]; rfl) ▸
          H.mul_mem hxH hxH
      · have hx_eq : x = Multiplicative.ofAdd (2 : ZMod 4) := Multiplicative.toAdd.injective ha_eq
        exact hx_eq ▸ hxH
      · have hx_eq : x = Multiplicative.ofAdd (3 : ZMod 4) := Multiplicative.toAdd.injective ha_eq
        exact (show x * x = Multiplicative.ofAdd (2 : ZMod 4) by rw [hx_eq]; rfl) ▸
          H.mul_mem hxH hxH
    have hinf : Multiplicative.ofAdd (2 : ZMod 4) ∈ N4 ⊓ H := ⟨Subgroup.mem_zpowers _, hmem2⟩
    rw [disjoint_iff.mp hH.disjoint, Subgroup.mem_bot] at hinf
    exact (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ (1 : Multiplicative (ZMod 4))) hinf
  · -- Two DISTINCT composition series of `Multiplicative (ZMod 6)`:
    let G6 := Multiplicative (ZMod 6)
    let K3 : Subgroup G6 := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
    let K2 : Subgroup G6 := Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
    have hK3_mem : ∀ x : G6, x ∈ K3 ↔ x = .ofAdd 0 ∨ x = .ofAdd 2 ∨ x = .ofAdd 4 := fun x => by
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have h3 : (Multiplicative.ofAdd (2 : ZMod 6)) ^ (3 : ℤ) = 1 := rfl
        have hdiv : k = 3 * (k / 3) + k % 3 := by omega
        rw [hdiv, zpow_add, zpow_mul, h3, one_zpow, one_mul]
        rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact K3.one_mem
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hK2_mem : ∀ x : G6, x ∈ K2 ↔ x = .ofAdd 0 ∨ x = .ofAdd 3 := fun x => by
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have h2 : (Multiplicative.ofAdd (3 : ZMod 6)) ^ (2 : ℤ) = 1 := rfl
        have hdiv : k = 2 * (k / 2) + k % 2 := by omega
        rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
        rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact K2.one_mem
        · exact ⟨1, rfl⟩
    have hcardG6 : Nat.card G6 = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 6
    have hcardK3 : Nat.card K3 = 3 := by
      let e : K3 ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ =>
            if x = .ofAdd 0 then 0 else if x = .ofAdd 2 then 1 else 2
          invFun := fun i => match i with
            | ⟨0, _⟩ => ⟨.ofAdd 0, K3.one_mem⟩
            | ⟨1, _⟩ => ⟨.ofAdd 2, ⟨1, rfl⟩⟩
            | ⟨2, _⟩ => ⟨.ofAdd 4, ⟨2, rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases (hK3_mem x).mp hx with rfl | rfl | rfl <;> apply Subtype.ext <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardK2 : Nat.card K2 = 2 := by
      let e : K2 ≃ Bool :=
        { toFun := fun ⟨x, _⟩ => decide (x = .ofAdd 3)
          invFun := fun b => if b then ⟨.ofAdd 3, ⟨1, rfl⟩⟩ else ⟨.ofAdd 0, K2.one_mem⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases (hK2_mem x).mp hx with rfl | rfl <;> apply Subtype.ext <;> rfl
          right_inv := fun b => by cases b <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
    let mkChain : (M : Subgroup G6) → SubnormalChain G6 := fun M =>
      { series :=
          { length := 2
            toFun := fun k => match k with
              | ⟨0, _⟩ => ⊥
              | ⟨1, _⟩ => M
              | ⟨_ + 2, _⟩ => ⊤
            step := fun i => match i with
              | ⟨0, _⟩ => ⟨bot_le, inferInstance⟩
              | ⟨1, _⟩ => ⟨le_top, inferInstance⟩ }
        head_eq_bot := rfl
        last_eq_top := rfl }
    have hcomp_of_prime : ∀ (M : Subgroup G6) (p q : ℕ), p.Prime → q.Prime →
        Nat.card M = p → p * q = 6 → (mkChain M).IsComposition := by
      intro M p q hp hq hMp hpq i
      have : Fact p.Prime := ⟨hp⟩
      have : Fact q.Prime := ⟨hq⟩
      fin_cases i
      · have hcard0 : Nat.card ((mkChain M).factor (0 : Fin 2)) = p := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
            ((⊥ : Subgroup G6).subgroupOf M)
          have hbot : Nat.card ((⊥ : Subgroup G6).subgroupOf M) = 1 :=
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe bot_le).toEquiv).trans
              (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩)
          rw [hbot, mul_one] at hmul
          exact hmul.symm.trans hMp
        exact CommGroup.is_simple_iff_prime_card.mpr (hcard0.symm ▸ hp)
      · have hcard1 : Nat.card ((mkChain M).factor (1 : Fin 2)) = q := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
            (M.subgroupOf (⊤ : Subgroup G6))
          have hsub : Nat.card (M.subgroupOf (⊤ : Subgroup G6)) = p :=
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_top).toEquiv).trans hMp
          have htop : Nat.card (⊤ : Subgroup G6) = 6 :=
            (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hcardG6
          rw [hsub, htop] at hmul
          have hq' : Nat.card ((mkChain M).factor (1 : Fin 2)) * p = q * p := by
            change Nat.card ((⊤ : Subgroup G6) ⧸ M.subgroupOf ⊤) * p = q * p
            exact hmul.symm.trans (hpq.symm.trans (mul_comm p q))
          exact Nat.eq_of_mul_eq_mul_right hp.pos hq'
        exact CommGroup.is_simple_iff_prime_card.mpr (hcard1.symm ▸ hq)
    let S₁ := mkChain K3
    let S₂ := mkChain K2
    have hS₁ : S₁.IsComposition :=
      hcomp_of_prime K3 3 2 Nat.prime_three Nat.prime_two hcardK3 rfl
    have hS₂ : S₂.IsComposition :=
      hcomp_of_prime K2 2 3 Nat.prime_two Nat.prime_three hcardK2 rfl
    have hne : S₁.series ⟨1, by decide⟩ ≠ S₂.series ⟨1, by decide⟩ := fun h => by
      change K3 = K2 at h
      have hmem : Multiplicative.ofAdd (2 : ZMod 6) ∈ K2 := h ▸ Subgroup.mem_zpowers _
      rcases (hK2_mem (.ofAdd 2)).mp hmem with h1 | h1 <;> exact absurd h1 (by decide)
    exact ⟨S₁, S₂, rfl, rfl, hS₁, hS₂, hne, jordan_holder_uniqueness S₁ S₂ hS₁ hS₂⟩

/-! ### 4. `S_3` (`IsRefinement`, `H₁ ≠ H₂` conjugacy) and non-abelian `Or.inl` (`S_3 × C_5`) -/

/-- Witness on `S_3 = Equiv.Perm (Fin 3)` and `S_3 × C_5`:
1. `schreier_subnormal_refinement` preserving BOTH `IsRefinement` conjuncts and equivalence.
2. `schur_zassenhaus_conjugate` on `A_3 ⊴ S_3` with TWO EXPLICIT DISTINCT complements `H₁ ≠ H₂`.
3. `schur_zassenhaus_conjugate` on NON-ABELIAN solvable `N ≃* S_3 ⊴ S_3 × C_5` (`Or.inl`).
4. Both `isSolvable_iff_forall_composition_prime_cyclic` and
   `isSolvable_iff_exists_composition_prime_cyclic`, `subnormalChain_card_prod`, and
   `fitting_centralizer_le_of_isSolvable`. -/
example :
    (let C1 : SubnormalChain (Equiv.Perm (Fin 3)) :=
        { series :=
            { length := 2
              toFun := fun k => match k with
                | ⟨0, _⟩ => ⊥ | ⟨1, _⟩ => alternatingGroup (Fin 3) | ⟨_ + 2, _⟩ => ⊤
              step := fun i => match i with
                | ⟨0, _⟩ => ⟨bot_le, Subgroup.normal_bot.comap _⟩
                | ⟨1, _⟩ => ⟨le_top, (inferInstance : (alternatingGroup (Fin 3)).Normal).comap _⟩ }
          head_eq_bot := rfl
          last_eq_top := rfl }
     let C2 : SubnormalChain (Equiv.Perm (Fin 3)) :=
        { series :=
            { length := 1
              toFun := fun k => match k with | ⟨0, _⟩ => ⊥ | ⟨_ + 1, _⟩ => ⊤
              step := fun i => match i with
                | ⟨0, _⟩ => ⟨bot_le, Subgroup.normal_bot.comap _⟩ }
          head_eq_bot := rfl
          last_eq_top := rfl }
     ∃ S' T' : SubnormalChain (Equiv.Perm (Fin 3)),
       C1.IsRefinement S' ∧ C2.IsRefinement T' ∧ S'.IsEquivalent T') ∧
      (let H₁ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
       let H₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
       H₁ ≠ H₂ ∧
         (alternatingGroup (Fin 3)).IsComplement' H₁ ∧
         (alternatingGroup (Fin 3)).IsComplement' H₂ ∧
         ∃ a ∈ alternatingGroup (Fin 3), H₂ = H₁.map (MulAut.conj a).toMonoidHom) ∧
      (let N : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) :=
         (⊤ : Subgroup (Equiv.Perm (Fin 3))).prod ⊥
       let H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) :=
         (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤
       (∃ x y : N, x * y ≠ y * x) ∧ Group.IsSolvable N ∧
         ∃ a ∈ N, H = H.map (MulAut.conj a).toMonoidHom) ∧
      (∀ S : SubnormalChain (Equiv.Perm (Fin 3)), S.IsComposition →
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime) ∧
      (∃ S : SubnormalChain (Equiv.Perm (Fin 3)), S.IsComposition ∧
        ∏ i : Fin S.series.length, Nat.card (S.factor i) = 6 ∧
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime) ∧
      Subgroup.centralizer (fittingSubgrp (Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) ≤
        fittingSubgrp (Equiv.Perm (Fin 3)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    have h := card_alternatingGroup (α := Fin 3)
    simp only [Fintype.card_fin] at h; exact h
  have hidxA3 : (alternatingGroup (Fin 3)).index = 2 := by
    have hmul := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardA3, hcardS3] at hmul; omega
  have hcop : Nat.Coprime (Nat.card (alternatingGroup (Fin 3)))
      (alternatingGroup (Fin 3)).index := by
    rw [hcardA3, hidxA3]; decide
  have hsolvS3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hsolvA3 : Group.IsSolvable (alternatingGroup (Fin 3)) :=
    alternatingGroup.isSolvable (by simp)
  -- Explicit distinct complements `H₁ ≠ H₂` of `A_3` in `S_3`:
  have hswap_comp : ∀ (σ : Equiv.Perm (Fin 3)), σ * σ = 1 → Equiv.Perm.sign σ = -1 →
      (alternatingGroup (Fin 3)).IsComplement' (Subgroup.zpowers σ) := by
    intro σ hsq hsign
    have hmem : ∀ x : Equiv.Perm (Fin 3), x ∈ Subgroup.zpowers σ ↔ x = 1 ∨ x = σ := fun x => by
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have h2 : σ ^ (2 : ℤ) = 1 := by change σ ^ (2 : ℕ) = 1; rw [sq, hsq]
        have hdiv : k = 2 * (k / 2) + k % 2 := by omega
        rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
        rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr (zpow_one σ)
      · rintro (rfl | hx)
        · exact (Subgroup.zpowers σ).one_mem
        · exact hx ▸ Subgroup.mem_zpowers σ
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff]
      apply le_antisymm ?_ bot_le
      intro x ⟨hxA, hxH⟩
      rcases (hmem x).mp hxH with rfl | hx
      · exact Subgroup.mem_bot.mpr rfl
      · exfalso
        have h1 : Equiv.Perm.sign σ = 1 := hx ▸ hxA
        rw [hsign] at h1
        exact (by decide : (-1 : ℤˣ) ≠ 1) h1
    · rw [← Subgroup.normal_mul]
      ext x
      simp only [SetLike.mem_coe, iff_true, Set.mem_univ]
      by_cases hx : Equiv.Perm.sign x = 1
      · exact Subgroup.mem_sup_left hx
      · have hxneg : Equiv.Perm.sign x = -1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h | h
          · exact absurd h hx
          · exact h
        have hxs : x * σ ∈ alternatingGroup (Fin 3) := by
          change Equiv.Perm.sign (x * σ) = 1
          rw [map_mul, hxneg, hsign]; decide
        have hEq : x = (x * σ) * σ := by rw [mul_assoc, hsq, mul_one]
        rw [hEq]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxs)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers σ))
  let H₁ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let H₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
  have h1comp : (alternatingGroup (Fin 3)).IsComplement' H₁ :=
    hswap_comp _ (by decide) (by decide)
  have h2comp : (alternatingGroup (Fin 3)).IsComplement' H₂ :=
    hswap_comp _ (by decide) (by decide)
  have hHne : H₁ ≠ H₂ := fun hEq => by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ H₂ := hEq ▸ Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have h2 : (Equiv.swap (0 : Fin 3) 2) ^ (2 : ℤ) = 1 := by decide
    have hdiv : k = 2 * (k / 2) + k % 2 := by omega
    rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul] at hk
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] at hk
    · exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) hk
    · exact (by decide : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1) (by simpa using hk)
  -- Non-abelian solvable `N ≃* S_3` inside `S_3 × C_5` (`Or.inl`):
  let G35 := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  let N35 : Subgroup G35 := (⊤ : Subgroup (Equiv.Perm (Fin 3))).prod ⊥
  let H35 : Subgroup G35 := (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤
  have hN35_norm : N35.Normal := by
    constructor; rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨g, h⟩
    refine ⟨trivial, ?_⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp hb
    change h * b * h⁻¹ ∈ (⊥ : Subgroup _)
    rw [hb1, mul_one, mul_inv_cancel]; exact Subgroup.mem_bot.mpr rfl
  have hN35_nonab : ∃ x y : N35, x * y ≠ y * x :=
    ⟨⟨(Equiv.swap 0 1, 1), trivial, rfl⟩, ⟨(Equiv.swap 0 2, 1), trivial, rfl⟩, fun h =>
      (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ≠
        Equiv.swap 0 2 * Equiv.swap 0 1) (congrArg (fun z : N35 => z.val.1) h)⟩
  have hN35_solv : Group.IsSolvable N35 :=
    Group.isSolvable_of_isSolvable_injective (f := (MonoidHom.fst _ _).comp N35.subtype)
      fun ⟨⟨a₁, b₁⟩, _, hb₁⟩ ⟨⟨a₂, b₂⟩, _, hb₂⟩ h => by
        have ha : a₁ = a₂ := h
        have hb : b₁ = b₂ := (Subgroup.mem_bot.mp hb₁).trans (Subgroup.mem_bot.mp hb₂).symm
        exact Subtype.ext (Prod.ext ha hb)
  have h35_comp : N35.IsComplement' H35 := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff]; apply le_antisymm ?_ bot_le
      rintro ⟨a, b⟩ ⟨⟨_, hb⟩, ⟨ha, _⟩⟩
      exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp ha) (Subgroup.mem_bot.mp hb))
    · rw [← Subgroup.normal_mul]
      ext ⟨a, b⟩
      simp only [SetLike.mem_coe, iff_true, Set.mem_univ]
      have hEq : (a, b) = (a, 1) * (1, b) := by simp
      rw [hEq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨trivial, rfl⟩)
        (Subgroup.mem_sup_right ⟨rfl, trivial⟩)
  have hN35_card : Nat.card N35 = 6 := by
    let e : N35 ≃ Equiv.Perm (Fin 3) :=
      { toFun := fun x => x.val.1
        invFun := fun a => ⟨(a, 1), trivial, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, _, hb⟩ => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp hb).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, hcardS3]
  have hH35_card : Nat.card H35 = 5 := by
    let e : H35 ≃ Multiplicative (ZMod 5) :=
      { toFun := fun x => x.val.2
        invFun := fun b => ⟨(1, b), rfl, trivial⟩
        left_inv := fun ⟨⟨_, _⟩, ha, _⟩ => Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card 5
  have hcop35 : Nat.Coprime (Nat.card N35) N35.index := by
    rw [hN35_card, h35_comp.symm.index_eq_card, hH35_card]; decide
  obtain ⟨S, hScomp, hSpc⟩ :=
    (isSolvable_iff_exists_composition_prime_cyclic (Equiv.Perm (Fin 3))).mp hsolvS3
  have hprod : ∏ i : Fin S.series.length, Nat.card (S.factor i) = 6 := by
    rw [subnormalChain_card_prod S, hcardS3]
  refine ⟨schreier_subnormal_refinement _ _,
    ⟨hHne, h1comp, h2comp,
      schur_zassenhaus_conjugate (alternatingGroup (Fin 3)) hcop (Or.inl hsolvA3) h1comp h2comp⟩,
    ⟨hN35_nonab, hN35_solv,
      schur_zassenhaus_conjugate N35 hcop35 (Or.inl hN35_solv) h35_comp h35_comp⟩,
    (isSolvable_iff_forall_composition_prime_cyclic (Equiv.Perm (Fin 3))).mp hsolvS3,
    ⟨S, hScomp, hprod, hSpc⟩,
    fitting_centralizer_le_of_isSolvable (Equiv.Perm (Fin 3))⟩

/-! ### 5. `A_5` sharpness & `A_5 × C_7` Schur–Zassenhaus `Or.inr` (non-solvable `N`) -/

/-- Witness on `A_5 = alternatingGroup (Fin 5)` and `A_5 × C_7`:
1. General simple non-solvable `fittingSubgrp A_5 = ⊥` and centralizer failure (moved from library),
   plus length-`1` composition series (`exists_composition_subnormalChain_of_isSimpleGroup`).
2. `schur_zassenhaus_conjugate` on `N ≃* A_5 ⊴ A_5 × C_7` with `¬ Group.IsSolvable N` and solvable
   quotient `G ⧸ N ≃* C_7`, exercising the `Or.inr` branch exclusively. -/
example :
    Fintype.card (alternatingGroup (Fin 5)) = 60 ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) ∧
      fittingSubgrp (alternatingGroup (Fin 5)) = ⊥ ∧
      ¬ (Subgroup.centralizer ((fittingSubgrp (alternatingGroup (Fin 5)) :
        Subgroup (alternatingGroup (Fin 5))) : Set (alternatingGroup (Fin 5))) ≤
        fittingSubgrp (alternatingGroup (Fin 5))) ∧
      (∃ S : SubnormalChain (alternatingGroup (Fin 5)),
        S.IsComposition ∧ S.series.length = 1 ∧
          ∀ i : Fin S.series.length, Nonempty (S.factor i ≃* alternatingGroup (Fin 5))) ∧
      (let N : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) :=
         (⊤ : Subgroup (alternatingGroup (Fin 5))).prod ⊥
       let H : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) :=
         (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤
       ¬ Group.IsSolvable N ∧ Group.IsSolvable
         ((alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ⧸ N) ∧
         ∃ a ∈ N, H = H.map (MulAut.conj a).toMonoidHom) := by
  have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    have h := card_alternatingGroup (α := Fin 5)
    simp only [Fintype.card_fin] at h; exact h
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnot_solv : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := fun hsolv => by
    obtain ⟨S, hS_comp, hS_len, hS_eq⟩ :=
      exists_composition_subnormalChain_of_isSimpleGroup (alternatingGroup (Fin 5))
    have hpc := (isSolvable_iff_forall_composition_prime_cyclic (alternatingGroup (Fin 5))).mp
      hsolv S hS_comp
    let i0 : Fin S.series.length := ⟨0, by omega⟩
    obtain ⟨e0⟩ := hS_eq i0
    have hprime60 : Nat.Prime 60 := by
      have hp := (hpc i0).right
      rwa [Nat.card_congr e0.toEquiv, Nat.card_eq_fintype_card, hcard] at hp
    exact (by decide : ¬ Nat.Prime 60) hprime60
  -- `Or.inr` witness on `A_5 × C_7`:
  let G57 := alternatingGroup (Fin 5) × Multiplicative (ZMod 7)
  let N57 : Subgroup G57 := (⊤ : Subgroup (alternatingGroup (Fin 5))).prod ⊥
  let H57 : Subgroup G57 := (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤
  have hN57_norm : N57.Normal := by
    constructor; rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨g, h⟩
    refine ⟨trivial, ?_⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp hb
    change h * b * h⁻¹ ∈ (⊥ : Subgroup _)
    rw [hb1, mul_one, mul_inv_cancel]; exact Subgroup.mem_bot.mpr rfl
  have hN57_not_solv : ¬ Group.IsSolvable N57 := fun hsolv => by
    let φ : N57 →* alternatingGroup (Fin 5) := (MonoidHom.fst _ _).comp N57.subtype
    have hsurj : Function.Surjective φ := fun a => ⟨⟨(a, 1), trivial, rfl⟩, rfl⟩
    exact hnot_solv (Group.isSolvable_of_surjective hsurj)
  have h57_comp : N57.IsComplement' H57 := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff]; apply le_antisymm ?_ bot_le
      rintro ⟨a, b⟩ ⟨⟨_, hb⟩, ⟨ha, _⟩⟩
      exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp ha) (Subgroup.mem_bot.mp hb))
    · rw [← Subgroup.normal_mul]
      ext ⟨a, b⟩
      simp only [SetLike.mem_coe, iff_true, Set.mem_univ]
      have hEq : (a, b) = (a, 1) * (1, b) := by simp
      rw [hEq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨trivial, rfl⟩)
        (Subgroup.mem_sup_right ⟨rfl, trivial⟩)
  have hQ57_solv : Group.IsSolvable (G57 ⧸ N57) := by
    have hH57_comm : Group.IsSolvable H57 :=
      Group.isSolvable_of_comm fun ⟨⟨a₁, b₁⟩, ha₁, _⟩ ⟨⟨a₂, b₂⟩, ha₂, _⟩ => by
        apply Subtype.ext
        have h1 : a₁ = 1 := Subgroup.mem_bot.mp ha₁
        have h2 : a₂ = 1 := Subgroup.mem_bot.mp ha₂
        change (a₁ * a₂, b₁ * b₂) = (a₂ * a₁, b₂ * b₁)
        rw [h1, h2, mul_comm b₁ b₂]
    exact Group.isSolvable_of_surjective (f := h57_comp.symm.QuotientMulEquiv.symm.toMonoidHom)
      h57_comp.symm.QuotientMulEquiv.symm.surjective
  have hN57_card : Nat.card N57 = 60 := by
    let e : N57 ≃ alternatingGroup (Fin 5) :=
      { toFun := fun x => x.val.1
        invFun := fun a => ⟨(a, 1), trivial, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, _, hb⟩ => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp hb).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, hcard]
  have hH57_card : Nat.card H57 = 7 := by
    let e : H57 ≃ Multiplicative (ZMod 7) :=
      { toFun := fun x => x.val.2
        invFun := fun b => ⟨(1, b), rfl, trivial⟩
        left_inv := fun ⟨⟨_, _⟩, ha, _⟩ => Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card 7
  have hcop57 : Nat.Coprime (Nat.card N57) N57.index := by
    rw [hN57_card, h57_comp.symm.index_eq_card, hH57_card]; decide
  exact ⟨hcard, hnot_solv,
    fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable (alternatingGroup (Fin 5)) hnot_solv,
    centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable (alternatingGroup (Fin 5))
      hnot_solv,
    exists_composition_subnormalChain_of_isSimpleGroup (alternatingGroup (Fin 5)),
    ⟨hN57_not_solv, hQ57_solv,
      schur_zassenhaus_conjugate N57 hcop57 (Or.inr hQ57_solv) h57_comp h57_comp⟩⟩

/-! ### 6. `S_4` (`O_2(S_4) ≠ ⊥`) and `Q_8 × C_3` (nontrivial commuting `O_2` and `O_3`) -/

/-- Witness on `Equiv.Perm (Fin 4)` (`S_4`) and `QuaternionGroup 2 × Multiplicative (ZMod 3)`:
1. `sylowPCore 2 (Equiv.Perm (Fin 4)) ≠ ⊥` (contains the double transposition `(0 1)(2 3)` via
   the normal Klein four-subgroup), characteristicity, `IsPGroup`, nilpotency, Fitting `iSup`
   decomposition, and Fitting self-centralizer.
2. On `Q_8 × C_3`, BOTH `O_2 ≠ ⊥` (contains `(.a 1, 1)`) AND `O_3 ≠ ⊥` (contains `(1, .ofAdd 1)`),
   with `O_2 ⊓ O_3 = ⊥` (`sylowPCore_inf_eq_bot`) and elementwise commutativity
   (`sylowPCore_commute`) on those two non-identity elements. -/
example :
    sylowPCore 2 (Equiv.Perm (Fin 4)) ≠ ⊥ ∧
      (sylowPCore 2 (Equiv.Perm (Fin 4))).Characteristic ∧
      IsPGroup 2 (sylowPCore 2 (Equiv.Perm (Fin 4))) ∧
      Group.IsNilpotent (sylowPCore 2 (Equiv.Perm (Fin 4))) ∧
      (fittingSubgrp (Equiv.Perm (Fin 4)) =
        ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val (Equiv.Perm (Fin 4))) ∧
      Subgroup.centralizer (fittingSubgrp (Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) ≤
        fittingSubgrp (Equiv.Perm (Fin 4)) ∧
      (let G24 := QuaternionGroup 2 × Multiplicative (ZMod 3)
       let x : G24 := (QuaternionGroup.a 1, 1)
       let y : G24 := (1, Multiplicative.ofAdd (1 : ZMod 3))
       x ≠ 1 ∧ y ≠ 1 ∧
         x ∈ sylowPCore 2 G24 ∧ y ∈ sylowPCore 3 G24 ∧
         sylowPCore 2 G24 ≠ ⊥ ∧ sylowPCore 3 G24 ≠ ⊥ ∧
         sylowPCore 2 G24 ⊓ sylowPCore 3 G24 = ⊥ ∧
         x * y = y * x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsolv4 : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  -- Show `O_2(S_4) ≠ ⊥` via the normal Klein four-group `V_4 ⊴ S_4`:
  let v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let V4 : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {σ | σ = 1 ∨ σ = v1 ∨ σ = v2 ∨ σ = v3}
      one_mem' := Or.inl rfl
      mul_mem' := fun {a b} ha hb => by
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
      inv_mem' := fun {a} ha => by
        rcases ha with rfl | rfl | rfl | rfl <;> decide }
  have hV4_norm : V4.Normal := by
    constructor; intro a ha g
    change g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = v1 ∨ g * a * g⁻¹ = v2 ∨ g * a * g⁻¹ = v3
    rcases ha with rfl | rfl | rfl | rfl <;> revert g <;> decide
  have hV4_pg : IsPGroup 2 V4 := fun ⟨a, ha⟩ => by
    refine ⟨1, Subtype.ext ?_⟩
    change a ^ 2 = 1
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  have hV4_le : V4 ≤ sylowPCore 2 (Equiv.Perm (Fin 4)) :=
    le_sylowPCore_of_normal_isPGroup hV4_norm hV4_pg
  have hO2_S4_ne : sylowPCore 2 (Equiv.Perm (Fin 4)) ≠ ⊥ := fun hbot =>
    (by decide : v1 ≠ 1) (Subgroup.mem_bot.mp (hbot ▸ hV4_le (Or.inr (Or.inl rfl))))
  -- Nontrivial `O_2(Q_8 × C_3) ≠ ⊥` and `O_3(Q_8 × C_3) ≠ ⊥`:
  let G24 := QuaternionGroup 2 × Multiplicative (ZMod 3)
  let P2 : Subgroup G24 := (⊤ : Subgroup (QuaternionGroup 2)).prod ⊥
  let P3 : Subgroup G24 := (⊥ : Subgroup (QuaternionGroup 2)).prod ⊤
  have hP2_norm : P2.Normal := by
    constructor; rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨g, h⟩
    refine ⟨trivial, ?_⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp hb
    change h * b * h⁻¹ ∈ (⊥ : Subgroup _)
    rw [hb1, mul_one, mul_inv_cancel]; exact Subgroup.mem_bot.mpr rfl
  have hP3_norm : P3.Normal := by
    constructor; rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨g, h⟩
    refine ⟨?_, trivial⟩
    have ha1 : a = 1 := Subgroup.mem_bot.mp ha
    change g * a * g⁻¹ ∈ (⊥ : Subgroup _)
    rw [ha1, mul_one, mul_inv_cancel]; exact Subgroup.mem_bot.mpr rfl
  have hP2_pg : IsPGroup 2 P2 := fun ⟨⟨a, b⟩, _, hb⟩ => by
    refine ⟨2, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change a ^ 4 = 1
      cases a with | a i => fin_cases i <;> decide | xa i => fin_cases i <;> decide
    · have hb1 : b = 1 := Subgroup.mem_bot.mp hb
      change b ^ 4 = 1; rw [hb1, one_pow]
  have hP3_pg : IsPGroup 3 P3 := fun ⟨⟨a, b⟩, ha, _⟩ => by
    refine ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have ha1 : a = 1 := Subgroup.mem_bot.mp ha
      change a ^ 3 = 1; rw [ha1, one_pow]
    · change b ^ 3 = 1
      have h3 : ∀ z : Multiplicative (ZMod 3), z ^ 3 = 1 := by decide
      exact h3 b
  have hP2_le : P2 ≤ sylowPCore 2 G24 := le_sylowPCore_of_normal_isPGroup hP2_norm hP2_pg
  have hP3_le : P3 ≤ sylowPCore 3 G24 := le_sylowPCore_of_normal_isPGroup hP3_norm hP3_pg
  let x : G24 := (QuaternionGroup.a 1, 1)
  let y : G24 := (1, Multiplicative.ofAdd (1 : ZMod 3))
  have hx_mem : x ∈ sylowPCore 2 G24 := hP2_le ⟨trivial, rfl⟩
  have hy_mem : y ∈ sylowPCore 3 G24 := hP3_le ⟨rfl, trivial⟩
  have hx_ne : x ≠ 1 := fun h =>
    (by decide : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) ≠ 1) (congrArg Prod.fst h)
  have hy_ne : y ≠ 1 := fun h =>
    (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1) (congrArg Prod.snd h)
  have hO2_ne : sylowPCore 2 G24 ≠ ⊥ := fun hbot => hx_ne (Subgroup.mem_bot.mp (hbot ▸ hx_mem))
  have hO3_ne : sylowPCore 3 G24 ≠ ⊥ := fun hbot => hy_ne (Subgroup.mem_bot.mp (hbot ▸ hy_mem))
  exact ⟨hO2_S4_ne, inferInstance, sylowPCore_isPGroup 2 (Equiv.Perm (Fin 4)),
    sylowPCore_isNilpotent 2 (Equiv.Perm (Fin 4)),
    fittingSubgrp_eq_iSup_sylowPCore (Equiv.Perm (Fin 4)),
    fitting_centralizer_le_of_isSolvable (Equiv.Perm (Fin 4)),
    ⟨hx_ne, hy_ne, hx_mem, hy_mem, hO2_ne, hO3_ne,
      sylowPCore_inf_eq_bot Nat.prime_two Nat.prime_three (by decide),
      sylowPCore_commute Nat.prime_two Nat.prime_three (by decide) hx_mem hy_mem⟩⟩

/-! ### 7. Exhaustive `#print axioms` audit for all 39 public declarations -/

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_normal_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhaus_butterfly_normal_left

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_normal_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhaus_butterfly_normal_right

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_inf_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhaus_butterfly_inf_left

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_inf_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhaus_butterfly_inf_right

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_normal_inf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhaus_butterfly_normal_inf

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhausButterflyEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhausButterflyEquiv

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhausButterflyEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zassenhausButterflyEquiv_apply

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.subnormalRel'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subnormalRel

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.instNormalSubnormalChainStep'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instNormalSubnormalChainStep

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain.factor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain.factor

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain.IsRefinement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain.IsRefinement

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain.IsEquivalent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain.IsEquivalent

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain.IsComposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain.IsComposition

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.schreier_subnormal_refinement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schreier_subnormal_refinement

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.instJordanHolderLatticeSubgroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instJordanHolderLatticeSubgroup

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.jordan_holder_uniqueness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jordan_holder_uniqueness

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.subnormalChain_card_prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subnormalChain_card_prod

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.SubnormalChain.length_eq_zero_iff_subsingleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubnormalChain.length_eq_zero_iff_subsingleton

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.exists_composition_subnormalChain_of_isSimpleGroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_composition_subnormalChain_of_isSimpleGroup

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.exists_composition_subnormalChain'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_composition_subnormalChain

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.isSolvable_iff_forall_composition_prime_cyclic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_iff_forall_composition_prime_cyclic

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.isSolvable_iff_exists_composition_prime_cyclic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_iff_exists_composition_prime_cyclic

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.schur_zassenhaus_conjugate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schur_zassenhaus_conjugate

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fitting_sup_lowerCentralSeries_eq_bot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fitting_sup_lowerCentralSeries_eq_bot

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fitting_sup_isNilpotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fitting_sup_isNilpotent

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fittingSubgrp

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.instCharacteristicFittingSubgrp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instCharacteristicFittingSubgrp

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp_isNilpotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fittingSubgrp_isNilpotent

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.le_fittingSubgrp_iff_isNilpotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_fittingSubgrp_iff_isNilpotent

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.sylowPCore'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylowPCore

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.instCharacteristicSylowPCore'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instCharacteristicSylowPCore

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.sylowPCore_isPGroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylowPCore_isPGroup

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.sylowPCore_isNilpotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylowPCore_isNilpotent

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.le_sylowPCore_of_normal_isPGroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_sylowPCore_of_normal_isPGroup

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp_eq_iSup_sylowPCore'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fittingSubgrp_eq_iSup_sylowPCore

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.sylowPCore_inf_eq_bot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylowPCore_inf_eq_bot

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.sylowPCore_commute'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sylowPCore_commute

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fitting_centralizer_le_of_isSolvable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fitting_centralizer_le_of_isSolvable

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable

/--
info: 'Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable

end Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.Tests
