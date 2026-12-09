/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MacWilliamsGleasonAndMDS`

Strict `module` client checks verifying:
* zero `Real` dependency (`assert_not_exists Real`);
* concrete evaluation witnesses for `vecHammingWeight`, `vecHammingDist`, `krawtchoukInt`, and
  `stirlingSnd`;
* sharp composite-alphabet (`q = 6`, `ZMod 6`) Delsarte linear-programming bound attainment at
  `n = 3, d = 3` (`card_code_le_delsarte_rat`) and `ℤ`-positivity
  (`sum_krawtchoukInt_vecHammingDist_nonneg`);
* concrete `[4, 2, 3]_5` Reed–Solomon MDS code over `ZMod 5` (`finrank = 2`, `IsMDSCode`, dual MDS,
  and closed-form weights `A_0 = 1, A_1 = 0, A_2 = 0, A_3 = 16, A_4 = 8`);
* concrete Type I (`[2, 1, 2]_2`), Type II (`extHamming8`), and Type III (`tetracode4`) self-dual
  codes exercising MacWilliams duality, Pless binomial and power moments, Gleason's theorem, and
  sharp Mallows–Sloane extremal weight bounds.
-/

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.MacWilliamsGleasonAndMDS

open Finset Cslib.Code.MacWilliamsGleason

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Computable kernel evaluation checks -/

/-- Direct kernel evaluation checks on `vecHammingWeight`, `vecHammingDist`, `krawtchoukInt`,
and `stirlingSnd`. -/
theorem computable_combinatorial_values :
    vecHammingWeight (![1, 0, 2, 1] : Fin 4 → ZMod 3) = 3 ∧
    vecHammingDist (![1, 2, 0] : Fin 3 → ZMod 6) ![1, 5, 4] = 2 ∧
    krawtchoukInt 2 8 2 4 = -4 ∧
    krawtchoukInt 6 3 1 3 = -3 ∧
    krawtchoukInt 6 3 1 0 = 15 ∧
    stirlingSnd 4 2 = 7 ∧
    stirlingSnd 4 3 = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Sharp composite-alphabet (`q = 6`) Delsarte LP witness -/

def repCodeMod6 : Finset (Fin 3 → ZMod 6) :=
  univ.image fun a : ZMod 6 => fun _ : Fin 3 => a

theorem card_repCodeMod6 : repCodeMod6.card = 6 := by
  unfold repCodeMod6
  rw [Finset.card_image_of_injective univ (fun a b h => congrFun h 0), Finset.card_univ,
    ZMod.card 6]

theorem minDist_repCodeMod6 :
    ∀ x ∈ repCodeMod6, ∀ y ∈ repCodeMod6, x ≠ y → 3 ≤ vecHammingDist x y := by
  unfold repCodeMod6
  intro x hx y hy hne
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := fun h => hne (by subst h; rfl)
  have hf : (univ.filter fun _ : Fin 3 => a ≠ b) = univ :=
    Finset.filter_eq_self.mpr fun _ _ => hab
  unfold vecHammingDist
  rw [hf, Finset.card_univ, Fintype.card_fin]

theorem composite_alphabet_delsarte_sharp :
    0 ≤ (∑ x ∈ repCodeMod6, ∑ y ∈ repCodeMod6,
      krawtchoukInt (Fintype.card (ZMod 6)) 3 2 (vecHammingDist x y)) ∧
    repCodeMod6.card = 6 ∧
    (∀ x ∈ repCodeMod6, ∀ y ∈ repCodeMod6, x ≠ y → 3 ≤ vecHammingDist x y) ∧
    ∀ C : Finset (Fin 3 → ZMod 6),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ vecHammingDist x y) →
      (C.card : ℚ) ≤ 6 := by
  refine ⟨sum_krawtchoukInt_vecHammingDist_nonneg repCodeMod6 2, card_repCodeMod6,
    minDist_repCodeMod6, ?_⟩
  intro C hd
  have hq : 1 ≤ Fintype.card (ZMod 6) := by rw [ZMod.card 6]; decide
  let c : ℕ → ℚ := fun k => if k = 0 then 1 else if k = 1 then (1 / 3 : ℚ) else 0
  have hc0 : 0 < c 0 := by norm_num [c]
  have hck : ∀ k ∈ Icc 1 3, 0 ≤ c k := by
    intro k hk
    rcases mem_Icc.mp hk with ⟨hk1, hk3⟩
    interval_cases k <;> norm_num [c]
  have hfw : ∀ w ∈ Icc 3 3,
      ∑ k ∈ range 4, c k * (krawtchoukInt (Fintype.card (ZMod 6)) 3 k w : ℚ) ≤ 0 := by
    intro w hw
    have hw3 : w = 3 := by
      rcases mem_Icc.mp hw with ⟨h1, h2⟩
      omega
    subst hw3
    rw [ZMod.card 6]
    norm_num [c, sum_range_succ, krawtchoukInt]
  have hbound := card_code_le_delsarte_rat hq C hd c hc0 hck hfw
  rw [ZMod.card 6] at hbound
  have hrhs :
      (∑ k ∈ range 4, c k * (krawtchoukInt 6 3 k 0 : ℚ)) / c 0 = 6 := by
    norm_num [c, sum_range_succ, krawtchoukInt]
  rwa [hrhs] at hbound

/-! ### 3. Concrete `[4, 2, 3]_5` Reed–Solomon MDS witness and weight distribution -/

def ptsMod5 : Fin 4 ↪ ZMod 5 where
  toFun i := (i.val : ZMod 5)
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem reedSolomon_mod5_witness :
    let C := reedSolomonSubmodule ptsMod5 2
    Module.finrank (ZMod 5) C = 2 ∧
    IsMDSCode C ∧
    IsMDSCode (orthoDualCode C) ∧
    Module.finrank (ZMod 5) C + Module.finrank (ZMod 5) (orthoDualCode C) = 4 ∧
    orthoDualCode (orthoDualCode C) = C := by
  dsimp only
  obtain ⟨hdim, hmds⟩ :=
    finrank_and_isMDSCode_reedSolomonSubmodule ptsMod5 (by decide : 2 ≤ 4)
  obtain ⟨hsum, hbid⟩ := finrank_add_finrank_orthoDualCode_and_bidual
    (reedSolomonSubmodule ptsMod5 2)
  exact ⟨hdim, hmds, (isMDSCode_orthoDualCode_iff _).mpr hmds, hsum, hbid⟩

theorem reedSolomon_mod5_weights :
    let C := reedSolomonSubmodule ptsMod5 2
    (@weightCount _ _ _ _ _ C (Classical.decPred _) 0 : ℤ) = 1 ∧
    (@weightCount _ _ _ _ _ C (Classical.decPred _) 1 : ℤ) = 0 ∧
    (@weightCount _ _ _ _ _ C (Classical.decPred _) 2 : ℤ) = 0 ∧
    (@weightCount _ _ _ _ _ C (Classical.decPred _) 3 : ℤ) = 16 ∧
    (@weightCount _ _ _ _ _ C (Classical.decPred _) 4 : ℤ) = 8 := by
  classical
  dsimp only
  obtain ⟨hdim, hmds⟩ :=
    finrank_and_isMDSCode_reedSolomonSubmodule ptsMod5 (by decide : 2 ≤ 4)
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [weightCount_of_isMDSCode _ hmds 0, ↓reduceIte]
  · rw [weightCount_of_isMDSCode _ hmds 1, hdim]
    norm_num
  · rw [weightCount_of_isMDSCode _ hmds 2, hdim]
    norm_num
  · rw [weightCount_of_isMDSCode _ hmds 3, hdim, hcard5]
    norm_num [sum_range_succ]
  · rw [weightCount_of_isMDSCode _ hmds 4, hdim, hcard5]
    norm_num [sum_range_succ]

/-! ### 4. Self-dual Type I, Type II (`extHamming8`), Type III (`tetracode4`), & Mallows–Sloane -/

def rep2Binary : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  Submodule.span (ZMod 2) ({![1, 1]} : Set (Fin 2 → ZMod 2))

theorem add_eq_zero_iff_eq_zmod2 : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide

theorem isSelfDual_rep2Binary : IsSelfDualCode rep2Binary := by
  unfold IsSelfDualCode rep2Binary
  ext y
  simp only [orthoDualCode, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_span_singleton]
  constructor
  · intro hy
    have h11 : dotProduct (![1, 1] : Fin 2 → ZMod 2) y = 0 := hy ![1, 1] ⟨1, one_smul _ _⟩
    unfold dotProduct at h11
    rw [Fin.sum_univ_two] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h11
    have hy1 : y 1 = y 0 := (add_eq_zero_iff_eq_zmod2 (y 0) (y 1)).mp h11
    refine ⟨y 0, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    · simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        mul_one, hy1]
  · rintro ⟨a, rfl⟩ c ⟨b, rfl⟩
    unfold dotProduct
    rw [Fin.sum_univ_two]
    revert a b
    decide

theorem gleason_and_mallows_sloane_witnesses :
    (∃ c ∈ rep2Binary, c ≠ 0 ∧ vecHammingWeight c ≤ 2) ∧
    (∃ c ∈ extHamming8, c ≠ 0 ∧ vecHammingWeight c ≤ 4) ∧
    (∃ c ∈ tetracode4, c ≠ 0 ∧ vecHammingWeight c ≤ 3) ∧
    IsTypeIICode extHamming8 ∧
    @homWeightEnum _ _ _ _ _ extHamming8 (Classical.decPred _) = gleasonPsi8 ∧
    IsSelfDualCode tetracode4 ∧
    @homWeightEnum _ _ _ _ _ tetracode4 (Classical.decPred _) = gleasonPsi4 := by
  have hMS1 := mallows_sloane_typeI_minWeight_le (by decide : 2 ≤ 2) rep2Binary
    isSelfDual_rep2Binary
  obtain ⟨hH8_type, hH8_enum⟩ := @isTypeII_and_weightEnum_extHamming8 (Classical.decPred _)
  have hMS2 := mallows_sloane_typeII_minWeight_le (by decide : 8 ≤ 8) extHamming8 hH8_type
  obtain ⟨hT4_sd, hT4_enum⟩ := @isSelfDual_and_weightEnum_tetracode4 (Classical.decPred _)
  have hMS3 := mallows_sloane_typeIII_minWeight_le (by decide : 4 ≤ 4) tetracode4 hT4_sd
  exact ⟨hMS1, hMS2, hMS3, hH8_type, hH8_enum, hT4_sd, hT4_enum⟩

theorem macwilliams_pless_gleason_concrete :
    2 ∣ (2 : ℕ) ∧ (∀ c ∈ rep2Binary, Even (vecHammingWeight c)) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      @homWeightEnum _ _ _ _ _ rep2Binary (Classical.decPred _) =
        MvPolynomial.aeval ![gleasonPsi2, gleasonPhi8] P) ∧
    8 ∣ (8 : ℕ) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      @homWeightEnum _ _ _ _ _ extHamming8 (Classical.decPred _) =
        MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    4 ∣ (4 : ℕ) ∧ (∀ c ∈ tetracode4, 3 ∣ vecHammingWeight c) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      @homWeightEnum _ _ _ _ _ tetracode4 (Classical.decPred _) =
        MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) := by
  classical
  obtain ⟨g1_div, g1_wt, g1_Z, _⟩ := gleason_typeI rep2Binary isSelfDual_rep2Binary
  obtain ⟨hH8_type, _⟩ := isTypeII_and_weightEnum_extHamming8
  obtain ⟨g2_div, g2_Z, _⟩ := gleason_typeII extHamming8 hH8_type
  obtain ⟨hT4_sd, _⟩ := isSelfDual_and_weightEnum_tetracode4
  obtain ⟨g3_div, g3_wt, g3_Z, _⟩ := gleason_typeIII tetracode4 hT4_sd
  exact ⟨g1_div, g1_wt, g1_Z, g2_div, g2_Z, g3_div, g3_wt, g3_Z⟩

theorem macwilliams_and_pless_identities_concrete :
    let dT := Classical.decPred (· ∈ tetracode4)
    let dTd := Classical.decPred (· ∈ orthoDualCode tetracode4)
    (@weightCount _ _ _ _ _ (orthoDualCode tetracode4) dTd 3 : ℤ) * 9 =
      ∑ w ∈ range 5, (@weightCount _ _ _ _ _ tetracode4 dT w : ℤ) * krawtchoukInt 3 4 3 w ∧
    Fintype.card (ZMod 3) ^ 1 *
        ∑ w ∈ range 5, @weightCount _ _ _ _ _ tetracode4 dT w * (4 - w).choose 1 =
      Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) tetracode4 *
        ∑ j ∈ range 2, @weightCount _ _ _ _ _ (orthoDualCode tetracode4) dTd j *
          (4 - j).choose (1 - j) ∧
    Fintype.card (ZMod 3) ^ 2 *
        ∑ w ∈ range 5, @weightCount _ _ _ _ _ tetracode4 dT w * (4 - w) ^ 2 =
      Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) tetracode4 *
        ∑ j ∈ range 3, @weightCount _ _ _ _ _ (orthoDualCode tetracode4) dTd j *
          ∑ r ∈ Icc j 2,
            r.factorial * stirlingSnd 2 r * Fintype.card (ZMod 3) ^ (2 - r) *
              (4 - j).choose (r - j) := by
  classical
  obtain ⟨hT4_sd, _⟩ := isSelfDual_and_weightEnum_tetracode4
  have hdim : Module.finrank (ZMod 3) tetracode4 = 2 := by
    obtain ⟨hb, _⟩ := finrank_add_finrank_orthoDualCode_and_bidual tetracode4
    rw [hT4_sd] at hb
    omega
  have hcard3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hmw := macwilliams_weightCount_krawtchouk tetracode4 3
  rw [hcard3, hdim] at hmw
  norm_num at hmw
  refine ⟨?_, pless_binomial_moment (r := 1) tetracode4, pless_power_moment tetracode4 2⟩
  linarith

end CslibFrontierTests.Foundations.Data.Code.MacWilliamsGleasonAndMDS
