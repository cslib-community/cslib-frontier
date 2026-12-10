/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.SymplecticGroupsIwasawaPSLAndBruhatBNPair
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

/-!
# Tests for Symplectic Groups, Iwasawa Simplicity of `PSL_n`/`PSp_{2m}`, and Bruhat–Tits BN-Pairs

Concrete binder-free kernel-checked witnesses exercising every public theorem (`20/20`) and
computable `@[expose]` definition in `Cslib.GroupTheory.SymplecticPSLAndBruhat` (including char-`2`
alternating sharpness, `Sp_4(ZMod 2) ≃* S_6`, an independent `A_5` witness for Iwasawa's simplicity
criterion, Klein's simple group `PSL_3(ZMod 2)` of order `168`, `PSp_4(ZMod 2)` vs. `PSp_6(ZMod 2)`
of order `1,451,520`, and `GL_n` Bruhat–Schubert cell counts and Poincaré polynomials), plus
exhaustive `#print axioms` checks.
-/

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat.Tests

open scoped BigOperators Matrix commutatorElement

/-! ### Part 1: Darboux normal form, `Sp_{2m}(K)`, transvections, & `Sp_4(𝔽_2) ≃* S_6` -/

example :
    IsAlternatingMat (darbouxSympForm 2 (ZMod 2)) ∧
      IsAlternatingMat (darbouxNormalMat 3 1 (ZMod 3)) ∧
      ¬ IsAlternatingMat (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) ∧
      (∀ i j : Fin 2, (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) j i =
        -(Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  · refine ⟨fun i => by fin_cases i <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  · intro h
    have h0 : (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) 0 0 = 0 := h.left 0
    revert h0; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

example :
    sympFormPair (m := 1) (K := ZMod 3) ![1, 0] ![0, 1] = 1 ∧
      IsSympMatrix (darbouxSympForm 2 (ZMod 2)) ∧
      (sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 2) 0 1 = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

example :
    ((1 : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) ∈ SympMatGroup 2 (ZMod 2) ↔
        IsSympMatrix (m := 2) (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))) ∧
      IsAlternatingMat (darbouxSympForm 2 (ZMod 2)) ∧
      darbouxSympForm 2 (ZMod 2) * darbouxSympForm 2 (ZMod 2) = -1 ∧
      (darbouxSympForm 2 (ZMod 2)).det = 1 ∧
      (sympTransvec (m := 2) (K := ZMod 2) ![1, 0, 0, 0] 1).val.val =
        sympTransvecMat ![1, 0, 0, 0] 1 ∧
      sympTransvecMat (m := 2) (K := ZMod 2) ![1, 0, 0, 0] 1 *ᵥ ![0, 0, 1, 0] =
        ![0, 0, 1, 0] + (1 * sympFormPair (m := 2) (K := ZMod 2)
          ![0, 0, 1, 0] ![1, 0, 0, 0]) • ![1, 0, 0, 0] ∧
      (sympTransvecMat (m := 2) (K := ZMod 2) ![1, 0, 0, 0] 1).det = 1 ∧
      sympTransvec (m := 2) (K := ZMod 2) ![1, 0, 0, 0] (1 + 1) =
        sympTransvec ![1, 0, 0, 0] 1 * sympTransvec ![1, 0, 0, 0] 1 ∧
      (1 : SympMatGroup 2 (ZMod 2)) * sympTransvec ![1, 0, 0, 0] 1 * 1⁻¹ =
        sympTransvec ((1 : SympMatGroup 2 (ZMod 2)).val.val *ᵥ ![1, 0, 0, 0]) 1 := by
  obtain ⟨hmem, halt, hsq, hdetJ, hval, hmv, hdetT, hadd, hconj⟩ :=
    darbouxSympForm_and_sympTransvec_basic 2 (ZMod 2)
  exact ⟨hmem 1, halt, hsq, hdetJ, hval ![1, 0, 0, 0] 1,
    hmv ![1, 0, 0, 0] ![0, 0, 1, 0] 1, hdetT ![1, 0, 0, 0] 1,
    hadd ![1, 0, 0, 0] 1 1, hconj 1 ![1, 0, 0, 0] 1⟩

example :
    (∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)),
        2 * r ≤ 2 ∧ P.val.transpose * darbouxSympForm 1 (ZMod 2) * P.val =
          darbouxNormalMat 2 r (ZMod 2)) ∧
      ¬ IsUnit (darbouxNormalMat 3 1 (ZMod 2)) ∧
      (∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin 2) ℚ),
        2 * r ≤ 2 ∧ P.val.transpose * darbouxSympForm 1 ℚ * P.val = darbouxNormalMat 2 r ℚ) := by
  have h3_alt : IsAlternatingMat (darbouxNormalMat 3 1 (ZMod 2)) :=
    ⟨fun i => by fin_cases i <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  have h2 := darboux_alternating_normal_form (K := ZMod 2)
    (darbouxSympForm_and_sympTransvec_basic 1 (ZMod 2)).right.left
  have h3 := (darboux_alternating_normal_form (K := ZMod 2) h3_alt).right.right
  have hq := darboux_alternating_normal_form (K := ℚ)
    (darbouxSympForm_and_sympTransvec_basic 1 ℚ).right.left
  refine ⟨h2.left, fun hu => ?_, hq.left⟩
  have hev : Even (3 : ℕ) := h3 hu
  revert hev; decide

example :
    Subgroup.closure {t : SympMatGroup 2 (ZMod 2) | ∃ (u : Fin 4 → ZMod 2) (c : ZMod 2),
        t = sympTransvec u c} = ⊤ ∧
      (∃ g : SympMatGroup 2 (ZMod 2), g.val.val *ᵥ ![1, 0, 0, 0] = ![0, 1, 0, 0]) ∧
      (darbouxSympForm 2 (ZMod 2)).det = 1 ∧
      (sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 2).det = 1 := by
  have hu : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hv : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hJ : IsSympMatrix (darbouxSympForm 2 (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hgen := sympMatGroup_eq_closure_transvec 2 (ZMod 2)
  have hbas3 := darbouxSympForm_and_sympTransvec_basic 1 (ZMod 3)
  have ht : IsSympMatrix (sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 2) := by
    rw [← hbas3.right.right.right.right.left ![1, 0] 2]
    exact (hbas3.left _).mp (sympTransvec (m := 1) (K := ZMod 3) ![1, 0] 2).property
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨hgen.left, hgen.right _ _ hu hv, isSympMatrix_det_eq_one hJ, isSympMatrix_det_eq_one ht⟩

example :
    (1 : SympMatGroup 1 (ZMod 3)) ∈ Subgroup.center (SympMatGroup 1 (ZMod 3)) ∧
      sympTransvec (m := 1) (K := ZMod 3) ![1, 0] 1 ∉
        Subgroup.center (SympMatGroup 1 (ZMod 3)) := by
  have hval : (sympTransvec (m := 1) (K := ZMod 3) ![1, 0] 1).val.val =
      sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 :=
    (darbouxSympForm_and_sympTransvec_basic 1 (ZMod 3)).right.right.right.right.left ![1, 0] 1
  have hne1 : sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 ≠ 1 := by
    intro h; have h01 := congrFun (congrFun h 0) 1; revert h01; decide
  have hne_neg : sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 ≠ -1 := by
    intro h; have h01 := congrFun (congrFun h 0) 1; revert h01; decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨(mem_center_sympMatGroup_iff (m := 1) (K := ZMod 3) le_rfl 1).mpr (Or.inl rfl), ?_⟩
  rw [mem_center_sympMatGroup_iff (m := 1) (K := ZMod 3) le_rfl, hval]
  rintro (h1 | h2)
  · exact hne1 h1
  · exact hne_neg h2

example :
    Fintype.card (SympMatGroup 0 (ZMod 2)) = 1 ∧
      Fintype.card (SympMatGroup 1 (ZMod 2)) = 6 ∧
      Fintype.card (SympMatGroup 1 (ZMod 3)) = 24 ∧
      Fintype.card (SympMatGroup 2 (ZMod 2)) = 720 ∧
      Fintype.card (SympMatGroup 3 (ZMod 2)) = 1451520 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sympMatGroup_card 0 (ZMod 2), ZMod.card]; decide
  · rw [sympMatGroup_card 1 (ZMod 2), ZMod.card]; decide
  · rw [sympMatGroup_card 1 (ZMod 3), ZMod.card]; decide
  · rw [sympMatGroup_card 2 (ZMod 2), ZMod.card]; decide
  · rw [sympMatGroup_card 3 (ZMod 2), ZMod.card]; decide

example :
    sympMatGroup_two_zmod2_mulEquiv_perm6 1 = 1 ∧
      sympMatGroup_two_zmod2_mulEquiv_perm6.symm 1 = 1 ∧
      Fintype.card (SympMatGroup 2 (ZMod 2)) = 720 ∧
      ¬ IsSimpleGroup (SympMatGroup 2 (ZMod 2)) ∧
      Nonempty ((⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ≃*
        alternatingGroup (Fin 6)) ∧
      IsSimpleGroup (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ∧
      Nat.card (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) = 360 :=
  ⟨map_one _, map_one _, sympMatGroup_two_zmod2_card_and_derived⟩

/-! ### Part 2: Iwasawa simplicity witness (`A_5`), `PSL_n(K)` (Klein `168`), & `PSp_{2m}(K)` -/

/-- Independent non-vacuous witness of `iwasawa_primitive_simplicity` via `A_5` acting on `Fin 5`
with Klein four-group `V_4 ⊴ A_4 = Stab_{A_5}(4)`. -/
example : IsSimpleGroup (alternatingGroup (Fin 5)) := by
  let G := alternatingGroup (Fin 5)
  let mkE (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d) : G :=
    ⟨Equiv.swap a b * Equiv.swap c d, by
      change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
      simp only [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd, mul_neg, mul_one,
        neg_neg]⟩
  have hGcard : Fintype.card G = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]; decide
  have hGnat : Nat.card G = 60 := by rw [Nat.card_eq_fintype_card, hGcard]
  let x₀ : Fin 5 := 4
  have hfaith : ∀ g : G, (∀ x : Fin 5, g • x = x) → g = 1 := fun g hg =>
    Subtype.ext (Equiv.ext hg)
  have htrans : ∀ x : Fin 5, ∃ g : G, g • x₀ = x := by
    intro x
    fin_cases x
    · exact ⟨mkE 0 4 1 2 (by decide) (by decide), by decide⟩
    · exact ⟨mkE 1 4 0 2 (by decide) (by decide), by decide⟩
    · exact ⟨mkE 2 4 0 1 (by decide) (by decide), by decide⟩
    · exact ⟨mkE 3 4 0 1 (by decide) (by decide), by decide⟩
    · exact ⟨1, rfl⟩
  let stab := MulAction.stabilizer G x₀
  have hstab_card : Nat.card stab = 12 := by
    let _ : Fintype (MulAction.orbit G x₀) := Fintype.ofFinite _
    let _ : Fintype stab := Fintype.ofFinite _
    have hmul : Fintype.card (MulAction.orbit G x₀) * Fintype.card stab = Fintype.card G :=
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
    have horb_eq : Fintype.card (MulAction.orbit G x₀) = 5 := by
      have huniv : MulAction.orbit G x₀ = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y => htrans y
      rw [← Nat.card_eq_fintype_card, huniv, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [horb_eq, hGcard] at hmul
    rw [Nat.card_eq_fintype_card]; omega
  have hmax : stab ≠ ⊤ ∧ ∀ H : Subgroup G, stab < H → H = ⊤ := by
    refine ⟨fun htop => ?_, fun H hlt => ?_⟩
    · have hc : Nat.card stab = 60 := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, hGcard]
      omega
    · have hdvd1 : Nat.card stab ∣ Nat.card H := Subgroup.card_dvd_of_le (le_of_lt hlt)
      have hdvd2 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
      let _ : Fintype stab := Fintype.ofFinite _
      let _ : Fintype H := Fintype.ofFinite _
      have hlt_card : Nat.card stab < Nat.card H := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card hlt
      rw [hstab_card] at hdvd1 hlt_card
      rw [hGnat] at hdvd2
      have hH60 : Nat.card H = 60 := by
        rcases hdvd1 with ⟨k, hk⟩
        rw [hk] at hdvd2 hlt_card
        rcases hdvd2 with ⟨m, hm⟩
        have hkm : k * m = 5 :=
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (by rw [← mul_assoc]; exact hm.symm)
        have hk5 : k = 5 := by
          rcases (Nat.dvd_prime Nat.prime_five).mp ⟨m, hkm.symm⟩ with h1 | h5
          · omega
          · exact h5
        omega
      exact Subgroup.eq_top_of_card_eq H (by rw [hH60, hGnat])
  let v1 : G := mkE 0 1 2 3 (by decide) (by decide)
  let v2 : G := mkE 0 2 1 3 (by decide) (by decide)
  let v3 : G := mkE 0 3 1 2 (by decide) (by decide)
  let A : Subgroup G :=
    { carrier := {1, v1, v2, v3}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          first | exact Or.inl (by decide) | exact Or.inr (Or.inl (by decide)) |
            exact Or.inr (Or.inr (Or.inl (by decide))) | exact Or.inr (Or.inr (Or.inr (by decide)))
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl)
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (Or.inl (by decide)))
        · exact Or.inr (Or.inr (Or.inr (by decide))) }
  have hAS : A ≤ stab := by
    rintro a (rfl | rfl | rfl | rfl) <;> decide
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;> decide
  have hAnorm : ∀ s ∈ stab, ∀ a ∈ A, s * a * s⁻¹ ∈ A := by
    intro s hs a ha
    have hs4 : s.val 4 = 4 := hs
    have hsinv4 : s.val.symm 4 = 4 := by
      have := congrArg s.val.symm hs4
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    by_cases ha1 : a = 1
    · subst ha1; simp only [mul_one, mul_inv_cancel]; exact A.one_mem
    · set b := s * a * s⁻¹
      have hb_app : ∀ y : Fin 5, b.val y = s.val (a.val (s.val.symm y)) := fun _ => rfl
      have h4 : b.val 4 = 4 := by
        have ha4 : a.val 4 = 4 := hAS ha
        rw [hb_app, hsinv4, ha4, hs4]
      have hder : ∀ i : Fin 5, i ≠ 4 → b.val i ≠ i := by
        intro i hi hfi
        have hxi : a.val (s.val.symm i) = s.val.symm i := by
          have := congrArg s.val.symm hfi
          rw [hb_app, Equiv.symm_apply_apply] at this
          exact this
        have hsi4 : s.val.symm i ≠ 4 := fun h => hi (by
          have := congrArg s.val h; rwa [Equiv.apply_symm_apply, hs4] at this)
        rcases ha with rfl | rfl | rfl | rfl
        · exact ha1 rfl
        · revert hxi hsi4; generalize s.val.symm i = y; fin_cases y <;> decide
        · revert hxi hsi4; generalize s.val.symm i = y; fin_cases y <;> decide
        · revert hxi hsi4; generalize s.val.symm i = y; fin_cases y <;> decide
      have hinv : ∀ y : Fin 5, b.val (b.val y) = y := by
        have ha2 : a * a = 1 := by rcases ha with rfl | rfl | rfl | rfl <;> decide
        have hb2 : b * b = 1 := by
          have : b * b = s * (a * a) * s⁻¹ := by simp only [b, mul_assoc, inv_mul_cancel_left]
          rw [this, ha2, mul_one, mul_inv_cancel]
        intro y
        have := congrArg (fun g : G => g.val y) hb2
        exact this
      have huniq : ∀ p q : Fin 5, p ≠ 0 → p ≠ 4 → q ≠ 0 → q ≠ p → q ≠ 4 →
          b.val 0 = p → b.val q ≠ 0 ∧ b.val q ≠ p ∧ b.val q ≠ q ∧ b.val q ≠ 4 := by
        intro p q hp0 _ hq0 hqp hq4 h0
        have hp : b.val p = 0 := by rw [← h0, hinv]
        exact ⟨fun h => hqp (b.val.injective (h.trans hp.symm)),
          fun h => hq0 (b.val.injective (h.trans h0.symm)),
          hder q hq4,
          fun h => hq4 (b.val.injective (h.trans h4.symm))⟩
      have hb0_ne0 : b.val 0 ≠ 0 := hder 0 (by decide)
      have hb0_ne4 : b.val 0 ≠ 4 := fun h =>
        (by decide : (0 : Fin 5) ≠ 4) (by rw [← hinv 0, h, h4])
      have hb0_cases : b.val 0 = 1 ∨ b.val 0 = 2 ∨ b.val 0 = 3 := by
        revert hb0_ne0 hb0_ne4; generalize b.val 0 = z; fin_cases z <;> decide
      rcases hb0_cases with h0 | h0 | h0
      · refine Or.inr (Or.inl (Subtype.ext (Equiv.ext fun y => ?_)))
        have h1 : b.val 1 = 0 := by rw [← h0, hinv]
        have h2 := huniq 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) h0
        have h2v : b.val 2 = 3 := by revert h2; generalize b.val 2 = z; fin_cases z <;> decide
        have h3v : b.val 3 = 2 := by rw [← h2v, hinv]
        fin_cases y <;> first | exact h0 | exact h1 | exact h2v | exact h3v | exact h4
      · refine Or.inr (Or.inr (Or.inl (Subtype.ext (Equiv.ext fun y => ?_))))
        have h2 : b.val 2 = 0 := by rw [← h0, hinv]
        have h1 := huniq 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) h0
        have h1v : b.val 1 = 3 := by revert h1; generalize b.val 1 = z; fin_cases z <;> decide
        have h3v : b.val 3 = 1 := by rw [← h1v, hinv]
        fin_cases y <;> first | exact h0 | exact h1v | exact h2 | exact h3v | exact h4
      · refine Or.inr (Or.inr (Or.inr (Subtype.ext (Equiv.ext fun y => ?_))))
        have h3 : b.val 3 = 0 := by rw [← h0, hinv]
        have h1 := huniq 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) h0
        have h1v : b.val 1 = 2 := by revert h1; generalize b.val 1 = z; fin_cases z <;> decide
        have h2v : b.val 2 = 1 := by rw [← h1v, hinv]
        fin_cases y <;> first | exact h0 | exact h1v | exact h2v | exact h3 | exact h4
  have hAgen : Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹} = ⊤ := by
    let K := Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹}
    have hv1K : v1 ∈ K := Subgroup.subset_closure ⟨1, v1, Or.inr (Or.inl rfl), by simp⟩
    have hv2K : v2 ∈ K := Subgroup.subset_closure ⟨1, v2, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    have hKcard_gt : 12 < Nat.card K := by
      let c1 : G := mkE 0 4 1 2 (by decide) (by decide)
      let c2 : G := mkE 1 4 0 2 (by decide) (by decide)
      let c3 : G := mkE 2 4 0 1 (by decide) (by decide)
      let c4 : G := mkE 3 4 0 1 (by decide) (by decide)
      let gens : List G :=
        [1, v1, v2, v3,
         c1 * v1 * c1⁻¹, c1 * v2 * c1⁻¹, c1 * v3 * c1⁻¹,
         c2 * v1 * c2⁻¹, c2 * v2 * c2⁻¹, c2 * v3 * c2⁻¹,
         c3 * v1 * c3⁻¹, c3 * v2 * c3⁻¹, c3 * v3 * c3⁻¹,
         c4 * v1 * c4⁻¹, c4 * v2 * c4⁻¹, c4 * v3 * c4⁻¹]
      let _ : DecidablePred (· ∈ K) := Classical.decPred _
      have hsub : gens.toFinset ⊆ (Finset.univ.filter fun g : G => g ∈ K) := by
        intro g hg
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [gens, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl
        · exact K.one_mem
        · exact hv1K
        · exact hv2K
        · exact Subgroup.subset_closure ⟨1, v3, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
        · exact Subgroup.subset_closure ⟨c1, v1, Or.inr (Or.inl rfl), rfl⟩
        · exact Subgroup.subset_closure ⟨c1, v2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c1, v3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c2, v1, Or.inr (Or.inl rfl), rfl⟩
        · exact Subgroup.subset_closure ⟨c2, v2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c2, v3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c3, v1, Or.inr (Or.inl rfl), rfl⟩
        · exact Subgroup.subset_closure ⟨c3, v2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c3, v3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c4, v1, Or.inr (Or.inl rfl), rfl⟩
        · exact Subgroup.subset_closure ⟨c4, v2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact Subgroup.subset_closure ⟨c4, v3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      have hcard_ge : 16 ≤ gens.toFinset.card := by
        have hnd : gens.Nodup := by decide
        rw [List.toFinset_card_of_nodup hnd]; decide
      have hle := Finset.card_le_card hsub
      have hKeq : (Finset.univ.filter fun g : G => g ∈ K).card = Nat.card K := by
        rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
      omega
    have hK_dvd : Nat.card K ∣ 60 := by
      have := Subgroup.card_subgroup_dvd_card K
      rwa [hGnat] at this
    have hA4 : 4 ∣ Nat.card K := by
      have hAK : A ≤ K := by
        rintro a (rfl | rfl | rfl | rfl)
        · exact K.one_mem
        · exact hv1K
        · exact hv2K
        · exact Subgroup.subset_closure ⟨1, v3, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
      have h4 : Nat.card A = 4 := by
        let _ : DecidablePred (· ∈ A) := Classical.decPred _
        let lA : List G := [1, v1, v2, v3]
        have hAeq : (Finset.univ.filter fun g : G => g ∈ A) = lA.toFinset := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lA, List.mem_toFinset,
            List.mem_cons, List.not_mem_nil, or_false]; rfl
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hAeq,
          List.toFinset_card_of_nodup (by decide : lA.Nodup)]; decide
      rw [← h4]; exact Subgroup.card_dvd_of_le hAK
    have h3 : 3 ∣ Nat.card K := by
      let c1 : G := mkE 0 4 2 3 (by decide) (by decide)
      let cyc : G := v1 * (c1 * v1 * c1⁻¹)
      have hcycK : cyc ∈ K := K.mul_mem hv1K (Subgroup.subset_closure
        ⟨c1, v1, Or.inr (Or.inl rfl), rfl⟩)
      let _ : Fintype K := Fintype.ofFinite _
      have hord3 : orderOf (⟨cyc, hcycK⟩ : K) = 3 := by
        rw [orderOf_eq_iff (by decide : 0 < 3)]
        refine ⟨Subtype.ext (by
            rw [Subgroup.coe_pow, OneMemClass.coe_one]; change cyc ^ 3 = 1; decide),
          fun m hm0 hm3 => ?_⟩
        interval_cases m
        · intro h; have h' : cyc ^ 1 = 1 := by
            have := congrArg Subtype.val h; rwa [Subgroup.coe_pow, OneMemClass.coe_one] at this
          revert h'; decide
        · intro h; have h' : cyc ^ 2 = 1 := by
            have := congrArg Subtype.val h; rwa [Subgroup.coe_pow, OneMemClass.coe_one] at this
          revert h'; decide
      rw [← hord3, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hK60 : Nat.card K = 60 := by
      rcases hK_dvd with ⟨q, hq⟩
      have h12 : 12 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hA4 h3
      rcases h12 with ⟨r, hr⟩
      have hrq : r * q = 5 :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (by rw [← mul_assoc, ← hr]; exact hq.symm)
      have hr5 : r = 5 := by
        rcases (Nat.dvd_prime Nat.prime_five).mp ⟨q, hrq.symm⟩ with h1 | h5
        · omega
        · exact h5
      omega
    exact Subgroup.eq_top_of_card_eq K (by rw [hK60, hGnat])
  have hperf : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) = ⊤ := by
    let D : Subgroup G := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
    have hAv : ∀ a ∈ A, a ∈ D := by
      have hv2_comm : v2 ∈ D := by
        let x : G := mkE 0 1 1 2 (by decide) (by decide)
        have hxy : ⁅x, v1⁆ = v2 := by decide
        rw [← hxy]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top v1)
      have hv1_comm : v1 ∈ D := by
        let x : G := mkE 0 2 2 1 (by decide) (by decide)
        have hxy : ⁅x, v2⁆ = v1 := by decide
        rw [← hxy]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top v2)
      have hv3_comm : v3 ∈ D := by
        have : v1 * v2 = v3 := by decide
        rw [← this]; exact D.mul_mem hv1_comm hv2_comm
      rintro a (rfl | rfl | rfl | rfl)
      · exact D.one_mem
      · exact hv1_comm
      · exact hv2_comm
      · exact hv3_comm
    have hsub : Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹} ≤ D := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, a, ha, rfl⟩
      exact (inferInstance : D.Normal).conj_mem a (hAv a ha) g
    exact eq_top_iff.mpr (le_trans (le_of_eq hAgen.symm) hsub)
  exact iwasawa_primitive_simplicity hfaith x₀ htrans hmax hperf A hAS hAnorm hAab hAgen

example :
    IsSimpleGroup (ProjSL 3 (ZMod 2)) ∧
      IsSimpleGroup (ProjSL 3 (ZMod 3)) ∧
      IsSimpleGroup (ProjSL 3 ℚ) ∧
      IsSimpleGroup (ProjSL 4 ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨(projSL_isSimpleGroup_all_fields 3 (ZMod 2) le_rfl).right.right,
    (projSL_isSimpleGroup_all_fields 3 (ZMod 3) le_rfl).right.right,
    (projSL_isSimpleGroup_all_fields 3 ℚ le_rfl).right.right,
    (projSL_isSimpleGroup_all_fields 4 ℚ (by decide)).right.right⟩

example :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
      Nat.card (ProjSL 2 (ZMod 3)) = 12 ∧
      IsSimpleGroup (ProjSL 3 (ZMod 2)) ∧
      Nat.card (ProjSL 3 (ZMod 2)) = 168 ∧
      Nat.card (ProjSL 3 (ZMod 3)) = 5616 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := projSL_finite_card 2 (ZMod 3) (by decide)
  have h3 := projSL_finite_card 3 (ZMod 3) (by decide)
  have hklein := projSL_three_zmod2_klein_168
  have hSL2 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [h2.left, ZMod.card]; decide
  have hPSL2 : Nat.card (ProjSL 2 (ZMod 3)) = 12 := by
    have hmul := h2.right.right
    rw [hSL2, ZMod.card] at hmul
    have hg : Nat.gcd 2 (3 - 1) = 2 := by decide
    rw [hg] at hmul; omega
  have hSL3 : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)) = 5616 := by
    rw [h3.left, ZMod.card]; decide
  have hPSL3 : Nat.card (ProjSL 3 (ZMod 3)) = 5616 := by
    have hmul := h3.right.right
    rw [hSL3, ZMod.card] at hmul
    have hg : Nat.gcd 3 (3 - 1) = 1 := by decide
    rw [hg, mul_one] at hmul; exact hmul
  exact ⟨hSL2, hPSL2, hklein.left, hklein.right, hPSL3⟩

example :
    ¬ IsSimpleGroup (ProjSp 2 (ZMod 2)) ∧
      IsSimpleGroup (ProjSp 3 (ZMod 2)) ∧
      IsSimpleGroup (ProjSp 2 (ZMod 3)) ∧
      IsSimpleGroup (ProjSp 2 ℚ) ∧
      Nat.card (ProjSp 2 (ZMod 3)) = 25920 ∧
      Nat.card (ProjSp 3 (ZMod 2)) = 1451520 := by
  have hne30 : (2 : ZMod 3) ≠ 0 := by decide
  have hne31 : (2 : ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h22_not : ¬ IsSimpleGroup (ProjSp 2 (ZMod 2)) := by
    intro hS
    obtain ⟨a, ha0, ha1⟩ := (projSp_isSimpleGroup_all_fields_iff 2 (ZMod 2) le_rfl).left.mp hS rfl
    fin_cases a
    · exact ha0 rfl
    · exact ha1 rfl
  have h23 := (projSp_isSimpleGroup_all_fields_iff 2 (ZMod 3) le_rfl).left.mpr
    (fun _ => ⟨2, hne30, hne31⟩)
  have h2q := (projSp_isSimpleGroup_all_fields_iff 2 ℚ le_rfl).left.mpr
    (fun _ => ⟨2, by decide, by decide⟩)
  have hmul23 := projSp_finite_card 2 (ZMod 3) (by decide)
  have hsp6 := projSp_three_zmod2_simple_and_card
  have hSp23 : Fintype.card (SympMatGroup 2 (ZMod 3)) = 51840 := by
    rw [sympMatGroup_card 2 (ZMod 3), ZMod.card]; decide
  have hPSp23 : Nat.card (ProjSp 2 (ZMod 3)) = 25920 := by
    rw [hSp23, ZMod.card] at hmul23
    have hg : Nat.gcd 2 (3 - 1) = 2 := by decide
    rw [hg] at hmul23; omega
  exact ⟨h22_not, hsp6.left, h23, h2q, hPSp23, hsp6.right⟩

/-! ### Part 3: Bruhat–Tits BN-pairs, parabolic lattice, & `GL_n(K)` Schubert cells -/

example :
    bruhatInvCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      bruhatInvCount (Equiv.swap (0 : Fin 3) 2) = 3 ∧
      (glPermUnit (ZMod 2) (Equiv.swap (0 : Fin 2) 1)).val 1 0 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [(mem_glBorel_and_glMonomial_iff 2 (ZMod 2)).left (Equiv.swap (0 : Fin 2) 1)]
  decide

example :
    (∀ (π : Equiv.Perm (Fin 3))
        (hπ : glPermUnit (ZMod 2) π ∈ glMonomialSubgroup 3 (ZMod 2)),
      glWeylMulEquiv 3 (ZMod 2) (QuotientGroup.mk ⟨glPermUnit (ZMod 2) π, hπ⟩) = π) ∧
      IsTitsBNPair (glBorelSubgroup 3 (ZMod 2)) (glMonomialSubgroup 3 (ZMod 2))
        (glSimpleReflSet 3 (ZMod 2)) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
        ∃! w : TitsWeylGroup (glBorelSubgroup 3 (ZMod 2)) (glMonomialSubgroup 3 (ZMod 2)),
          g ∈ bruhatDoubleCoset (glBorelSubgroup 3 (ZMod 2)) (glMonomialSubgroup 3 (ZMod 2)) w) ∧
      Nat.card {P : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) //
        glBorelSubgroup 3 (ZMod 2) ≤ P} = 4 ∧
      (∃ J : Set (glSimpleReflSet 3 (ZMod 2)),
        glBorelSubgroup 3 (ZMod 2) ⊔ ⊥ =
          titsStandardParabolic
            (gl_isTitsBNPair_and_bruhat 3 (ZMod 2) (by decide)).right.left J) := by
  have hGL3 := gl_isTitsBNPair_and_bruhat 3 (ZMod 2) (by decide)
  have hBN := hGL3.right.left
  have hrig := (titsStandardParabolic_card_and_rigidity hBN).right.right.right ⊥ inferInstance
  exact ⟨fun π hπ => hGL3.left π hπ, hBN, fun g => titsBNPair_bruhat_existsUnique hBN g,
    hGL3.right.right.right, hrig⟩

example :
    (∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
      ∃! t : Equiv.Perm (Fin 2) ×
          Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ×
          Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
        IsSchubertUnitUpper t.fst t.snd.fst ∧
        t.snd.snd ∈ glBorelSubgroup 2 (ZMod 2) ∧
        g = t.snd.fst * glPermUnit (ZMod 2) t.fst * t.snd.snd) ∧
    (∃! t : Equiv.Perm (Fin 3) ×
        Matrix.GeneralLinearGroup (Fin 3) ℚ × Matrix.GeneralLinearGroup (Fin 3) ℚ,
      let (π, u, b) := t
      IsSchubertUnitUpper π u ∧ b ∈ glBorelSubgroup 3 ℚ ∧
        (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ) = u * glPermUnit ℚ π * b) :=
  ⟨fun g => gl_schubert_normal_form_existsUnique g,
    gl_schubert_normal_form_existsUnique (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)⟩

example :
    Fintype.card (glBorelSubgroup 2 (ZMod 2)) = 2 ∧
      Fintype.card {g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) //
        g ∈ glBruhatCell (ZMod 2) (Equiv.swap (0 : Fin 2) 1)} = 4 ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
      Fintype.card (glBorelSubgroup 3 (ZMod 2)) = 8 ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 ∧
      (∑ π : Equiv.Perm (Fin 3), (Fintype.card (ZMod 2)) ^ bruhatInvCount π) = 21 ∧
      Fintype.card (glBorelSubgroup 2 (ZMod 3)) = 12 ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h22 := gl_bruhat_cell_card_and_flag_poincare 2 (ZMod 2)
  have h32 := gl_bruhat_cell_card_and_flag_poincare 3 (ZMod 2)
  have h23 := gl_bruhat_cell_card_and_flag_poincare 2 (ZMod 3)
  have hB22 : Fintype.card (glBorelSubgroup 2 (ZMod 2)) = 2 := by
    rw [h22.right.left, ZMod.card]; decide
  have hC22 : Fintype.card {g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) //
      g ∈ glBruhatCell (ZMod 2) (Equiv.swap (0 : Fin 2) 1)} = 4 := by
    rw [h22.left (Equiv.swap (0 : Fin 2) 1), hB22, ZMod.card]; decide
  have hP22 : (∑ π : Equiv.Perm (Fin 2), (Fintype.card (ZMod 2)) ^ bruhatInvCount π) = 3 := by
    rw [h22.right.right.right, ZMod.card]; decide
  have hGL22 : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [h22.right.right.left, hB22, hP22]
  have hB32 : Fintype.card (glBorelSubgroup 3 (ZMod 2)) = 8 := by
    rw [h32.right.left, ZMod.card]; decide
  have hP32 : (∑ π : Equiv.Perm (Fin 3), (Fintype.card (ZMod 2)) ^ bruhatInvCount π) = 21 := by
    rw [h32.right.right.right, ZMod.card]; decide
  have hGL32 : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 := by
    rw [h32.right.right.left, hB32, hP32]
  have hB23 : Fintype.card (glBorelSubgroup 2 (ZMod 3)) = 12 := by
    rw [h23.right.left, ZMod.card]; decide
  have hP23 : (∑ π : Equiv.Perm (Fin 2), (Fintype.card (ZMod 3)) ^ bruhatInvCount π) = 4 := by
    rw [h23.right.right.right, ZMod.card]; decide
  have hGL23 : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
    rw [h23.right.right.left, hB23, hP23]
  exact ⟨hB22, hC22, hGL22, hB32, hGL32, hP32, hB23, hGL23⟩

/-! ### Axiom audits on all 20 public theorems -/

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.darbouxSympForm_and_sympTransvec_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms darbouxSympForm_and_sympTransvec_basic

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.darboux_alternating_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms darboux_alternating_normal_form

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.sympMatGroup_eq_closure_transvec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sympMatGroup_eq_closure_transvec

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.isSympMatrix_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSympMatrix_det_eq_one

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.mem_center_sympMatGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_center_sympMatGroup_iff

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.sympMatGroup_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sympMatGroup_card

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.sympMatGroup_two_zmod2_card_and_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sympMatGroup_two_zmod2_card_and_derived

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.iwasawa_primitive_simplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwasawa_primitive_simplicity

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSL_isSimpleGroup_all_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSL_isSimpleGroup_all_fields

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSL_finite_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSL_finite_card

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSL_three_zmod2_klein_168' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSL_three_zmod2_klein_168

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSp_isSimpleGroup_all_fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSp_isSimpleGroup_all_fields_iff

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSp_finite_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSp_finite_card

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.projSp_three_zmod2_simple_and_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projSp_three_zmod2_simple_and_card

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.titsBNPair_bruhat_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms titsBNPair_bruhat_existsUnique

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.titsStandardParabolic_card_and_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms titsStandardParabolic_card_and_rigidity

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.mem_glBorel_and_glMonomial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_glBorel_and_glMonomial_iff

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.gl_isTitsBNPair_and_bruhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gl_isTitsBNPair_and_bruhat

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.gl_schubert_normal_form_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gl_schubert_normal_form_existsUnique

/-- info: 'Cslib.GroupTheory.SymplecticPSLAndBruhat.gl_bruhat_cell_card_and_flag_poincare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gl_bruhat_cell_card_and_flag_poincare

end Cslib.GroupTheory.SymplecticPSLAndBruhat.Tests
