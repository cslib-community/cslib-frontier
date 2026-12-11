/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.FuzzyMapping
public import Mathlib.Algebra.Field.ZMod

import CslibFrontier.Probability.PMF.EventCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Black-Box Fuzzy Mapping, Fuzzy OPRF, and Fuzzy PSI Compilers

Concrete `ZMod 17` witnesses exercising `Cslib.Crypto.Protocols.FuzzyPSI`:

1. `dhOPRF2ExactFuzzyMapping` over `G = ZMod 17` (`nR = 2, nS = 2`): exact `ε_corr = 0`
   consistency, exact `ε_hide = 0` receiver privacy (`fuzzyPSI_of_fuzzyMapping_receiver_private`
   and `fuzzyPSI_of_fuzzyMapping_receiver_private_adv`), and preservation under `toFuzzyOPRF`.
2. Concrete injective-center exact table mapping `exactTableFM` over `X = Fin 4`, `Y = ZMod 17`
   (`R = ![0, 2]`, `S = ![2, 1]`): `inter = {0}`, `outOfBallReal = outOfBallIdeal`, `toFuzzyOPRF`
   consistency/out-of-ball uniformity preservation, and concrete `≤ 4 / 17 < 1` correctness and
   sender-privacy simulation bounds.
-/

public section

namespace CslibFrontierTests.Crypto.FuzzyMapping

open Cslib.Crypto.Protocols.FuzzyPSI
open scoped Cslib.Probability.PMF

/-- Concrete exact-equality mapping over `X = Fin 4`, `Y = ZMod 17`, `nR = 2` using uniform
independent lookup tables `(tag, outKey)` (`ε_corr = 0`, `ε_out = 0`). -/
@[expose] noncomputable def exactTableFM :
    FuzzyMapping 2 (Fin 4) (ZMod 17) (Fin 2 → Fin 4) (Fin 2 → ZMod 17) Unit
      ((Fin 2 → Fin 4) × (Fin 2 → ZMod 17) × (Fin 4 → ZMod 17)) where
  fmGen R := PMF.pure ((), R)
  fmEval R := (Cslib.Probability.PMF.uniformOfFintype
      ((Fin 2 → ZMod 17) × (Fin 4 → ZMod 17))).map fun q ↦ ((R, q.1, q.2), q.1)
  fmSenderMap := fun (rTbl, tags, outFn) x ↦
    if h : ∃ j, x = rTbl j then tags (Classical.choose h) else outFn x
  fmReceiverDerive _ m2 j := m2 j

private theorem exactTableFM_consistent :
    exactTableFM.IsConsistent (fun c ↦ {c}) Function.Injective 0 := by
  intro R hR j x hx
  have hx' : x = R j := by simpa using hx
  subst hx'
  have hzero : (exactTableFM.exec R).toOuterMeasure
      {t | match t with
        | (st, _, k, m2) =>
          exactTableFM.fmSenderMap k (R j) ≠ exactTableFM.fmReceiverDerive st m2 j} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun t ht ↦ ?_
    simp only [FuzzyMapping.exec, exactTableFM, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at ht
    rcases ht with ⟨_, ⟨⟨_, rfl⟩, rfl⟩, _, ⟨a, _, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, not_not, exactTableFM]
    split_ifs with hfin
    · exact congrArg a.1 (hR (Classical.choose_spec hfin).symm)
    · exact absurd ⟨j, rfl⟩ hfin
  simp [hzero]

private theorem exactTableFM_outOfBallUniform :
    exactTableFM.IsOutOfBallUniform (fun c ↦ {c}) Function.Injective 0 := by
  intro R _ x hx q qs hqs
  have hxnot : ¬ ∃ j : Fin 2, x = R j := fun ⟨j, hj⟩ ↦ hx j hj
  have heq : exactTableFM.outOfBallReal R qs x = exactTableFM.outOfBallIdeal R qs := by
    simp only [FuzzyMapping.outOfBallReal, FuzzyMapping.outOfBallIdeal, FuzzyMapping.exec,
      exactTableFM, PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    simp only [Function.comp_def]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl ((Fin 2 → ZMod 17) × (Fin 4 → ZMod 17))),
        ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl ((Fin 2 → ZMod 17) × (Fin 4 → ZMod 17)))]
    simp only [Equiv.refl_apply]
    refine congrArg (Cslib.Probability.PMF.uniformOfFintype _).bind (funext fun tag ↦ ?_)
    have hres : ∀ (f : Fin 4 → ZMod 17) (u : ZMod 17),
        (((), tag), (fun i ↦ exactTableFM.fmSenderMap (R, tag, Function.update f x u) (qs i)),
          exactTableFM.fmSenderMap (R, tag, Function.update f x u) x) =
        (((), tag), (fun i ↦ exactTableFM.fmSenderMap (R, tag, f) (qs i)), u) := fun f u ↦ by
      refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) ?_)
      · dsimp [exactTableFM]
        split_ifs with hi
        · rfl
        · simp [Function.update_of_ne (hqs i)]
      · dsimp [exactTableFM]
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hxnot]
        exact Function.update_self x u f
    have hadapt := Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (fun (_ : Fin 4 → ZMod 17) ↦ x) (fun _ _ ↦ rfl)
      (fun f ↦ PMF.pure (((), tag), (fun i ↦ exactTableFM.fmSenderMap (R, tag, f) (qs i)),
        exactTableFM.fmSenderMap (R, tag, f) x))
    change (Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 17)).bind (fun f ↦
        PMF.pure (((), tag), (fun i ↦ exactTableFM.fmSenderMap (R, tag, f) (qs i)),
          exactTableFM.fmSenderMap (R, tag, f) x)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 17)).bind fun f ↦
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 17)).map fun u ↦
          (((), tag), (fun i ↦ exactTableFM.fmSenderMap (R, tag, f) (qs i)), u)
    rw [← hadapt]
    simp_rw [← PMF.bind_pure_comp, Function.comp_def, hres]
  rw [heq, dist_self]

/-- Concrete witness for `dhOPRF2ExactFuzzyMapping`, `toFuzzyOPRF`, and the generic Fuzzy PSI
compiler over `ZMod 17`. -/
theorem witness_fuzzyMapping_zmod17 :
    let R_oprf : Fin 2 → Fin 4 := ![1, 3]
    let S_oprf : Fin 2 → Fin 4 := ![3, 0]
    let dh := dhOPRF2ExactFuzzyMapping (nR := 2) (q := 17) (X := Fin 4)
      (1 : ZMod 17) (fun v ↦ (v.val : ZMod 17))
    let pExt : PMF (ZMod 17) := Cslib.Probability.PMF.uniformOfFintype (ZMod 17)
    let ext : ZMod 17 → ZMod 17 ≃ ZMod 17 := fun k ↦ Equiv.addRight k
    let R_tbl : Fin 2 → Fin 4 := ![0, 2]
    let S_tbl : Fin 2 → Fin 4 := ![2, 1]
    let inter := fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl S_tbl
    let matchIdx : Fin 2 → Fin 2 := fun _ ↦ 1
    (toFuzzyOPRF dh pExt ext).IsConsistent (fun c ↦ {c}) (fun _ ↦ True) 0 ∧
    (toFuzzyOPRF dh pExt ext).IsReceiverPrivate (fun _ ↦ True) 0 ∧
    dist (psiSenderView dh R_oprf S_oprf) (psiSenderView dh S_oprf S_oprf) = 0 ∧
    (∀ D, |(((psiSenderView dh R_oprf S_oprf).bind D) true).toReal -
      (((psiSenderView dh S_oprf S_oprf).bind D) true).toReal| = 0) ∧
    (toFuzzyOPRF exactTableFM pExt ext).IsOutOfBallUniform (fun c ↦ {c}) Function.Injective 0 ∧
    inter = {0} ∧
    ((psiOutputDist exactTableFM R_tbl S_tbl).toOuterMeasure {out | out ≠ inter}).toReal ≤
      (4 : ℝ) / 17 ∧
    dist (psiRealReceiverJoint exactTableFM R_tbl S_tbl)
      (psiIdealReceiverJoint exactTableFM R_tbl inter matchIdx) ≤ (4 : ℝ) / 17 ∧
    ((4 : ℝ) / 17 < 1) := by
  intro R_oprf S_oprf dh pExt ext R_tbl S_tbl inter matchIdx
  have hdh_c := dhOPRF2ExactFuzzyMapping_consistent (nR := 2) (q := 17) (X := Fin 4)
    (1 : ZMod 17) (fun v ↦ (v.val : ZMod 17))
  have hdh_p := dhOPRF2ExactFuzzyMapping_receiver_private (nR := 2) (q := 17) (X := Fin 4)
    (g := (1 : ZMod 17)) (fun z ↦ ⟨z, by simp⟩) (fun v ↦ (v.val : ZMod 17))
  have hkoprf := fuzzyOPRF_of_fuzzyMapping_outOfBallUniform exactTableFM pExt ext
    (fun c ↦ {c}) Function.Injective exactTableFM_outOfBallUniform
  have hinter : inter = {0} := by
    ext i; fin_cases i <;>
      simp [inter, fuzzyInter, R_tbl, S_tbl]
  have hR_inj : Function.Injective R_tbl := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [R_tbl]
  have hS_inj : Function.Injective S_tbl := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [S_tbl]
  have hmatch : ∀ i, i ∈ inter → S_tbl i ∈ ({R_tbl (matchIdx i)} : Set (Fin 4)) := by
    intro i hi; rw [hinter, Finset.mem_singleton] at hi; subst hi; decide
  have hcorr_psi :
      ((psiOutputDist exactTableFM R_tbl S_tbl).toOuterMeasure {out | out ≠ inter}).toReal ≤
        (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_correct exactTableFM (fun c ↦ {c})
      Function.Injective (le_refl 0) (le_refl 0) exactTableFM_consistent
      exactTableFM_outOfBallUniform hR_inj S_tbl).trans_eq (by rw [ZMod.card]; norm_num)
  have hsim_psi :
      dist (psiRealReceiverJoint exactTableFM R_tbl S_tbl)
        (psiIdealReceiverJoint exactTableFM R_tbl inter matchIdx) ≤ (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_sender_private exactTableFM (fun c ↦ {c})
      Function.Injective (le_refl 0) exactTableFM_consistent exactTableFM_outOfBallUniform hR_inj
      hS_inj matchIdx hmatch).trans_eq (by rw [ZMod.card]; norm_num)
  exact ⟨fuzzyOPRF_of_fuzzyMapping_consistent dh pExt ext _ _ hdh_c,
    fuzzyOPRF_of_fuzzyMapping_receiver_private dh pExt ext _ hdh_p,
    le_antisymm
      (fuzzyPSI_of_fuzzyMapping_receiver_private dh _ hdh_p trivial trivial S_oprf)
      dist_nonneg,
    fun D ↦ le_antisymm
      (fuzzyPSI_of_fuzzyMapping_receiver_private_adv dh _ hdh_p trivial trivial S_oprf D)
      (abs_nonneg _),
    hkoprf, hinter, hcorr_psi, hsim_psi, by norm_num⟩

end CslibFrontierTests.Crypto.FuzzyMapping
