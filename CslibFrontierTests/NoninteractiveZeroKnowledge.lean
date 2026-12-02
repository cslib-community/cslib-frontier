/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.NoninteractiveZeroKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Checked instances of common-random-string proofs

Includes a non-dyadic `1 / 3` `NIPZK` protocol (`thirdsProtocol`) simulated perfectly with zero
statistical error by a strict polynomial-time simulator (`thirdsSim`) that aborts (`none`) with
probability `1 / 4 ≤ 1 / 2` via rejection sampling on `2` private coin bits.
-/

set_option linter.privateModule false

@[expose] section

namespace CslibFrontierTests.NoninteractiveZeroKnowledge

open Cslib.Complexity Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal

private noncomputable def echoProtocol : CRSProtocol encBool where
  commonLength := 1
  proofLength := 1
  verify := Prod.fst
  computableInPolyTime_verify := ComputableInPolyTime.fst encBool encBits
  respond := fun _ r => PMF.pure r

/-- The honest transcript retains the dependence between the common string and the proof. -/
example (a : Bool) {t : CRSTranscript} (h : t ∈ (echoProtocol.transcript a).support) :
    t.commonString = t.proof ∧ t.accepted = a := by
  dsimp only [CRSProtocol.transcript, echoProtocol] at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨r, _, hr⟩ := h
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨proof, hproof, rfl⟩ := hr
  rw [PMF.mem_support_pure_iff] at hproof
  subst hproof
  exact ⟨rfl, rfl⟩

example : {b : Bool | b = true} ∈ NISZK encBool := by
  apply NIPZK_subset_NISZK encBool
  apply BPP_subset_NIPZK encBool
  apply P_subset_BPP
  exact mem_P.mpr ⟨id, ComputableInPolyTime.id', fun _ => Iff.rfl⟩

private def thirdWords : Fin 3 → List Bool
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]

private def thirdProofVec : Fin 3 → (Fin 2 → Bool)
  | 0 => ![false, false]
  | 1 => ![false, true]
  | 2 => ![true, false]

private theorem ofFn_thirdProofVec_cast (i : Fin 3) {n : ℕ} (hn : n = 2) :
    List.ofFn (fun k : Fin n => thirdProofVec i (k.cast hn)) = thirdWords i := by
  subst hn
  fin_cases i <;> decide

private noncomputable def thirdsProtocol : CRSProtocol encBool where
  commonLength := 0
  proofLength := 2
  verify := fun p =>
    p.1 && (p.2 == [false, false] || p.2 == [false, true] || p.2 == [true, false])
  computableInPolyTime_verify := by fun_prop
  respond := fun a _ =>
    (PMF.uniformOfFintype (Fin 3)).map fun i k =>
      thirdProofVec i (k.cast (Polynomial.eval_ofNat 2 (encBool a).length))

private noncomputable def thirdsSim : CRSTranscriptSimulator encBool where
  coinLength := 2
  sample := fun p =>
    if p.2 == [true, true] then none else some (CRSTranscript.mk [] p.2 p.1)
  computableInPolyTime_sample := by
    have hmk : ComputableInPolyTime (fun p : Bool × List Bool => CRSTranscript.mk [] p.2 p.1)
        (encProd encBool encBits) encCRSTranscript := by fun_prop
    exact ComputableInPolyTime.ite (by fun_prop)
      (ComputableInPolyTime.const (none : Option CRSTranscript))
      (((OptionEncoding.some (enc₁ := encCRSTranscript)
        (enc := encOption encCRSTranscript)).computableInPolyTime).comp hmk)

private def fin2Equiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

private theorem map_ofFn_uniform {n m : ℕ} (h : n = m) :
    (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn =
      (PMF.uniformOfFintype (Fin m → Bool)).map List.ofFn := by
  subst h
  rfl

private theorem map_ofFn_fin2 :
    (PMF.uniformOfFintype (Fin 2 → Bool)).map List.ofFn =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p => [p.1, p.2] := by
  have heq : PMF.uniformOfFintype (Fin 2 → Bool) =
      (PMF.uniformOfFintype (Bool × Bool)).map fin2Equiv := by
    ext f
    rw [PMF.map_apply, tsum_eq_single (fin2Equiv.symm f) fun p hp => by
      have hne : f ≠ fin2Equiv p := fun h => hp (by rw [h, Equiv.symm_apply_apply])
      simp [hne]]
    simp [PMF.uniformOfFintype_apply]
  rw [heq, PMF.map_comp]
  rfl

private theorem thirdsSim_runRaw_true :
    thirdsSim.runRaw true =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        if [p.1, p.2] == [true, true] then none
        else some (CRSTranscript.mk [] [p.1, p.2] true) := by
  calc thirdsSim.runRaw true
      = ((PMF.uniformOfFintype (Fin ((2 : Polynomial ℕ).eval (encBool true).length) → Bool)).map
          List.ofFn).map fun w => thirdsSim.sample (true, w) := by
        rw [CRSTranscriptSimulator.runRaw, PMF.map_comp]; rfl
    _ = ((PMF.uniformOfFintype (Bool × Bool)).map fun p => [p.1, p.2]).map
          fun w => thirdsSim.sample (true, w) := by
        rw [map_ofFn_uniform (Polynomial.eval_ofNat 2 _), map_ofFn_fin2]
    _ = _ := by rw [PMF.map_comp]; rfl

private theorem thirdsProtocol_transcript_true :
    thirdsProtocol.transcript true =
      (PMF.uniformOfFintype (Fin 3)).map fun i =>
        CRSTranscript.mk [] (thirdWords i) true := by
  dsimp only [CRSProtocol.transcript, thirdsProtocol]
  simp only [Polynomial.eval_zero, List.ofFn_zero, PMF.bind_const, PMF.map_comp, List.nil_append]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin 3))) (funext fun i => ?_)
  simp only [Function.comp_apply, ofFn_thirdProofVec_cast]
  fin_cases i <;> rfl

/-- Non-dyadic (`1 / 3`) honest proof distribution simulated with zero error in `NIPZK` via
simulator failure `none` (`⊥`) on `[true, true]` (abort probability `1 / 4 ≤ 1 / 2`). -/
theorem thirds_mem_NIPZK : {b : Bool | b = true} ∈ NIPZK encBool := by
  refine ⟨thirdsProtocol, thirdsSim, ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · have ha' : a = true := ha
    subst ha'
    rw [thirdsProtocol_transcript_true, PMF.map_comp]
    have hconst : (CRSTranscript.accepted ∘ fun i : Fin 3 =>
        CRSTranscript.mk [] (thirdWords i) true) = Function.const (Fin 3) true := rfl
    rw [hconst, PMF.map_const, PMF.pure_apply_self]
    norm_num [ENNReal.div_le_iff]
  · have ha' : a = false := Bool.eq_false_iff.mpr ha
    subst ha'
    refine boundedErrorAt_false_iff.mpr ?_
    have hzero : acceptCount (arthurMerlinSlice encBool thirdsProtocol.proofLength
        thirdsProtocol.verify) false
        (Polynomial.eval (encBool false).length thirdsProtocol.commonLength) = 0 :=
      Finset.card_eq_zero.mpr
        (Finset.eq_empty_of_forall_notMem fun _ h => by
          have h2 := (Finset.mem_filter.mp h).2
          simp [thirdsProtocol, arthurMerlinSlice] at h2)
    rw [hzero, mul_zero]
    exact Nat.zero_le _
  · have ha' : a = true := ha
    subst ha'
    have hnone : thirdsSim.runRaw true none = 1 / 4 := by
      rw [thirdsSim_runRaw_true, PMF.map_apply, tsum_fintype]
      simp [Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
    have habort : thirdsSim.runRaw true none ≤ 1 / 2 := by
      rw [hnone]
      norm_num [ENNReal.div_le_iff]
    refine ⟨habort, ?_⟩
    ext ⟨r, w, acc⟩
    rw [CRSTranscriptSimulator.conditioned_apply, hnone]
    have hinv : (1 - (1 / 4 : ℝ≥0∞))⁻¹ = 4 / 3 := by
      have h1 : (1 : ℝ≥0∞) = 3 / 4 + 1 / 4 := by
        rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)]
      have hsub : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 :=
        ENNReal.sub_eq_of_eq_add (by norm_num) h1
      rw [hsub, ENNReal.inv_div (.inr (by norm_num)) (.inr (by norm_num))]
    rw [hinv, thirdsSim_runRaw_true, thirdsProtocol_transcript_true, PMF.map_apply, PMF.map_apply,
      tsum_fintype, tsum_fintype]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, thirdWords,
      PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have h43 : (4 : ℝ≥0∞)⁻¹ * (4 / 3) = (3 : ℝ≥0∞)⁻¹ := by
      rw [mul_div_assoc', ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_div]
    by_cases hr : r = []
    · subst hr
      by_cases hacc_b : acc = true
      · subst hacc_b
        by_cases hw0 : w = [false, false]
        · subst hw0
          simpa only [BEq.rfl, ↓reduceIte, reduceCtorEq, List.cons_beq_cons, beq_true,
            Bool.and_true, Bool.and_false, Bool.false_eq_true, Option.some.injEq,
            CRSTranscript.mk.injEq, List.cons.injEq, and_true, and_false, add_zero,
            Bool.and_self, Nat.reduceMul, Nat.cast_ofNat, zero_add] using h43
        · by_cases hw1 : w = [false, true]
          · subst hw1
            simpa only [BEq.rfl, ↓reduceIte, reduceCtorEq, List.cons_beq_cons, beq_true,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, Option.some.injEq,
              CRSTranscript.mk.injEq, List.cons.injEq, Bool.true_eq_false, and_true,
              and_self, and_false, add_zero, Nat.reduceMul, Nat.cast_ofNat, Bool.and_self,
              zero_add] using h43
          · by_cases hw2 : w = [true, false]
            · subst hw2
              simpa only [BEq.rfl, ↓reduceIte, reduceCtorEq, List.cons_beq_cons, beq_true,
                Bool.and_true, Bool.and_false, Bool.false_eq_true, Nat.reduceMul, Nat.cast_ofNat,
                zero_add, Option.some.injEq, CRSTranscript.mk.injEq, List.cons.injEq,
                Bool.true_eq_false, and_true, and_self, and_false, Bool.and_self,
                add_zero] using h43
            · by_cases hw3 : w = [true, true]
              · subst hw3; simp
              · simp [hw0, hw1, hw2]
      · have hacc_f : acc = false := Bool.eq_false_iff.mpr hacc_b
        subst hacc_f
        simp
    · simp [hr]

end CslibFrontierTests.NoninteractiveZeroKnowledge

end
