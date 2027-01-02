/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessBFROM
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Closed `T = 1` Non-Vacuity Witnesses and Cheating-Satisfiability Check

This module instantiates the concrete `BF-ROM`, `AI-ROM`, and pure-ROM secrecy and soundness bounds
from `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Bounds`, `SecrecyBFROM`, and
`SoundnessBFROM` at nontrivial online query budget `T = 1` with closed numerical upper bounds
strictly below `1`, and exports a cheating-satisfiability witness whose proof verifies while checked
decryption returns `none`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.exists_cheating_saltedVEnc_transcript`: cheating
  transcript witness showing that the soundness failure event is non-vacuous.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Cheating-Satisfiability Witness (Soundness Failure Event Is Non-Vacuous) -/

/-- Cheating-satisfiability witness: there exists a transcript `(ct, proof)` for statement `1`
whose verification succeeds while checked trustee decryption returns `none`. -/
public theorem exists_cheating_saltedVEnc_transcript :
    ∃ (H : VEncDomain Unit (ZMod 2) Unit 2 4 → VEncRange 2 4)
      (ct : VEncCiphertext (ZMod 2) 2 4) (proof : VEncProof (ZMod 2) 2 4),
      saltedVEncVerify (1 : ZMod 2) H () 0 () 1 ct proof = true ∧
        saltedVEncDecrypt (1 : ZMod 2) H () 0 () 1 ct = none :=
  ⟨fun _ => (0, fun _ => false),
    { left := fun _ => ⟨0, 0⟩, right := fun _ => ⟨0, 0⟩ },
    { schnorrCom := 0, shareImg := fun _ => 0, resp := ⟨0, fun _ => 0, fun _ => 0⟩ },
    by decide⟩

/-! ### Shared `ZMod 17` Helpers for `T = 1` Non-Vacuity Witnesses -/

private theorem injective_smul_one_17 :
    Function.Injective (fun k : ZMod 17 => k • (1 : ZMod 17)) := by
  have h1 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  intro x y h
  simpa only [h1] using h

private theorem prob_const_zero_cell {Salt Lbl : Type} {κ : ℕ}
    (C : VEncCDHInput Salt (ZMod 17) →
      ProbOracleComp (fun _ : VEncDomain Salt (ZMod 17) Lbl 17 κ => VEncRange 17 κ) (ZMod 17))
    (h1 : ∀ (c : VEncCDHInput Salt (ZMod 17))
      (H : VEncDomain Salt (ZMod 17) Lbl 17 κ → VEncRange 17 κ),
      Pr[(fun w => decide (w = (0 : ZMod 17))) <$> (C c).run fun d => pure (H d)] = 1)
    (H : VEncDomain Salt (ZMod 17) Lbl 17 κ → VEncRange 17 κ)
    (a : Salt) (x r : ZMod 17) :
    Pr[((fun w => decide (w = (r * x) • (1 : ZMod 17))) <$>
      C ⟨a, x • (1 : ZMod 17), r • (1 : ZMod 17)⟩).run fun d => pure (H d)] =
    if r * x = 0 then 1 else 0 := by
  have h17 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  rw [run_map]
  by_cases hrx : r * x = 0
  · simpa [hrx] using h1 _ H
  · rw [ite_eq_right hrx]
    let p := (C ⟨a, x • (1 : ZMod 17), r • (1 : ZMod 17)⟩).run fun d => pure (H d)
    have hs := Probability.PMF.sum_toReal (ProbComp.eval p)
    have hp : ((ProbComp.eval p) 0).toReal + ((ProbComp.eval p) (r * x)).toReal ≤ 1 := by
      rw [← hs, ← Finset.sum_pair (f := fun w => ((ProbComp.eval p) w).toReal) (Ne.symm hrx)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have h1' : ((ProbComp.eval p) 0).toReal = 1 := by
      simpa [p, run_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_singleton] using
        h1 ⟨a, x • (1 : ZMod 17), r • (1 : ZMod 17)⟩ H
    have hnn : 0 ≤ ((ProbComp.eval p) (r * x)).toReal := ENNReal.toReal_nonneg
    have hz : ((ProbComp.eval p) (r * x)).toReal = 0 := by linarith
    simpa [p, h17, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton] using hz

private theorem prob_const_zero_vencCDH_le {Salt Lbl : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Lbl] [DecidableEq Lbl] {κ P : ℕ}
    (O : BitFixingOracle (VEncDomain Salt (ZMod 17) Lbl 17 κ) (VEncRange 17 κ) P)
    (C : VEncCDHInput Salt (ZMod 17) →
      ProbOracleComp (fun _ : VEncDomain Salt (ZMod 17) Lbl 17 κ => VEncRange 17 κ) (ZMod 17))
    (h1 : ∀ (c : VEncCDHInput Salt (ZMod 17))
      (H : VEncDomain Salt (ZMod 17) Lbl 17 κ → VEncRange 17 κ),
      Pr[(fun w => decide (w = (0 : ZMod 17))) <$> (C c).run fun d => pure (H d)] = 1) :
    (Game.succProbability (bfromGame O (saltedVEncCDHExp (1 : ZMod 17)) C) : ℝ) ≤ 2 / 17 := by
  have hzero17 : ∀ a b : ZMod 17, a * b = 0 → a = 0 ∨ b = 0 := by decide
  have hsum_x (x : ZMod 17) :
      (17 : ℝ)⁻¹ * ∑ r : ZMod 17, (if r * x = 0 then (1 : ℝ) else 0) ≤
        if x = 0 then (1 : ℝ) else 1 / 17 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hzero : ∀ r : ZMod 17, r * x = 0 ↔ r = 0 := fun r =>
        ⟨fun h => (hzero17 r x h).resolve_right hx, fun h => by rw [h, zero_mul]⟩
      simp [hx, hzero, one_div]
  have hsum_a : (17 : ℝ)⁻¹ * ∑ x : ZMod 17, (17 : ℝ)⁻¹ * ∑ r : ZMod 17,
      (if r * x = 0 then (1 : ℝ) else 0) ≤ 2 / 17 := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsum_x x)
      (by norm_num)).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17))]
    simp only [ite_true]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod 17), (if x = 0 then (1 : ℝ) else 1 / 17) =
        16 / 17 := by
      have hc : ∑ x ∈ Finset.univ.erase (0 : ZMod 17), (if x = 0 then (1 : ℝ) else 1 / 17) =
          ∑ _x ∈ Finset.univ.erase (0 : ZMod 17), (1 / 17 : ℝ) :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      norm_num
    rw [hrest]
    norm_num
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [saltedVEncCDHExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  have hinner (a : Salt) :
      Pr[(do
        let x ← ProbOracleComp.sample ($ᵗ ZMod 17)
        let r ← ProbOracleComp.sample ($ᵗ ZMod 17)
        let w ← C ⟨a, x • (1 : ZMod 17), r • (1 : ZMod 17)⟩
        pure (@decide (w = (r * x) • (1 : ZMod 17)) (Classical.propDecidable _))).run
          fun d => pure (H d)] ≤ 2 / 17 := by
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card, div_eq_inv_mul]
    refine (le_of_eq (congrArg ((17 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_))).trans hsum_a
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card, div_eq_inv_mul]
    refine congrArg ((17 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => ?_)
    have hc := prob_const_zero_cell C h1 H a x r
    rw [run_map, map_eq_pure_bind] at hc
    rw [run_bind]
    exact (congrArg (fun p : ProbComp Bool => Pr[p]) (congrArg (Bind.bind _)
      (funext fun w => congrArg pure (decide_eq_decide.mpr Iff.rfl)))).trans hc
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Salt)) fun a _ => hinner a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Salt))).mpr (by linarith)

private def zeroCom17 (κ : ℕ) : VEncCommit (ZMod 17) 17 κ where
  schnorrCom := 0
  shareImg _ := 0
  ct := { left := fun _ => ⟨0, 0⟩, right := fun _ => ⟨0, 0⟩ }

private theorem prob_vencToCDH_proofQuery_zero {Salt Req : Type} {κ : ℕ}
    (mk : VEncRange 17 κ → Req) (c : VEncCDHInput Salt (ZMod 17))
    (H : VEncDomain Salt (ZMod 17) Unit 17 κ → VEncRange 17 κ) :
    let B : VEncOnline Salt (ZMod 17) Unit Unit Req 17 κ := fun inp =>
      match inp.challenge with
      | none => ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 κ)) >>=
          fun r => pure (.challenge (mk r) ())
      | some _ => pure (.guess false)
    Pr[(fun w => decide (w = (0 : ZMod 17))) <$>
      (vencToCDH (1 : ZMod 17) 1 B c).run fun d => pure (H d)] = 1 := by
  intro B
  have h1 : (ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : VEncDomain Salt (ZMod 17) Unit 17 κ =>
          VEncRange 17 κ)) (fun d _ => [d])) (B ⟨c.salt, c.pkT, none⟩)).run [] =
      ProbOracleComp.query (c.salt, .proof c.pkT () 0 (zeroCom17 κ)) >>= fun r =>
        pure (.challenge (mk r) (), [(c.salt, .proof c.pkT () 0 (zeroCom17 κ))]) := by
    dsimp only [B]
    rw [simulateState_bind, simulateState_query, StateT.run_bind]
    simp only [StateT.run, OracleComp.traceHandler_apply, simulateState_pure,
      List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  have hget : ∀ i : Fin 2, ([0] : List (ZMod 17)).getD i.val 0 = 0 := fun ⟨n, _⟩ => by
    cases n with
    | zero => rfl
    | succ _ => rfl
  unfold vencToCDH
  dsimp only
  rw [h1]
  simp only [B, simulateState_pure, StateT.run_pure, run_bind, run_query, run_sample, run_pure,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, List.map_cons, List.map_nil, hget, decide_true, PMF.bind_const, PMF.pure_map,
    PMF.pure_apply_self, ENNReal.toReal_one]

/-! ### Closed `T = 1` Secrecy Non-Vacuity Witnesses (`< 1`) -/

private example :
    let O : BitFixingOracle (VEncDomain (BitString 4) (ZMod 17) Unit 17 2) (VEncRange 17 2) 4 :=
      { fixed := {(fun _ => false, .proof 0 () 0 (zeroCom17 2))}, card_le := by norm_num,
        vals := fun _ => (0, fun _ => false) }
    let B : VEncOnline (BitString 4) (ZMod 17) Unit Unit (Unit × ZMod 17) 17 2 := fun inp =>
      match inp.challenge with
      | none => ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 2)) >>=
          fun r => pure (.challenge ((), r.1) ())
      | some _ => pure (.guess false)
    (Game.advantage (bfromGame O (saltedVEncRealExp (1 : ZMod 17) Prod.fst Prod.snd) B)
      (bfromGame O (saltedVEncRandExp (1 : ZMod 17)) B) : ℝ) < 1 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    dsimp only [B]
    cases c.challenge with
    | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | some _ => exact .pure _ 1
  have hbd := bfrom_saltedVEncRealRand_le (1 : ZMod 17) injective_smul_one_17 O B hB
  have hcdh : (Game.succProbability (saltedVEncExtractCDHGame (1 : ZMod 17) 1 O B) : ℝ) ≤ 2 / 17 :=
    prob_const_zero_vencCDH_le O (vencToCDH (1 : ZMod 17) 1 B) fun c H =>
      prob_vencToCDH_proofQuery_zero (fun r => ((), r.1)) c H
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hcdh ⊢
  linarith

private example :
    let O : BitFixingOracle (VEncDomain (BitString 4) (ZMod 17) Unit 17 2) (VEncRange 17 2) 4 :=
      { fixed := {(fun _ => false, .proof 0 () 0 (zeroCom17 2))}, card_le := by norm_num,
        vals := fun _ => (0, fun _ => false) }
    let B : VEncOnline (BitString 4) (ZMod 17) Unit Unit (VEncLRReq Unit 17) 17 2 := fun inp =>
      match inp.challenge with
      | none => ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 2)) >>=
          fun r => pure (.challenge ⟨(), r.1, 0⟩ ())
      | some _ => pure (.guess false)
    (Game.advantage (bfromGame O (saltedVEncLRExp (1 : ZMod 17) false) B)
      (bfromGame O (saltedVEncLRExp (1 : ZMod 17) true) B) : ℝ) < 1 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    dsimp only [B]
    cases c.challenge with
    | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | some _ => exact .pure _ 1
  have hbd := bfrom_saltedVEncLR_le (1 : ZMod 17) injective_smul_one_17 O B hB
  have hcdh : (Game.succProbability (saltedVEncExtractCDHGame (1 : ZMod 17) 1 O B) : ℝ) ≤ 2 / 17 :=
    prob_const_zero_vencCDH_le O (vencToCDH (1 : ZMod 17) 1 B) fun c H =>
      prob_vencToCDH_proofQuery_zero (fun r => ⟨(), r.1, 0⟩) c H
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hcdh ⊢
  linarith

private example :
    let A : VEncAdversary (BitString 8) (ZMod 17) Unit Unit (Unit × ZMod 17) 17 2 4 :=
      { preprocess := fun _ _ => false
        online := fun _ inp => match inp.challenge with
          | none => ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 2)) >>=
              fun r => pure (.challenge ((), r.1) ())
          | some _ => pure (.guess false) }
    (Game.advantage (saltedVEncRealGame (1 : ZMod 17) A)
      (saltedVEncRandGame (1 : ZMod 17) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.challenge with
    | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | some _ => exact .pure _ 1
  have hbd := airom_saltedVEncRealRand_of_cdh_le (1 : ZMod 17) injective_smul_one_17
    A hA (P := 1024) (by norm_num) (slack := 4) (by norm_num) (ε := 2 / 17) fun O σ =>
      prob_const_zero_vencCDH_le O (vencToCDH (1 : ZMod 17) 1 (A.online σ)) fun c H =>
        prob_vencToCDH_proofQuery_zero (fun r => ((), r.1)) c H
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (6 : ℝ) / (1024 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  rw [h2pow] at hbd
  norm_num at hbd hlin ⊢
  linarith

private example :
    let A : VEncAdversary Unit (ZMod 17) Unit Unit (Unit × ZMod 17) 17 2 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ inp => match inp.challenge with
          | none => ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 2)) >>=
              fun r => pure (.challenge ((), r.1) ())
          | some _ => pure (.guess false) }
    (Game.advantage (saltedVEncRealGame (1 : ZMod 17) A)
      (saltedVEncRandGame (1 : ZMod 17) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.challenge with
    | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | some _ => exact .pure _ 1
  have hbd := rom_saltedVEncRealRand_of_cdh_le (1 : ZMod 17) injective_smul_one_17
    A hA (ε := 2 / 17) fun O σ =>
      prob_const_zero_vencCDH_le O (vencToCDH (1 : ZMod 17) 1 (A.online σ)) fun c H =>
        prob_vencToCDH_proofQuery_zero (fun r => ((), r.1)) c H
  norm_num at hbd ⊢
  linarith

/-! ### Closed `T = 1` Soundness Non-Vacuity Witnesses (`< 1`) -/

private def oneQuerySoundOnline {Salt : Type} : VEncSoundOnline Salt (ZMod 17) Unit 17 4 :=
  fun inp =>
    ProbOracleComp.query (inp.salt, .proof inp.pkT () 0 (zeroCom17 4)) >>= fun r =>
      pure ⟨(), r.1, { left := fun _ => ⟨0, 0⟩, right := fun _ => ⟨0, 0⟩ },
        { schnorrCom := 0, shareImg := fun _ => 0, resp := ⟨0, fun _ => 0, fun _ => 0⟩ }⟩

private theorem isQueryBounded_oneQuerySoundOnline {Salt : Type} :
    ∀ c, (oneQuerySoundOnline (Salt := Salt) c).IsQueryBounded 1 := fun _ =>
  (IsQueryBounded.query _).bind fun _ => .pure _ 0

private example :
    let O : BitFixingOracle (VEncDomain (BitString 4) (ZMod 17) Unit 17 4) (VEncRange 17 4) 4 :=
      { fixed := {(fun _ => false, .proof 0 () 0 (zeroCom17 4))}, card_le := by norm_num,
        vals := fun _ => (0, fun _ => false) }
    (Game.succProbability (bfromGame O (saltedVEncSoundExp (1 : ZMod 17))
      oneQuerySoundOnline) : ℝ) < 1 := by
  intro O
  have hbd := bfrom_saltedVEncSound_le (1 : ZMod 17) injective_smul_one_17 O
    isQueryBounded_oneQuerySoundOnline
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd ⊢
  linarith

private example :
    let A : VEncSoundAdversary (BitString 12) (ZMod 17) Unit 17 4 4 :=
      { preprocess := fun _ _ => false, online := fun _ => oneQuerySoundOnline }
    (Game.succProbability (saltedVEncSoundGame (1 : ZMod 17) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_oneQuerySoundOnline
  have hreg : ((4 : ℝ) + 4) * ((1 + 2 * 4 + 1 : ℕ) : ℝ) ≤ (512 : ℝ) := by norm_num
  have hbd := airom_saltedVEncSound_le_two (1 : ZMod 17) injective_smul_one_17 A hA
    (P := 512) (slack := 4) (by norm_num) hreg
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  rw [h2pow] at hbd
  norm_num at hbd ⊢
  linarith

private example :
    let A : VEncSoundAdversary Unit (ZMod 17) Unit 17 4 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => oneQuerySoundOnline }
    (Game.succProbability (saltedVEncSoundGame (1 : ZMod 17) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_oneQuerySoundOnline
  have hbd := rom_saltedVEncSound_le (1 : ZMod 17) injective_smul_one_17 A hA
  norm_num at hbd ⊢
  linarith

private example :
    let O : BitFixingOracle (VEncDomain (BitString 4) (ZMod 17) Unit 17 4) (VEncRange 17 4) 4 :=
      { fixed := {(fun _ => false, .proof 0 () 0 (zeroCom17 4))}, card_le := by norm_num,
        vals := fun _ => (0, fun _ => false) }
    (Game.succProbability (bfromGame O (saltedVEncFalseStmtExp (1 : ZMod 17))
      oneQuerySoundOnline) : ℝ) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O
  have hbd := bfrom_saltedVEncFalseStmt_le (1 : ZMod 17) injective_smul_one_17 O
    isQueryBounded_oneQuerySoundOnline
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd ⊢
  linarith

private example :
    let O : BitFixingOracle (VEncDomain Unit (ZMod 2) Unit 2 1) (VEncRange 2 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => (0, fun _ => false) }
    let B : VEncOnline Unit (ZMod 2) Unit Unit Unit 2 1 := fun _ => pure (.guess false)
    0 < (Game.succProbability (saltedVEncExtractCDHGame (1 : ZMod 2) 0 O B) : ℝ) := by
  intro O B
  rw [Game.coe_succProbability]
  have hmem : true ∈ (saltedVEncExtractCDHGame (1 : ZMod 2) 0 O B).support := by
    rw [saltedVEncExtractCDHGame, bfromGame, evalAgainstOracle, PMF.mem_support_bind_iff]
    obtain ⟨H, hH⟩ := O.toPMF.support_nonempty
    refine ⟨H, hH, ?_⟩
    simp only [saltedVEncCDHExp, vencToCDH, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.mem_support_bind_iff]
    exact ⟨(), by simp, 0, by simp, 0, by simp, by simp⟩
  exact ENNReal.toReal_pos hmem (PMF.apply_ne_top _ _)

private example :
    let A : VEncSoundAdversary Unit (ZMod 2 × ZMod 2) Unit 2 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure ⟨(), (0, 1),
          { left := fun _ => ⟨0, 0⟩, right := fun _ => ⟨0, 0⟩ },
          { schnorrCom := 0, shareImg := fun _ => 0,
            resp := ⟨0, fun _ => 0, fun _ => 0⟩ }⟩ }
    0 < (Game.succProbability (saltedVEncFalseStmtGame (Salt := Unit) (Lbl := Unit)
      ((1, 0) : ZMod 2 × ZMod 2) A) : ℝ) := by
  intro A
  rw [Game.coe_succProbability]
  have hmem : true ∈ (saltedVEncFalseStmtGame (Salt := Unit) (Lbl := Unit)
      ((1, 0) : ZMod 2 × ZMod 2) A).support := by
    rw [saltedVEncFalseStmtGame, airomGame, PMF.mem_support_bind_iff]
    let H0 : VEncDomain Unit (ZMod 2 × ZMod 2) Unit 2 1 → VEncRange 2 1 :=
      fun _ => (0, fun _ => false)
    refine ⟨H0, ?_, ?_⟩
    · change uniformOracle (VEncDomain Unit (ZMod 2 × ZMod 2) Unit 2 1) (VEncRange 2 1) H0 ≠ 0
      simp only [uniformOracle, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
    · simp only [saltedVEncFalseStmtExp, A, run_bind, run_sample, run_query, run_queryFin,
        run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.mem_support_bind_iff]
      refine ⟨(), by simp, 0, by simp, ?_⟩
      simp [H0]
  exact ENNReal.toReal_pos hmem (PMF.apply_ne_top _ _)

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
