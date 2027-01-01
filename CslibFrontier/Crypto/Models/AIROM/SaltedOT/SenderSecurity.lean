/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sender Security of Salted Random-Oracle 1-out-of-2 OT in BF-ROM and AI-ROM

This module proves concrete (P, T)-BF-ROM, (S, T)-AI-ROM, balanced square-root, and asymptotic
Negligible sender-hiding bounds for the salted random-oracle 1-out-of-2 OT scheme defined in
CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs. The multi-instance parallel hybrid bound lives in
CslibFrontier.Crypto.Models.AIROM.SaltedOT.Multi.

The proof reuses the slice-planting and key-hit engine from
CslibFrontier.Crypto.Models.AIROM.SaltedSlice (plantOracle, sum_toReal_plantOracle_eq,
abs_plant_step_le, sum_evalFlag_le), the presampling theorems from
CslibFrontier.Crypto.Models.AIROM.Core (airom_to_bfrom_distinguish_exp_of_le,
airom_to_bfrom_distinguish_of_le), PMF.uniformOfFintype_update,
PMF.uniformOfFintype_map_add_left, and Cslib.Crypto.Negligible.sqrt.

## Main results

* Cslib.Crypto.AIROM.bfrom_saltedOTSender_le: concrete (P, T)-BF-ROM sender-hiding bound
  P / (|Salt| * |K|) + 2 * (2 * T + min 1 T) / |K|, valid for all P, T, mLen : Nat (evaluating
  to 0 when P = 0 and T = 0).
* Cslib.Crypto.AIROM.bfrom_saltedOTSender_le_linear: linear corollary
  P / (|Salt| * |K|) + 6 * T / |K|.
* Cslib.Crypto.AIROM.airom_saltedOTSender_le,
  Cslib.Crypto.AIROM.airom_saltedOTSender_le_linear,
  Cslib.Crypto.AIROM.airom_saltedOTSender_le_sqrt: concrete (S, T)-AI-ROM sender-hiding bounds
  (general exponential form, linear form, and balanced square-root choice of P).
* Cslib.Crypto.AIROM.negligible_airom_saltedOTSender: asymptotic AI-ROM sender security via
  Filter.Eventually and Cslib.Crypto.Negligible.sqrt.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Single-Instance BF-ROM Proof Helpers -/

section SingleProof

variable {Salt K State : Type} {mLen : ℕ}

private noncomputable def otStage2Real (side : Bool) (a : Salt) (s : K)
    (B : SaltedOTOnline Salt K State mLen) :
    SaltedOTChallenge K State mLen ⊕ Bool →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool
  | .inr guess => pure guess
  | .inl ch => do
    let padKeep ← ProbOracleComp.query (a, ch.secret, ch.choice)
    let padHide ← ProbOracleComp.query (a, s, !ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep padHide
    match ← B (.inr (a, ch.state, ct)) with
    | .inr guess => return guess
    | .inl _ => return false

private noncomputable def otStage2Blind [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) :
    SaltedOTChallenge K State mLen ⊕ Bool →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool
  | .inr guess => pure guess
  | .inl ch =>
    let padKeep := plantOracle a s H f (a, ch.secret, ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep (f (!ch.choice))
    B (.inr (a, ch.state, ct)) >>= fun resp => match resp with
      | .inr guess => pure guess
      | .inl _ => pure false

private noncomputable def otHitNext [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) (s : K) :
    SaltedOTChallenge K State mLen ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl ch =>
    let padKeep := plantOracle a s H f (a, ch.secret, ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep (f (!ch.choice))
    evalFlag H a s false (B (.inr (a, ch.state, ct))) fun _ => pure false

private theorem eval_saltedOTSenderExp_eq_avg
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (side : Bool) (B : SaltedOTOnline Salt K State mLen)
    (H : SaltedOTDomain Salt K → BitString mLen) :
    ProbComp.eval ((saltedOTSenderExp side B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun s =>
        ProbComp.eval ((B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)) := by
  simp only [saltedOTSenderExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr guess => simp [otStage2Real, run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl ch =>
    simp only [otStage2Real, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rfl

private theorem bfrom_ot_game_eq
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (side : Bool) (B : SaltedOTOnline Salt K State mLen) :
    Pr[bfromGame O (saltedOTSenderExp side) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H,
        (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)] := by
  simp only [bfromGame, evalAgainstOracle, eval_saltedOTSenderExp_eq_avg,
    Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun H _ => by ring

private theorem abs_ot_plant_step_le [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) :
    |Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (plantOracle a s H f x)] -
      Pr[(B (.inl a) >>= otStage2Blind side a s H f B).run fun x => pure (H x)]| ≤
      Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)] := by
  refine abs_plant_step_le H f a s _ _ _ fun resp => ?_
  cases resp with
  | inr guess => simp [otStage2Real, otStage2Blind, otHitNext]
  | inl ch =>
    have hhide : plantOracle a s H f (a, s, !ch.choice) = f (!ch.choice) := by
      simp [plantOracle]
    have hreal :
        (otStage2Real side a s B (.inl ch)).run (fun x => pure (plantOracle a s H f x)) =
        (B (.inr (a, ch.state,
            saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
              ch.choice (plantOracle a s H f (a, ch.secret, ch.choice)) (f (!ch.choice)))) >>=
          fun r => match r with | .inr g => pure g | .inl _ => pure false).run
          (fun x => pure (plantOracle a s H f x)) := by
      simp [otStage2Real, run_bind, run_query, pure_bind, hhide]
    rw [hreal]
    exact abs_plant_step_le H f a s _ _ (fun _ => pure false) fun r => by
      cases r <;> simp

private theorem sum_otHitNext_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) {B : SaltedOTOnline Salt K State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (resp : SaltedOTChallenge K State mLen ⊕ Bool) :
    ∑ s : K, Pr[otHitNext side a H f B s resp] ≤ (T + min 1 T : ℕ) := by
  cases resp with
  | inr _ =>
    simp only [otHitNext, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, Finset.sum_const_zero]
    positivity
  | inl ch =>
    let ct₀ := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice (H (a, ch.secret, ch.choice)) (f (!ch.choice))
    let ct₁ := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice (f ch.choice) (f (!ch.choice))
    have hself_le_T :
        Pr[evalFlag H a ch.secret false (B (.inr (a, ch.state, ct₁))) fun _ => pure false] ≤
          (T : ℝ) :=
      (Finset.single_le_sum (f := fun s : K =>
        Pr[evalFlag H a s false (B (.inr (a, ch.state, ct₁))) fun _ => pure false])
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ch.secret)).trans <| by
        simpa using sum_evalFlag_le H a (hB (.inr (a, ch.state, ct₁)))
          (fun _ _ => pure false) (C := 0) (by simp)
    have hself : Pr[otHitNext side a H f B ch.secret (.inl ch)] ≤ ((min 1 T : ℕ) : ℝ) := by
      have h1 : Pr[otHitNext side a H f B ch.secret (.inl ch)] ≤ 1 :=
        Probability.PMF.toReal_apply_le_one _ _
      have heq : otHitNext side a H f B ch.secret (.inl ch) =
          evalFlag H a ch.secret false (B (.inr (a, ch.state, ct₁))) fun _ => pure false := by
        simp [otHitNext, plantOracle, ct₁]
      exact (le_min h1 (heq ▸ hself_le_T)).trans_eq (by simp [Nat.cast_min])
    have hrest : ∑ s ∈ Finset.univ.erase ch.secret,
        Pr[otHitNext side a H f B s (.inl ch)] ≤ (T : ℝ) := by
      have hcongr : ∑ s ∈ Finset.univ.erase ch.secret, Pr[otHitNext side a H f B s (.inl ch)] =
          ∑ s ∈ Finset.univ.erase ch.secret,
            Pr[evalFlag H a s false (B (.inr (a, ch.state, ct₀))) fun _ => pure false] :=
        Finset.sum_congr rfl fun s hs => by
          have hne : ch.secret ≠ s := (Finset.ne_of_mem_erase hs).symm
          simp [otHitNext, plantOracle, hne, ct₀]
      rw [hcongr]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans <| by
        simpa using sum_evalFlag_le H a (hB (.inr (a, ch.state, ct₀)))
          (fun _ _ => pure false) (C := 0) (by simp)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ch.secret), Nat.cast_add]
    linarith

private theorem sum_ot_hit_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) {B : SaltedOTOnline Salt K State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ s : K, Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)] ≤
      (2 * T + min 1 T : ℕ) := by
  have h := sum_evalFlag_le H a (hB (.inl a)) (otHitNext side a H f B)
    (sum_otHitNext_le side a H f hB)
  refine h.trans_eq ?_
  push_cast
  ring

private theorem blind_stage2_uniform_eq [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (B : SaltedOTOnline Salt K State mLen) (ch : SaltedOTChallenge K State mLen) :
    (uniformOracle Bool (BitString mLen)).bind
        (fun f => ProbComp.eval ((otStage2Blind false a s H f B (.inl ch)).run
          fun x => pure (H x))) =
      (uniformOracle Bool (BitString mLen)).bind
        (fun f => ProbComp.eval ((otStage2Blind true a s H f B (.inl ch)).run
          fun x => pure (H x))) := by
  have hone (side : Bool) :
      (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((otStage2Blind side a s H f B (.inl ch)).run
            fun x => pure (H x))) =
        (uniformOracle Bool (BitString mLen)).bind fun f₀ =>
          (PMF.uniformOfFintype (BitString mLen)).bind fun cH =>
            ProbComp.eval ((B (.inr (a, ch.state,
              let padKeep := plantOracle a s H f₀ (a, ch.secret, ch.choice)
              let cKeep := ch.mKeep + padKeep
              if ch.choice then (cH, cKeep) else (cKeep, cH))) >>=
                fun resp => match resp with | .inr g => pure g | .inl _ => pure false).run
              fun x => pure (H x)) := by
    conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update (!ch.choice)]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun f₀ => ?_)
    have hupd (y : BitString mLen) :
        otStage2Blind side a s H (Function.update f₀ (!ch.choice) y) B (.inl ch) =
          B (.inr (a, ch.state,
            let padKeep := plantOracle a s H f₀ (a, ch.secret, ch.choice)
            let cKeep := ch.mKeep + padKeep
            let cH := (if side then ch.mAlt₁ else ch.mAlt₀) + y
            if ch.choice then (cH, cKeep) else (cKeep, cH))) >>=
              fun resp => match resp with | .inr g => pure g | .inl _ => pure false := by
      have hne : ch.choice ≠ !ch.choice := by cases ch.choice <;> decide
      simp [otStage2Blind, plantOracle, saltedOTEncryptPair, hne]
    simp_rw [hupd]
    let mSide := if side then ch.mAlt₁ else ch.mAlt₀
    change (PMF.uniformOfFintype (BitString mLen)).bind
        ((fun cH => ProbComp.eval ((B (.inr (a, ch.state,
          let padKeep := plantOracle a s H f₀ (a, ch.secret, ch.choice)
          let cKeep := ch.mKeep + padKeep
          if ch.choice then (cH, cKeep) else (cKeep, cH))) >>=
            fun resp => match resp with | .inr g => pure g | .inl _ => pure false).run
          fun x => pure (H x))) ∘ (mSide + ·)) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_add_left mSide]
  rw [hone false, hone true]

private theorem sum_otBlind_eq [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (B : SaltedOTOnline Salt K State mLen) :
    ∑ f : Bool → BitString mLen,
        (uniformOracle Bool (BitString mLen) f).toReal *
          Pr[(B (.inl a) >>= otStage2Blind false a s H f B).run fun x => pure (H x)] =
      ∑ f : Bool → BitString mLen,
        (uniformOracle Bool (BitString mLen) f).toReal *
          Pr[(B (.inl a) >>= otStage2Blind true a s H f B).run fun x => pure (H x)] := by
  have heq :
      (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((B (.inl a) >>= otStage2Blind false a s H f B).run
            fun x => pure (H x))) =
        (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((B (.inl a) >>= otStage2Blind true a s H f B).run
            fun x => pure (H x))) := by
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm, PMF.bind_comm (uniformOracle Bool (BitString mLen))]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr guess => simp [otStage2Blind, PMF.bind_const]
    | inl ch => exact blind_stage2_uniform_eq a s H B ch
  simpa only [Probability.PMF.bind_apply_toReal] using
    congrArg (fun μ : Game => (μ true).toReal) heq

private theorem abs_avg_plant_diff_le
    {α : Type} [Fintype α] (μ : PMF α) (real blind hit : Bool → α → ℝ)
    (hdiff : ∀ side, |∑ x, (μ x).toReal * real side x - ∑ x, (μ x).toReal * blind side x| ≤
      ∑ x, (μ x).toReal * hit side x)
    (hbl : ∑ x, (μ x).toReal * blind false x = ∑ x, (μ x).toReal * blind true x) :
    |(∑ x, (μ x).toReal * real false x) - ∑ x, (μ x).toReal * real true x| ≤
      ∑ x, (μ x).toReal * (hit false x + hit true x) := by
  calc |(∑ x, (μ x).toReal * real false x) - ∑ x, (μ x).toReal * real true x|
      ≤ |(∑ x, (μ x).toReal * real false x) - ∑ x, (μ x).toReal * blind false x| +
        |(∑ x, (μ x).toReal * blind false x) - ∑ x, (μ x).toReal * real true x| := abs_sub_le ..
    _ = |(∑ x, (μ x).toReal * real false x) - ∑ x, (μ x).toReal * blind false x| +
        |(∑ x, (μ x).toReal * real true x) - ∑ x, (μ x).toReal * blind true x| := by
          rw [hbl, abs_sub_comm (∑ x, (μ x).toReal * blind true x)]
    _ ≤ (∑ x, (μ x).toReal * hit false x) + ∑ x, (μ x).toReal * hit true x :=
          add_le_add (hdiff false) (hdiff true)
    _ = ∑ x, (μ x).toReal * (hit false x + hit true x) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => (mul_add ..).symm

private theorem bfrom_ot_slice_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K] {P : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (a : Salt) (s : K) :
    let real (side : Bool) (H : SaltedOTDomain Salt K → BitString mLen) : ℝ :=
      Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)]
    let hit (side : Bool) (H : SaltedOTDomain Salt K → BitString mLen)
        (f : Bool → BitString mLen) : ℝ :=
      Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)]
    |∑ H, (O.toPMF H).toReal * (real false H - real true H)| ≤
      (if s ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal * ∑ f : Bool → BitString mLen,
          (uniformOracle Bool (BitString mLen) f).toReal * (hit false H f + hit true H f) := by
  classical
  intro real hit
  by_cases hs : s ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hs]
    have h1 : |∑ H, (O.toPMF H).toReal * (real false H - real true H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hb (b : Bool) : 0 ≤ real b H ∧ real b H ≤ 1 :=
          ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_sub_le_iff.mpr
          ⟨by linarith [(hb false).2, (hb true).1],
            by linarith [(hb true).2, (hb false).1]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal * ∑ f : Bool → BitString mLen,
        (uniformOracle Bool (BitString mLen) f).toReal * (hit false H f + hit true H f) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by positivity))
    linarith
  · rw [ite_eq_right hs, zero_add]
    have hfree : ∀ x : Bool, (a, s, x) ∉ O.fixed := fun x hx =>
      hs (Finset.mem_image.mpr ⟨(a, s, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
    have hrew (side : Bool) := sum_toReal_plantOracle_eq O a s hfree (real side)
    rw [show ∑ H, (O.toPMF H).toReal * (real false H - real true H) =
        ∑ H, (O.toPMF H).toReal *
          ((∑ f, (uniformOracle Bool (BitString mLen) f).toReal *
              real false (plantOracle a s H f)) -
            ∑ f, (uniformOracle Bool (BitString mLen) f).toReal *
              real true (plantOracle a s H f)) by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hrew]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left (abs_avg_plant_diff_le (uniformOracle Bool (BitString mLen))
      (fun side f => real side (plantOracle a s H f))
      (fun side f => Pr[(B (.inl a) >>= otStage2Blind side a s H f B).run fun x => pure (H x)])
      (fun side f => hit side H f) (fun side => ?_) (sum_otBlind_eq a s H B)) ENNReal.toReal_nonneg
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_ot_plant_step_le side a s H f B) ENNReal.toReal_nonneg)

end SingleProof

/-! ### Concrete BF-ROM and AI-ROM Bounds -/

section MainBounds

variable {Salt K State : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]

omit [Nonempty Salt] in
private theorem bfrom_ot_salt_avg_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    |(Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
        (Pr[(B (.inl a) >>= otStage2Real false a s B).run fun x => pure (H x)] -
          Pr[(B (.inl a) >>= otStage2Real true a s B).run fun x => pure (H x)])| ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) /
          (Fintype.card K : ℝ) +
        (2 * (2 * T + min 1 T) : ℝ) / (Fintype.card K : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hhit_sum : ∑ s : K, ∑ H, (O.toPMF H).toReal * ∑ f : Bool → BitString mLen,
      (uniformOracle Bool (BitString mLen) f).toReal *
        (Pr[evalFlag H a s false (B (.inl a)) (otHitNext false a H f B s)] +
          Pr[evalFlag H a s false (B (.inl a)) (otHitNext true a H f B s)]) ≤
      (2 * (2 * T + min 1 T) : ℝ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun H _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun f _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle Bool _), one_mul]))
      ENNReal.toReal_nonneg
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h1 := sum_ot_hit_le false a H f hB
    have h2 := sum_ot_hit_le true a H f hB
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min, Nat.cast_one] at h1 h2 ⊢
    linarith
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ => bfrom_ot_slice_term_le O B a s)) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div, inv_mul_eq_div]
  gcongr

/-- **BF-ROM Salted 1-out-of-2 OT Sender-Hiding Bound.** Valid for all `P, T, mLen : Nat`
(including `P = 0`, `T = 0`, `mLen = 0`, and `|Salt| = 1`); evaluates to `0` when `P = 0` and
`T = 0`. -/
public theorem bfrom_saltedOTSender_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOTSenderExp false) B)
      (bfromGame O (saltedOTSenderExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (2 * (2 * T + min 1 T) : ℝ) / (Fintype.card K : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_ot_game_eq O false B, bfrom_ot_game_eq O true B, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have hsub_eq : ∑ a : Salt,
      ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real false a s B).run fun x => pure (H x)] -
        (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real true a s B).run fun x => pure (H x)]) =
      ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
        (Pr[(B (.inl a) >>= otStage2Real false a s B).run fun x => pure (H x)] -
          Pr[(B (.inl a) >>= otStage2Real true a s B).run fun x => pure (H x)]) :=
    Finset.sum_congr rfl fun _ _ => by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm)
  rw [hsub_eq]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => bfrom_ot_salt_avg_le O B hB a)) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hSalt.ne', mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

/-- Linear corollary of `bfrom_saltedOTSender_le`, valid for all `P, T, mLen : Nat`. -/
public theorem bfrom_saltedOTSender_le_linear {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOTSenderExp false) B)
      (bfromGame O (saltedOTSenderExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ) := by
  refine (bfrom_saltedOTSender_le O B hB).trans ?_
  have hmin : (2 * (2 * T + min 1 T) : ℝ) ≤ (6 * T : ℝ) := by
    have : 2 * (2 * T + min 1 T) ≤ 6 * T := by omega
    exact_mod_cast this
  gcongr

/-- **AI-ROM Salted 1-out-of-2 OT Sender-Hiding Bound (exponential form).** -/
public theorem airom_saltedOTSender_le {S T P : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTSenderGame false A) (saltedOTSenderGame true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedOTSenderExp false) (saltedOTSenderExp true)
    (fun _ hB => isQueryBounded_saltedOTSenderExp false hB)
    (fun _ hB => isQueryBounded_saltedOTSenderExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedOTSender_le_linear O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted 1-out-of-2 OT Sender-Hiding Bound (linear form).** -/
public theorem airom_saltedOTSender_le_linear {S T P : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTSenderGame false A) (saltedOTSenderGame true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ)) +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOTSenderExp false) (saltedOTSenderExp true)
    (fun _ hB => isQueryBounded_saltedOTSenderExp false hB)
    (fun _ hB => isQueryBounded_saltedOTSenderExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedOTSender_le_linear O (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root AI-ROM Salted OT Sender-Hiding Bound.** Obtained by instantiating
`airom_saltedOTSender_le_linear` at
`P = max 1 (Nat.ceil (Real.sqrt (((S + slack) * (2 * T + 2)) * (|Salt| * |K|))))`. -/
public theorem airom_saltedOTSender_le_sqrt {S T : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := ((2 * T + 2 : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedOTSenderGame false A) (saltedOTSenderGame true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (6 * T : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by
    have : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  have hnum_pos : 0 < num := by positivity
  have h1 := airom_saltedOTSender_le_linear (P := P) A hA (le_max_left _ _) hslack
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    have hcast : (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) := by simp [P]
    rw [hcast]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    have hs : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    field_simp [hs.ne', hSK_pos.ne']
    rw [mul_add, mul_one, mul_left_comm, Real.mul_self_sqrt hSK_pos.le]
  have hterm2 : 2 * Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) ≤
      2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
      (div_le_div_of_nonneg_left hnum_pos.le
        (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos)) hP_ge).trans_eq <| by
        rw [Real.sqrt_mul hnum_pos.le, Real.sqrt_div hnum_pos.le]
        have hs1 := Real.sqrt_pos.mpr hnum_pos
        have hs2 := Real.sqrt_pos.mpr hSK_pos
        field_simp [hs1.ne', hs2.ne']
        rw [Real.sq_sqrt hnum_pos.le]
    calc 2 * Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ)
        = 2 * Real.log 2 * (num / (P : ℝ)) := by
            dsimp only [num]
            ring
      _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) :=
          mul_le_mul_of_nonneg_left hdiv (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
  linarith

end MainBounds

/-! ### Asymptotic AI-ROM Sender Security -/

section Asymptotic

variable {Salt K State : ℕ → Type} {mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]

private theorem airom_ot_asymp_step {S T Scard Kcard n : ℕ} {adv : ℝ}
    (hSalt_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (6 * T : ℝ) / (Kcard : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * (NNReal.sqrt
        (((S : ℝ≥0) / ((Scard * Kcard : ℕ) : ℝ≥0) +
          ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * ((2 * T + 2 : ℕ) : ℝ≥0)) : ℝ) +
      ((1 + 6 * T : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_ge : (2 : ℝ) ^ n ≤ (Kcard : ℝ) := by exact_mod_cast hK
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hSalt_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * ((2 * T + 2 : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have hsqrt_coe : (NNReal.sqrt
      (((S : ℝ≥0) / ((Scard * Kcard : ℕ) : ℝ≥0) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * ((2 * T + 2 : ℕ) : ℝ≥0)) : ℝ) =
      Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * ((2 * T + 2 : ℕ) : ℝ)) := by
    refine (Real.sqrt_sq (NNReal.coe_nonneg _)).symm.trans ?_
    congr 1
    have hsq := congrArg NNReal.toReal (NNReal.sq_sqrt
      (((S : ℝ≥0) / ((Scard * Kcard : ℕ) : ℝ≥0) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * ((2 * T + 2 : ℕ) : ℝ≥0)))
    simpa only [NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul] using hsq
  have ht1 : (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * T + 2 : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) ≤
      3 * (NNReal.sqrt
        (((S : ℝ≥0) / ((Scard * Kcard : ℕ) : ℝ≥0) +
          ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * ((2 * T + 2 : ℕ) : ℝ≥0)) : ℝ) := by
    rw [hsqrt_coe]
    exact mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht2 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht3 : (6 * T : ℝ) / (Kcard : ℝ) ≤ (6 * T : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  have hpoly_eq : (1 : ℝ) / (2 : ℝ) ^ n + (6 * T : ℝ) / (2 : ℝ) ^ n =
      ((1 + 6 * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    ring
  linarith [hsqrt, ht1, ht2, ht3, hpoly_eq]

/-- **Asymptotic AI-ROM Salted 1-out-of-2 OT Sender Security.** Proved via
`airom_saltedOTSender_le_sqrt`, `Filter.Eventually`, and `Cslib.Crypto.Negligible.sqrt`. -/
public theorem negligible_airom_saltedOTSender
    (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, SaltedOTAdversary (Salt n) (K n) (State n) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedOTSenderGame false (A n))
      (saltedOTSenderGame true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => 2 * T n + 2
  let poly2 : ℕ → ℕ := fun n => 1 + 6 * T n
  have hpoly1 : PolynomiallyBounded poly1 := ((PolynomiallyBounded.const 2).mul hT).add (.const 2)
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 6).mul hT)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  have hrad_neg : Negligible (fun n =>
      ((S n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * (poly1 n : ℝ≥0)) := by
    negligible
  have hsqrt_neg : Negligible (fun n =>
      NNReal.sqrt (((S n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * (poly1 n : ℝ≥0))) :=
    Cslib.Crypto.Negligible.sqrt hrad_neg
  have h1_neg : Negligible (fun n => 3 * NNReal.sqrt
      (((S n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0) +
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * (poly1 n : ℝ≥0))) :=
    hsqrt_neg.const_mul 3
  have h2_neg : Negligible (fun n => (poly2 n : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
  have h3_neg : Negligible (fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by negligible
  have htot := (h1_neg.add h2_neg).add h3_neg
  intro d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htot d)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hK] with n hKn
  have hstep := airom_ot_asymp_step (Fintype.card_pos (α := Salt n)) hKn
    (airom_saltedOTSender_le_sqrt (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) zero_le

end Asymptotic

end Cslib.Crypto.AIROM
