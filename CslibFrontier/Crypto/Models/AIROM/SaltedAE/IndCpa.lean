/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `IND$-CPA` and `IND-CCA` Security of Salted Random-Oracle Encrypt-then-MAC AE

This module proves concrete `BF-ROM` and `AI-ROM` `IND$-CPA` and `IND-CCA` bounds and the asymptotic
`IND-CCA` corollary for the domain-separated salted random-oracle Encrypt-then-MAC scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs`, bridging blind `IND-CCA` to blind `IND$-CPA`
via the blind `INT-CTXT` bound from `CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCpa_le`: concrete `BF-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCpa_le`: concrete `AI-ROM` `IND$-CPA` bound.
* `Cslib.Crypto.AIROM.bfrom_saltedAE_indCca_le`: concrete `BF-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.airom_saltedAE_indCca_le`: concrete `AI-ROM` `IND-CCA` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedAE_indCca`: asymptotic `AI-ROM` `IND-CCA` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindCca

variable {Salt K N State : Type} {n : ℕ}

private noncomputable def hitAECcaLoop [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K]
    [DecidableEq N] (H : SaltedAEDomain Salt K N n → BitString n)
    (f : SaltedAEInput N n → BitString n) (a : Salt) (k : K)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (saltedAEFlagKeyOracle H a k)).run false
  | r' + 1, log, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (saltedAEFlagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (.enc m st') => do
        let r ← $ᵗ N
        let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
        hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
      | .inl (.dec ct st') =>
        if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
        else if f (.inr (ct.nonce, ct.body)) = ct.tag then
          hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
        else hitAECcaLoop H f a k B r' log (some (st', .inr none))

private theorem sum_hitAECcaLoop_le [Fintype K] [Fintype N] [Nonempty N]
    [DecidableEq Salt] [DecidableEq K] [DecidableEq N] {T : ℕ}
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      ∑ k : K, Pr[hitAECcaLoop H f a k B r log st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, log, st => by
    have heq (k : K) : hitAECcaLoop H f a k B 0 log st =
        saltedAEEvalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitAECcaLoop saltedAEEvalFlag
      rw [map_eq_pure_bind]
      congr 1
      funext ⟨_, hit⟩
      cases hit <;> rfl
    simp_rw [heq]
    simpa using saltedAE_sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, log, st => by
    refine (saltedAE_sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (.enc m st') => ($ᵗ N) >>= fun r =>
            let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
            hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
        | .inl (.dec ct st') =>
            if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
            else if f (.inr (ct.nonce, ct.body)) = ct.tag then
              hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
            else hitAECcaLoop H f a k B r' log (some (st', .inr none)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec ct st' =>
        by_cases hmem : ct ∈ log
        · simp only [hmem, ↓reduceIte]
          exact sum_hitAECcaLoop_le H f a hB r' log _
        · by_cases htag : f (.inr (ct.nonce, ct.body)) = ct.tag
          · simp only [hmem, htag, ↓reduceIte]
            exact sum_hitAECcaLoop_le H f a hB r' log _
          · simp only [hmem, htag, ↓reduceIte]
            exact sum_hitAECcaLoop_le H f a hB r' log _
      | enc m st' =>
        simp_rw [saltedAE_prob_unif_bind]
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          sum_hitAECcaLoop_le H f a hB r' _ _) (by positivity)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := N))])

private noncomputable def blindCcaRealLoop [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | _ => pure false
  | r' + 1, log, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (.enc m st') => do
      let r ← $ᵗ N
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      blindCcaRealLoop H f a B r' (ct :: log) (some (st', .inl ct))
    | .inl (.dec ct st') =>
      if ct ∈ log then blindCcaRealLoop H f a B r' log (some (st', .inr none))
      else if f (.inr (ct.nonce, ct.body)) = ct.tag then
        blindCcaRealLoop H f a B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
      else blindCcaRealLoop H f a B r' log (some (st', .inr none))

private noncomputable def blindCcaNullDecLoop [Fintype N] [Nonempty N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : SaltedAEInput N n => BitString n) Bool
  | 0, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (.inl r)
      let t ← ProbOracleComp.query (.inr (r, m + pad))
      blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))
    | .inl (.dec _ st') => blindCcaNullDecLoop H a B r' (some (st', .inr none))

private noncomputable def ccaRealStep [Fintype N] [Nonempty N] [DecidableEq N]
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr b => pure b
  | .inl (.enc m st') => do
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (a, k, Sum.inl r)
      let t ← ProbOracleComp.query (a, k, Sum.inr (r, m + pad))
      saltedAECcaRealLoop a k B r' (⟨r, m + pad, t⟩ :: log) (some (st', .inl ⟨r, m + pad, t⟩))
  | .inl (.dec ct st') =>
      if ct ∈ log then saltedAECcaRealLoop a k B r' log (some (st', .inr none))
      else do
        let t' ← ProbOracleComp.query (a, k, Sum.inr (ct.nonce, ct.body))
        if t' = ct.tag then do
          let pad ← ProbOracleComp.query (a, k, Sum.inl ct.nonce)
          saltedAECcaRealLoop a k B r' log (some (st', .inr (some (ct.body + pad))))
        else saltedAECcaRealLoop a k B r' log (some (st', .inr none))

private noncomputable def ccaBlindStep [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) (r' : ℕ)
    (log : List (SaltedAECiphertext N n)) :
    SaltedAEQuery N n State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | .inr b => pure b
  | .inl (.enc m st') => ProbOracleComp.sample <| ($ᵗ N) >>= fun r =>
      let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
      blindCcaRealLoop H f a B r' (ct :: log) (some (st', .inl ct))
  | .inl (.dec ct st') => ProbOracleComp.sample <|
      if ct ∈ log then blindCcaRealLoop H f a B r' log (some (st', .inr none))
      else if f (.inr (ct.nonce, ct.body)) = ct.tag then
        blindCcaRealLoop H f a B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
      else blindCcaRealLoop H f a B r' log (some (st', .inr none))

private theorem abs_saltedAECcaRealLoop_plant_sub_blind_le
    [Fintype N] [Nonempty N] [DecidableEq Salt] [DecidableEq K] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (k : K) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      |Pr[(saltedAECcaRealLoop a k B r log st).run
            fun x => pure (saltedAEPlantOracle a k H f x)] -
        Pr[blindCcaRealLoop H f a B r log st]| ≤ Pr[hitAECcaLoop H f a k B r log st]
  | 0, log, st => by
    let c : SaltedAEQuery N n State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c]))
    have hh : Pr[hitAECcaLoop H f a k B 0 log st] =
        Pr[saltedAEEvalFlag H a k false (B (a, st)) fun _ => pure false] := by
      rw [hitAECcaLoop, saltedAEEvalFlag, map_eq_pure_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl))
    rw [saltedAECcaRealLoop, h0, hh]
    exact saltedAE_abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, log, st => by
    let h : SaltedAEQuery N n State ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (.enc m st') => ($ᵗ N) >>= fun r =>
          let ct : SaltedAECiphertext N n := ⟨r, m + f (.inl r), f (.inr (r, m + f (.inl r)))⟩
          hitAECcaLoop H f a k B r' (ct :: log) (some (st', .inl ct))
      | .inl (.dec ct st') =>
          if ct ∈ log then hitAECcaLoop H f a k B r' log (some (st', .inr none))
          else if f (.inr (ct.nonce, ct.body)) = ct.tag then
            hitAECcaLoop H f a k B r' log (some (st', .inr (some (ct.body + f (.inl ct.nonce)))))
          else hitAECcaLoop H f a k B r' log (some (st', .inr none))
    have ha : saltedAECcaRealLoop a k B (r' + 1) log st = B (a, st) >>= ccaRealStep a k B r' log :=
      (congrArg (B (a, st) >>= ·) (funext fun
        | .inr _ => rfl
        | .inl (.enc _ _) => rfl
        | .inl (.dec _ _) => rfl))
    have hb : Pr[blindCcaRealLoop H f a B (r' + 1) log st] =
        Pr[(B (a, st) >>= ccaBlindStep H f a B r' log).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun
        | .inr _ => by simp [ccaBlindStep]
        | .inl (.enc _ _) => by simp [ccaBlindStep]
        | .inl (.dec _ _) => by simp [ccaBlindStep]))
    rw [ha, hb]
    refine saltedAE_abs_plant_step_le H f a k _ _ h fun resp => ?_
    cases resp with
    | inr _ => simp [ccaRealStep, ccaBlindStep, h]
    | inl qry => cases qry with
      | dec ct st' =>
        by_cases hmem : ct ∈ log
        · simpa [ccaRealStep, ccaBlindStep, h, hmem] using
            abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' log _
        · by_cases htag : f (.inr (ct.nonce, ct.body)) = ct.tag
          · simpa [ccaRealStep, ccaBlindStep, h, hmem, htag, saltedAEPlantOracle] using
              abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' log _
          · simpa [ccaRealStep, ccaBlindStep, h, hmem, htag, saltedAEPlantOracle] using
              abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' log _
      | enc m st' =>
        simp only [ccaRealStep, ccaBlindStep, h, saltedAEPlantOracle, run_bind, run_sample,
          run_query, and_self, ↓reduceIte, saltedAE_prob_unif_bind, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card N : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ =>
            abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B r' _ _)) (by positivity)

private theorem blindIntCtxtRawLoop_true [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      Pr[saltedAEBlindIntCtxtRawLoop H f a B r log st true] = 1
  | 0, _, _ => by simp [saltedAEBlindIntCtxtRawLoop]
  | r' + 1, log, st => saltedAE_prob_bind_eq_const _ _ fun resp => by
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | dec _ _ => simpa [Bool.true_or] using blindIntCtxtRawLoop_true H f a B r' log _
      | enc _ _ =>
        exact saltedAE_prob_bind_eq_const _ _ fun _ => blindIntCtxtRawLoop_true H f a B r' _ _

private theorem abs_blindCcaReal_sub_nullDec_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n)
    (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      |Pr[blindCcaRealLoop H f a B r log st] -
        Pr[(blindCcaNullDecLoop H a B r st).run fun x => pure (f x)]| ≤
        Pr[saltedAEBlindIntCtxtRawLoop H f a B r log st false]
  | 0, log, st => by
    have heq : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(blindCcaNullDecLoop H a B 0 st).run fun x => pure (f x)] := by
      rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
    rw [heq, sub_self, abs_zero]
    positivity
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, saltedAEBlindIntCtxtRawLoop, run_bind, run_sample]
    refine saltedAE_abs_prob_bind_sub_le _ _ _ _ fun resp => ?_
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | enc m st' =>
        simp only [run_bind, run_sample, run_query, saltedAE_prob_unif_bind, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card N : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => abs_blindCcaReal_sub_nullDec_le H f a B r' _ _))
          (by positivity)
      | dec ct st' =>
        by_cases hmem : ct ∈ log
        · simpa [hmem] using abs_blindCcaReal_sub_nullDec_le H f a B r' log _
        · by_cases htag : f (.inr (ct.nonce, ct.body)) = ct.tag
          · simp only [hmem, htag, ↓reduceIte, not_false_eq_true, and_self, decide_true,
              Bool.false_or, blindIntCtxtRawLoop_true]
            exact saltedAE_abs_prob_sub_le_one _ _
          · simpa [hmem, htag] using abs_blindCcaReal_sub_nullDec_le H f a B r' log _

private theorem abs_cylinderAcc_blindEnc_used_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt) (B : SaltedAEOnline Salt K N State n)
    {r' : ℕ} {m : BitString n} {st' : State} {r : N}
    {J : Finset (SaltedAEInput N n)} {z : SaltedAEInput N n → BitString n} :
    |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
        (ProbOracleComp.query (.inl r) >>= fun pad =>
          ProbOracleComp.query (.inr (r, m + pad)) >>= fun t =>
            blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))) -
      (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[($ᵗ BitString n) >>= fun c => ($ᵗ BitString n) >>= fun t =>
          (saltedAECcaIdealLoop a B r' (some (st', .inl ⟨r, c, t⟩))).run fun x => pure (H x)]| ≤
      1 / (2 ^ n : ℝ) ^ J.card := by
  let p := ProbOracleComp.query (.inl r) >>= fun pad =>
    ProbOracleComp.query (.inr (r, m + pad)) >>= fun t =>
      blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))
  let q0 := ($ᵗ BitString n) >>= fun c => ($ᵗ BitString n) >>= fun t =>
    (saltedAECcaIdealLoop a B r' (some (st', .inl ⟨r, c, t⟩))).run fun x => pure (H x)
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  have h1 := (cylinderAcc_le_cylinder (uniformOracle (SaltedAEInput N n) (BitString n))
    J z p).trans_eq (by rw [saltedAE_cylinderAcc_uniform_eq, hcardR])
  have h2 : (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (2 ^ n : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (saltedAE_prob_real_le_one q0)
  have h1nn := cylinderAcc_nonneg (uniformOracle (SaltedAEInput N n) (BitString n)) J z p
  have h2nn : 0 ≤ (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem abs_cylinderAcc_blindEnc_fresh_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt) (B : SaltedAEOnline Salt K N State n)
    {r' : ℕ} {used : Finset N} {m : BitString n} {st' : State} {r : N}
    {J : Finset (SaltedAEInput N n)} {z : SaltedAEInput N n → BitString n}
    (hinv : ∀ x ∈ J, Sum.elim id Prod.fst x ∈ used) (hr : r ∉ used)
    (ih : ∀ (st1 : Option (State × SaltedAEReply N n)) (J1 : Finset (SaltedAEInput N n))
      (z1 : SaltedAEInput N n → BitString n),
      (∀ x ∈ J1, Sum.elim id Prod.fst x ∈ insert r used) →
      |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J1 z1
          (blindCcaNullDecLoop H a B r' st1) -
        (1 / (2 ^ n : ℝ) ^ J1.card) *
          Pr[(saltedAECcaIdealLoop a B r' st1).run fun x => pure (H x)]| ≤
        (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) /
          ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ J1.card)) :
    |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
        (ProbOracleComp.query (.inl r) >>= fun pad =>
          ProbOracleComp.query (.inr (r, m + pad)) >>= fun t =>
            blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))) -
      (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[($ᵗ BitString n) >>= fun c => ($ᵗ BitString n) >>= fun t =>
          (saltedAECcaIdealLoop a B r' (some (st', .inl ⟨r, c, t⟩))).run fun x => pure (H x)]| ≤
      (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) /
        ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ J.card) := by
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  have hRpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hNpos : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  have h1J : Sum.inl r ∉ J := fun h => hr (by simpa using hinv _ h)
  have h2J (pad : BitString n) : Sum.inr (r, m + pad) ∉ insert (Sum.inl r) J := fun h =>
    (Finset.mem_insert.mp h).elim (fun he => nomatch he) fun hm => hr (by simpa using hinv _ hm)
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr (Sum.inl r)) >>= _) - _| ≤ _
  let g := fun c t =>
    Pr[(saltedAECcaIdealLoop a B r' (some (st', .inl ⟨r, c, t⟩))).run fun x => pure (H x)]
  rw [cylinderAcc_split_coord _ z h1J, show
    (∑ pad : BitString n, cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n))
      (insert (.inl r) J) (Function.update z (.inl r) pad)
      (ProbOracleComp.query (.inr (r, m + pad)) >>= fun t =>
        blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩)))) =
    ∑ pad, ∑ t, cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n))
      (insert (.inr (r, m + pad)) (insert (.inl r) J))
      (Function.update (Function.update z (.inl r) pad) (.inr (r, m + pad)) t)
      (blindCcaNullDecLoop H a B r' (some (st', .inl ⟨r, m + pad, t⟩))) from
    Finset.sum_congr rfl fun pad _ => cylinderAcc_split_coord _ _ (h2J pad) _]
  simp_rw [saltedAE_prob_unif_bind, hcardR]
  have hid : (1 / (2 ^ n : ℝ) ^ J.card) * ((2 ^ n : ℝ)⁻¹ * ∑ c, (2 ^ n : ℝ)⁻¹ * ∑ t, g c t) =
      ∑ pad, ∑ t, (1 / (2 ^ n : ℝ) ^ (J.card + 2)) * g (m + pad) t := by
    rw [← Equiv.sum_comp (Equiv.addLeft m) (fun c => (2 ^ n : ℝ)⁻¹ * ∑ t, g c t)]
    simp_rw [Equiv.coe_addLeft, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [pow_add, pow_two]
      field_simp [hRpos.ne']
  rw [hid, ← Finset.sum_sub_distrib]
  let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) /
    ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ (J.card + 2))
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul Finset.univ _ ((2 ^ n : ℝ) * B0) fun pad _ => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_card_nsmul Finset.univ _ B0 fun t _ => ?_).trans_eq
          (by rw [Finset.card_univ, nsmul_eq_mul, hcardR])
      have hs := ih (some (st', .inl ⟨r, m + pad, t⟩))
        (insert (.inr (r, m + pad)) (insert (.inl r) J))
        (Function.update (Function.update z (.inl r) pad) (.inr (r, m + pad)) t) fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => by simp [h]) fun hx1 =>
            (Finset.mem_insert.mp hx1).elim (fun h => by simp [h]) fun hxJ =>
              Finset.mem_insert_of_mem (hinv x hxJ)
      rwa [Finset.card_insert_of_notMem (h2J pad), Finset.card_insert_of_notMem h1J] at hs).trans_eq
      (by
        rw [Finset.card_univ, nsmul_eq_mul, hcardR]
        dsimp only [B0]
        rw [pow_add, pow_two]
        field_simp [hRpos.ne', hNpos.ne'])

private theorem abs_cylinderAcc_blindNullDec_sub_ideal_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ∀ (r : ℕ) (used : Finset N) (st : Option (State × SaltedAEReply N n))
      (J : Finset (SaltedAEInput N n)) (z : SaltedAEInput N n → BitString n),
      (∀ x ∈ J, Sum.elim id Prod.fst x ∈ used) →
      |cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
          (blindCcaNullDecLoop H a B r st) -
        (1 / (2 ^ n : ℝ) ^ J.card) *
          Pr[(saltedAECcaIdealLoop a B r st).run fun x => pure (H x)]| ≤
        ((used.card * r + r.choose 2 : ℕ) : ℝ) /
          ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ J.card)
  | 0, _, st, J, z, _ => by
    have hi (f : SaltedAEInput N n → BitString n) :
        Pr[(blindCcaNullDecLoop H a B 0 st).run fun x => pure (f x)] =
        Pr[(saltedAECcaIdealLoop a B 0 st).run fun x => pure (H x)] := by
      rw [blindCcaNullDecLoop, saltedAECcaIdealLoop, run_bind, run_sample, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp))
    rw [show cylinderAcc (uniformOracle (SaltedAEInput N n) (BitString n)) J z
        (blindCcaNullDecLoop H a B 0 st) = (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[(saltedAECcaIdealLoop a B 0 st).run fun x => pure (H x)] by
      rw [← (by simp [BitString] : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ)),
        ← saltedAE_cylinderAcc_uniform_eq J z, ← cylinderAcc_pure_true,
        cylinderAcc, cylinderAcc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp [hi f], sub_self, abs_zero]
    positivity
  | r' + 1, used, st, J, z, hinv => by
    rw [blindCcaNullDecLoop, saltedAECcaIdealLoop, run_bind]
    refine saltedAE_abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_
    cases resp with
    | inr b =>
      cases b <;> simp only [run_pure, cylinderAcc_pure_false, cylinderAcc_pure_true,
        saltedAE_cylinderAcc_uniform_eq, (by simp [BitString] :
          (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ)), one_div, ProbComp.eval_pure,
        PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one,
        mul_zero, mul_one, sub_self, abs_zero] <;> positivity
    | inl qry => cases qry with
      | dec _ _ =>
        exact (abs_cylinderAcc_blindNullDec_sub_ideal_le H a B r' used _ J z hinv).trans
          (by gcongr <;> exact Nat.le_succ r')
      | enc m st' =>
        let C0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) /
          ((Fintype.card N : ℝ) * (2 ^ n : ℝ) ^ J.card)
        rw [saltedAE_cylinderAcc_sample_unif_eq, run_bind, run_sample, saltedAE_prob_unif_bind,
          mul_left_comm (1 / (2 ^ n : ℝ) ^ J.card),
          Finset.mul_sum (s := Finset.univ) (a := 1 / (2 ^ n : ℝ) ^ J.card),
          ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
        have hrem := (Finset.sum_le_card_nsmul Finset.univ
          (fun x : N => if x ∈ used then (0 : ℝ) else C0) C0 fun _ _ => by
            split_ifs <;> first | positivity | exact le_rfl).trans_eq
            (by rw [Finset.card_univ, nsmul_eq_mul])
        have hbd := abs_cylinderAcc_blindNullDec_sub_ideal_le H a B r'
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
          ((Finset.sum_le_sum (g := fun r => (if r ∈ used then 1 / (2 ^ n : ℝ) ^ J.card else 0) +
            (if r ∈ used then 0 else C0)) fun r _ => by
            by_cases hr : r ∈ used
            · simpa [hr] using abs_cylinderAcc_blindEnc_used_le H a B
            · simpa [hr, C0] using abs_cylinderAcc_blindEnc_fresh_le H a B hinv hr fun s J1 z1 h =>
                by simpa [Finset.card_insert_of_notMem hr] using hbd (insert r used) s J1 z1 h
          ).trans_eq (by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              nsmul_eq_mul])).trans (add_le_add le_rfl hrem)) (by positivity)).trans_eq ?_
        dsimp only [C0]
        rw [← (show used.card + ((used.card + 1) * r' + r'.choose 2) =
            used.card * (r' + 1) + (r' + 1).choose 2 by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
          ring)]
        push_cast
        field_simp [(by exact_mod_cast Fintype.card_pos (α := N) :
          (0 : ℝ) < Fintype.card N).ne', (by positivity : (0 : ℝ) < (2 ^ n : ℝ)).ne']

private theorem blindIndCpa_avg_le [Fintype N] [Nonempty N] [DecidableEq N]
    (H : SaltedAEDomain Salt K N n → BitString n) (a : Salt)
    (B : SaltedAEOnline Salt K N State n) (q : ℕ) :
    |(∑ f : SaltedAEInput N n → BitString n,
        (uniformOracle (SaltedAEInput N n) (BitString n) f).toReal *
          Pr[(blindCcaNullDecLoop H a B q none).run fun x => pure (f x)]) -
      Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindNullDec_sub_ideal_le H a B q ∅ none ∅ (fun _ => fun _ => false)
      (fun _ hx => absurd hx (Finset.notMem_empty _))

private theorem blindCcaRealLoop_embed_eq [Fintype N] [Nonempty N] [DecidableEq N]
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (H : SaltedAEDomain Salt K N n → BitString n) (f : SaltedAEInput N n → BitString n) (a : Salt) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      Pr[blindCcaRealLoop H f a (embedSaltedAECpaOnline B) r log st] =
        Pr[(blindCcaNullDecLoop H a (embedSaltedAECpaOnline B) r st).run fun x => pure (f x)]
  | 0, _, _ => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample]
    exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullDecLoop, run_bind, run_sample]
    refine saltedAE_prob_bind_congr_support _ _ _ fun resp hsup => ?_
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | enc _ _ =>
        simp only [run_bind, run_sample, run_query, saltedAE_prob_unif_bind]
        congr 1
        exact Finset.sum_congr rfl fun r _ => blindCcaRealLoop_embed_eq B H f a r' _ _
      | dec _ _ =>
        simp only [embedSaltedAECpaOnline, run_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hsup
        obtain ⟨r0, _, hr0⟩ := hsup
        cases r0 <;> simp [ProbComp.eval_pure] at hr0

private theorem bfrom_saltedAECca_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype (SaltedAEDomain Salt K N n → BitString n)]
    {P q : ℕ} (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : SaltedAEOnline Salt K N State n) :
    (Game.advantage (bfromGame O (saltedAECcaRealExp q) B)
      (bfromGame O (saltedAECcaIdealExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)] -
            Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)])| := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hr : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaRealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)] := by
    simp_rw [saltedAECcaRealExp, run_bind, run_sample, saltedAE_prob_unif_bind, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hi : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaIdealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)] := by
    have h1 : ∑ H, (O.toPMF H).toReal * Pr[(saltedAECcaIdealExp q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)] := by
      simp_rw [saltedAECcaIdealExp, run_bind, run_sample, saltedAE_prob_unif_bind, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
  rw [hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

end BlindCca

private theorem airomGame_congr_inst {D R γ α : Type}
    (f₁ f₂ : Fintype D) (d₁ d₂ : DecidableEq D)
    (r₁ r₂ : Fintype R) (n₁ n₂ : Nonempty R) {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) :
    @airomGame D R γ α f₁ d₁ r₁ n₁ S exp A = @airomGame D R γ α f₂ d₂ r₂ n₂ S exp A := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  cases Subsingleton.elim n₁ n₂
  rfl

/-! ### Main `IND$-CPA` and `IND-CCA` Security Theorems -/

/-- **BF-ROM Salted AE `IND$-CPA` Bound.** -/
public theorem bfrom_saltedAE_indCpa_le {Salt K N State : Type} {n P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedAECpaRealExp q) B)
      (bfromGame O (saltedAECpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let : Fintype (SaltedAEDomain Salt K N n → BitString n) := Pi.instFintype
  let Be := embedSaltedAECpaOnline B
  have hBe : ∀ c, (Be c).IsQueryBounded T := isQueryBounded_embedSaltedAECpaOnline hB
  change (Game.advantage (bfromGame O (saltedAECcaRealExp q) Be)
    (bfromGame O (saltedAECcaIdealExp q) Be) : ℝ) ≤ _
  rw [bfrom_saltedAECca_eq_avg O Be]
  exact saltedAE_bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedAECcaRealLoop a k Be q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindCcaNullDecLoop H a Be q none).run fun x => pure (f x)])
    (fun a k H f => Pr[hitAECcaLoop H f a k Be q [] none])
    (fun a H => Pr[(saltedAECcaIdealLoop a Be q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, saltedAE_prob_real_le_one _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, saltedAE_prob_real_le_one _⟩)
    (fun a k H f => by
      rw [← blindCcaRealLoop_embed_eq B H f a q [] none]
      exact abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k Be q [] none)
    (fun a H f => sum_hitAECcaLoop_le H f a hBe q [] none)
    (fun a H => blindIndCpa_avg_le H a Be q)

/-- **AI-ROM Salted AE `IND$-CPA` Bound.** -/
public theorem airom_saltedAE_indCpa_le {Salt K N State : Type} {n S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (A : AIROMAdversary (SaltedAEDomain Salt K N n) (BitString n) S
      (Salt × Option (State × SaltedAECiphertext N n)) ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedAECpaRealGame q A) (saltedAECpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedAECpaRealExp q) (saltedAECpaIdealExp q)
    (fun _ hB => isQueryBounded_saltedAECcaRealExp (isQueryBounded_embedSaltedAECpaOnline hB))
    (fun _ hB => isQueryBounded_saltedAECcaIdealExp (isQueryBounded_embedSaltedAECpaOnline hB))
    A hA hP hslack (fun O σ => bfrom_saltedAE_indCpa_le O (A.online σ) (hA.online_bounded σ))
  unfold saltedAECpaRealGame saltedAECpaIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
  · exact airomGame_congr_inst _ _ _ _ _ _ _ _ _ _
  · exact airomGame_congr_inst _ _ _ _ _ _ _ _ _ _

/-- **BF-ROM Salted AE `IND-CCA` Bound.** Bridges blind `IND-CCA` to blind `IND$-CPA` via blind
`INT-CTXT`. -/
public theorem bfrom_saltedAE_indCca_le {Salt K N State : Type} {n P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (SaltedAEDomain Salt K N n) (BitString n) P)
    (B : SaltedAEOnline Salt K N State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedAECcaRealExp q) B)
      (bfromGame O (saltedAECcaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let : Fintype (SaltedAEDomain Salt K N n → BitString n) := Pi.instFintype
  rw [bfrom_saltedAECca_eq_avg O B]
  refine (saltedAE_bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedAECcaRealLoop a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCcaRealLoop H f a B q [] none])
    (fun a k H f => Pr[hitAECcaLoop H f a k B q [] none])
    (fun a H => Pr[(saltedAECcaIdealLoop a B q none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, saltedAE_prob_real_le_one _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, saltedAE_prob_real_le_one _⟩)
    (fun a k H f => abs_saltedAECcaRealLoop_plant_sub_blind_le H f a k B q [] none)
    (fun a H f => sum_hitAECcaLoop_le H f a hB q [] none)
    (fun a H => (abs_sub_le _ (∑ f, (uniformOracle _ _ f).toReal *
      Pr[(blindCcaNullDecLoop H a B q none).run fun x => pure (f x)]) _).trans <|
      add_le_add (by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (abs_blindCcaReal_sub_nullDec_le H f a B q [] none) ENNReal.toReal_nonneg).trans
          (saltedAE_blindIntCtxt_avg_le H a B q)) (blindIndCpa_avg_le H a B q))).trans_eq (by ring)

/-- **AI-ROM Salted AE `IND-CCA` Bound.** -/
public theorem airom_saltedAE_indCca_le {Salt K N State : Type} {n S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (A : SaltedAEAdversary Salt K N State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedAECcaRealGame q A) (saltedAECcaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ n : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedAECcaRealExp q) (saltedAECcaIdealExp q)
    (fun _ hB => isQueryBounded_saltedAECcaRealExp hB)
    (fun _ hB => isQueryBounded_saltedAECcaIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_saltedAE_indCca_le O (A.online σ) (hA.online_bounded σ))
  unfold saltedAECcaRealGame saltedAECcaIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
  · exact airomGame_congr_inst _ _ _ _ _ _ _ _ _ _
  · exact airomGame_congr_inst _ _ _ _ _ _ _ _ _ _

/-- **Asymptotic `AI-ROM` Salted AE `IND-CCA` Security.** -/
public theorem negligible_airom_saltedAE_indCca
    {Salt K N State : ℕ → Type} {len S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)] [∀ lam, Nonempty (N lam)] [∀ lam, DecidableEq (N lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      (S lam + lam + 1) * 2 ^ (2 * lam) ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hN : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (N lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, SaltedAEAdversary (Salt lam) (K lam) (N lam) (State lam) (len lam) (S lam))
    (hA : ∀ lam, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedAECcaRealGame (q lam) (A lam))
        (saltedAECcaIdealGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    3 * ((q lam + 1) * (T lam + 2)) + (q lam + 1) * T lam + q lam + q lam * q lam
  have hpoly : PolynomiallyBounded poly :=
    ((((PolynomiallyBounded.const 3).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))).add
      ((hq.add (.const 1)).mul hT)).add hq).add (hq.mul hq)
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.advantage (saltedAECcaRealGame (q lam) (A lam))
        (saltedAECcaIdealGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hN, hLen] with lam hSKn hKn hNn hLenn
    set Q : ℕ := (q lam + 1) * (T lam + 2)
    set sl : ℕ := S lam + (lam + 1)
    set P : ℕ := sl * Q * 2 ^ lam
    have hQ : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hP_pos : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _)) hQ) (Nat.pow_pos two_pos)
    have hb := airom_saltedAE_indCca_le (q := q lam) (P := P) (slack := ((lam + 1 : ℕ) : ℝ))
      (A lam) (hA lam) hP_pos (by positivity)
    have hPeq : (P : ℝ) = (sl : ℝ) * (Q : ℝ) * (2 : ℝ) ^ lam := by simp [P]
    have hdiv (a : ℝ) (c : ℕ) (ha : 0 ≤ a) (hc : 2 ^ lam ≤ c) :
        a / (c : ℝ) ≤ a / (2 : ℝ) ^ lam :=
      div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast hc)
    have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
        (Q : ℝ) / (2 : ℝ) ^ lam := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hPeq,
        show (sl : ℝ) * Q * 2 ^ lam * 2 ^ lam = Q * (sl * (2 ^ lam * 2 ^ lam)) by ring]
      exact mul_le_mul_of_nonneg_left (by
        exact_mod_cast (show sl * (2 ^ lam * 2 ^ lam) = (S lam + lam + 1) * 2 ^ (2 * lam) by
          simp only [sl, ← pow_add, two_mul, add_assoc]).symm ▸ hSKn) (Nat.cast_nonneg _)
    have ht2 := hdiv (((q lam + 1) * T lam : ℕ) : ℝ) _ (Nat.cast_nonneg _) hKn
    have ht3 : (q lam : ℝ) / (2 ^ len lam : ℝ) ≤ (q lam : ℝ) / (2 : ℝ) ^ lam := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hdiv (q lam : ℝ) (2 ^ len lam) (Nat.cast_nonneg _) (Nat.pow_le_pow_right two_pos hLenn)
    have ht4 := (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.choose_two_right (q lam) ▸
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) :
        ((q lam).choose 2 : ℝ) ≤ ((q lam * q lam : ℕ) : ℝ))
      (Nat.cast_nonneg _)).trans (hdiv _ _ (Nat.cast_nonneg _) hNn)
    have ht5 : 2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) / (P : ℝ) ≤
        2 * (Q : ℝ) / (2 : ℝ) ^ lam := by
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
      have hpos : 0 < (sl : ℝ) * (Q : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.add_pos_right (S lam) (Nat.succ_pos lam)) hQ
      rw [show (S lam : ℝ) + ((lam + 1 : ℕ) : ℝ) = (sl : ℝ) by simp [sl], hPeq]
      calc _ ≤ 2 * 1 * (sl : ℝ) * (Q : ℝ) / ((sl : ℝ) * (Q : ℝ) * (2 : ℝ) ^ lam) := by gcongr
        _ = 2 / (2 : ℝ) ^ lam := by
            field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right
            (by linarith [(by exact_mod_cast hQ : (1 : ℝ) ≤ (Q : ℝ))]) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    refine hb.trans ?_
    have hrhs : (Q : ℝ) / (2 : ℝ) ^ lam + (((q lam + 1) * T lam : ℕ) : ℝ) / (2 : ℝ) ^ lam +
        (q lam : ℝ) / (2 : ℝ) ^ lam + ((q lam * q lam : ℕ) : ℝ) / (2 : ℝ) ^ lam +
        2 * (Q : ℝ) / (2 : ℝ) ^ lam = (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      simp only [poly, Q]
      push_cast
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM
