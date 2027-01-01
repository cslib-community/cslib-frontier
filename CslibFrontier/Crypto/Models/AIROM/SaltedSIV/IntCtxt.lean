/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Deterministic SIV INT-CTXT Authenticity in `BF-ROM` and `AI-ROM`

This module proves concrete and asymptotic ciphertext-integrity (INT-CTXT) forgery upper bounds
for salted deterministic SIV in the bit-fixing and auxiliary-input random oracle models.

## Main results

* `Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivIntCtxt_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / 2 ^ ivLen` (valid for all `P, q, T : Nat`).
* `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le`: concrete `(S, T)`-`AI-ROM` bound
  valid for all `1 <= P` and arbitrary `slack : Real`.
* `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le_two`: specialization in the regime
  `(S + slack) * (q + 1) * (T + 2) <= P` (including `P = 0` when `S = 0, slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivIntCtxt`: asymptotic `Negligible`
  authenticity under `Filter.Eventually` parameter bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind Simulation and Lazy Forgery Bound -/

private noncomputable def blindIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (a : Salt)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ℕ → List (AD × SivCiphertext ivLen msgLen) → Option (State × SivCiphertext ivLen msgLen) →
      ProbComp Bool
  | r, log, st => do
    let resp ← (B (a, st)).run fun x => pure (H x)
    match resp with
    | .forge ad ct =>
      return decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)
    | .enc ad m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let ct := sivEncPair f0 f1 ad m
        blindIntCtxtLoop H f0 f1 a B r' ((ad, ct) :: log) (some (st', ct))

private noncomputable def hitIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ℕ → Option (State × SivCiphertext ivLen msgLen) → ProbComp Bool
  | r, st =>
    evalFlag H a k false (B (a, st)) fun resp =>
      match resp with
      | .forge _ _ => pure false
      | .enc ad m st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          let iv := (f (Sum.inl (ad, m))).1
          hitIntCtxtLoop H f a k B r' (some (st', (iv, m + (f (Sum.inr iv)).2)))

private theorem saltedSivIntCtxtLoop_plant_le {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ∀ (r : ℕ) (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivCiphertext ivLen msgLen)),
      Pr[(saltedSivIntCtxtLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] ≤
        Pr[blindIntCtxtLoop H (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2) a B r log st] +
          Pr[hitIntCtxtLoop H f a k B r st]
  | r, log, st => by
    let f0 : AD × BitString msgLen → BitString ivLen := fun x => (f (.inl x)).1
    let f1 : BitString ivLen → BitString msgLen := fun iv => (f (.inr iv)).2
    let c1 : SivIntCtxtAction AD ivLen msgLen State →
        ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
          Bool
      | .forge ad ct => sivDecM a k ad ct >>= fun dec =>
          pure (decide ((ad, ct) ∉ log ∧ dec.isSome))
      | .enc ad m st' => match r with
        | 0 => pure false
        | r' + 1 => sivEncM a k ad m >>= fun ct =>
            saltedSivIntCtxtLoop a k B r' ((ad, ct) :: log) (some (st', ct))
    let c2 : SivIntCtxtAction AD ivLen msgLen State →
        ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
          Bool
      | .forge ad ct => ProbOracleComp.sample
          (pure (decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)))
      | .enc ad m st' => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            (blindIntCtxtLoop H f0 f1 a B r' ((ad, sivEncPair f0 f1 ad m) :: log)
              (some (st', sivEncPair f0 f1 ad m)))
    have hblind : Pr[blindIntCtxtLoop H f0 f1 a B r log st] =
        Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [blindIntCtxtLoop, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp <;> cases r <;> simp [c2, run_sample, run_pure]
    rw [saltedSivIntCtxtLoop, hblind, hitIntCtxtLoop]
    refine plant_step_le_blind_add_hit H f a k c1 c2 _ fun resp => ?_
    cases resp with
    | forge ad ct => simp [c1, c2, run_sivDecM, sivDec, sivDecPair,
        sivH0_plantOracle, sivH1_plantOracle, f0, f1]
    | enc ad m st' =>
      cases r with
      | zero => simp [c1, c2, run_pure]
      | succ r' =>
        have hih := saltedSivIntCtxtLoop_plant_le H f a k B r'
          ((ad, sivEncPair f0 f1 ad m) :: log) (some (st', sivEncPair f0 f1 ad m))
        simpa [c1, c2, run_bind, run_sivEncM, run_sample, sivEnc, sivEncPair, f0, f1] using hih

private theorem sum_hitIntCtxtLoop_le {Salt K AD State : Type} {ivLen msgLen T : ℕ}
    [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen) (a : Salt)
    {B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SivCiphertext ivLen msgLen)),
      ∑ k : K, Pr[hitIntCtxtLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    unfold hitIntCtxtLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := 0) fun resp => ?_).trans_eq (by simp)
    cases resp <;> simp
  | r' + 1, st => by
    unfold hitIntCtxtLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := (((r' + 1) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | forge _ _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | enc ad m st' =>
      exact sum_hitIntCtxtLoop_le H f a hB r'
        (some (st', ((f (.inl (ad, m))).1, m + (f (.inr (f (.inl (ad, m))).1)).2)))

private theorem prob_blind_enc_step_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen)
    (g : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ)
    (hg_fresh : ∀ (iv : BitString ivLen) (pad : BitString msgLen),
      (ad, m) ∉ O0.fixed → iv ∉ O1.fixed →
      ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal * g f0 f1 (iv, m + pad) ≤
        1 / (2 : ℝ) ^ ivLen)
    (hg_mem1 : ∀ (iv : BitString ivLen), (ad, m) ∉ O0.fixed → iv ∈ O1.fixed →
      ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (iv, m + O1.vals iv) ≤ 1 / (2 : ℝ) ^ ivLen)
    (hg_mem0 : (ad, m) ∈ O0.fixed → O0.vals (ad, m) ∈ O1.fixed →
      ∑ f0, (O0.toPMF f0).toReal *
        ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (O0.vals (ad, m), m + O1.vals (O0.vals (ad, m))) ≤
        1 / (2 : ℝ) ^ ivLen)
    (hinv0 : ∀ p ∈ O0.fixed, O0.vals p ∈ O1.fixed) :
    ∑ f0, (O0.toPMF f0).toReal *
      ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) ≤ 1 / (2 : ℝ) ^ ivLen := by
  by_cases hm : (ad, m) ∈ O0.fixed
  · rw [sum_sivEnc_swap O0 O1 ad m (O0.vals (ad, m)) (O1.vals (O0.vals (ad, m)))
      (fun f0 hs0 => (O0.mem_support_toPMF_iff f0).mp hs0 (ad, m) hm)
      (fun f1 hs1 => (O1.mem_support_toPMF_iff f1).mp hs1 _ (hinv0 (ad, m) hm))]
    exact hg_mem0 hm (hinv0 (ad, m) hm)
  · rw [toPMF_sum_fresh O0 hm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun iv _ => ?_) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := BitString ivLen)), one_mul])
    have hfix0 (f0 : AD × BitString msgLen → BitString ivLen)
        (hs0 : f0 ∈ (fixPoint O0 (ad, m) iv).toPMF.support) : f0 (ad, m) = iv := by
      simpa [fixPoint] using ((fixPoint O0 (ad, m) iv).mem_support_toPMF_iff f0).mp hs0
        (ad, m) (Finset.mem_insert_self _ _)
    by_cases hiv : iv ∈ O1.fixed
    · rw [sum_sivEnc_swap (fixPoint O0 (ad, m) iv) O1 ad m iv (O1.vals iv) hfix0
        (fun f1 hs1 => (O1.mem_support_toPMF_iff f1).mp hs1 iv hiv)]
      exact hg_mem1 iv hm hiv
    · have hswap :
          ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
            ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) =
          ∑ f1, (O1.toPMF f1).toReal *
            ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal * g f0 f1 (sivEncPair f0 f1 ad m) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      rw [hswap, toPMF_sum_fresh O1 hiv]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pad _ => ?_)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := BitString msgLen)),
            one_mul])
      have hback :
          ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal *
            ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal * g f0 f1 (sivEncPair f0 f1 ad m) =
          ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
            ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal * g f0 f1 (iv, m + pad) := by
        have hs :
            ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal *
              ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal * g f0 f1 (sivEncPair f0 f1 ad m) =
            ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
              ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
        rw [hs]
        exact sum_sivEnc_swap (fixPoint O0 (ad, m) iv) (fixPoint O1 iv pad) ad m iv pad hfix0
          (fun f1 hs1 => by simpa [fixPoint] using
            ((fixPoint O1 iv pad).mem_support_toPMF_iff f1).mp hs1 iv (Finset.mem_insert_self _ _))
          g
      rw [hback]
      exact hg_fresh iv pad hm hiv

private theorem prob_blindIntCtxtLoop_forge_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (log : List (AD × SivCiphertext ivLen msgLen)) (hinv : SivCacheInv O0 O1 log)
    (ad : AD) (ct : SivCiphertext ivLen msgLen) :
    ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
      Pr[(pure (decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)) : ProbComp Bool)] ≤
      1 / (2 : ℝ) ^ ivLen := by
  by_cases hlog : (ad, ct) ∈ log
  · simp only [hlog, not_true_eq_false, false_and, decide_false, ProbComp.eval_pure,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
      Finset.sum_const_zero]
    positivity
  · have heq (f0 : AD × BitString msgLen → BitString ivLen)
        (f1 : BitString ivLen → BitString msgLen) :
        Pr[(pure (decide ((ad, ct) ∉ log ∧ (sivDecPair f0 f1 ad ct).isSome)) : ProbComp Bool)] =
          if (sivDecPair f0 f1 ad ct).isSome then (1 : ℝ) else 0 := by
      simp only [hlog, not_false_eq_true, true_and, ProbComp.eval_pure, PMF.pure_apply]
      cases (sivDecPair f0 f1 ad ct).isSome <;> simp
    simp_rw [heq]
    exact sivDec_hit_prob_le O0 O1 log hinv ad ct hlog

private theorem prob_blindIntCtxtLoop_le {Salt K AD State : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ∀ (r : ℕ)
      (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
      (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivCiphertext ivLen msgLen)),
      SivCacheInv O0 O1 log →
      ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
        Pr[blindIntCtxtLoop H f0 f1 a B r log st] ≤ 1 / (2 : ℝ) ^ ivLen
  | r, O0, O1, log, st, hinv => by
    let ι := (AD × BitString msgLen → BitString ivLen) × (BitString ivLen → BitString msgLen)
    let w : ι → ℝ := fun p => (O0.toPMF p.1).toReal * (O1.toPMF p.2).toReal
    let next : ι → SivIntCtxtAction AD ivLen msgLen State → ProbComp Bool := fun p resp =>
      match resp with
      | .forge ad ct => pure (decide ((ad, ct) ∉ log ∧ (sivDecPair p.1 p.2 ad ct).isSome))
      | .enc ad m st' => match r with
        | 0 => pure false
        | r' + 1 => blindIntCtxtLoop H p.1 p.2 a B r' ((ad, sivEncPair p.1 p.2 ad m) :: log)
            (some (st', sivEncPair p.1 p.2 ad m))
    have hrew : ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal *
        Pr[blindIntCtxtLoop H f0 f1 a B r log st] =
        ∑ p : ι, w p * Pr[(B (a, st)).run (fun x => pure (H x)) >>= next p] := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [w, next]
      rw [blindIntCtxtLoop]
    rw [hrew]
    refine sum_run_pure_bind_le H (B (a, st)) next w fun resp => ?_
    have hprod : ∑ p : ι, w p * Pr[next p resp] =
        ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * Pr[next (f0, f1) resp] := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun f0 _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f1 _ => mul_assoc _ _ _
    rw [hprod]
    cases resp with
    | forge ad ct => exact prob_blindIntCtxtLoop_forge_le O0 O1 log hinv ad ct
    | enc ad m st' =>
      cases r with
      | zero =>
        simp only [next, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero]
        positivity
      | succ r' =>
        exact prob_blind_enc_step_le O0 O1 ad m
          (fun f0 f1 ct => Pr[blindIntCtxtLoop H f0 f1 a B r' ((ad, ct) :: log) (some (st', ct))])
          (fun iv pad hm hiv => prob_blindIntCtxtLoop_le H a B r' _ _ _ _
            (hinv.insert_enc_fresh hm hiv))
          (fun iv hm hiv => prob_blindIntCtxtLoop_le H a B r' _ _ _ _ (hinv.insert_enc_mem hm hiv))
          (fun _ _ => prob_blindIntCtxtLoop_le H a B r' _ _ _ _ (hinv.cons_log _))
          (fun p hp => (hinv p hp).1)

/-! ### Main `BF-ROM` and `AI-ROM` Authenticity Bounds -/

private theorem intCtxt_good_key_inner_le {Salt K AD State : Type} {ivLen msgLen q : ℕ}
    [Fintype AD] [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ∑ f, (uniformOracle _ _ f).toReal *
        Pr[(saltedSivIntCtxtLoop a k B q [] none).run fun x => pure (plantOracle a k H f x)] ≤
      1 / (2 : ℝ) ^ ivLen +
        ∑ f, (uniformOracle _ _ f).toReal * Pr[hitIntCtxtLoop H f a k B q none] := by
  refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (saltedSivIntCtxtLoop_plant_le H f a k B q [] none) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [sum_uniformOracle_sivSplit
    (g := fun f0 f1 => Pr[blindIntCtxtLoop H f0 f1 a B q [] none])]
  let O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) 0 :=
    ⟨∅, le_rfl, fun _ => fun _ => false⟩
  let O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) 0 :=
    ⟨∅, le_rfl, fun _ => fun _ => false⟩
  have h0 := prob_blindIntCtxtLoop_le H a B q O0 O1 [] none (by simp [SivCacheInv, O0])
  simpa only [O0, O1, toPMF_emptyOracle] using h0

/-- **BF-ROM Salted SIV INT-CTXT Bound.** Against any `P`-bit-fixing oracle `O`, every adaptive
`q`-encryption-query adversary making at most `T` random-oracle queries per round forges a fresh
`(ad, ct)` ciphertext with probability at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / 2 ^ ivLen`. Valid for all `P, q, T : Nat`. -/
public theorem bfrom_saltedSivIntCtxt_le {Salt K AD State : Type} {ivLen msgLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.succProbability (bfromGame O (saltedSivIntCtxtExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (2 : ℝ) ^ ivLen := by
  classical
  have hsplit : (Game.succProbability (bfromGame O (saltedSivIntCtxtExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedSivIntCtxtLoop a k B q [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [saltedSivIntCtxtExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  rw [hsplit]
  refine bfrom_key_avg_le O
    (fun a k => ∑ H, (O.toPMF H).toReal *
      Pr[(saltedSivIntCtxtLoop a k B q [] none).run fun x => pure (H x)])
    (fun H f a k => Pr[hitIntCtxtLoop H f a k B q none])
    (by positivity)
    (fun a k => (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _))
    (fun _ _ _ _ => ENNReal.toReal_nonneg)
    (fun a k hfree => ?_)
    (fun a H f => sum_hitIntCtxtLoop_le H f a hB q none)
  rw [sum_toPMF_plant_eq O a k hfree]
  refine (Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (intCtxt_good_key_inner_le H a k B) ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  convert rfl

/-- **AI-ROM Salted SIV INT-CTXT Bound.** Valid for all `1 <= P` and arbitrary `slack : Real`
(when `slack <= 0`, `1 <= 2 ^ (-slack)` closes the bound trivially). -/
public theorem airom_saltedSivIntCtxt_le {Salt K AD State : Type} {ivLen msgLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ ivLen) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le (saltedSivIntCtxtExp q)
      (fun _ hB => isQueryBounded_saltedSivIntCtxtExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedSivIntCtxt_le O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) *
        (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (2 : ℝ) ^ ivLen) := by positivity
    linarith

/-- **AI-ROM Salted SIV INT-CTXT Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** Holds for arbitrary `slack : Real` and handles `P = 0`
when `S = 0` and `slack <= 0`. -/
public theorem airom_saltedSivIntCtxt_le_two {Salt K AD State : Type} {ivLen msgLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ ivLen) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < (((q + 1) * (T + 2) : ℕ) : ℝ) := by positivity
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le :
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) ≤
          2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_saltedSivIntCtxt_le A hA hP slack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (Game.succProbability (saltedSivIntCtxtGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith [show (0 : ℝ) ≤ 2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (2 : ℝ) ^ ivLen) by positivity]

/-- **Asymptotic `AI-ROM` Salted SIV INT-CTXT Authenticity.** For polynomially bounded `(q, T)`
and any advice schedule `S` eventually satisfying `(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|`
together with `2 ^ n <= |K n|` and `n <= ivLen n` (in particular canonical `Salt n = K n =
BitString n`, `ivLen n = n` for any polynomially bounded `S`), every `(S n, T n)`-`AI-ROM`
adversary family has negligible forgery probability. -/
public theorem negligible_airom_saltedSivIntCtxt
    {Salt K AD State : ℕ → Type} {ivLen msgLen : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (AD n)] [∀ n, DecidableEq (AD n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hIV : ∀ᶠ n in Filter.atTop, n ≤ ivLen n)
    (A : ∀ n, AIROMAdversary (SivDomain (Salt n) (K n) (AD n) (ivLen n) (msgLen n))
      (SivCiphertext (ivLen n) (msgLen n)) (S n)
      (Salt n × Option (State n × SivCiphertext (ivLen n) (msgLen n)))
      (SivIntCtxtAction (AD n) (ivLen n) (msgLen n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedSivIntCtxtGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * (2 * ((q n + 1) * (T n + 2)) + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))).add
        (.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedSivIntCtxtGame (q n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK, hK, hIV] with n hSKn hKn hIVn
    set P : ℕ := (S n + (n + 1)) * ((q n + 1) * (T n + 2))
    have hb := airom_saltedSivIntCtxt_le_two (q := q n) (P := P) (A n) (hA n) ((n + 1 : ℕ) : ℝ)
      (by
        dsimp only [P]
        cast_linarith)
    have hSK' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by
      rw [add_assoc] at hSKn
      exact_mod_cast hSKn
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hIV' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ivLen n := pow_le_pow_right₀ (by norm_num) hIVn
    have ht1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        (((q n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (P : ℝ) * (2 : ℝ) ^ n
          = (((q n + 1) * (T n + 2) : ℕ) : ℝ) * (((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            dsimp only [P]
            push_cast
            ring
        _ ≤ _ := by gcongr
    have ht2 : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        (((q n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have h1 : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
          (((q n + 1) * (T n + 2) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) := by
        gcongr
        omega
      exact h1.trans (by gcongr)
    have ht3 : 1 / (2 : ℝ) ^ ivLen n ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hrhs : 2 * ((((q n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n +
          (((q n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) =
          (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedSIV
