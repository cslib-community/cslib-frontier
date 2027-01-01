/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `INT-CTXT` Security of Salted Random-Oracle Deterministic Key Wrapping

Concrete `BF-ROM` and `AI-ROM` `INT-CTXT` bounds and the asymptotic `Negligible` corollary for
salted SIV key wrapping, reusing `CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

## Main results

* `Cslib.Crypto.AIROM.saltedKeyWrap_blindIntCtxt_avg_le`
* `Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_intCtxt_le`
* `Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le`
* `Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_intCtxt`
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindIntCtxt

variable {Salt K State : Type} {kLen : ℕ}

private def kwIntCtxtBlindNext (f : SaltedKeyWrapInput kLen → BitString kLen)
    (log : List (BitString kLen × WrappedKey kLen)) :
    SaltedKeyWrapQuery kLen State →
      List (BitString kLen × WrappedKey kLen) × Option (State × SaltedKeyWrapReply kLen) × Bool
  | .wrap sk st' =>
    if sk ∈ log.map Prod.fst then (log, some (st', .inl none), false)
    else
      let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
      ((sk, ct) :: log, some (st', .inl (some ct)), false)
  | .unwrap ct st' =>
    (log, some (st', .inr none),
      decide (ct ∉ log.map Prod.snd ∧ f (.inl (ct.body + f (.inr ct.siv))) = ct.siv))

private noncomputable def hitKWLoop [DecidableEq Salt] [DecidableEq K]
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen) → Option (State × SaltedKeyWrapReply kLen) → ProbComp Bool
  | 0, _, _ => pure false
  | r' + 1, skLog, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a wk)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (.wrap sk st') =>
        if sk ∈ skLog then hitKWLoop H f a wk B r' skLog (some (st', .inl none))
        else
          let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
          hitKWLoop H f a wk B r' (sk :: skLog) (some (st', .inl (some ct)))
      | .inl (.unwrap _ st') => hitKWLoop H f a wk B r' skLog (some (st', .inr none))

private noncomputable def hitKWStep [DecidableEq Salt] [DecidableEq K]
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen)
    (r' : ℕ) (skLog : List (BitString kLen)) :
    SaltedKeyWrapQuery kLen State ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl (.wrap sk st') =>
    if sk ∈ skLog then hitKWLoop H f a wk B r' skLog (some (st', .inl none))
    else
      let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
      hitKWLoop H f a wk B r' (sk :: skLog) (some (st', .inl (some ct)))
  | .inl (.unwrap _ st') => hitKWLoop H f a wk B r' skLog (some (st', .inr none))

private theorem sum_hitKWLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (skLog : List (BitString kLen)) (st : Option (State × SaltedKeyWrapReply kLen)),
      ∑ wk : K, Pr[hitKWLoop H f a wk B r skLog st] ≤ ((r * T : ℕ) : ℝ)
  | 0, _, _ => by simp [hitKWLoop]
  | r' + 1, skLog, st => by
    refine (sum_evalFlag_le H a (hB (a, st)) (fun wk => hitKWStep H f a wk B r' skLog)
      (C := ((r' * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [hitKWStep, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | unwrap _ _ => exact sum_hitKWLoop_le H f a hB r' skLog _
      | wrap _ _ =>
        dsimp only [hitKWStep]
        split_ifs <;> exact sum_hitKWLoop_le H f a hB r' _ _

/-- Blind `INT-CTXT` loop replacing the `(a, wk)`-slice by an independent function `f`. -/
@[expose] public noncomputable def saltedKeyWrapBlindIntCtxtRawLoop
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) → Bool → ProbComp Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr _ => pure won
    | .inl (.wrap sk st') =>
      if sk ∈ log.map Prod.fst then
        saltedKeyWrapBlindIntCtxtRawLoop H f a B r' log (some (st', .inl none)) won
      else
        let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
        saltedKeyWrapBlindIntCtxtRawLoop H f a B r' ((sk, ct) :: log)
          (some (st', .inl (some ct))) won
    | .inl (.unwrap ct st') =>
      saltedKeyWrapBlindIntCtxtRawLoop H f a B r' log (some (st', .inr none))
        (won || decide (ct ∉ log.map Prod.snd ∧ f (.inl (ct.body + f (.inr ct.siv))) = ct.siv))

private noncomputable def intCtxtRealStep
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) (r' : ℕ)
    (log : List (BitString kLen × WrappedKey kLen)) (won : Bool) :
    SaltedKeyWrapQuery kLen State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | .inr _ => pure won
  | .inl (.wrap sk st') =>
    if sk ∈ log.map Prod.fst then saltedKeyWrapIntCtxtLoop a wk B r' log (some (st', .inl none)) won
    else do
      let siv ← ProbOracleComp.query (a, wk, Sum.inl sk)
      let pad ← ProbOracleComp.query (a, wk, Sum.inr siv)
      saltedKeyWrapIntCtxtLoop a wk B r' ((sk, ⟨siv, sk + pad⟩) :: log)
        (some (st', .inl (some ⟨siv, sk + pad⟩))) won
  | .inl (.unwrap ct st') => do
    let pad ← ProbOracleComp.query (a, wk, Sum.inr ct.siv)
    let siv' ← ProbOracleComp.query (a, wk, Sum.inl (ct.body + pad))
    saltedKeyWrapIntCtxtLoop a wk B r' log (some (st', .inr none))
      (won || decide (ct ∉ log.map Prod.snd ∧ siv' = ct.siv))

private noncomputable def intCtxtBlindStep
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) (r' : ℕ)
    (log : List (BitString kLen × WrappedKey kLen)) (won : Bool) :
    SaltedKeyWrapQuery kLen State ⊕ Bool →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | .inr _ => pure won
  | .inl qry =>
    let ns := kwIntCtxtBlindNext f log qry
    ProbOracleComp.sample (saltedKeyWrapBlindIntCtxtRawLoop H f a B r' ns.1 ns.2.1 (won || ns.2.2))

private theorem abs_saltedKeyWrapIntCtxtLoop_plant_sub_blind_le
    [DecidableEq Salt] [DecidableEq K]
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)) (won : Bool),
      |Pr[(saltedKeyWrapIntCtxtLoop a wk B r log st won).run
            fun x => pure (plantOracle a wk H f x)] -
        Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B r log st won]| ≤
          Pr[hitKWLoop H f a wk B r (log.map Prod.fst) st]
  | 0, _, _, won => by
    simp [saltedKeyWrapIntCtxtLoop, saltedKeyWrapBlindIntCtxtRawLoop, hitKWLoop]
  | r' + 1, log, st, won => by
    have ha : saltedKeyWrapIntCtxtLoop a wk B (r' + 1) log st won =
        B (a, st) >>= intCtxtRealStep a wk B r' log won := by
      rw [saltedKeyWrapIntCtxtLoop]
      exact congrArg (B (a, st) >>= ·) (funext fun
        | .inr _ => rfl
        | .inl qry => by cases qry <;> rfl)
    have hb : Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B (r' + 1) log st won] =
        Pr[(B (a, st) >>= intCtxtBlindStep H f a B r' log won).run fun x => pure (H x)] := by
      rw [saltedKeyWrapBlindIntCtxtRawLoop, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inr _ => simp [intCtxtBlindStep]
      | inl qry => cases qry with
        | wrap _ _ =>
          dsimp only [intCtxtBlindStep, kwIntCtxtBlindNext]
          split_ifs <;> simp
        | unwrap _ _ => simp [intCtxtBlindStep, kwIntCtxtBlindNext]
    rw [ha, hb]
    refine abs_plant_step_le H f a wk _ _ (hitKWStep H f a wk B r' (log.map Prod.fst))
      fun resp => ?_
    cases resp with
    | inr _ => simp [intCtxtRealStep, intCtxtBlindStep, hitKWStep]
    | inl qry => cases qry with
      | unwrap ct st' =>
        simpa [intCtxtRealStep, intCtxtBlindStep, kwIntCtxtBlindNext, hitKWStep,
          plantOracle] using
          abs_saltedKeyWrapIntCtxtLoop_plant_sub_blind_le H f a wk B r' log _ _
      | wrap sk st' =>
        dsimp only [intCtxtRealStep, intCtxtBlindStep, kwIntCtxtBlindNext, hitKWStep]
        split_ifs
        · simpa [plantOracle] using
            abs_saltedKeyWrapIntCtxtLoop_plant_sub_blind_le H f a wk B r' log _ won
        · have hstep := abs_saltedKeyWrapIntCtxtLoop_plant_sub_blind_le H f a wk B r'
            ((sk, ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩) :: log)
            (some (st', .inl (some ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩))) won
          rw [List.map_cons] at hstep
          simpa [plantOracle] using hstep

private noncomputable def blindTagIntCtxtLoop
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (fPad : BitString kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) → Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : BitString kLen => BitString kLen) Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr _ => pure false
    | .inl (.wrap sk st') =>
      if sk ∈ log.map Prod.fst then
        blindTagIntCtxtLoop H fPad a B r' log (some (st', .inl none))
      else do
        let siv ← ProbOracleComp.query sk
        let ct : WrappedKey kLen := ⟨siv, sk + fPad siv⟩
        blindTagIntCtxtLoop H fPad a B r' ((sk, ct) :: log) (some (st', .inl (some ct)))
    | .inl (.unwrap ct st') =>
      let sk' := ct.body + fPad ct.siv
      (ProbOracleComp.query sk' >>= fun siv' =>
        pure (decide (ct ∉ log.map Prod.snd ∧ siv' = ct.siv))) >>= fun b₁ =>
          blindTagIntCtxtLoop H fPad a B r' log (some (st', .inr none)) >>= fun b₂ =>
            pure (b₁ || b₂)

private theorem blindIntCtxtRawLoop_le_tagLoop
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (fTag fPad : BitString kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)) (won : Bool),
      Pr[saltedKeyWrapBlindIntCtxtRawLoop H (Sum.elim fTag fPad) a B r log st won] ≤
        (if won then (1 : ℝ) else 0) +
          Pr[(blindTagIntCtxtLoop H fPad a B r log st).run fun x => pure (fTag x)]
  | 0, _, _, won => by
    cases won <;> simp [saltedKeyWrapBlindIntCtxtRawLoop, blindTagIntCtxtLoop]
  | r' + 1, log, st, true => by
    simp only [↓reduceIte]
    linarith [Probability.PMF.toReal_apply_le_one
        (ProbComp.eval (saltedKeyWrapBlindIntCtxtRawLoop H (Sum.elim fTag fPad) a B
          (r' + 1) log st true)) true,
      ENNReal.toReal_nonneg (a := ProbComp.eval
        ((blindTagIntCtxtLoop H fPad a B (r' + 1) log st).run fun x => pure (fTag x)) true)]
  | r' + 1, log, st, false => by
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [saltedKeyWrapBlindIntCtxtRawLoop, blindTagIntCtxtLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | wrap sk st' =>
        dsimp only [kwIntCtxtBlindNext]
        split_ifs
        · simpa using blindIntCtxtRawLoop_le_tagLoop H fTag fPad a B r' log _ false
        · simpa [Sum.elim_inl, Sum.elim_inr, run_bind, run_query, pure_bind] using
            blindIntCtxtRawLoop_le_tagLoop H fTag fPad a B r' _ _ false
      | unwrap ct st' =>
        dsimp only [kwIntCtxtBlindNext]
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        simp only [Bool.false_or, run_bind, run_query, pure_bind, bind_assoc]
        by_cases hb : ct ∉ log.map Prod.snd ∧ fTag (ct.body + fPad ct.siv) = ct.siv
        · rw [decide_eq_true hb]
          simp only [hb]
          refine (Probability.PMF.toReal_apply_le_one _ _).trans_eq (Eq.symm ?_)
          rw [ProbComp.eval_bind,
            Probability.PMF.bind_apply_of_forall (b := true) (c := 1) _ fun _ => by
              simp [ProbComp.eval_pure]]
          simp
        · have hstep := blindIntCtxtRawLoop_le_tagLoop H fTag fPad a B r' log
            (some (st', .inr none)) false
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hstep
          simp only [run_pure, bind_pure, decide_eq_false hb, Bool.false_or]
          exact (congrArg (fun b => Pr[saltedKeyWrapBlindIntCtxtRawLoop H (Sum.elim fTag fPad) a B
            r' log (some (st', .inr none)) b])
            ((fun d => @decide_eq_false _ d hb) _)).trans_le hstep

private theorem cylinderAcc_tagUnwrap_head_le
    (fPad : BitString kLen → BitString kLen)
    (log : List (BitString kLen × WrappedKey kLen))
    (J : Finset (BitString kLen)) (z : BitString kLen → BitString kLen) (ct : WrappedKey kLen)
    (hinv : ∀ sk ∈ J, (sk, (⟨z sk, sk + fPad (z sk)⟩ : WrappedKey kLen)) ∈ log) :
    let sk' := ct.body + fPad ct.siv
    cylinderAcc (uniformOracle (BitString kLen) (BitString kLen)) J z
      (ProbOracleComp.query sk' >>= fun siv' =>
        pure (decide (ct ∉ log.map Prod.snd ∧ siv' = ct.siv))) ≤
      (1 / (2 ^ kLen : ℝ)) * (1 / (2 ^ kLen : ℝ) ^ J.card) := by
  intro sk'
  have hcardR : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr sk') >>= _) ≤ _
  by_cases hsk : sk' ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hsk]
    have hf : ¬ (ct ∉ log.map Prod.snd ∧ z sk' = ct.siv) := fun ⟨hn, he⟩ => by
      have hmem := hinv sk' hsk
      have hct_eq : (⟨z sk', sk' + fPad (z sk')⟩ : WrappedKey kLen) = ct := by
        cases ct with
        | mk siv body =>
          dsimp only [sk'] at he ⊢
          rw [he]
          congr 1
          exact BitString.add_cancel_right body (fPad siv)
      exact hn (List.mem_map.mpr ⟨(sk', ct), hct_eq ▸ hmem, rfl⟩)
    rw [decide_eq_false hf, cylinderAcc_pure_false]
    positivity
  · rw [cylinderAcc_split_coord _ z hsk, Finset.sum_eq_single_of_mem ct.siv (Finset.mem_univ _)]
    · by_cases hnot : ct ∉ log.map Prod.snd
      · simp only [hnot, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, hcardR, Finset.card_insert_of_notMem hsk, pow_succ]
        rw [div_mul_div_comm, one_mul, mul_comm ((2 ^ kLen : ℝ) ^ J.card)]
      · rw [decide_eq_false (fun h => hnot h.1), cylinderAcc_pure_false]
        positivity
    · intro y _ hne
      simp [hne, cylinderAcc_pure_false]

private theorem cylinderAcc_blindTagIntCtxtLoop_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (fPad : BitString kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen))
      (J : Finset (BitString kLen)) (z : BitString kLen → BitString kLen),
      (∀ sk ∈ J, (sk, (⟨z sk, sk + fPad (z sk)⟩ : WrappedKey kLen)) ∈ log) →
      cylinderAcc (uniformOracle (BitString kLen) (BitString kLen)) J z
        (blindTagIntCtxtLoop H fPad a B r log st) ≤
        ((r : ℝ) / (2 ^ kLen : ℝ)) * (1 / (2 ^ kLen : ℝ) ^ J.card)
  | 0, _, _, _, _, _ => by simp [blindTagIntCtxtLoop, cylinderAcc_pure_false]
  | r' + 1, log, st, J, z, hinv => by
    have hcardR : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
    unfold blindTagIntCtxtLoop
    refine cylinderAcc_sample_le _ _ _ _ _ fun resp => ?_
    cases resp with
    | inr _ =>
      rw [cylinderAcc_pure_false]
      positivity
    | inl qry => cases qry with
      | wrap sk st' =>
        dsimp only
        by_cases hmem : sk ∈ log.map Prod.fst
        · rw [ite_eq_left hmem]
          exact (cylinderAcc_blindTagIntCtxtLoop_le H fPad a B r' log _ J z hinv).trans (by
            gcongr
            exact_mod_cast Nat.le_succ r')
        · rw [ite_eq_right hmem]
          have hskJ : sk ∉ J := fun h => hmem (List.mem_map.mpr ⟨_, hinv sk h, rfl⟩)
          change cylinderAcc _ _ _ (OracleComp.query (Sum.inr sk) >>= _) ≤ _
          rw [cylinderAcc_split_coord _ z hskJ]
          refine (Finset.sum_le_sum (g := fun _ =>
              ((r' : ℝ) / (2 ^ kLen : ℝ)) * (1 / (2 ^ kLen : ℝ) ^ (J.card + 1)))
            fun siv _ => ?_).trans ?_
          · have hs := cylinderAcc_blindTagIntCtxtLoop_le H fPad a B r'
              ((sk, ⟨siv, sk + fPad siv⟩) :: log) (some (st', .inl (some ⟨siv, sk + fPad siv⟩)))
              (insert sk J) (Function.update z sk siv) fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hxJ
                · simp
                · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxJ hskJ)]
                  exact List.mem_cons_of_mem _ (hinv x hxJ)
            rwa [Finset.card_insert_of_notMem hskJ] at hs
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR, pow_succ,
              show (2 ^ kLen : ℝ) * (((r' : ℝ) / (2 ^ kLen : ℝ)) *
                (1 / ((2 ^ kLen : ℝ) ^ J.card * (2 ^ kLen : ℝ)))) =
                ((r' : ℝ) / (2 ^ kLen : ℝ)) * (1 / (2 ^ kLen : ℝ) ^ J.card) by
                  field_simp [pow_ne_zero kLen (two_ne_zero : (2 : ℝ) ≠ 0)]]
            gcongr
            exact_mod_cast Nat.le_succ r'
      | unwrap ct st' =>
        refine (cylinderAcc_or_le _ J z _ _).trans ?_
        have h1 := cylinderAcc_tagUnwrap_head_le fPad log J z ct hinv
        have h2 := cylinderAcc_blindTagIntCtxtLoop_le H fPad a B r' log
          (some (st', .inr none)) J z hinv
        exact (add_le_add h1 h2).trans_eq (by
          rw [← add_mul, ← add_div, add_comm (1 : ℝ)]
          push_cast
          rfl)

/-- Average blind `INT-CTXT` win probability over a uniform `(a, wk)`-slice is at most
`q / 2 ^ kLen`. -/
public theorem saltedKeyWrap_blindIntCtxt_avg_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (a : Salt)
    (B : SaltedKeyWrapOnline Salt K State kLen) (q : ℕ) :
    ∑ f : SaltedKeyWrapInput kLen → BitString kLen,
      (uniformOracle (SaltedKeyWrapInput kLen) (BitString kLen) f).toReal *
        Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B q [] none false] ≤
      (q : ℝ) / (2 ^ kLen : ℝ) := by
  let e := Equiv.sumArrowEquivProdArrow (BitString kLen) (BitString kLen) (BitString kLen)
  have hsplit : ∑ f : SaltedKeyWrapInput kLen → BitString kLen,
      (uniformOracle (SaltedKeyWrapInput kLen) (BitString kLen) f).toReal *
        Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B q [] none false] =
      ∑ fPad, (uniformOracle (BitString kLen) (BitString kLen) fPad).toReal *
        ∑ fTag, (uniformOracle (BitString kLen) (BitString kLen) fTag).toReal *
          Pr[saltedKeyWrapBlindIntCtxtRawLoop H (Sum.elim fTag fPad) a B q [] none false] := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [uniformOracle, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      Fintype.card_fun, Fintype.card_sum, pow_add, Nat.cast_mul, Nat.cast_pow, ENNReal.toReal_mul]
    rw [mul_inv, mul_comm ((_ : ℝ)⁻¹), mul_assoc]
    rfl
  rw [hsplit]
  refine (Finset.sum_le_sum fun fPad _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by
      rw [← Finset.sum_mul,
        Probability.PMF.sum_toReal (uniformOracle (BitString kLen) (BitString kLen)), one_mul])
  refine (Finset.sum_le_sum fun fTag _ => mul_le_mul_of_nonneg_left
    (by simpa using blindIntCtxtRawLoop_le_tagLoop H fTag fPad a B q [] none false)
    ENNReal.toReal_nonneg).trans ?_
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_blindTagIntCtxtLoop_le H fPad a B q [] none ∅ (fun _ _ => false)
      (fun _ hp => absurd hp (Finset.notMem_empty _))

end BlindIntCtxt

/-! ### Main `INT-CTXT` Security Theorems -/

/-- **BF-ROM Salted Key-Wrap `INT-CTXT` Bound.** Valid for all `P, q, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_intCtxt_le {Salt K State : Type} {kLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ kLen : ℝ) := by
  let : Fintype (SaltedKeyWrapDomain Salt K kLen → BitString kLen) := Pi.instFintype
  have hsplit : (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
        ∑ H : SaltedKeyWrapDomain Salt K kLen → BitString kLen, (O.toPMF H).toReal *
          (Pr[(saltedKeyWrapIntCtxtLoop a wk B q [] none false).run fun x => pure (H x)] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [sub_zero, saltedKeyWrapIntCtxtExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hsplit]
  exact (le_abs_self _).trans <| bfrom_slice_avg_le O
    (fun a wk H => Pr[(saltedKeyWrapIntCtxtLoop a wk B q [] none false).run fun x => pure (H x)])
    (fun a H f => Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B q [] none false])
    (fun a wk H f => Pr[hitKWLoop H f a wk B q [] none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a wk H f => abs_saltedKeyWrapIntCtxtLoop_plant_sub_blind_le H f a wk B q [] none false)
    (fun a H f => sum_hitKWLoop_le H f a hB q [] none)
    (fun a H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        saltedKeyWrap_blindIntCtxt_avg_le H a B q)

/-- **AI-ROM Salted Key-Wrap `INT-CTXT` Bound.** Valid unconditionally for all real `slack`. -/
public theorem airom_saltedKeyWrap_intCtxt_le {Salt K State : Type} {kLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} :
    (Game.succProbability (saltedKeyWrapIntCtxtGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ kLen : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · classical
    exact airom_to_bfrom_search_of_le (saltedKeyWrapIntCtxtExp q)
      (fun _ hB => isQueryBounded_saltedKeyWrapIntCtxtExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedKeyWrap_intCtxt_le O (A.online σ) (hA.online_bounded σ)
  · have h1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one (saltedKeyWrapIntCtxtGame q A))
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow one_le_two (by linarith)
    linarith [show 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 2) : ℕ) : ℝ) /
      (P : ℝ)) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) / (2 ^ kLen : ℝ)) by positivity]

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `INT-CTXT` Security.** -/
public theorem negligible_airom_saltedKeyWrap_intCtxt
    {Salt K State : ℕ → Type} {kLen S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, SaltedKeyWrapAdversary (Salt lam) (K lam) (State lam) (kLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability (saltedKeyWrapIntCtxtGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    2 * ((lam + 2) * (q lam * (T lam + 2)) + q lam * T lam + q lam)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedKeyWrapIntCtxtGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hLen, hA] with lam hSKn hKn hLenn hAn
    by_cases hq0 : q lam = 0
    · rw [hq0, saltedKeyWrapIntCtxt_succProbability_eq_zero_of_queries_zero]
      simp only [NNReal.coe_zero]
      positivity
    · set P : ℕ := (S lam + (lam + 1)) * (q lam * (T lam + 2))
      have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
        (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.succ_pos _))
      have hb := airom_saltedKeyWrap_intCtxt_le (q := q lam) (P := P)
        (slack := ((lam + 1 : ℕ) : ℝ)) (A lam) hAn hP_pos
      have h1 : Real.exp (Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((q lam * (T lam + 2) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
        (Real.exp_le_exp.mpr <| (div_le_iff₀ (by exact_mod_cast hP_pos)).mpr <|
          le_of_eq (by
            dsimp only [P]
            push_cast
            ring)).trans_eq (Real.exp_log two_pos)
      have hpow := hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt lam)))
      have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
          (((lam + 2) * (q lam * (T lam + 2)) : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hSK_nat := (Nat.add_le_add hSKn (Nat.mul_le_mul_left (lam + 1) hpow)).trans_eq
          (show Fintype.card (Salt lam) * Fintype.card (K lam) +
            (lam + 1) * (Fintype.card (Salt lam) * Fintype.card (K lam)) =
            (lam + 2) * (Fintype.card (Salt lam) * Fintype.card (K lam)) by ring)
        have hnat := (Nat.mul_le_mul_left (q lam * (T lam + 2)) hSK_nat).trans_eq'
          (show q lam * (T lam + 2) * (S lam * 2 ^ lam + (lam + 1) * 2 ^ lam) =
            P * 2 ^ lam by ring)
        exact_mod_cast hnat.trans_eq (by ring)
      have ht2 : ((q lam * T lam : ℕ) : ℝ) / (Fintype.card (K lam) : ℝ) ≤
          ((q lam * T lam : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hKn)
      have ht3 : (q lam : ℝ) / (2 ^ kLen lam : ℝ) ≤ (q lam : ℝ) / (2 : ℝ) ^ lam :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hrhs : 2 * ((((lam + 2) * (q lam * (T lam + 2)) : ℕ) : ℝ) / (2 : ℝ) ^ lam +
          ((q lam * T lam : ℕ) : ℝ) / (2 : ℝ) ^ lam + (q lam : ℝ) / (2 : ℝ) ^ lam) =
          (poly lam : ℝ) / (2 : ℝ) ^ lam := by
        dsimp only [poly]
        push_cast
        ring
      have hnn : 0 ≤ (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) +
          ((q lam * T lam : ℕ) : ℝ) / (Fintype.card (K lam) : ℝ) +
          (q lam : ℝ) / (2 ^ kLen lam : ℝ) := by positivity
      nlinarith
  negligible eventually hle

end Cslib.Crypto.AIROM
