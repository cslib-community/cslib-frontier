/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Exact Real-World Execution Laws for Plain-Model UC PAKE

This module proves that honest (`C = empty`) and corrupted-party-`1` (`C = {1}`) real-world
executions of `honestPAKEEnv` and `pakeMatchEnv` against `dummyAdversary` match `prot.acceptGame`.

All theorems are original library infrastructure (`sources := []`) in the statistical,
unbounded-local-computation, static-corruption, call-bounded, pull-based UC port model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.eval_exec_honestPAKEEnv`,
  `Cslib.Crypto.Protocols.UC.PAKE.eval_exec_real_pakeMatchEnv`.
* Interface step lemmas `Cslib.Crypto.Protocols.UC.PAKE.handle_prot_newSession1`,
  `Cslib.Crypto.Protocols.UC.PAKE.handle_prot_deliverTo1`.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### 1. Exact real-world execution laws (`C = empty` and `C = {1}`) -/

section RealExec
variable {State0 State1 Msg Key : Type}

private theorem handle_prot_newSession0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (pw : List Bool)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (0, .newSession sid pw))).run
      ((.idle, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₀ => (none, ((p₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.init0 κ sid pw >>= prot.startRound0 κ sid 0) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run, bind_pure_comp]

/-- Single-step unfolding of honest party-`1` `newSession`. -/
public theorem handle_prot_newSession1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (sid : PAKESessionId) (pw : List Bool)
    (s₁ : PAKEP0State State0 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (1, .newSession sid pw))).run
      ((s₁, .idle) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₁ => (none, ((s₁, p₁) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.init1 κ sid pw >>= fun st₁ =>
          if 0 < prot.rounds κ then pure (.waiting sid 0 none st₁)
          else (fun k => .done sid none k) <$> prot.finish1 κ st₁) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleInput, StateT.run,
    ProbOracleComp.sample_bind, map_bind]
  refine congrArg (fun k => ProbOracleComp.sample (prot.init1 κ sid pw) >>= k) (funext fun _ => ?_)
  split_ifs
  · simp only [ProbOracleComp.sample_pure, map_pure]
  · simp only [map_eq_bind_pure_comp, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
      bind_assoc, pure_bind, Function.comp_def]

private theorem handle_prot_deliverTo0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (t : ℕ) (m m₁ : Msg) (st₀ : State0)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inr (.inr (.deliverTo0 m₁)))).run
      ((.sending sid t m st₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₀ => (.inr .ack, ((p₀, s₂) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.recv0 κ t st₀ m₁ >>= prot.startRound0 κ sid (t + 1)) := by
  rw [corruptRouter_handle_inr_inr]
  refine (show (((prot.toProtocol κ C).handle (.inr (.deliverTo0 m₁))).run
      (.sending sid t m st₀, s₂) >>= fun p => pure (Sum.inr p.1, p.2)) = _ from ?_)
  rw [map_eq_bind_pure_comp]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleNet, StateT.run,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    Function.comp_def]

/-- Single-step unfolding of network `deliverTo1`. -/
public theorem handle_prot_deliverTo1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (s₁ : PAKEP0State State0 Msg Key) (sid : PAKESessionId)
    (t : ℕ) (out : Option Msg) (st₁ : State1) (m₀ : Msg) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inr (.inr (.deliverTo1 m₀)))).run
      ((s₁, .waiting sid t out st₁) : (corruptRouter C (prot.toProtocol κ C)).State) =
      (fun p₁ => (.inr .ack, ((s₁, p₁) : (corruptRouter C (prot.toProtocol κ C)).State))) <$>
        ProbOracleComp.sample (prot.step1 κ t st₁ m₀ >>= fun y =>
          if t + 1 < prot.rounds κ then pure (.waiting sid (t + 1) (some y.1) y.2)
          else (fun k => .done sid (some y.1) k) <$> prot.finish1 κ y.2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (show (((prot.toProtocol κ C).handle (.inr (.deliverTo1 m₀))).run
      (s₁, .waiting sid t out st₁) >>= fun p => pure (Sum.inr p.1, p.2)) = _ from ?_)
  rw [map_eq_bind_pure_comp]
  simp only [PlainPAKEProtocol.toProtocol, PlainPAKEProtocol.handleNet, StateT.run,
    ProbOracleComp.sample_bind, bind_assoc, Function.comp_def]
  refine congrArg (fun k => ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= k)
    (funext fun _ => ?_)
  split_ifs <;> simp only [ProbOracleComp.sample_pure, ProbOracleComp.sample_bind,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem handle_prot_poll0 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (k : Option Key)
    (s₂ : PAKEP1State State1 Msg Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (0, .poll sid))).run
      ((.done sid k, s₂) : (corruptRouter C (prot.toProtocol κ C)).State) =
      pure (k.map .key, ((.done sid k, s₂) : (corruptRouter C (prot.toProtocol κ C)).State)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run]

private theorem handle_prot_poll1 (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (s₁ : PAKEP0State State0 Msg Key)
    (sid : PAKESessionId) (out : Option Msg) (k : Option Key) :
    ((corruptRouter C (prot.toProtocol κ C)).handle (.inl (1, .poll sid))).run
      ((s₁, .done sid out k) : (corruptRouter C (prot.toProtocol κ C)).State) =
      pure (k.map .key,
        ((s₁, .done sid out k) : (corruptRouter C (prot.toProtocol κ C)).State)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h1, PlainPAKEProtocol.toProtocol,
    PlainPAKEProtocol.handleInput, StateT.run]

private theorem eval_pakeMatchLoop_runFrom [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sid : PAKESessionId) (κ : ℕ) :
    ∀ rem t (st₀ : State0) (st₁ : State1) (s₂ : PAKEP1State State1 Msg Key),
      t + rem = prot.rounds κ →
      ((prot.startRound0 κ sid t st₀).eval.bind fun p₀ =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter {1} (prot.toProtocol κ {1})).runFrom
            (do
              match ← pakeMatchLoop prot κ rem t st₁ with
              | some st₁' =>
                let out₀ ← queryParty 0 (.poll sid)
                let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
                return match k₁?, out₀ with
                  | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
              | none => return false)
            ((p₀, s₂) : (corruptRouter {1} (prot.toProtocol κ {1})).State))).eval) =
      (do
        let (st₀', st₁') ← prot.honestLoop κ rem t st₀ st₁
        let k₀ ← prot.finish0 κ st₀'
        let k₁ ← prot.finish1 κ st₁'
        return match k₁, k₀ with | some b, some a => decide (a = b) | _, _ => false).eval
  | 0, t, st₀, st₁, _, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show ¬ (t < prot.rounds κ) by omega, ↓reduceIte,
      pakeMatchLoop, PlainPAKEProtocol.honestLoop, handle_prot_poll0 prot κ {1} (by decide)]
    exact congrArg (PMF.bind (prot.finish0 κ st₀).eval) (funext fun k₀ =>
      congrArg (PMF.bind (prot.finish1 κ st₁).eval) (funext fun k₁ => by
        cases k₀ <;> cases k₁ <;> rfl))
  | rem + 1, t, st₀, st₁, s₂, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show t < prot.rounds κ by omega, ↓reduceIte,
      pakeMatchLoop, PlainPAKEProtocol.honestLoop]
    refine congrArg (PMF.bind (prot.send0 κ t st₀).eval) (funext fun ⟨m₀, st₀'⟩ => ?_)
    have hr0 : ((corruptRouter {1} (prot.toProtocol κ {1})).handle (.inr (.inr .readMsg0))).run
        ((.sending sid t m₀ st₀', s₂) : (corruptRouter {1} (prot.toProtocol κ {1})).State) =
        pure (.inr (.msg0 (some m₀)), (.sending sid t m₀ st₀', s₂)) := rfl
    uc_norm [hr0]
    refine congrArg (PMF.bind (prot.step1 κ t st₁ m₀).eval) (funext fun ⟨m₁, st₁'⟩ => ?_)
    uc_norm [handle_prot_deliverTo0 prot κ {1}]
    refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun a => ?_)
    have ih := eval_pakeMatchLoop_runFrom prot sid κ rem (t + 1) a st₁' s₂ (by omega)
    uc_norm [] at ih
    exact ih

private theorem eval_honestLoop_runFrom [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sid : PAKESessionId) (κ : ℕ) :
    ∀ rem t (st₀ : State0) (st₁ : State1) (out : Option Msg),
      t + rem = prot.rounds κ →
      ((prot.startRound0 κ sid t st₀).eval.bind fun p₀ =>
        ((if 0 < rem then pure (PAKEP1State.waiting sid t out st₁)
          else (fun k => PAKEP1State.done sid out k) <$> prot.finish1 κ st₁).eval.bind fun p₁ =>
          (Prod.fst <$> Machine.closeProgram
            ((corruptRouter ∅ (prot.toProtocol κ ∅)).runFrom
              (do
                if ← honestPAKEEnvLoop Msg Key rem then do
                  let out₀ ← queryParty 0 (.poll sid)
                  let out₁ ← queryParty 1 (.poll sid)
                  return match out₀, out₁ with
                    | some (.key a), some (.key b) => decide (a = b) | _, _ => false
                else return false)
              ((p₀, p₁) : (corruptRouter ∅ (prot.toProtocol κ ∅)).State))).eval)) =
      (do
        let (st₀', st₁') ← prot.honestLoop κ rem t st₀ st₁
        let k₀ ← prot.finish0 κ st₀'
        let k₁ ← prot.finish1 κ st₁'
        return match k₀, k₁ with | some a, some b => decide (a = b) | _, _ => false).eval
  | 0, t, st₀, st₁, _, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show ¬ (t < prot.rounds κ) by omega, Nat.lt_irrefl,
      ↓reduceIte, honestPAKEEnvLoop, PlainPAKEProtocol.honestLoop,
      handle_prot_poll0 prot κ ∅ (by decide), handle_prot_poll1 prot κ ∅ (by decide)]
    exact congrArg (PMF.bind (prot.finish0 κ st₀).eval) (funext fun k₀ =>
      congrArg (PMF.bind (prot.finish1 κ st₁).eval) (funext fun k₁ => by
        cases k₀ <;> cases k₁ <;> rfl))
  | rem + 1, t, st₀, st₁, out, htr => by
    uc_norm [PlainPAKEProtocol.startRound0, show t < prot.rounds κ by omega, ↓reduceIte,
      Nat.succ_pos rem, honestPAKEEnvLoop, PlainPAKEProtocol.honestLoop]
    refine congrArg (PMF.bind (prot.send0 κ t st₀).eval) (funext fun ⟨m₀, st₀'⟩ => ?_)
    have hr0 : ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg0))).run
        ((.sending sid t m₀ st₀', .waiting sid t out st₁) :
          (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
        pure (.inr (.msg0 (some m₀)), (.sending sid t m₀ st₀', .waiting sid t out st₁)) := rfl
    uc_norm [hr0, handle_prot_deliverTo1 prot κ ∅]
    refine congrArg (PMF.bind _) (funext fun (m₁, st₁') => ?_)
    by_cases hrem : t + 1 < prot.rounds κ
    · have hr1 : ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg1))).run
          ((.sending sid t m₀ st₀', .waiting sid (t + 1) (some m₁) st₁') :
            (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
          pure (.inr (.msg1 (some m₁)),
            (.sending sid t m₀ st₀', .waiting sid (t + 1) (some m₁) st₁')) := rfl
      uc_norm [hrem, show 0 < rem by omega, ↓reduceIte, hr1, handle_prot_deliverTo0 prot κ ∅]
      refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun a => ?_)
      have ih := eval_honestLoop_runFrom prot sid κ rem (t + 1) a st₁' (some m₁) (by omega)
      uc_norm [show 0 < rem by omega, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at ih
      exact ih
    · have hrem0 : rem = 0 := by omega
      subst hrem0
      have hr1 : ∀ k₁, ((corruptRouter ∅ (prot.toProtocol κ ∅)).handle (.inr (.inr .readMsg1))).run
          ((.sending sid t m₀ st₀', .done sid (some m₁) k₁) :
            (corruptRouter ∅ (prot.toProtocol κ ∅)).State) =
          pure (.inr (.msg1 (some m₁)), (.sending sid t m₀ st₀', .done sid (some m₁) k₁)) :=
        fun _ => rfl
      uc_norm [hrem, Bool.false_eq_true, ↓reduceIte, hr1, handle_prot_deliverTo0 prot κ ∅,
        PlainPAKEProtocol.startRound0, honestPAKEEnvLoop, handle_prot_poll0 prot κ ∅ (by decide),
        handle_prot_poll1 prot κ ∅ (by decide)]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind (prot.recv0 κ t st₀' m₁).eval) (funext fun st₀'' => ?_)
      simp only [PlainPAKEProtocol.honestLoop, ProbComp.eval_pure, PMF.pure_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind (prot.finish0 κ st₀'').eval) (funext fun k₀ =>
        congrArg (PMF.bind (prot.finish1 κ st₁').eval) (funext fun k₁ => by
          cases k₀ <;> cases k₁ <;> rfl))

/-- Honest execution (`C = empty`, `dummyAdversary`) of `honestPAKEEnv` equals
`prot.acceptGame`. -/
public theorem eval_exec_honestPAKEEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    (exec prot.toProtocol (dummyAdversary 2 _ _) ∅
      (honestPAKEEnv prot samplePwd sid) κ z).eval = prot.acceptGame samplePwd sid κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestPAKEEnv,
    PlainPAKEProtocol.acceptGame,
    handle_prot_newSession0 prot κ ∅ (by decide), handle_prot_newSession1 prot κ ∅ (by decide)]
  rw [show (corruptRouter ∅ (prot.toProtocol κ ∅)).init.eval = PMF.pure (.idle, .idle) from rfl]
  refine (PMF.pure_bind _ _).trans ?_
  refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
  rw [handle_prot_newSession0 prot κ ∅ (by decide) sid pw .idle]
  uc_norm [handle_prot_newSession1 prot κ ∅ (by decide)]
  pmf_swap with st₀ st₁
  have h := eval_honestLoop_runFrom prot sid κ (prot.rounds κ) 0 st₀ st₁ none (Nat.zero_add _)
  uc_norm [] at h
  by_cases h0 : 0 < prot.rounds κ <;>
    simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at h ⊢ <;>
    exact h

/-- Real execution (`C = {1}`, `dummyAdversary`) of `pakeMatchEnv` equals `prot.acceptGame`. -/
public theorem eval_exec_real_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (κ : ℕ) (z : List Bool) :
    (exec prot.toProtocol (dummyAdversary 2 _ _) {1}
      (pakeMatchEnv prot samplePwd sid) κ z).eval = prot.acceptGame samplePwd sid κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, pakeMatchEnv,
    PlainPAKEProtocol.acceptGame]
  rw [show (corruptRouter {1} (prot.toProtocol κ {1})).init.eval = PMF.pure (.idle, .idle) from rfl]
  refine (PMF.pure_bind _ _).trans ?_
  refine congrArg (PMF.bind (samplePwd κ).eval) (funext fun pw => ?_)
  rw [handle_prot_newSession0 prot κ {1} (by decide) sid pw .idle]
  uc_norm []
  pmf_swap with st₀ st₁
  have h := eval_pakeMatchLoop_runFrom prot sid κ (prot.rounds κ) 0 st₀ st₁ .idle (Nat.zero_add _)
  uc_norm [] at h
  refine h.trans (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun k₀ =>
    congrArg (PMF.bind _) (funext fun k₁ => by cases k₀ <;> cases k₁ <;> simp))))

end RealExec

end Cslib.Crypto.Protocols.UC.PAKE
