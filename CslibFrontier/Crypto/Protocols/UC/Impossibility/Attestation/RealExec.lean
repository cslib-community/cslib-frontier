/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.SupportEval

/-!
# Exact Real-World Execution Laws and Transcript Factorization for Plain Attestation

This module proves exact real-world execution equations at `C = empty` for `honestAttestEnv` and
`forgeAttestEnv` against `PlainAttestProtocol.toProtocol` and `dummyAdversary`, establishes the
two-party transcript factorization (`eval_runDirectSchedTrace_toNNReal_eq_mul`,
`eval_keyGenPrefixComp_toNNReal_eq_mul`) from independent initialization `init0` / `init1`, and
constructs the zero-query deterministic host-state reconstruction `optimalHostState` certifying
`P.acceptProb <= P.forgeProb ... (optimalHostState ...)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.hostTraceWeight`, `verifierTraceWeight`,
  `keyGenHostWeight`, `keyGenVerifierWeight`: per-party transcript weights over `NNReal`.
* `Cslib.Crypto.Protocols.UC.Attestation.optimalHostState`, `optForgeAttestEnv`: Bayes-optimal
  deterministic host-state reconstruction from `(tau, pk, hk)` and the resulting optimal
  forgery/MITM environment.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.eval_exec_real_honestAttestEnv`: exact real-world
  execution equality with `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.Attestation.eval_exec_real_forgeAttestEnv`: exact real-world
  execution equality with `P.forgeGame`.
* `Cslib.Crypto.Protocols.UC.Attestation.eval_runDirectSchedTrace_toNNReal_eq_mul`,
  `eval_keyGenPrefixComp_toNNReal_eq_mul`: two-party conditional-independence factorization by
  transcript in `NNReal`.
* `Cslib.Crypto.Protocols.UC.Attestation.acceptProb_le_forgeProb_optimalHostState`: exact
  zero-loss inequality `P.acceptProb <= P.forgeProb ... (optimalHostState ...)`.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

section RealExec

variable {S0 S1 Msg : Type}

private abbrev PlainAttestExecSpec (Msg : Type) :=
  execSpec 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
    (RoutedNetR AttestOutput (Option Msg))

private def plainAttestSt (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) (s0 : S0) (s1 : S1) :
    (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).State :=
  (s0, s1)

private theorem runFrom_plain_inl {α : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (i : Fin 2) (x : AttestInput)
    (k : Option AttestOutput → ProbOracleComp (PlainAttestExecSpec Msg) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainAttestSt P κ s0 s1)) =
      if i = 0 then
        (P.onInput0 κ x s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainAttestSt P κ p.2 s1))
      else
        (P.onInput1 κ x s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainAttestSt P κ s0 p.2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  have hstep : Machine.closeEval
      (((P.toProtocol κ ∅).handle (Sum.inl (i, x))).run (plainAttestSt P κ s0 s1)) =
    if i = 0 then (P.onInput0 κ x s0).eval.bind fun p => PMF.pure (p.1, plainAttestSt P κ p.2 s1)
    else (P.onInput1 κ x s1).eval.bind fun p => PMF.pure (p.1, plainAttestSt P κ s0 p.2) := by
    by_cases hi : i = 0 <;>
      simp only [hi, ↓reduceIte, PlainAttestProtocol.toProtocol, plainAttestSt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput0 κ x s0).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainAttestSt P κ p.2 s1) _))
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput1 κ x s1).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainAttestSt P κ s0 p.2) _))

private theorem runFrom_plain_inr {α : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (nq : PlainAttestNetQ Msg)
    (k : RoutedNetR AttestOutput (Option Msg) → ProbOracleComp (PlainAttestExecSpec Msg) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainAttestSt P κ s0 s1)) =
      match nq with
      | .step0To1 =>
        (P.send0 κ s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainAttestSt P κ p.2 s1))
      | .deliverTo1 m =>
        (P.recv1 κ m s1).eval.bind fun s1' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainAttestSt P κ s0 s1'))
      | .step1To0 =>
        (P.send1 κ s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainAttestSt P κ s0 p.2))
      | .deliverTo0 m =>
        (P.recv0 κ m s0).eval.bind fun s0' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainAttestSt P κ s0' s1)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr nq))).run (plainAttestSt P κ s0 s1)) =
    match nq with
    | .step0To1 =>
      (P.send0 κ s0).eval.bind fun p => PMF.pure (Sum.inr p.1, plainAttestSt P κ p.2 s1)
    | .deliverTo1 m =>
      (P.recv1 κ m s1).eval.bind fun s1' => PMF.pure (Sum.inr none, plainAttestSt P κ s0 s1')
    | .step1To0 =>
      (P.send1 κ s1).eval.bind fun p => PMF.pure (Sum.inr p.1, plainAttestSt P κ s0 p.2)
    | .deliverTo0 m =>
      (P.recv0 κ m s0).eval.bind fun s0' => PMF.pure (Sum.inr none, plainAttestSt P κ s0' s1) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) (P.toProtocol κ ∅) nq
      (s0, s1)).trans ?_
    cases nq <;>
      simp only [PlainAttestProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

private theorem runFrom_runHonestSchedTrace {α : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AttestRelayDir)
    (k : List (Option Msg) → ProbOracleComp (PlainAttestExecSpec Msg) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runHonestSchedTrace Msg sched >>= k) (plainAttestSt P κ s0 s1)) =
      (runDirectSchedTrace P κ sched s0 s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.1) (plainAttestSt P κ p.2.1 p.2.2)) := by
  induction sched generalizing s0 s1 k with
  | nil =>
    simp only [runHonestSchedTrace, runDirectSchedTrace, pure_bind, ProbComp.eval_pure,
      PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toVerifier =>
      simp only [runHonestSchedTrace, runDirectSchedTrace, bind_assoc, ProbComp.eval_bind,
        PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none =>
        simpa only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind] using ih (fun τ => k (none :: τ)) s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih (fun τ => k (some m :: τ)) s0' s1')
    | toHost =>
      simp only [runHonestSchedTrace, runDirectSchedTrace, bind_assoc, ProbComp.eval_bind,
        PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none =>
        simpa only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind] using ih (fun τ => k (none :: τ)) s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih (fun τ => k (some m :: τ)) s0' s1')

private theorem runFrom_runForgeSched {α : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AttestRelayDir)
    (k : S0 → ProbOracleComp (PlainAttestExecSpec Msg) α)
    (s0Unused s0Local : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runForgeSched P κ sched s0Local >>= k) (plainAttestSt P κ s0Unused s1)) =
      (runDirectSchedTrace P κ sched s0Local s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.2.1) (plainAttestSt P κ s0Unused p.2.2)) := by
  induction sched generalizing s0Local s1 with
  | nil =>
    simp only [runForgeSched, runDirectSchedTrace, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toVerifier =>
      simp only [runForgeSched, runDirectSchedTrace, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none =>
        simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using
          ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toHost =>
      simp only [runForgeSched, runDirectSchedTrace, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none =>
        simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using
          ih s0Local s1'
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

private theorem eval_exec_keyGenPrefix (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir)
    (k : List (Option Msg) → Option AttestOutput →
      ProbOracleComp (PlainAttestExecSpec Msg) Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty 0 .keyGen
          let τ ← runHonestSchedTrace Msg keyGenSched
          let rParams ← queryParty 0 .pollParams
          k τ rParams) κ []).eval =
      (keyGenPrefixComp P κ keyGenSched).eval.bind fun q =>
        (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k q.1 q.2.1) (plainAttestSt P κ q.2.2.1 q.2.2.2))).map Prod.fst := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainAttestSt P κ s0 s1)) from rfl]
  simp only [keyGenPrefixComp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
  rw [runFrom_runHonestSchedTrace, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨τ, s0'', s1'⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]

/-- Exact real-world execution law of `honestAttestEnv` against `P.toProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_honestAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out) κ z).eval =
      P.acceptGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) := by
  have hz : (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out) κ z).eval =
      (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out) κ []).eval := rfl
  rw [hz, PlainAttestProtocol.acceptGame, ProbComp.eval_bind]
  refine (eval_exec_keyGenPrefix P κ (keyGenSched κ) _).trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨_, rParams, s0, s1⟩ => ?_)
  rcases rParams with _ | o
  · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · cases o with
    | params pk hk =>
      simp only [attestTailComp, ProbComp.eval_bind]
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
      rw [runFrom_runHonestSchedTrace, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''', s1'⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨rQuote, s0''''⟩ => ?_)
      rcases rQuote with _ | o'
      · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      · cases o' with
        | quote sig =>
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            ProbComp.eval_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
          rw [runFrom_runHonestSchedTrace, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, _, s1'''⟩ => ?_)
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            Machine.runFrom_pure, Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
        | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of `forgeAttestEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `P.forgeGame`. -/
public theorem eval_exec_real_forgeAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost)
        κ z).eval =
      P.forgeGame κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) (chooseHost κ) := by
  have hz : (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost)
        κ z).eval =
      (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost)
        κ []).eval := rfl
  rw [hz, PlainAttestProtocol.forgeGame, ProbComp.eval_bind]
  refine (eval_exec_keyGenPrefix P κ (keyGenSched κ) _).trans ?_
  refine congrArg (PMF.bind _) (funext fun ⟨τ, rParams, s0Unused, s1⟩ => ?_)
  rcases rParams with _ | o
  · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · cases o with
    | params pk hk =>
      simp only [attestTailComp, ProbComp.eval_bind]
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0'⟩ => ?_)
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
      rw [runFrom_runForgeSched, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨_, s0''', s1'⟩ => ?_)
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨rQuote, s0''''⟩ => ?_)
      rcases rQuote with _ | o'
      · simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      · cases o' with
        | quote sig =>
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            ProbComp.eval_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
          rw [runFrom_runForgeSched, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨_, _, s1'''⟩ => ?_)
          rw [runFrom_plain_inl]
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
            Machine.runFrom_pure, Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
        | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | _ => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

end RealExec

/-! ### Two-party transcript factorization and Bayes-optimal host-state reconstruction -/

section TranscriptFactor

variable {S0 S1 Msg : Type}

/-- Platform-side transition mass of observing transcript `tau` along `sched` from `s0` to `s0'`.
-/
private noncomputable def hostTraceProb (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) :
    List AttestRelayDir → List (Option Msg) → S0 → S0 → ℝ≥0∞
  | [], [], s0, s0' => by classical exact if s0' = s0 then 1 else 0
  | .toVerifier :: rest, m? :: τ, s0, s0' =>
    ∑' s0Mid, (P.send0 κ s0).eval (m?, s0Mid) * hostTraceProb P κ rest τ s0Mid s0'
  | .toHost :: rest, none :: τ, s0, s0' =>
    hostTraceProb P κ rest τ s0 s0'
  | .toHost :: rest, some m :: τ, s0, s0' =>
    ∑' s0Mid, (P.recv0 κ m s0).eval s0Mid * hostTraceProb P κ rest τ s0Mid s0'
  | _, _, _, _ => 0

/-- Verifier-side transition mass of observing transcript `tau` along `sched` from `s1` to `s1'`.
-/
private noncomputable def verifierTraceProb (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) :
    List AttestRelayDir → List (Option Msg) → S1 → S1 → ℝ≥0∞
  | [], [], s1, s1' => by classical exact if s1' = s1 then 1 else 0
  | .toVerifier :: rest, none :: τ, s1, s1' =>
    verifierTraceProb P κ rest τ s1 s1'
  | .toVerifier :: rest, some m :: τ, s1, s1' =>
    ∑' s1Mid, (P.recv1 κ m s1).eval s1Mid * verifierTraceProb P κ rest τ s1Mid s1'
  | .toHost :: rest, m? :: τ, s1, s1' =>
    ∑' s1Mid, (P.send1 κ s1).eval (m?, s1Mid) * verifierTraceProb P κ rest τ s1Mid s1'
  | _, _, _, _ => 0

/-- Platform-side transition weight in `NNReal` for observing transcript `tau` along `sched`. -/
public noncomputable def hostTraceWeight (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AttestRelayDir) (τ : List (Option Msg)) (s0 s0' : S0) : ℝ≥0 :=
  (hostTraceProb P κ sched τ s0 s0').toNNReal

/-- Verifier-side transition weight in `NNReal` for observing transcript `tau` along `sched`. -/
public noncomputable def verifierTraceWeight (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AttestRelayDir) (τ : List (Option Msg)) (s1 s1' : S1) : ℝ≥0 :=
  (verifierTraceProb P κ sched τ s1 s1').toNNReal

private theorem eval_cons_trace {α β : Type} (c : ProbComp (List (Option Msg) × α × β))
    (m0 : Option Msg) (τ : List (Option Msg)) (a : α) (b : β) :
    (c >>= fun p => pure (m0 :: p.1, p.2.1, p.2.2)).eval (τ, a, b) =
      match τ with
      | [] => 0
      | m :: τ' => by classical exact if m = m0 then c.eval (τ', a, b) else 0 := by
  classical
  rw [ProbComp.eval_bind, PMF.bind_apply]
  cases τ with
  | nil => simp [PMF.pure_apply]
  | cons m τ' =>
    by_cases hm : m = m0
    · subst hm
      rw [tsum_eq_single (τ', a, b)]
      · simp [PMF.pure_apply]
      · intro x hx
        have hne : (m :: τ', a, b) ≠ (m :: x.1, x.2.1, x.2.2) := by
          intro h
          apply hx
          rcases x with ⟨τx, ax, bx⟩
          simp only [Prod.mk.injEq, List.cons.injEq] at h
          rcases h with ⟨⟨_, rfl⟩, rfl, rfl⟩
          rfl
        simp [PMF.pure_apply, hne]
    · simp only [hm, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      have hne : (m :: τ', a, b) ≠ (m0 :: x.1, x.2.1, x.2.2) := by
        intro h
        exact hm (List.cons.inj (Prod.mk.inj h).1).1
      simp [PMF.pure_apply, hne]

private theorem trace_step_toVerifier (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (rest : List AttestRelayDir) (s0 : S0) (s1 : S1) (τ : List (Option Msg))
    (s0' : S0) (s1' : S1)
    (ih : ∀ s0 s1 τ, (runDirectSchedTrace P κ rest s0 s1).eval (τ, s0', s1') =
      hostTraceProb P κ rest τ s0 s0' * verifierTraceProb P κ rest τ s1 s1') :
    (runDirectSchedTrace P κ (.toVerifier :: rest) s0 s1).eval (τ, s0', s1') =
      hostTraceProb P κ (.toVerifier :: rest) τ s0 s0' *
        verifierTraceProb P κ (.toVerifier :: rest) τ s1 s1' := by
  classical
  cases τ with
  | nil =>
    simp only [runDirectSchedTrace, ProbComp.eval_bind, PMF.bind_apply, hostTraceProb,
      verifierTraceProb, mul_zero]
    refine tsum_eq_zero_iff.mpr fun ⟨m?, s0Mid⟩ => ?_
    cases m? with
    | none => simp
    | some m =>
      rw [ProbComp.eval_bind, PMF.bind_apply]
      simp
  | cons m0 τ' =>
    simp only [runDirectSchedTrace, ProbComp.eval_bind, PMF.bind_apply, hostTraceProb]
    rw [tsum_prod', tsum_eq_single m0]
    · cases m0 with
      | none =>
        simp only [verifierTraceProb, eval_cons_trace, ↓reduceIte, ih, ← mul_assoc,
          ← ENNReal.tsum_mul_right]
      | some m =>
        simp only [verifierTraceProb]
        have hstep (s0Mid : S0) :
            (P.recv1 κ m s1 >>= fun s1Mid =>
              runDirectSchedTrace P κ rest s0Mid s1Mid >>= fun x =>
                pure (some m :: x.1, x.2.1, x.2.2)).eval (some m :: τ', s0', s1') =
            hostTraceProb P κ rest τ' s0Mid s0' *
              ∑' s1Mid, (P.recv1 κ m s1).eval s1Mid * verifierTraceProb P κ rest τ' s1Mid s1' := by
          rw [ProbComp.eval_bind, PMF.bind_apply]
          simp only [eval_cons_trace, ↓reduceIte, ih]
          simp_rw [← mul_assoc, mul_comm _ (hostTraceProb P κ rest τ' s0Mid s0'), mul_assoc,
            ENNReal.tsum_mul_left]
        simp_rw [hstep, ← mul_assoc, ENNReal.tsum_mul_right]
    · intro m? hm?
      refine tsum_eq_zero_iff.mpr fun s0Mid => ?_
      cases m? with
      | none => simp [hm?.symm]
      | some m =>
        rw [ProbComp.eval_bind, PMF.bind_apply]
        simp [hm?.symm]

private theorem trace_step_toHost (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (rest : List AttestRelayDir) (s0 : S0) (s1 : S1) (τ : List (Option Msg))
    (s0' : S0) (s1' : S1)
    (ih : ∀ s0 s1 τ, (runDirectSchedTrace P κ rest s0 s1).eval (τ, s0', s1') =
      hostTraceProb P κ rest τ s0 s0' * verifierTraceProb P κ rest τ s1 s1') :
    (runDirectSchedTrace P κ (.toHost :: rest) s0 s1).eval (τ, s0', s1') =
      hostTraceProb P κ (.toHost :: rest) τ s0 s0' *
        verifierTraceProb P κ (.toHost :: rest) τ s1 s1' := by
  classical
  cases τ with
  | nil =>
    simp only [runDirectSchedTrace, ProbComp.eval_bind, PMF.bind_apply, hostTraceProb,
      verifierTraceProb, mul_zero]
    refine tsum_eq_zero_iff.mpr fun ⟨m?, s1Mid⟩ => ?_
    cases m? with
    | none => simp
    | some m =>
      rw [ProbComp.eval_bind, PMF.bind_apply]
      simp
  | cons m0 τ' =>
    simp only [runDirectSchedTrace, ProbComp.eval_bind, PMF.bind_apply, verifierTraceProb]
    rw [tsum_prod', tsum_eq_single m0]
    · cases m0 with
      | none =>
        simp only [hostTraceProb, eval_cons_trace, ↓reduceIte, ih]
        simp_rw [← mul_assoc, mul_comm _ (hostTraceProb P κ rest τ' s0 s0'), mul_assoc,
          ENNReal.tsum_mul_left]
      | some m =>
        simp only [hostTraceProb]
        have hstep (s1Mid : S1) :
            (P.recv0 κ m s0 >>= fun s0Mid =>
              runDirectSchedTrace P κ rest s0Mid s1Mid >>= fun x =>
                pure (some m :: x.1, x.2.1, x.2.2)).eval (some m :: τ', s0', s1') =
            (∑' s0Mid, (P.recv0 κ m s0).eval s0Mid * hostTraceProb P κ rest τ' s0Mid s0') *
              verifierTraceProb P κ rest τ' s1Mid s1' := by
          rw [ProbComp.eval_bind, PMF.bind_apply]
          simp only [eval_cons_trace, ↓reduceIte, ih]
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
        simp_rw [hstep, ← mul_assoc, mul_comm ((P.send1 κ s1).eval (some m, _)), mul_assoc,
          ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun s1Mid => mul_comm _ _
    · intro m? hm?
      refine tsum_eq_zero_iff.mpr fun s1Mid => ?_
      cases m? with
      | none => simp [hm?.symm]
      | some m =>
        rw [ProbComp.eval_bind, PMF.bind_apply]
        simp [hm?.symm]

private theorem eval_runDirectSchedTrace_eq_mul (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AttestRelayDir) (s0 : S0) (s1 : S1)
    (τ : List (Option Msg)) (s0' : S0) (s1' : S1) :
    (runDirectSchedTrace P κ sched s0 s1).eval (τ, s0', s1') =
      hostTraceProb P κ sched τ s0 s0' * verifierTraceProb P κ sched τ s1 s1' := by
  classical
  induction sched generalizing s0 s1 τ with
  | nil =>
    cases τ with
    | nil =>
      simp only [runDirectSchedTrace, ProbComp.eval_pure, PMF.pure_apply, Prod.mk.injEq,
        true_and, hostTraceProb, verifierTraceProb]
      by_cases h0 : s0' = s0 <;> by_cases h1 : s1' = s1 <;> simp [h0, h1]
    | cons _ _ =>
      simp [runDirectSchedTrace, PMF.pure_apply, hostTraceProb, verifierTraceProb]
  | cons dir rest ih =>
    cases dir with
    | toVerifier => exact trace_step_toVerifier P κ rest s0 s1 τ s0' s1' ih
    | toHost => exact trace_step_toHost P κ rest s0 s1 τ s0' s1' ih

/-- **Two-party transcript factorization (`NNReal`):** the joint probability mass of
`(tau, s0', s1')` produced by `runDirectSchedTrace` factors as
`hostTraceWeight * verifierTraceWeight`. -/
public theorem eval_runDirectSchedTrace_toNNReal_eq_mul (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (sched : List AttestRelayDir) (s0 : S0) (s1 : S1)
    (τ : List (Option Msg)) (s0' : S0) (s1' : S1) :
    ((runDirectSchedTrace P κ sched s0 s1).eval (τ, s0', s1')).toNNReal =
      hostTraceWeight P κ sched τ s0 s0' * verifierTraceWeight P κ sched τ s1 s1' := by
  rw [eval_runDirectSchedTrace_eq_mul, ENNReal.toNNReal_mul]
  rfl

private noncomputable def keyGenHostMass (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg))
    (rParams : Option AttestOutput) (s0' : S0) : ℝ≥0∞ :=
  ∑' s0, (P.init0 κ).eval s0 *
    ∑' p : Option AttestOutput × S0, (P.onInput0 κ .keyGen s0).eval p *
      ∑' s0Mid, hostTraceProb P κ keyGenSched τ p.2 s0Mid *
        (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')

private noncomputable def keyGenVerifierMass (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (s1' : S1) : ℝ≥0∞ :=
  ∑' s1, (P.init1 κ).eval s1 * verifierTraceProb P κ keyGenSched τ s1 s1'

/-- Marginal platform weight in `NNReal` of `(tau, rParams, s0')` after `keyGenPrefixComp`. -/
public noncomputable def keyGenHostWeight (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg))
    (rParams : Option AttestOutput) (s0' : S0) : ℝ≥0 :=
  (keyGenHostMass P κ keyGenSched τ rParams s0').toNNReal

/-- Marginal verifier weight in `NNReal` of `(tau, s1')` after `keyGenPrefixComp`. -/
public noncomputable def keyGenVerifierWeight (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (s1' : S1) : ℝ≥0 :=
  (keyGenVerifierMass P κ keyGenSched τ s1').toNNReal

private theorem eval_keyGenPrefixComp_eq_mul (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (rParams : Option AttestOutput)
    (s0' : S0) (s1' : S1) :
    (keyGenPrefixComp P κ keyGenSched).eval (τ, rParams, s0', s1') =
      keyGenHostMass P κ keyGenSched τ rParams s0' *
        keyGenVerifierMass P κ keyGenSched τ s1' := by
  classical
  have hinner (s0 : S0) (s1 : S1) :
      ((runDirectSchedTrace P κ keyGenSched s0 s1).eval.bind fun q =>
        (P.onInput0 κ .pollParams q.2.1).eval.bind fun r =>
          PMF.pure (q.1, r.1, r.2, q.2.2)) (τ, rParams, s0', s1') =
        (∑' s0Mid, hostTraceProb P κ keyGenSched τ s0 s0Mid *
          (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')) *
          verifierTraceProb P κ keyGenSched τ s1 s1' := by
    rw [PMF.bind_apply, tsum_prod', tsum_eq_single τ]
    · rw [tsum_prod']
      refine (tsum_congr fun s0Mid => ?_).trans (ENNReal.tsum_mul_right ..)
      rw [tsum_eq_single s1']
      · rw [eval_runDirectSchedTrace_eq_mul, PMF.bind_apply, tsum_eq_single (rParams, s0')]
        · simp [PMF.pure_apply, mul_assoc, mul_comm, mul_left_comm]
        · intro r hr
          have hne : (τ, rParams, s0', s1') ≠ (τ, r.1, r.2, s1') := fun h =>
            hr (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1.symm
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm)
          simp [PMF.pure_apply, hne]
      · intro s1Mid hs1
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun r => by
          have hne : (τ, rParams, s0', s1') ≠ (τ, r.1, r.2, s1Mid) := fun h =>
            hs1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
          simp [PMF.pure_apply, hne], mul_zero]
    · intro τq hτ
      refine tsum_eq_zero_iff.mpr fun p => ?_
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun r => by
        have hne : (τ, rParams, s0', s1') ≠ (τq, r.1, r.2, p.2) := fun h =>
          hτ (Prod.mk.inj h).1.symm
        simp [PMF.pure_apply, hne], mul_zero]
  simp only [keyGenPrefixComp, ProbComp.eval_bind, ProbComp.eval_pure, keyGenHostMass,
    keyGenVerifierMass]
  rw [PMF.bind_apply]
  refine (tsum_congr fun s0 => ?_).trans (ENNReal.tsum_mul_right ..)
  rw [PMF.bind_apply]
  have hswap :
      (∑' s1, (P.init1 κ).eval s1 *
        ∑' p : Option AttestOutput × S0, (P.onInput0 κ .keyGen s0).eval p *
          ((∑' s0Mid, hostTraceProb P κ keyGenSched τ p.2 s0Mid *
            (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')) *
            verifierTraceProb P κ keyGenSched τ s1 s1')) =
      (∑' p : Option AttestOutput × S0, (P.onInput0 κ .keyGen s0).eval p *
        ∑' s0Mid, hostTraceProb P κ keyGenSched τ p.2 s0Mid *
          (P.onInput0 κ .pollParams s0Mid).eval (rParams, s0')) *
        ∑' s1, (P.init1 κ).eval s1 * verifierTraceProb P κ keyGenSched τ s1 s1' := by
    simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun s1 => ?_
    rw [mul_comm ((P.init1 κ).eval s1), mul_assoc, mul_comm _ (verifierTraceProb _ _ _ _ _ _),
      ← mul_assoc]
  simp only [PMF.bind_apply, hinner]
  rw [hswap, ← mul_assoc]

/-- **Conditional-independence factorization of `keyGenPrefixComp` (`NNReal`):** because `init0`
and `init1` are independent, the post-`pollParams` joint mass of `(tau, rParams, s0', s1')`
factors as `keyGenHostWeight ... tau rParams s0' * keyGenVerifierWeight ... tau s1'`. -/
public theorem eval_keyGenPrefixComp_toNNReal_eq_mul (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched : List AttestRelayDir) (τ : List (Option Msg)) (rParams : Option AttestOutput)
    (s0' : S0) (s1' : S1) :
    ((keyGenPrefixComp P κ keyGenSched).eval (τ, rParams, s0', s1')).toNNReal =
      keyGenHostWeight P κ keyGenSched τ rParams s0' *
        keyGenVerifierWeight P κ keyGenSched τ s1' := by
  rw [eval_keyGenPrefixComp_eq_mul, ENNReal.toNNReal_mul]
  rfl

private noncomputable def forgeHostScore (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out pk hk : List Bool) (τ : List (Option Msg)) (s0' : S0) : ℝ≥0∞ :=
  ∑' s1', keyGenVerifierMass P κ keyGenSched τ s1' *
    (attestTailComp P κ attestSched verifySched eid prog inp out pk hk s0' s1').eval true

/-- Zero-query deterministic host-state reconstruction maximizing posterior verifier acceptance
score over the finite set of host states reachable in `keyGenPrefixComp`. -/
public noncomputable def optimalHostState (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) (τ : List (Option Msg)) (pk hk : List Bool) : S0 :=
  Classical.choose <|
    Set.exists_max_image
      ((fun x : List (Option Msg) × Option AttestOutput × S0 × S1 => x.2.2.1) ''
        (keyGenPrefixComp P κ keyGenSched).eval.support)
      (forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ)
      ((ProbComp.eval_support_finite (keyGenPrefixComp P κ keyGenSched)).image _)
      (((keyGenPrefixComp P κ keyGenSched).eval.support_nonempty).image _)

/-- Optimal statistical forgery/MITM environment instantiating `forgeAttestEnv` with
`optimalHostState`. -/
@[expose] public noncomputable def optForgeAttestEnv (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out
    (fun κ => optimalHostState P κ (keyGenSched κ) (attestSched κ) (verifySched κ)
      (eid κ) (prog κ) (inp κ) (out κ))

/-- **Zero-loss Bayes-optimal forgery lower bound:** deterministic host-state reconstruction
`optimalHostState` achieves forgery probability at least `P.acceptProb`. -/
public theorem acceptProb_le_forgeProb_optimalHostState (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) :
    P.acceptProb κ keyGenSched attestSched verifySched eid prog inp out ≤
      P.forgeProb κ keyGenSched attestSched verifySched eid prog inp out
        (optimalHostState P κ keyGenSched attestSched verifySched eid prog inp out) := by
  let f := optimalHostState P κ keyGenSched attestSched verifySched eid prog inp out
  have hmax : ∀ (τ : List (Option Msg)) (pk hk : List Bool) (s0' : S0),
      s0' ∈ (fun x : List (Option Msg) × Option AttestOutput × S0 × S1 => x.2.2.1) ''
          (keyGenPrefixComp P κ keyGenSched).eval.support →
        forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ s0' ≤
          forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ
            (f τ pk hk) := fun τ pk hk =>
    (Classical.choose_spec <|
      Set.exists_max_image
        ((fun x : List (Option Msg) × Option AttestOutput × S0 × S1 => x.2.2.1) ''
          (keyGenPrefixComp P κ keyGenSched).eval.support)
        (forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ)
        ((ProbComp.eval_support_finite (keyGenPrefixComp P κ keyGenSched)).image _)
        (((keyGenPrefixComp P κ keyGenSched).eval.support_nonempty).image _)).2
  have henn :
      P.acceptGame κ keyGenSched attestSched verifySched eid prog inp out true ≤
        P.forgeGame κ keyGenSched attestSched verifySched eid prog inp out f true := by
    simp only [PlainAttestProtocol.acceptGame, PlainAttestProtocol.forgeGame, ProbComp.eval_bind,
      PMF.bind_apply, tsum_prod']
    refine tsum_le_tsum fun τ => tsum_le_tsum fun rParams => ?_
    rcases rParams with _ | o
    · exact le_rfl
    · cases o with
      | params pk hk =>
        refine tsum_le_tsum fun s0' => ?_
        simp_rw [eval_keyGenPrefixComp_eq_mul, mul_assoc, ENNReal.tsum_mul_left]
        change keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' *
            forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ s0' ≤
          keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' *
            forgeHostScore P κ keyGenSched attestSched verifySched eid prog inp out pk hk τ
              (f τ pk hk)
        by_cases hW0 : keyGenHostMass P κ keyGenSched τ (some (.params pk hk)) s0' = 0
        · simp [hW0]
        · by_cases hW1 : ∃ s1', keyGenVerifierMass P κ keyGenSched τ s1' ≠ 0
          · obtain ⟨s1', hs1'⟩ := hW1
            have hmem : (τ, some (.params pk hk), s0', s1') ∈
                (keyGenPrefixComp P κ keyGenSched).eval.support := by
              rw [PMF.mem_support_iff, eval_keyGenPrefixComp_eq_mul]
              exact mul_ne_zero hW0 hs1'
            exact mul_le_mul_right (hmax τ pk hk s0' ⟨_, hmem, rfl⟩) _
          · push Not at hW1
            simp [forgeHostScore, hW1]
      | _ => exact le_rfl
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) henn

end TranscriptFactor

end Cslib.Crypto.Protocols.UC.Attestation
