/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Real-World Equivalence for Plain-Model UC aPAKE (`C = {1}` vs. `C = empty`)

Proves exact output-distribution equality between running `corruptClientEnv` at `C = {1}` and
running `honestServerDictEnv` at `C = empty` against any plain-model two-party aPAKE protocol
`P : PlainAPAKEProtocol` with `dummyAdversary`.

All definitions and results are original library infrastructure (no external theorem claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.eval_exec_real_corruptClientEnvFixed`,
  `Cslib.Crypto.Protocols.UC.APAKE.eval_exec_real_corruptClientEnv`: exact real-world equality
  between `corruptClientEnv` (`C = {1}`) and `honestServerDictEnv` (`C = empty`).
-/

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE

/-- Typed state wrapper for `corruptRouter C (P.toProtocol k C)` avoiding `def`-transparency
mismatches in `Machine.runFrom` rewrites. -/
private def plainSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : P.ServerState) (sC : P.ClientState) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  { server := sS, client := sC }

private theorem close_plain_inl_zero {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : APAKEInput) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      ((corruptRouter C (P.toProtocol κ C)).runFrom (queryParty 0 x) (plainSt P κ C sS sC)) =
    (fun r => (r.1, plainSt P κ C r.2 sC)) <$> (P.serverInput κ x).run sS := by
  rw [queryParty, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h0]
  change Machine.closeProgram (do
      let res ← ProbOracleComp.sample ((P.serverInput κ x).run sS)
      pure (res.1, plainSt P κ C res.2 sC)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_eq_bind_pure_comp, Function.comp_def]

private theorem close_plain_inl_one {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : APAKEInput) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      ((corruptRouter C (P.toProtocol κ C)).runFrom (queryParty 1 x) (plainSt P κ C sS sC)) =
    (fun r => (r.1, plainSt P κ C sS r.2)) <$> (P.clientInput κ x).run sC := by
  rw [queryParty, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h1]
  change Machine.closeProgram (do
      let res ← ProbOracleComp.sample ((P.clientInput κ x).run sC)
      pure (res.1, plainSt P κ C sS res.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_eq_bind_pure_comp, Function.comp_def]

private theorem close_plain_net_server {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (q0 : NetQ0) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      ((corruptRouter C (P.toProtocol κ C)).runFrom (queryAdv (.inr (.inl q0)))
        (plainSt P κ C sS sC)) =
    (fun r => ((.inr (.inl r.1) : PlainAPAKERoutedR Key NetR0 NetR1),
      plainSt P κ C r.2 sC)) <$> (P.serverNet κ q0).run sS := by
  rw [queryAdv, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  change Machine.closeProgram (do
      let a ← (do
        let res ← ProbOracleComp.sample ((P.serverNet κ q0).run sS)
        pure ((.inl res.1 : NetR0 ⊕ NetR1), plainSt P κ C res.2 sC))
      pure ((.inr a.1 : PlainAPAKERoutedR Key NetR0 NetR1), a.2)) = _
  simp only [bind_assoc, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure, map_eq_bind_pure_comp, Function.comp_def]

private theorem close_plain_net_client {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (q1 : NetQ1) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      ((corruptRouter C (P.toProtocol κ C)).runFrom (queryAdv (.inr (.inr q1)))
        (plainSt P κ C sS sC)) =
    (fun r => ((.inr (.inr r.1) : PlainAPAKERoutedR Key NetR0 NetR1),
      plainSt P κ C sS r.2)) <$> (P.clientNet κ q1).run sC := by
  rw [queryAdv, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  change Machine.closeProgram (do
      let a ← (do
        let res ← ProbOracleComp.sample ((P.clientNet κ q1).run sC)
        pure ((.inr res.1 : NetR0 ⊕ NetR1), plainSt P κ C sS res.2))
      pure ((.inr a.1 : PlainAPAKERoutedR Key NetR0 NetR1), a.2)) = _
  simp only [bind_assoc, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure, map_eq_bind_pure_comp, Function.comp_def]

private theorem closeEval_sched_localClient_eq_real {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ)
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sS : P.ServerState) (sC sCu : P.ClientState)
    (k : P.ServerState → ProbComp Bool) :
    (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) (P.toProtocol κ {1})).runFrom
          (runSchedWithLocalClient P κ prog sC) (plainSt P κ {1} sS sCu)) >>=
      fun x => k x.2.server).eval =
    (Machine.closeProgram
        ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
          (runSchedOnAdv (Key := Key) prog) (plainSt P κ ∅ sS sC)) >>=
      fun x => k x.2.server).eval := by
  induction prog using OracleComp.induction generalizing sS sC sCu with
  | pure a =>
    simp only [runSchedWithLocalClient, runSchedOnAdv, OracleComp.interpret_pure, StateT.run_pure,
      Machine.runFrom_pure, Machine.closeProgram_pure, pure_bind]
    rfl
  | query_bind u cont ih =>
    rcases u with m | q
    · simp only [runSchedWithLocalClient, runSchedOnAdv, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left, bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample,
        pure_bind, ProbComp.eval_bind]
      exact congrArg ((ProbComp.unifFin m).eval.bind) (funext fun r => by
        simpa only [runSchedWithLocalClient, runSchedOnAdv, ProbComp.eval_bind] using
          ih r sS sC sCu)
    · rcases q with q0 | q1
      · simp only [runSchedWithLocalClient, runSchedOnAdv, PFunctor.FreeM.bind_eq_bind,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, StateT.run_lift, Machine.runFrom_bind, bind_map_left, bind_assoc,
          Machine.closeProgram_bind, pure_bind, close_plain_net_server P κ {1} q0 sS sCu,
          close_plain_net_server P κ ∅ q0 sS sC, ProbComp.eval_bind, extractServerNetR]
        exact congrArg (((P.serverNet κ q0).run sS).eval.bind) (funext fun res => by
          simpa only [runSchedWithLocalClient, runSchedOnAdv, ProbComp.eval_bind] using
            ih (some res.1) res.2 sC sCu)
      · simp only [runSchedWithLocalClient, runSchedOnAdv, PFunctor.FreeM.bind_eq_bind,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind]
        dsimp only [StateT.run]
        simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc,
          Machine.closeProgram_bind, Machine.closeProgram_sample, pure_bind,
          close_plain_net_client P κ ∅ q1 sS sC, ProbComp.eval_bind, extractClientNetR]
        exact congrArg (((P.clientNet κ q1).run sC).eval.bind) (funext fun res => by
          simpa only [runSchedWithLocalClient, runSchedOnAdv, ProbComp.eval_bind, StateT.run] using
            ih (some res.1) sS res.2 sCu)

private theorem close_plain_poll_eval {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (sid : PAKESessionId)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (st : (corruptRouter C (P.toProtocol κ C)).State) :
    (Machine.closeProgram
        ((corruptRouter C (P.toProtocol κ C)).runFrom (queryParty 0 (.poll sid)) st)).eval.bind
      (fun a => PMF.map Prod.fst (pure (isKeyOutput a.1, a.2) : ProbComp _).eval) =
    PMF.map (fun p => isKeyOutput p.1) ((P.serverInput κ (.poll sid)).run st.server).eval := by
  rcases st with ⟨sS, sC⟩
  change (Machine.closeProgram
      ((corruptRouter C (P.toProtocol κ C)).runFrom (queryParty 0 (.poll sid))
        (plainSt P κ C sS sC))).eval.bind
    (fun a => PMF.map Prod.fst (pure (isKeyOutput a.1, a.2) : ProbComp _).eval) = _
  rw [close_plain_inl_zero P κ h0]
  simp only [ProbComp.eval_map, PMF.bind_map, ProbComp.eval_pure, PMF.pure_map,
    Function.comp_def, plainSt]
  rfl

/-- Exact fixed-password real-world equality between `corruptClientEnvFixed` (`C = {1}`) and
`honestServerEnv` (`C = empty`). -/
public theorem eval_exec_real_corruptClientEnvFixed {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) (κ : ℕ) (z z' : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnvFixed P sched uid sid pw) κ z).eval =
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
      (honestServerEnv sched uid sid pw) κ z').eval := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h00 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 0
  have h10 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  have hinit : ∀ C : Finset (Fin 2),
      (corruptRouter C (P.toProtocol κ C)).init =
      (P.initServer κ >>= fun sS => P.initClient κ >>= fun sC => pure (plainSt P κ C sS sC)) :=
    fun _ => rfl
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.run, Machine.link, Machine.run,
    Machine.link, hinit {1}, hinit ∅]
  simp only [corruptClientEnvFixed, honestServerEnv, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.runFrom_pure, bind_map_left, map_bind, bind_assoc, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, Machine.closeProgram_pure, pure_bind,
    ProbComp.eval_bind]
  refine congrArg ((P.initServer κ).eval.bind) (funext fun sS0 => ?_)
  simp only [close_plain_inl_zero P κ h01, close_plain_inl_zero P κ h00,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (((P.serverInput κ (.storePwdFile uid pw)).run sS0).eval.bind)
    (funext fun r1 => ?_)
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (((P.serverInput κ (.serverSession sid uid)).run r1.2).eval.bind)
    (funext fun r2 => ?_)
  refine (PMF.bind_congr_on_support _ _ (fun _ => _) fun sCu _ => ?_).trans (PMF.bind_const _ _)
  refine congrArg ((P.initClient κ).eval.bind) (funext fun sC0 => ?_)
  simp only [close_plain_inl_one P κ h10, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg (((P.clientInput κ (.clientSession sid uid pw)).run sC0).eval.bind)
    (funext fun r3 => ?_)
  have hsched := closeEval_sched_localClient_eq_real P κ (sched κ) r2.2 r3.2 sCu
    (fun sS => (fun p => isKeyOutput p.1) <$> (P.serverInput κ (.poll sid)).run sS)
  simp only [close_plain_poll_eval P κ sid h01, close_plain_poll_eval P κ sid h00]
  simpa only [ProbComp.eval_bind, ProbComp.eval_map] using hsched

/-- Exact dictionary-averaged real-world equality between `corruptClientEnv` (`C = {1}`) and
`honestServerDictEnv` (`C = empty`). -/
public theorem eval_exec_real_corruptClientEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    (κ : ℕ) (z z' : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv P sched uid sid pwd) κ z).eval =
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
      (honestServerDictEnv sched uid sid pwd) κ z').eval := by
  dsimp only [exec, corruptClientEnv, honestServerDictEnv]
  rw [Machine.eval_run_sample_bind, Machine.eval_run_sample_bind]
  exact congrArg _ (funext fun idx =>
    eval_exec_real_corruptClientEnvFixed P sched uid sid (pwd idx) κ z z')

end Cslib.Crypto.Protocols.UC.APAKE
