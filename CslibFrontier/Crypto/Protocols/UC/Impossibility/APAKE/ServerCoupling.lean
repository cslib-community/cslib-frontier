/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.CouplingCore
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# `C = {1}` Spy-Machine Coupling for Plain-Model UC aPAKE

Proves Link 2 of the plain-model UC impossibility proof for `fapake`: for every plain-model
two-party aPAKE protocol `P`, interactive schedule `sched`, corrupted-client simulator `S1`
(`C = {1}`), and static corruption set `C0` with `1 notin C0` (including `C0 = {0}` and
`C0 = empty`), the ideal success probability of `corruptClientEnv` against `(fapake, S1)` at
`C = {1}` is at most the real success probability of `corruptServerEnv S1` against
`(P.toProtocol, dummyAdversary)` at `C0`.

All definitions and results are original library infrastructure (no external theorem claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.succProbability_ideal_corruptClientEnv_le_real_corruptServerEnv`:
  spy-machine coupling from ideal `C = {1}` to real `C0` (`1 notin C0`).
-/

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE

private def spySimSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (sS₁ : (S₁ κ {1}).State) (sSpy : FapakeSpyState Key) :
    (spySim S₁ uid sid κ).State :=
  (sS₁, sSpy)

private def serverInitState (Key : Type) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (pw : List Bool) : APAKEState Key :=
  { secParam := κ
    serverCorrupt := false
    clientCorrupt := true
    files := [(uid, { password := pw, compromised := false })]
    pendingRegs := []
    sessions := [({ party := 0, sid := sid }, { uid := uid, password := none })] }

private def ServerTrap {Key : Type} (sid : PAKESessionId) (sF : APAKEState Key) : Prop :=
  sF.clientCorrupt = true ∧
  ∃ rec, sF.getRecord 0 sid = some rec ∧
    (rec.outcome = some .abort ∨ (rec.status = .interrupted ∧ rec.outcome = none))

private theorem runSchedWithLocalClient_query_inl {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (q0 : NetQ0)
    (cont : Option NetR0 → ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sC : P.ClientState) :
    runSchedWithLocalClient P κ
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl q0))) cont) sC =
    (extractServerNetR <$> queryAdv (.inr (.inl q0))) >>= fun r =>
      runSchedWithLocalClient P κ (cont r) sC := by
  simp only [runSchedWithLocalClient, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
    bind_assoc, pure_bind]

private theorem runSchedWithSpySim_query_inl {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (q0 : NetQ0)
    (cont : Option NetR0 → ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (st : (spySim S₁ uid sid κ).State) :
    runSchedWithSpySim S₁ uid sid κ
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl q0))) cont) st =
    ProbOracleComp.sample (Machine.closeProgram
        (((spySim S₁ uid sid κ).handle (.inr (.inl q0))).run st)) >>= fun res =>
      runSchedWithSpySim S₁ uid sid κ (cont (extractServerNetR res.1)) res.2 := by
  simp only [runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
  dsimp only [StateT.run]
  simp only [bind_assoc, pure_bind]

private theorem serverTrap_setRecord_ne {Key : Type} {sid s' : PAKESessionId} {p : Fin 2}
    {sF : APAKEState Key} (hT : ServerTrap sid sF) (he : ¬ ((0 : Fin 2) = p ∧ sid = s'))
    (r' : APAKESessionRecord Key) : ServerTrap sid (sF.setRecord p s' r') :=
  ⟨hT.1, let ⟨rec, hrec, hst⟩ := hT.2
    ⟨rec, by simp [APAKEState.getRecord_setRecord, he, hrec], hst⟩⟩

private theorem serverTrap_onBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (sid : PAKESessionId) (bq : APAKEBackQ Key)
    {sF : APAKEState Key} (hT : ServerTrap sid sF) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey bq sF keyDom).eval.support) :
    ServerTrap sid res.2 := by
  have hkeep : ServerTrap sid sF := hT
  rcases hT with ⟨hcc, rec, hrec, hst⟩
  cases bq with
  | listFiles | listPendingRegs | listSessions | readFile _ | readPendingReg _
  | readSession _ _ | offlineTestPwd _ _ =>
    supp_cases hres [fapakeOnBackdoor]
    exact hkeep
  | deliverRegister u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getPendingReg u with
    | none => exact hkeep
    | some reg =>
      dsimp only; split_ifs
      · exact hkeep
      · cases (sF.setPendingReg u { reg with delivered := true }).getFile u <;> exact hkeep
  | stealPwdFile u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.serverCorrupt <;> [exact hkeep; cases sF.getFile u <;> exact hkeep]
  | impersonate s' u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getFile u <;> cases sF.getRecord 1 s' <;> try exact hkeep
    dsimp only; split_ifs <;>
      first | exact hkeep | exact serverTrap_setRecord_ne hkeep (fun h => by cases h.1) _
  | testPwd s' p _ =>
    supp_cases hres [fapakeOnBackdoor]
    by_cases he : (0 : Fin 2) = p ∧ sid = s'
    · rcases he with ⟨rfl, rfl⟩
      have hg : (rec.status == .fresh && rec.outcome.isNone && !sF.hasPartnerKey 0 sid) = false :=
        by rcases hst with h | ⟨h, _⟩ <;> simp [h]
      simpa only [hrec, hg, Bool.false_eq_true, ↓reduceIte] using hkeep
    · cases sF.getRecord p s' <;> try exact hkeep
      dsimp only; split_ifs <;> try exact hkeep
      cases sF.sessionPassword p _ <;> [exact hkeep; exact serverTrap_setRecord_ne hkeep he _]
  | abort s' p =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getRecord p s' with
    | none => exact hkeep
    | some r' =>
      dsimp only; split_ifs <;> try exact hkeep
      by_cases he : (0 : Fin 2) = p ∧ sid = s'
      · rcases he with ⟨rfl, rfl⟩
        exact ⟨hcc, { r' with outcome := some .abort }, by simp, Or.inl rfl⟩
      · exact serverTrap_setRecord_ne hkeep he _
  | newKey s' p chosen? =>
    by_cases he : (0 : Fin 2) = p ∧ sid = s'
    · rcases he with ⟨rfl, rfl⟩
      rcases hst with ho | ⟨hs, ho⟩
      · supp_cases hres [fapakeOnBackdoor, hrec, ho, Option.isSome_some]
        exact hkeep
      · supp_cases hres [fapakeOnBackdoor, hrec, hs, ho, Option.isSome_none, Bool.false_eq_true]
        exact ⟨hcc, { rec with outcome := some .abort }, by simp [hs], Or.inl rfl⟩
    · rcases mem_support_fapakeOnBackdoor_newKey sampleKey s' p chosen? sF hres with
        ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact hkeep
      · exact hkeep
      · exact serverTrap_setRecord_ne hkeep he _

private theorem serverSpyStepSpec (Key : Type) (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) (pw : List Bool) :
    SpyStepSpec ({1} : Finset (Fin 2)) 0 sid pw
      (fun sF sSpy => sF = serverInitState Key uid sid κ pw ∧ sSpy = fapakeSpyInit Key uid sid κ)
      (ServerTrap sid) where
  isCorrupt := by
    rintro _ _ ⟨rfl, _⟩ i hi
    simp [Finset.mem_singleton.mp hi, APAKEState.isCorrupt, serverInitState]
  pendingNil := by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  filesCompat := by
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, fun _ => ?_, fun _ => Or.inl rfl, fun _ _ hf => ?_, fun _ => Or.inr rfl⟩
    · simp only [serverInitState, fapakeSpyInit, APAKEState.getFile, List.lookup]; split <;> rfl
    · simp only [serverInitState, APAKEState.getFile, List.lookup] at hf
      split at hf <;> [exact (congrArg APAKEFileRecord.compromised (Option.some.inj hf)).symm;
        cases hf]
  sessionsEq := by
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, PAKEStatus.noConfusion,
      by simp [serverInitState, APAKEState.sessionPassword, APAKEState.getFile], fun _ => rfl,
      fun _ => Or.inl ⟨rfl, { uid := uid, password := none, status := .interrupted },
        by simp [serverInitState], Or.inr ⟨rfl, rfl⟩⟩,
      Or.inl ⟨rfl, { uid := uid, password := none, outcome := some .abort },
        by simp [serverInitState], Or.inl rfl⟩⟩

private theorem serverTrap_sched_zero {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (sid : PAKESessionId) (κ : ℕ)
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sS₁ : (S₁ κ {1}).State) {sF : APAKEState Key} (sC : P.ClientState)
    (hT : ServerTrap sid sF) :
    (Machine.closeProgram
        ((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).runFrom
          (runSchedWithLocalClient P κ prog sC)
          (fapakeESt sampleKey keyDom S₁ κ {1} sS₁ sF)) >>=
      fun x => pure (isKeyOutput (fapakeOnInput 0 (.poll sid) x.2.2).1)).eval true = 0 := by
  have hnoP := queriesSatisfy_noParty_of_isCostBounded
    (isCostBounded_runSchedWithLocalClient_steps (Key := Key) (cP := 1) (cA := 0) P κ
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => Nat.mul_zero _) prog) sC)
  rw [ProbComp.eval_bind, PMF.bind_apply]
  refine PMF.tsum_mul_eq_const_of_support _ fun ⟨_, st₁⟩ hmem => ?_
  have hT₁ := execMachine_ideal_invariant_of_mem_support_runFrom (fapake sampleKey keyDom) S₁ κ {1}
    (Sum.elim (fun _ => False) (fun _ => True)) (ServerTrap sid) (fun _ _ _ h => h.elim)
    (fun i _ _ hi hTs _ hr =>
      (fapakeOnInput_snd_eq_of_isCorrupt sampleKey keyDom
        (by simp [Finset.mem_singleton.mp hi, APAKEState.isCorrupt, hTs.1]) hr).symm ▸ hTs)
    (fun bq _ hTs _ hr => serverTrap_onBackdoor sampleKey keyDom sid bq hTs hr) _ hnoP hT hmem
  rcases hT₁ with ⟨_, rec, hrec, ho | ⟨_, ho⟩⟩ <;> cases hsc : st₁.2.serverCorrupt <;>
    simp [fapakeOnInput, APAKEState.isCorrupt, hsc, hrec, ho, isKeyOutput]

private theorem spyGuess_sched_one {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) {C₀ : Finset (Fin 2)}
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sS₁ : (S₁ κ {1}).State) (sSpy : FapakeSpyState Key) (sC : P.ClientState) (sSu : P.ServerState)
    (hG : sSpy.firstGuess = some pw) :
    (Machine.closeProgram
        ((corruptRouter C₀ (P.toProtocol κ C₀)).runFrom
          (runSchedWithSpySim S₁ uid sid κ prog (spySimSt S₁ uid sid κ sS₁ sSpy))
          (plainSt P κ C₀ sSu sC)) >>=
      fun ⟨⟨_, stSpy⟩, _⟩ => pure (decide (spySimFirstGuess stSpy = some pw))).eval true = 1 := by
  induction prog using OracleComp.induction generalizing sS₁ sSpy sC sSu with
  | pure a =>
    uc_norm [runSchedWithSpySim, OracleComp.interpret_pure, spySimFirstGuess, spySimSt, hG]; simp
  | query_bind u cont ih =>
    rcases u with m | (q0 | q1)
    · uc_norm [runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler]
      exact PMF.bind_apply_of_forall _ fun r => by simpa only [runSchedWithSpySim,
        ProbComp.eval_bind, ProbComp.eval_pure] using ih r sS₁ sSpy sC sSu hG
    · rw [runSchedWithSpySim_query_inl]; uc_norm; rw [PMF.bind_apply]
      exact PMF.tsum_mul_eq_const_of_support _ fun ⟨r, sS₁', sSpy'⟩ hmem => by
        simpa only [ProbComp.eval_bind, ProbComp.eval_pure, spySimSt] using
          ih (extractServerNetR r) sS₁' sSpy' sC sSu
            (compSpy_handle_mem_support_preserves_firstGuess S₁ {1} 0 sid
              (fapakeSpyInit Key uid sid κ) κ pw (.inr (.inl q0)) (sS₁, sSpy) hG hmem)
    · uc_norm [runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, close_plain_net_client P κ C₀ q1 sSu sC,
        extractClientNetR]
      exact PMF.bind_apply_of_forall _ fun res => by simpa only [runSchedWithSpySim,
        ProbComp.eval_bind, ProbComp.eval_pure] using ih (some res.1) sS₁ sSpy res.2 sSu hG

private theorem serverSpy_sched_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) {C₀ : Finset (Fin 2)}
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (sS₁ : (S₁ κ {1}).State) (sC : P.ClientState) (sSu : P.ServerState) :
    (Machine.closeProgram
        ((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).runFrom
          (runSchedWithLocalClient P κ prog sC)
          (fapakeESt sampleKey keyDom S₁ κ {1} sS₁ (serverInitState Key uid sid κ pw))) >>=
      fun x => pure (isKeyOutput (fapakeOnInput 0 (.poll sid) x.2.2).1)).eval true ≤
    (Machine.closeProgram
        ((corruptRouter C₀ (P.toProtocol κ C₀)).runFrom
          (runSchedWithSpySim S₁ uid sid κ prog
            (spySimSt S₁ uid sid κ sS₁ (fapakeSpyInit Key uid sid κ)))
          (plainSt P κ C₀ sSu sC)) >>=
      fun ⟨⟨_, stSpy⟩, _⟩ =>
        pure (decide (spySimFirstGuess stSpy = some pw))).eval true := by
  induction prog using OracleComp.induction generalizing sS₁ sC sSu with
  | pure a =>
    uc_norm [runSchedWithLocalClient, runSchedWithSpySim, OracleComp.interpret_pure, fapakeESt,
      serverInitState, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord, isKeyOutput]
    simp
  | query_bind u cont ih =>
    rcases u with m | (q0 | q1)
    · uc_norm [runSchedWithLocalClient, runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
      exact PMF.bind_apply_mono_on_support _ _ fun r _ => by simpa only [runSchedWithLocalClient,
        runSchedWithSpySim, ProbComp.eval_bind, ProbComp.eval_pure] using ih r sS₁ sC sSu
    · rw [runSchedWithLocalClient_query_inl, runSchedWithSpySim_query_inl]
      simp only [Machine.runFrom_bind, queryAdv, Machine.runFrom_query, Machine.runFrom_sample,
        bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc]
      exact fapakeSpy_exec_handle_le sampleKey keyDom S₁ {1} 0 sid (fapakeSpyInit Key uid sid κ) κ
        pw _ (ServerTrap sid) (serverSpyStepSpec Key uid sid κ pw)
        (fun _ hT i hi => by simp [Finset.mem_singleton.mp hi, APAKEState.isCorrupt, hT.1])
        (fun bq _ hT _ hr => serverTrap_onBackdoor sampleKey keyDom sid bq hT hr)
        (.inr (.inl q0)) sS₁ _ _ ⟨rfl, rfl⟩ _ _
        (fun _ sS₁' _ hT' => serverTrap_sched_zero P sampleKey keyDom S₁ sid κ _ sS₁' sC hT')
        (fun _ sS₁' sSpy' hG' => spyGuess_sched_one P S₁ uid sid κ pw _ sS₁' sSpy' sC sSu hG')
        (fun r sS₁' _ _ hEq => by
          rcases hEq with ⟨rfl, rfl⟩; exact ih (extractServerNetR r) sS₁' sC sSu)
    · simp only [runSchedWithLocalClient, runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift]
      dsimp only [StateT.run]
      uc_norm [close_plain_net_client P κ C₀ q1 sSu sC, extractClientNetR]
      exact PMF.bind_apply_mono_on_support _ _ fun res _ => by
        simpa only [runSchedWithLocalClient, runSchedWithSpySim, ProbComp.eval_bind,
          ProbComp.eval_pure, StateT.run] using ih (some res.1) sS₁ res.2 sSu

private theorem fapake_server_poll_close {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (sid : PAKESessionId) (κ : ℕ)
    (st : (execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).State) :
    (Machine.closeProgram
        (((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).handle
          (.inl (0, .poll sid))).run st)).eval.bind
      (fun a => PMF.pure (isKeyOutput a.1)) =
    PMF.pure (isKeyOutput (fapakeOnInput 0 (.poll sid) st.2).1) := by
  obtain ⟨sS₁', sF, hst⟩ : ∃ sS₁' sF, st = fapakeESt sampleKey keyDom S₁ κ {1} sS₁' sF :=
    ⟨st.1, st.2, rfl⟩
  subst hst
  rw [close_execMachine_fapake_inl sampleKey keyDom S₁ κ
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) (.poll sid) sS₁' sF]
  simp [fapakeESt]

private theorem eval_ideal_corruptClientFixed_le_real_corruptServerFixed
    {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀) (κ : ℕ) (z₁ z₀ : List Bool) :
    (exec (fapake sampleKey keyDom).toProtocol S₁ {1}
      (corruptClientEnvFixed P sched uid sid pw) κ z₁).eval true ≤
    (exec P.toProtocol (dummyAdversary 2 _ _) C₀
      (corruptServerEnvFixed S₁ sched uid sid pw) κ z₀).eval true := by
  let sF₀ : APAKEState Key := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
  rw [exec_dummyAdversary, exec, Machine.run, Machine.link, Machine.run, Machine.link,
    show (execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).init = ((S₁ κ {1}).init >>=
      fun sS₁ => pure (fapakeESt sampleKey keyDom S₁ κ {1} sS₁ sF₀)) from pure_bind _ _,
    show (corruptRouter C₀ (P.toProtocol κ C₀)).init = (P.initServer κ >>= fun sS =>
      P.initClient κ >>= fun sC => pure (plainSt P κ C₀ sS sC)) from rfl]
  uc_norm [corruptClientEnvFixed, corruptServerEnvFixed, corruptServerBody,
    show (spySim S₁ uid sid κ).init = ((S₁ κ {1}).init >>= fun sS₁ =>
      pure (spySimSt S₁ uid sid κ sS₁ (fapakeSpyInit Key uid sid κ))) from pure_bind _ _]
  refine PMF.le_bind_apply_on_support _ fun sSu _ => ?_
  uc_norm [close_plain_inl_one P κ hC₀]
  conv_rhs => arg 1; arg 2; ext sC0; rw [PMF.bind_comm]
  conv_rhs => arg 1; rw [PMF.bind_comm]
  refine PMF.bind_apply_mono_on_support _ _ fun sS₁ _ => ?_
  uc_norm [close_execMachine_fapake_inl sampleKey keyDom S₁ κ
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), show (fapakeOnInput 0 (.serverSession sid
      uid) (fapakeOnInput 0 (.storePwdFile uid pw) sF₀).2).2 = serverInitState Key uid sid κ pw by
      simp [sF₀, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile, APAKEState.setFile,
        APAKEState.getRecord, APAKEState.setRecord, serverInitState, ForMathlib.List.upsertAssoc]]
  exact PMF.bind_apply_mono_on_support _ _ fun _ _ =>
    PMF.bind_apply_mono_on_support _ _ fun c _ => by
      simpa only [ProbComp.eval_bind, ProbComp.eval_pure,
        fapake_server_poll_close sampleKey keyDom S₁ sid κ] using
        serverSpy_sched_le P sampleKey keyDom S₁ uid sid κ pw (C₀ := C₀) (sched κ) sS₁ c.2 sSu

/-- **Spy-machine coupling (`Ideal(C = {1}) <= Real(C0)`):** for every plain-model protocol `P`,
schedule `sched`, simulator `S1`, and `C0` with `1 notin C0` (including `C0 = {0}` and
`C0 = empty`), the ideal success probability of `corruptClientEnv` against `(fapake, S1)` at
`C = {1}` is at most the real success probability of `corruptServerEnv S1` against
`(P.toProtocol, dummyAdversary)` at `C0`. -/
public theorem succProbability_ideal_corruptClientEnv_le_real_corruptServerEnv
    {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀) (κ : ℕ) (z₁ z₀ : List Bool) :
    Game.succProbability
      (exec (fapake sampleKey keyDom).toProtocol S₁ {1}
        (corruptClientEnv P sched uid sid pwd) κ z₁).eval ≤
    Game.succProbability
      (exec P.toProtocol (dummyAdversary 2 _ _) C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z₀).eval := by
  refine Game.succProbability_mono ?_
  dsimp only [exec, corruptClientEnv, corruptServerEnv]
  rw [Machine.eval_run_sample_bind, Machine.eval_run_sample_bind]
  exact PMF.bind_apply_mono_on_support _ _ fun idx _ =>
    eval_ideal_corruptClientFixed_le_real_corruptServerFixed P sampleKey keyDom S₁ sched uid sid
      (pwd idx) hC₀ κ z₁ z₀

end Cslib.Crypto.Protocols.UC.APAKE
