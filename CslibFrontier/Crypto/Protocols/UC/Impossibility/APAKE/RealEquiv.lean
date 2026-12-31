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
`P : PlainAPAKEProtocol` with `dummyAdversary`. Also exports the small typed-state and
uniform-dictionary `PMF` helper lemmas reused by `ServerCoupling.lean` and `ClientCoupling.lean`.

All definitions and results are original library infrastructure (no external theorem claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.eval_exec_real_corruptClientEnvFixed`,
  `Cslib.Crypto.Protocols.UC.APAKE.eval_exec_real_corruptClientEnv`: exact real-world equality
  between `corruptClientEnv` (`C = {1}`) and `honestServerDictEnv` (`C = empty`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open scoped ENNReal

namespace Internal

/-- Typed state wrapper for `corruptRouter C (P.toProtocol k C)` avoiding `def`-transparency
mismatches in `Machine.runFrom` rewrites. -/
@[expose] def plainSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : P.ServerState) (sC : P.ClientState) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  { server := sS, client := sC }

/-- Typed state wrapper for `corruptRouter C ((fapake sampleKey keyDom).toProtocol k C)`. -/
@[expose] def fapakeRSt {Key : Type} (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (sF : APAKEState Key) :
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).State :=
  sF

/-- Typed state wrapper for `execMachine (fapake sampleKey keyDom).toProtocol S k C`. -/
@[expose] def fapakeESt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : (S κ C).State) (sF : APAKEState Key) :
    (execMachine (fapake sampleKey keyDom).toProtocol S κ C).State :=
  (sS, sF)

/-- Pointwise monotonicity of `PMF.bind` in its second argument. -/
theorem pmf_bind_apply_le_of_forall {α β : Type} (p : PMF α) (f g : α → PMF β) (b : β)
    (h : ∀ a, f a b ≤ g a b) : p.bind f b ≤ p.bind g b := by
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun a => mul_le_mul_right (h a) (p a)

/-- If every continuation yields `true` with mass `1`, so does the bind. -/
theorem pmf_bind_apply_eq_one_of_forall {α : Type} (p : PMF α) (f : α → PMF Bool)
    (h : ∀ a, f a true = 1) : p.bind f true = 1 := by
  simp only [PMF.bind_apply, h, mul_one, PMF.tsum_coe]

/-- If every continuation yields `true` with mass `0`, so does the bind. -/
theorem pmf_bind_apply_eq_zero_of_forall {α : Type} (p : PMF α) (f : α → PMF Bool)
    (h : ∀ a, f a true = 0) : p.bind f true = 0 := by
  simp only [PMF.bind_apply, h, mul_zero, tsum_zero]

/-- Single party-`0` input step on `corruptRouter C (P.toProtocol k C)` when `0 notin C`. -/
theorem close_plain_inl_zero {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

/-- Single party-`1` input step on `corruptRouter C (P.toProtocol k C)` when `1 notin C`. -/
theorem close_plain_inl_one {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

/-- Corrupted-party routed input step on `corruptRouter C ((fapake sampleKey keyDom).toProtocol)`.
-/
theorem close_corruptRouter_fapake_inr_inl {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (sF : APAKEState Key) (hcor : i ∈ C → sF.isCorrupt i = true) :
    Machine.closeProgram
      (((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).handle
        (.inr (.inl (i, x)))).run (fapakeRSt sampleKey keyDom κ C sF)) =
    pure ((.inl none : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C sF) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    change Machine.closeProgram (do
      let a ← ProbOracleComp.sample (pure (fapakeOnInput i x sF))
      pure ((.inl a.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
        fapakeRSt sampleKey keyDom κ C a.2)) = _
    simp [fapakeOnInput, hcor hi]
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

/-- Backdoor query step on `corruptRouter C ((fapake sampleKey keyDom).toProtocol)`. -/
theorem close_corruptRouter_fapake_inr_inr {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (C : Finset (Fin 2)) (bq : APAKEBackQ Key)
    (sF : APAKEState Key) :
    Machine.closeProgram
      (((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).handle (.inr (.inr bq))).run
        (fapakeRSt sampleKey keyDom κ C sF)) =
    (fun p => ((.inr p.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C p.2)) <$> fapakeOnBackdoor sampleKey bq sF keyDom := by
  rw [corruptRouter_handle_inr_inr]
  change Machine.closeProgram (do
    let a ← ProbOracleComp.sample (fapakeOnBackdoor sampleKey bq sF keyDom)
    pure ((.inr a.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C a.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_eq_bind_pure_comp, Function.comp_def]

/-- Honest-party input step on `execMachine (fapake sampleKey keyDom).toProtocol S`. -/
theorem close_execMachine_fapake_inl {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : APAKEInput) (sS : (S κ C).State) (sF : APAKEState Key) :
    Machine.closeProgram
      ((execMachine (fapake sampleKey keyDom).toProtocol S κ C).runFrom (queryParty i x)
        (fapakeESt sampleKey keyDom S κ C sS sF)) =
    pure ((fapakeOnInput i x sF).1,
      fapakeESt sampleKey keyDom S κ C sS (fapakeOnInput i x sF).2) := by
  rw [queryParty, Machine.runFrom_query]
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
      (queryParty i x >>= fun o => pure (o, sS))
      (fapakeRSt sampleKey keyDom κ C sF)) = _
  rw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem _ _ hi]
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$> (do
    let a ← ProbOracleComp.sample (pure (fapakeOnInput i x sF))
    pure ((a.1, sS), fapakeRSt sampleKey keyDom κ C a.2))) = _
  simp only [Machine.closeProgram_map, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure, pure_bind, map_pure, Equiv.prodAssoc_apply]
  rfl

/-- Adversary-port step on `execMachine (fapake sampleKey keyDom).toProtocol S`. -/
theorem close_execMachine_fapake_inr {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (q : PlainAPAKERoutedQ NetQ0 NetQ1) (sS : (S κ C).State) (sF : APAKEState Key) :
    Machine.closeProgram
      (((execMachine (fapake sampleKey keyDom).toProtocol S κ C).handle (.inr q)).run
        (fapakeESt sampleKey keyDom S κ C sS sF)) =
    (fun ⟨⟨r, sS'⟩, sF'⟩ => (r, fapakeESt sampleKey keyDom S κ C sS' sF')) <$>
      Machine.closeProgram
        ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
          (liftNet (((S κ C).handle q).run sS)) (fapakeRSt sampleKey keyDom κ C sF)) := by
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
      (liftNet (((S κ C).handle q).run sS)) (fapakeRSt sampleKey keyDom κ C sF)) = _
  rw [Machine.closeProgram_map]; rfl

/-- Single server-network query step on `corruptRouter C (P.toProtocol k C)`. -/
theorem close_plain_net_server {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

/-- Single client-network query step on `corruptRouter C (P.toProtocol k C)`. -/
theorem close_plain_net_client {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

/-- Pulling an initial `unifFin n` draw outside `UC.exec`. -/
theorem eval_exec_unifFin_gen {NetQ NetR AdvQ AdvR Key : Type}
    (π : Protocol 2 APAKEInput (APAKEOutput Key) NetQ NetR)
    (A : ExecAdversary 2 APAKEInput (APAKEOutput Key) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin 2)) {n : ℕ}
    (E : Fin (n + 1) → Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec π A C (fun κ' z' => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => E i κ' z')
      κ z).eval =
    (ProbComp.unifFin n).eval.bind fun i => (exec π A C (E i) κ z).eval := by
  simp only [exec, Machine.run, Machine.link, Machine.runFrom_bind, Machine.runFrom_sample,
    bind_map_left, map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind]
  rw [PMF.bind_comm]

/-- Schedule-level real-world equivalence: running an interactive schedule with a local client at
`C = {1}` yields the same server-state output law as running it on the adversary port at
`C = empty`. -/
theorem closeEval_sched_localClient_eq_real {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

end Internal

open Internal

/-- Exact fixed-password real-world equality between `corruptClientEnvFixed` (`C = {1}`) and
`honestServerEnv` (`C = empty`). -/
theorem eval_exec_real_corruptClientEnvFixed {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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
  have hpoll : ∀ {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
      (st : (corruptRouter C (P.toProtocol κ C)).State),
      (Machine.closeProgram
          ((corruptRouter C (P.toProtocol κ C)).runFrom (queryParty 0 (.poll sid)) st)).eval.bind
        (fun a => PMF.map Prod.fst (pure (isKeyOutput a.1, a.2) : ProbComp _).eval) =
      PMF.map (fun p => isKeyOutput p.1) ((P.serverInput κ (.poll sid)).run st.server).eval := by
    intro C h0 st
    obtain ⟨sS, sC, hst⟩ : ∃ sS sC, st = plainSt P κ C sS sC := ⟨st.server, st.client, rfl⟩
    subst hst
    rw [close_plain_inl_zero P κ h0]
    simp only [ProbComp.eval_map, PMF.bind_map, ProbComp.eval_pure, PMF.pure_map,
      Function.comp_def, plainSt]
    rfl
  have hsched := closeEval_sched_localClient_eq_real P κ (sched κ) r2.2 r3.2 sCu
    (fun sS => (fun p => isKeyOutput p.1) <$> (P.serverInput κ (.poll sid)).run sS)
  simp only [hpoll h01, hpoll h00]
  simpa only [ProbComp.eval_bind, ProbComp.eval_map] using hsched

/-- Exact dictionary-averaged real-world equality between `corruptClientEnv` (`C = {1}`) and
`honestServerDictEnv` (`C = empty`). -/
theorem eval_exec_real_corruptClientEnv {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    (κ : ℕ) (z z' : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv P sched uid sid pwd) κ z).eval =
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
      (honestServerDictEnv sched uid sid pwd) κ z').eval := by
  change (exec P.toProtocol (dummyAdversary 2 _ _) {1}
      (fun κ' z'' => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
        corruptClientEnvFixed P sched uid sid (pwd i) κ' z'') κ z).eval =
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
      (fun κ' z'' => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
        honestServerEnv sched uid sid (pwd i) κ' z'') κ z').eval
  rw [eval_exec_unifFin_gen, eval_exec_unifFin_gen]
  exact congrArg _ (funext fun idx =>
    eval_exec_real_corruptClientEnvFixed P sched uid sid (pwd idx) κ z z')

end Cslib.Crypto.Protocols.UC.APAKE
