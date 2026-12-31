/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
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

private def plainSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : P.ServerState) (sC : P.ClientState) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  { server := sS, client := sC }

private def fapakeRSt {Key : Type} (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (sF : APAKEState Key) :
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).State :=
  sF

private def fapakeESt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : (S κ C).State) (sF : APAKEState Key) :
    (execMachine (fapake sampleKey keyDom).toProtocol S κ C).State :=
  (sS, sF)

private def spySt {Key : Type} (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (st : FapakeSpyState Key) : (fapakeSpyMachine Key uid sid κ).State :=
  st

private def spySimSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (sS₁ : (S₁ κ {1}).State) (sSpy : FapakeSpyState Key) :
    (spySim S₁ uid sid κ).State :=
  (sS₁, spySt uid sid κ sSpy)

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
    (rec.status = .interrupted ∨ rec.outcome = some .abort) ∧
    ∀ k, rec.outcome ≠ some (.key k)

private def runSchedWithSpySim {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
    (st : (spySim S₁ uid sid κ).State) :
    ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1))
      (PUnit × (spySim S₁ uid sid κ).State) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      fun q =>
        match q with
        | .inl q0 => fun st => do
          let res ← ProbOracleComp.sample
            (Machine.closeProgram (((spySim S₁ uid sid κ).handle (.inr (.inl q0))).run st))
          return (extractServerNetR res.1, res.2)
        | .inr q1 => StateT.lift (extractClientNetR <$> queryAdv (.inr (.inr q1))))
    prog).run st

private theorem runFrom_query_inr_bind {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) (q : ιE) (cont : E q → ProbOracleComp E α) (s : M.State) :
    M.runFrom (OracleComp.query (spec := probOracleSpec E) (Sum.inr q) >>= cont) s =
      (M.handle q).run s >>= fun y => M.runFrom (cont y.1) y.2 :=
  Machine.runFrom_call_bind M q cont s

private theorem liftNet_query_inr_bind {n : ℕ} {In Out Q R α : Type}
    (q : Q) (cont : R → ProbOracleComp (netSpec Q R) α) :
    liftNet (n := n) (In := In) (Out := Out)
      (OracleComp.query (spec := probOracleSpec (netSpec Q R)) (Sum.inr q) >>= cont) =
    ProbOracleComp.query (spec := execSpec n In Out Q R) (.inr q) >>= fun r =>
      liftNet (cont r) := by
  rw [liftNet, Machine.liftRightProgram_bind]
  rfl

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

private theorem close_corruptRouter_fapake_inr_inl {Key : Type} (sampleKey : ℕ → ProbComp Key)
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
    simp only [fapakeOnInput, hcor hi, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind,
      Machine.closeProgram_pure]
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

private theorem close_corruptRouter_fapake_inr_inr {Key : Type} (sampleKey : ℕ → ProbComp Key)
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

private theorem close_execMachine_fapake_inl {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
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

private theorem close_execMachine_fapake_inr {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (q : PlainAPAKERoutedQ NetQ0 NetQ1) (sS : (S κ C).State) (sF : APAKEState Key) :
    Machine.closeProgram
      (((execMachine (fapake sampleKey keyDom).toProtocol S κ C).handle (.inr q)).run
        (fapakeESt sampleKey keyDom S κ C sS sF)) =
    (fun ⟨⟨r, sS'⟩, sF'⟩ => (r, fapakeESt sampleKey keyDom S κ C sS' sF')) <$>
      Machine.closeProgram
        ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
          (liftNet (((S κ C).handle q).run sS)) (fapakeRSt sampleKey keyDom κ C sF)) :=
  Machine.closeProgram_map _ _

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

private theorem close_spySim_handle {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (q : PlainAPAKERoutedQ NetQ0 NetQ1) (sS₁ : (S₁ κ {1}).State) (sSpy : FapakeSpyState Key) :
    Machine.closeProgram (((spySim S₁ uid sid κ).handle q).run (spySimSt S₁ uid sid κ sS₁ sSpy)) =
    (fun ⟨⟨r, sS₁'⟩, sSpy'⟩ => (r, spySimSt S₁ uid sid κ sS₁' sSpy')) <$>
      Machine.closeProgram
        ((fapakeSpyMachine Key uid sid κ).runFrom (((S₁ κ {1}).handle q).run sS₁)
          (spySt uid sid κ sSpy)) :=
  Machine.closeProgram_map _ _

private theorem getRecord_serverInitState_ne {Key : Type} (uid : APAKEUserId)
    (sid s' : PAKESessionId) (κ : ℕ) (pw : List Bool) (p : Fin 2) (hne : ¬ (p = 0 ∧ s' = sid)) :
    (serverInitState Key uid sid κ pw).getRecord p s' = none := by
  simp only [serverInitState, APAKEState.getRecord, List.lookup]
  have hne' : ({ party := p, sid := s' } : PAKESessionKey) ≠ { party := 0, sid := sid } :=
    fun h => hne ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  simp [beq_false_of_ne hne']

private theorem getRecord_serverInitState_eq {Key : Type} (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) :
    (serverInitState Key uid sid κ pw).getRecord 0 sid = some { uid := uid, password := none } := by
  simp [serverInitState, APAKEState.getRecord]

private theorem fapakeSpyStep_preserves_firstGuess {Key : Type} (sid : PAKESessionId)
    (pw : List Bool) (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (st : FapakeSpyState Key)
    (h : st.firstGuess = some pw) : (fapakeSpyStep sid q st).2.firstGuess = some pw := by
  rcases q with _ | bq
  · exact h
  · cases bq with
    | testPwd s' p _ =>
      dsimp only [fapakeSpyStep]
      split_ifs
      · cases st.apake.getRecord 0 sid with
        | none => exact h
        | some _ =>
          dsimp only
          split_ifs <;> simp [h]
      · exact h
    | abort s' p | newKey s' p _ =>
      dsimp only [fapakeSpyStep]
      cases st.apake.getRecord p s' with
      | none => exact h
      | some _ =>
        dsimp only
        split_ifs <;> exact h
    | _ => exact h

private theorem runFrom_eval_const_of_inv {E_q : Type} {E : E_q → Type} {α : Type}
    (M : Machine OracleSpec.empty E) (P : M.State → Prop) (Q : E_q → Prop)
    (hstep : ∀ q s r s', Q q →
      (r, s') ∈ (Machine.closeProgram ((M.handle q).run s)).eval.support → P s → P s')
    (prog : ProbOracleComp E α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    (s : M.State) (hP : P s) (k : α × M.State → ProbComp Bool) (c : ENNReal)
    (hk : ∀ a s', P s' → (k (a, s')).eval true = c) :
    (Machine.closeProgram (M.runFrom prog s) >>= k).eval true = c := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    rw [Machine.runFrom_pure, Machine.closeProgram_pure, pure_bind]
    exact hk a s hP
  | query_bind u cont ih =>
    have ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rcases u with m | q
    · rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_coin_bind, Machine.closeProgram_bind,
        Machine.closeProgram_sample, bind_assoc, ProbComp.eval_bind]
      exact PMF.bind_apply_of_forall _ fun r => ih r (hcont r) s hP
    · rw [PFunctor.FreeM.bind_eq_bind, runFrom_query_inr_bind, Machine.closeProgram_bind,
        bind_assoc, ProbComp.eval_bind]
      refine le_antisymm
        (PMF.bind_apply_le_on_support _ fun ⟨r, s'⟩ hmem => ?_)
        (PMF.le_bind_apply_on_support _ fun ⟨r, s'⟩ hmem => ?_)
      · exact (ih r (hcont r) s' (hstep q s r s' hq hmem hP)).le
      · exact (ih r (hcont r) s' (hstep q s r s' hq hmem hP)).ge

private theorem fapakeSpyMachine_runFrom_preserves_firstGuess {Key α : Type}
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (st : FapakeSpyState Key) (h : st.firstGuess = some pw)
    (k : α × (fapakeSpyMachine Key uid sid κ).State → ProbComp Bool)
    (hk : ∀ a (st' : FapakeSpyState Key), st'.firstGuess = some pw →
      (k (a, spySt uid sid κ st')).eval true = 1) :
    (Machine.closeProgram
      ((fapakeSpyMachine Key uid sid κ).runFrom prog (spySt uid sid κ st)) >>= k).eval true =
      1 :=
  runFrom_eval_const_of_inv (fapakeSpyMachine Key uid sid κ)
    (fun st' => st'.firstGuess = some pw) (fun _ => True)
    (fun q st' r st'' _ hmem hG => by
      let s : FapakeSpyState Key := st'
      have hst : ((fapakeSpyMachine Key uid sid κ).handle q).run (spySt uid sid κ s) =
          pure ((fapakeSpyStep sid q s).1, spySt uid sid κ (fapakeSpyStep sid q s).2) := rfl
      change (r, st'') ∈ (Machine.closeProgram (((fapakeSpyMachine Key uid sid κ).handle q).run
          (spySt uid sid κ s))).eval.support at hmem
      rw [hst, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      have hst' : st'' = (fapakeSpyStep sid q s).2 := congrArg Prod.snd hmem
      exact hst' ▸ fapakeSpyStep_preserves_firstGuess sid pw q s hG)
    prog (OracleComp.QueriesSatisfy.of_forall (fun u => by cases u <;> trivial) prog)
    (spySt uid sid κ st) h k 1 hk

private theorem serverTrap_setRecord_ne {Key : Type} {sid s' : PAKESessionId} {p : Fin 2}
    {sF : APAKEState Key} (hT : ServerTrap sid sF) (he : ¬ ((0 : Fin 2) = p ∧ sid = s'))
    (r' : APAKESessionRecord Key) : ServerTrap sid (sF.setRecord p s' r') :=
  ⟨hT.1, let ⟨rec, hrec, hst, hnk⟩ := hT.2
    ⟨rec, by simp [APAKEState.getRecord_setRecord, he, hrec], hst, hnk⟩⟩

private theorem serverTrap_newKey {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (sid s' : PAKESessionId) (p : Fin 2) (chosen? : Option Key)
    {sF : APAKEState Key} (hT : ServerTrap sid sF) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.newKey s' p chosen?) sF keyDom).eval.support) :
    ServerTrap sid res.2 := by
  rcases hT with ⟨hcc, rec, hrec, hst, hnk⟩
  by_cases he : (0 : Fin 2) = p ∧ sid = s'
  · rcases he with ⟨rfl, rfl⟩
    supp_cases hres [fapakeOnBackdoor]
    simp only [hrec] at hres
    cases ho : rec.outcome with
    | some o =>
      simp only [ho, Option.isSome_some, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      exact hres ▸ ⟨hcc, rec, hrec, hst, hnk⟩
    | none =>
      rcases hst with hs | ho'
      · simp only [ho, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        rw [hres]
        exact ⟨hcc, { rec with status := .interrupted, outcome := some .abort }, by simp,
          Or.inl rfl, fun _ h => by cases h⟩
      · simp [ho] at ho'
  · supp_cases hres [fapakeOnBackdoor]
    cases hr' : sF.getRecord p s' <;> simp only [hr'] at hres
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      exact hres ▸ ⟨hcc, rec, hrec, hst, hnk⟩
    · split_ifs at hres
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        exact hres ▸ ⟨hcc, rec, hrec, hst, hnk⟩
      · split at hres
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          exact hres ▸ serverTrap_setRecord_ne ⟨hcc, rec, hrec, hst, hnk⟩ he _
        · supp_cases hres
          exact serverTrap_setRecord_ne ⟨hcc, rec, hrec, hst, hnk⟩ he _

private theorem serverTrap_testPwd {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (sid s' : PAKESessionId) (p : Fin 2) (pwG : List Bool)
    {sF : APAKEState Key} (hT : ServerTrap sid sF) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.testPwd s' p pwG) sF keyDom).eval.support) :
    ServerTrap sid res.2 := by
  have hkeep : ServerTrap sid sF := hT
  rcases hT with ⟨hcc, rec, hrec, hst, hnk⟩
  supp_cases hres [fapakeOnBackdoor]
  by_cases he : p = 0 ∧ s' = sid
  · rcases he with ⟨rfl, rfl⟩
    have hg : (rec.status == .fresh && rec.outcome.isNone && !sF.hasPartnerKey 0 s') = false := by
      rcases hst with h | h <;> simp [h]
    simp only [hrec, hg, Bool.false_eq_true, ↓reduceIte]
    exact hkeep
  · cases sF.getRecord p s' with
    | none => exact hkeep
    | some r' =>
      dsimp only
      split_ifs
      · cases sF.sessionPassword p r' with
        | none => exact hkeep
        | some _ =>
          exact serverTrap_setRecord_ne hkeep (fun ⟨a, b⟩ => he ⟨a.symm, b.symm⟩) _
      · exact hkeep

private theorem serverTrap_onBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (sid : PAKESessionId) (bq : APAKEBackQ Key)
    {sF : APAKEState Key} (hT : ServerTrap sid sF) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey bq sF keyDom).eval.support) :
    ServerTrap sid res.2 := by
  have hcc : sF.clientCorrupt = true := hT.1
  rcases hT with ⟨_, rec, hrec, hst, hnk⟩
  have hup : ∀ {f : APAKEState Key} (_ : f.clientCorrupt = true)
      (_ : f.getRecord 0 sid = some rec), ServerTrap sid f := fun hc hr => ⟨hc, rec, hr, hst, hnk⟩
  cases bq with
  | newKey s' p chosen? =>
    exact serverTrap_newKey sampleKey keyDom sid s' p chosen? ⟨hcc, rec, hrec, hst, hnk⟩ hres
  | testPwd s' p pwG =>
    exact serverTrap_testPwd sampleKey keyDom sid s' p pwG ⟨hcc, rec, hrec, hst, hnk⟩ hres
  | listFiles | listPendingRegs | listSessions | readFile _ | readPendingReg _
  | readSession _ _ | offlineTestPwd _ _ =>
    supp_cases hres [fapakeOnBackdoor]
    exact ⟨hcc, rec, hrec, hst, hnk⟩
  | deliverRegister u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getPendingReg u with
    | none => exact ⟨hcc, rec, hrec, hst, hnk⟩
    | some reg =>
      dsimp only
      split_ifs
      · exact ⟨hcc, rec, hrec, hst, hnk⟩
      · cases (sF.setPendingReg u { reg with delivered := true }).getFile u <;>
          exact hup hcc hrec
  | stealPwdFile u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.serverCorrupt
    · exact ⟨hcc, rec, hrec, hst, hnk⟩
    · cases sF.getFile u <;> exact hup hcc hrec
  | impersonate s' u =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getFile u with
    | none => exact ⟨hcc, rec, hrec, hst, hnk⟩
    | some _ =>
      cases sF.getRecord 1 s' with
      | none => exact ⟨hcc, rec, hrec, hst, hnk⟩
      | some _ =>
        dsimp only
        split_ifs <;>
          first
          | exact ⟨hcc, rec, hrec, hst, hnk⟩
          | exact serverTrap_setRecord_ne ⟨hcc, rec, hrec, hst, hnk⟩ (fun h => by cases h.1) _
  | abort s' p =>
    supp_cases hres [fapakeOnBackdoor]
    cases sF.getRecord p s' with
    | none => exact ⟨hcc, rec, hrec, hst, hnk⟩
    | some r' =>
      dsimp only
      split_ifs
      · by_cases he : (0 : Fin 2) = p ∧ sid = s'
        · rcases he with ⟨rfl, rfl⟩
          exact ⟨hcc, { r' with outcome := some .abort }, by simp, Or.inr rfl,
            fun _ h => by cases h⟩
        · exact serverTrap_setRecord_ne ⟨hcc, rec, hrec, hst, hnk⟩ he _
      · exact ⟨hcc, rec, hrec, hst, hnk⟩

private theorem serverTrap_routed_step {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (sid : PAKESessionId)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) {sF : APAKEState Key} (hT : ServerTrap sid sF)
    {res : RoutedNetR (APAKEOutput Key) APAKEBackR ×
      (corruptRouter ({1} : Finset (Fin 2)) ((fapake sampleKey keyDom).toProtocol κ {1})).State}
    (hres : res ∈ (Machine.closeProgram
      (((corruptRouter ({1} : Finset (Fin 2)) ((fapake sampleKey keyDom).toProtocol κ {1})).handle
        (.inr q)).run (fapakeRSt sampleKey keyDom κ {1} sF))).eval.support) :
    ServerTrap sid res.2 := by
  rcases q with ⟨i, x⟩ | bq
  · have hcor : i ∈ ({1} : Finset (Fin 2)) → sF.isCorrupt i = true := fun hi => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      simp [APAKEState.isCorrupt, hT.1]
    rw [close_corruptRouter_fapake_inr_inl sampleKey keyDom κ {1} i x sF hcor,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    exact (congrArg Prod.snd hres) ▸ hT
  · rw [close_corruptRouter_fapake_inr_inr, ProbComp.eval_map, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨⟨_, s'⟩, hmem, hmk⟩
    exact (congrArg Prod.snd hmk.symm) ▸ serverTrap_onBackdoor sampleKey keyDom sid bq hT hmem

private theorem serverTrap_runFrom_eq_zero {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (sid : PAKESessionId)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    {sF : APAKEState Key} (hT : ServerTrap sid sF)
    (k : α × (corruptRouter ({1} : Finset (Fin 2))
      ((fapake sampleKey keyDom).toProtocol κ {1})).State → ProbComp Bool)
    (hk : ∀ a (sF' : APAKEState Key), ServerTrap sid sF' →
      (k (a, fapakeRSt sampleKey keyDom κ {1} sF')).eval true = 0) :
    (Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fapake sampleKey keyDom).toProtocol κ {1})).runFrom
        (liftNet prog) (fapakeRSt sampleKey keyDom κ {1} sF)) >>= k).eval true = 0 :=
  runFrom_eval_const_of_inv
    (corruptRouter ({1} : Finset (Fin 2)) ((fapake sampleKey keyDom).toProtocol κ {1}))
    (ServerTrap sid) (fun u => match u with | .inl _ => False | .inr _ => True)
    (fun u sF' r sF'' hu hmem hT' => by
      rcases u with _ | q
      · exact False.elim hu
      · exact serverTrap_routed_step sampleKey keyDom κ sid q hT' hmem)
    (liftNet prog)
    (OracleComp.IsCostBounded.interpret (cost := fun _ => 0)
      (fun
        | .inl _ => OracleComp.QueriesSatisfy.query trivial
        | .inr _ => OracleComp.QueriesSatisfy.query trivial)
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog))
    (fapakeRSt sampleKey keyDom κ {1} sF) hT k 0 hk

private theorem serverTrap_isKey_false {Key : Type} (sid : PAKESessionId) {sF : APAKEState Key}
    (hT : ServerTrap sid sF) : isKeyOutput (fapakeOnInput 0 (.poll sid) sF).1 = false := by
  rcases hT with ⟨_, rec, hrec, _, hnk⟩
  cases hsc : sF.serverCorrupt with
  | true => simp [fapakeOnInput, APAKEState.isCorrupt, hsc, isKeyOutput]
  | false =>
    have hp : (fapakeOnInput 0 (.poll sid) sF).1 = rec.outcome := by
      simp [fapakeOnInput, APAKEState.isCorrupt, hsc, hrec]
    rw [hp]
    cases ho : rec.outcome with
    | none => rfl
    | some o => cases o with
      | abort => rfl
      | key k => exact absurd ho (hnk k)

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
  induction prog using OracleComp.induction generalizing sS₁ sF sC with
  | pure a =>
    rw [runSchedWithLocalClient, OracleComp.interpret_pure, StateT.run_pure,
      Machine.runFrom_pure, Machine.closeProgram_pure, pure_bind]
    simp [fapakeESt, serverTrap_isKey_false sid hT]
  | query_bind u cont ih =>
    rcases u with m | q
    · simp only [runSchedWithLocalClient, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc,
        Machine.closeProgram_bind, Machine.closeProgram_sample, pure_bind, ProbComp.eval_bind]
      exact PMF.bind_apply_of_forall _ fun r => by
        simpa only [runSchedWithLocalClient, ProbComp.eval_bind] using ih r sS₁ sC hT
    · rcases q with q0 | q1
      · rw [runSchedWithLocalClient_query_inl, Machine.runFrom_bind, Machine.runFrom_map,
          queryAdv, Machine.runFrom_query, bind_map_left, Machine.closeProgram_bind, bind_assoc,
          close_execMachine_fapake_inr, bind_map_left]
        exact serverTrap_runFrom_eq_zero sampleKey keyDom κ sid
          (((S₁ κ {1}).handle (.inr (.inl q0))).run sS₁) hT
          (fun x => Machine.closeProgram
              ((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).runFrom
                (runSchedWithLocalClient P κ (cont (extractServerNetR x.1.1)) sC)
                (fapakeESt sampleKey keyDom S₁ κ {1} x.1.2 x.2)) >>=
            fun y => pure (isKeyOutput (fapakeOnInput 0 (.poll sid) y.2.2).1))
          (fun ⟨r, sS₁'⟩ sF' hT' => ih (extractServerNetR r) sS₁' sC hT')
      · simp only [runSchedWithLocalClient, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
        dsimp only [StateT.run]
        simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc,
          Machine.closeProgram_bind, Machine.closeProgram_sample, pure_bind, ProbComp.eval_bind]
        exact PMF.bind_apply_of_forall _ fun res => by
          simpa only [runSchedWithLocalClient, ProbComp.eval_bind, StateT.run] using
            ih (some res.1) sS₁ res.2 hT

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
      fun ⟨⟨_, stSpy⟩, _⟩ => pure (decide (spySimFirstGuess stSpy = some pw))).eval true =
      1 := by
  induction prog using OracleComp.induction generalizing sS₁ sSpy sC sSu with
  | pure a =>
    rw [runSchedWithSpySim, OracleComp.interpret_pure, StateT.run_pure, Machine.runFrom_pure,
      Machine.closeProgram_pure, pure_bind]
    simp [spySimFirstGuess, spySimSt, spySt, hG]
  | query_bind u cont ih =>
    rcases u with m | q
    · simp only [runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc,
        Machine.closeProgram_bind, Machine.closeProgram_sample, pure_bind, ProbComp.eval_bind]
      exact PMF.bind_apply_of_forall _ fun r => by
        simpa only [runSchedWithSpySim, ProbComp.eval_bind] using ih r sS₁ sSpy sC sSu hG
    · rcases q with q0 | q1
      · rw [runSchedWithSpySim_query_inl, Machine.runFrom_bind, Machine.runFrom_sample,
          bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc,
          close_spySim_handle, bind_map_left]
        exact fapakeSpyMachine_runFrom_preserves_firstGuess uid sid κ pw
          (((S₁ κ {1}).handle (.inr (.inl q0))).run sS₁) sSpy hG
          (fun ⟨⟨r, sS₁'⟩, sSpy'⟩ => Machine.closeProgram
              ((corruptRouter C₀ (P.toProtocol κ C₀)).runFrom
                (runSchedWithSpySim S₁ uid sid κ (cont (extractServerNetR r))
                  (spySimSt S₁ uid sid κ sS₁' sSpy'))
                (plainSt P κ C₀ sSu sC)) >>=
            fun ⟨⟨_, stSpy⟩, _⟩ => pure (decide (spySimFirstGuess stSpy = some pw)))
          (fun ⟨r, sS₁'⟩ sSpy' hG' => ih (extractServerNetR r) sS₁' sSpy' sC sSu hG')
      · simp only [runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
          Machine.runFrom_bind, bind_map_left, bind_assoc, Machine.closeProgram_bind, pure_bind,
          close_plain_net_client P κ C₀ q1 sSu sC, ProbComp.eval_bind, extractClientNetR]
        exact PMF.bind_apply_of_forall _ fun res => by
          simpa only [runSchedWithSpySim, ProbComp.eval_bind] using
            ih (some res.1) sS₁ sSpy res.2 sSu hG

private theorem serverSpy_testPwd_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (uid : APAKEUserId) (sid s' : PAKESessionId) (p : Fin 2)
    (κ : ℕ) (pw pwG : List Bool)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key → ProbComp Bool)
    (hTrap : ∀ r sF', ServerTrap sid sF' → (k₁ (r, sF')).eval true = 0)
    (hGuess : ∀ r sSpy', sSpy'.firstGuess = some pw → (k₂ (r, sSpy')).eval true = 1)
    (hSync : ∀ r, (k₁ (r, serverInitState Key uid sid κ pw)).eval true ≤
      (k₂ (r, fapakeSpyInit Key uid sid κ)).eval true) :
    (fapakeOnBackdoor sampleKey (.testPwd s' p pwG) (serverInitState Key uid sid κ pw) keyDom >>=
      fun x => k₁ (.inr x.1, x.2)).eval true ≤
    (k₂ (fapakeSpyStep sid (.inr (.testPwd s' p pwG))
      (fapakeSpyInit Key uid sid κ))).eval true := by
  set sF₀ := serverInitState Key uid sid κ pw
  by_cases he : p = 0 ∧ s' = sid
  · rcases he with ⟨rfl, rfl⟩
    have hpk : sF₀.hasPartnerKey 0 s' = false := by
      simp [sF₀, serverInitState, APAKEState.hasPartnerKey, APAKEState.isCorrupt, partner]
    have hspw : sF₀.sessionPassword 0 { uid := uid, password := none } = some pw := by
      simp [APAKEState.sessionPassword, sF₀, serverInitState, APAKEState.getFile]
    simp only [fapakeOnBackdoor, sF₀, getRecord_serverInitState_eq, hpk, hspw, Option.isNone_none,
      beq_self_eq_true, Bool.and_self, Bool.not_false, ↓reduceIte, pure_bind]
    by_cases hpw : pwG = pw
    · subst hpw
      rw [hGuess _ _ (by simp [fapakeSpyStep, fapakeSpyInit, APAKEState.getRecord])]
      exact PMF.coe_le_one _ _
    · simp only [beq_false_of_ne hpw, Bool.false_eq_true, ↓reduceIte]
      rw [hTrap _ _ ⟨rfl, { uid := uid, password := none, status := .interrupted },
        by simp [serverInitState], Or.inl rfl, fun _ h => by cases h⟩]
      exact zero_le
  · have hnone : sF₀.getRecord p s' = none := getRecord_serverInitState_ne uid sid s' κ pw p he
    simpa only [fapakeOnBackdoor, fapakeSpyStep, hnone, he, ↓reduceIte, pure_bind] using hSync _

private theorem getRecord_serverInitState_and_spy_ne {Key : Type} (uid : APAKEUserId)
    (sid s' : PAKESessionId) (κ : ℕ) (pw : List Bool) (p : Fin 2) (he : ¬ (p = 0 ∧ s' = sid)) :
    (serverInitState Key uid sid κ pw).getRecord p s' = none ∧
      (fapakeSpyInit Key uid sid κ).apake.getRecord p s' = none :=
  have h := getRecord_serverInitState_ne (Key := Key) uid sid s' κ pw p he
  ⟨h, by simpa [serverInitState, fapakeSpyInit, APAKEState.getRecord] using h⟩

private theorem serverSpy_deliverAbort_le {Key : Type} (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) (pw : List Bool)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key → ProbComp Bool)
    (hTrap : ∀ r sF', ServerTrap sid sF' → (k₁ (r, sF')).eval true = 0)
    (r : RoutedNetR (APAKEOutput Key) APAKEBackR)
    (x : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key) :
    (k₁ (r, (serverInitState Key uid sid κ pw).setRecord 0 sid
      { uid := uid, password := none, outcome := some .abort })).eval true ≤
    (k₂ x).eval true := by
  rw [hTrap _ _ ⟨rfl, { uid := uid, password := none, outcome := some .abort },
    by simp [serverInitState], Or.inr rfl, fun _ h => by cases h⟩]
  exact zero_le

private theorem getFile_serverInitState_compromised {Key : Type} (uid u : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) (file : APAKEFileRecord)
    (hf : (serverInitState Key uid sid κ pw).getFile u = some file) :
    file.compromised = false := by
  by_cases hu : u = uid
  · subst hu
    simp only [serverInitState, APAKEState.getFile, List.lookup, beq_self_eq_true,
      Option.some.injEq] at hf
    rw [← hf]
  · simp [serverInitState, APAKEState.getFile, List.lookup, beq_false_of_ne hu] at hf

private theorem serverSpy_single_backdoor_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (bq : APAKEBackQ Key)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key → ProbComp Bool)
    (hTrap : ∀ r sF', ServerTrap sid sF' → (k₁ (r, sF')).eval true = 0)
    (hGuess : ∀ r sSpy', sSpy'.firstGuess = some pw → (k₂ (r, sSpy')).eval true = 1)
    (hSync : ∀ r, (k₁ (r, serverInitState Key uid sid κ pw)).eval true ≤
      (k₂ (r, fapakeSpyInit Key uid sid κ)).eval true) :
    (fapakeOnBackdoor sampleKey bq (serverInitState Key uid sid κ pw) keyDom >>=
      fun p => k₁ (.inr p.1, p.2)).eval true ≤
    (k₂ (fapakeSpyStep sid (.inr bq) (fapakeSpyInit Key uid sid κ))).eval true := by
  set sF₀ := serverInitState Key uid sid κ pw
  set sSpy₀ := fapakeSpyInit Key uid sid κ
  cases bq with
  | listFiles | listPendingRegs | listSessions =>
    simpa only [fapakeOnBackdoor, fapakeSpyStep, sF₀, sSpy₀, serverInitState, fapakeSpyInit,
      APAKEState.fileViews, APAKEState.pendingRegViews, APAKEState.sessionViews,
      APAKESessionRecord.toView, List.map, pure_bind] using hSync _
  | readFile u =>
    have hrf : (sF₀.getFile u).map APAKEFileRecord.compromised =
        (sSpy₀.apake.getFile u).map APAKEFileRecord.compromised := by
      simp only [sF₀, sSpy₀, serverInitState, fapakeSpyInit, APAKEState.getFile, List.lookup]
      split <;> rfl
    simpa only [fapakeOnBackdoor, fapakeSpyStep, pure_bind, hrf] using hSync _
  | readPendingReg _ | deliverRegister _ | stealPwdFile _ =>
    simpa only [fapakeOnBackdoor, fapakeSpyStep, sF₀, sSpy₀, serverInitState, fapakeSpyInit,
      APAKEState.getPendingReg, List.lookup, Bool.false_eq_true, ↓reduceIte, pure_bind] using
      hSync _
  | readSession s' p =>
    simpa only [fapakeOnBackdoor, fapakeSpyStep, pure_bind, sF₀, sSpy₀, serverInitState,
      fapakeSpyInit, APAKEState.getView, APAKEState.getRecord] using hSync _
  | offlineTestPwd u pwG =>
    simp only [fapakeOnBackdoor, fapakeSpyStep, pure_bind]
    cases hf : sF₀.getFile u with
    | none => exact hSync _
    | some file =>
      simp only [getFile_serverInitState_compromised uid u sid κ pw file hf, Bool.false_and]
      exact hSync _
  | impersonate s' u =>
    have h1 : sF₀.getRecord 1 s' = none :=
      getRecord_serverInitState_ne (Key := Key) uid sid s' κ pw 1 (fun h => by cases h.1)
    cases hf : sF₀.getFile u <;>
      simpa only [fapakeOnBackdoor, fapakeSpyStep, hf, h1, pure_bind] using hSync _
  | testPwd s' p pwG =>
    exact serverSpy_testPwd_le sampleKey keyDom uid sid s' p κ pw pwG k₁ k₂ hTrap hGuess hSync
  | abort s' p =>
    by_cases he : p = 0 ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      simpa only [fapakeOnBackdoor, sF₀, getRecord_serverInitState_eq, Option.isNone_none,
        ↓reduceIte, pure_bind] using serverSpy_deliverAbort_le uid s' κ pw k₁ k₂ hTrap _ _
    · obtain ⟨h₁, h₂⟩ := getRecord_serverInitState_and_spy_ne (Key := Key) uid sid s' κ pw p he
      simpa only [fapakeOnBackdoor, fapakeSpyStep, sF₀, sSpy₀, h₁, h₂, pure_bind] using hSync _
  | newKey s' p chosen? =>
    by_cases he : p = 0 ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      have hfo : sF₀.freshPartnerOutcome 0 s' { uid := uid, password := none } = some .abort := by
        simp [sF₀, serverInitState, APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, partner]
      simpa only [fapakeOnBackdoor, sF₀, getRecord_serverInitState_eq, hfo, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, pure_bind] using
        serverSpy_deliverAbort_le uid s' κ pw k₁ k₂ hTrap _ _
    · obtain ⟨h₁, h₂⟩ := getRecord_serverInitState_and_spy_ne (Key := Key) uid sid s' κ pw p he
      simpa only [fapakeOnBackdoor, fapakeSpyStep, sF₀, sSpy₀, h₁, h₂, pure_bind] using hSync _

private theorem serverSpy_sim_runFrom_le {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (k₁ : α × (corruptRouter ({1} : Finset (Fin 2))
      ((fapake sampleKey keyDom).toProtocol κ {1})).State → ProbComp Bool)
    (k₂ : α × (fapakeSpyMachine Key uid sid κ).State → ProbComp Bool)
    (hTrap : ∀ a (sF' : APAKEState Key), ServerTrap sid sF' →
      (k₁ (a, fapakeRSt sampleKey keyDom κ {1} sF')).eval true = 0)
    (hGuess : ∀ a (sSpy' : FapakeSpyState Key), sSpy'.firstGuess = some pw →
      (k₂ (a, spySt uid sid κ sSpy')).eval true = 1)
    (hSync : ∀ a,
      (k₁ (a, fapakeRSt sampleKey keyDom κ {1} (serverInitState Key uid sid κ pw))).eval true ≤
      (k₂ (a, spySt uid sid κ (fapakeSpyInit Key uid sid κ))).eval true) :
    (Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fapake sampleKey keyDom).toProtocol κ {1})).runFrom
        (liftNet prog) (fapakeRSt sampleKey keyDom κ {1} (serverInitState Key uid sid κ pw))) >>=
      k₁).eval true ≤
    (Machine.closeProgram
      ((fapakeSpyMachine Key uid sid κ).runFrom prog
        (spySt uid sid κ (fapakeSpyInit Key uid sid κ))) >>= k₂).eval true := by
  induction prog using OracleComp.induction with
  | pure a =>
    rw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      Machine.closeProgram_pure, Machine.closeProgram_pure, pure_bind, pure_bind]
    exact hSync a
  | query_bind u cont ih =>
    rcases u with m | q
    · rw [PFunctor.FreeM.bind_eq_bind, ← ProbOracleComp.sample_unifFin, liftNet,
        Machine.runFrom_liftRightProgram_sample_bind, Machine.runFrom_sample_bind,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_bind,
        Machine.closeProgram_sample, bind_assoc, bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
      exact PMF.bind_apply_mono_on_support _ _ fun r _ => ih r
    · rw [PFunctor.FreeM.bind_eq_bind, liftNet_query_inr_bind, Machine.runFrom_bind,
        Machine.runFrom_query, runFrom_query_inr_bind]
      have hspy : ((fapakeSpyMachine Key uid sid κ).handle q).run
            (spySt uid sid κ (fapakeSpyInit Key uid sid κ)) =
          pure ((fapakeSpyStep sid q (fapakeSpyInit Key uid sid κ)).1,
            spySt uid sid κ (fapakeSpyStep sid q (fapakeSpyInit Key uid sid κ)).2) := rfl
      rw [hspy, pure_bind, Machine.closeProgram_bind, bind_assoc]
      rcases q with ⟨i, x⟩ | bq
      · have hcor : i ∈ ({1} : Finset (Fin 2)) →
            (serverInitState Key uid sid κ pw).isCorrupt i = true := fun hi => by
          simp [Finset.mem_singleton.mp hi, APAKEState.isCorrupt, serverInitState]
        rw [close_corruptRouter_fapake_inr_inl sampleKey keyDom κ {1} i x _ hcor, pure_bind]
        exact ih (.inl none)
      · rw [close_corruptRouter_fapake_inr_inr, bind_map_left]
        exact serverSpy_single_backdoor_le sampleKey keyDom uid sid κ pw bq
          (fun x => Machine.closeProgram
            ((corruptRouter ({1} : Finset (Fin 2))
                ((fapake sampleKey keyDom).toProtocol κ {1})).runFrom
              (liftNet (cont x.1)) (fapakeRSt sampleKey keyDom κ {1} x.2)) >>= k₁)
          (fun x => Machine.closeProgram
            ((fapakeSpyMachine Key uid sid κ).runFrom (cont x.1) (spySt uid sid κ x.2)) >>= k₂)
          (fun r sF' hT' => serverTrap_runFrom_eq_zero sampleKey keyDom κ sid (cont r) hT' k₁ hTrap)
          (fun r sSpy' hG' => fapakeSpyMachine_runFrom_preserves_firstGuess uid sid κ pw (cont r)
            sSpy' hG' k₂ hGuess)
          (fun r => ih r)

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
    rw [runSchedWithLocalClient, runSchedWithSpySim, OracleComp.interpret_pure,
      OracleComp.interpret_pure, StateT.run_pure, StateT.run_pure, Machine.runFrom_pure,
      Machine.runFrom_pure, Machine.closeProgram_pure, Machine.closeProgram_pure,
      pure_bind, pure_bind]
    simp [fapakeESt, serverInitState, fapakeOnInput, APAKEState.isCorrupt,
      APAKEState.getRecord, isKeyOutput]
  | query_bind u cont ih =>
    rcases u with m | q
    · simp only [runSchedWithLocalClient, runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left, bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample,
        pure_bind, ProbComp.eval_bind]
      exact PMF.bind_apply_mono_on_support _ _ fun r _ => by
        simpa only [runSchedWithLocalClient, runSchedWithSpySim, ProbComp.eval_bind] using
          ih r sS₁ sC sSu
    · rcases q with q0 | q1
      · rw [runSchedWithLocalClient_query_inl, runSchedWithSpySim_query_inl,
          Machine.runFrom_bind, Machine.runFrom_map, queryAdv, Machine.runFrom_query,
          Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_map_left,
          Machine.closeProgram_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
          bind_assoc, bind_assoc, close_execMachine_fapake_inr, close_spySim_handle,
          bind_map_left, bind_map_left]
        exact serverSpy_sim_runFrom_le sampleKey keyDom uid sid κ pw
          (((S₁ κ {1}).handle (.inr (.inl q0))).run sS₁)
          (fun ⟨⟨r, sS₁'⟩, sF'⟩ => Machine.closeProgram
              ((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).runFrom
                (runSchedWithLocalClient P κ (cont (extractServerNetR r)) sC)
                (fapakeESt sampleKey keyDom S₁ κ {1} sS₁' sF')) >>=
            fun x => pure (isKeyOutput (fapakeOnInput 0 (.poll sid) x.2.2).1))
          (fun ⟨⟨r, sS₁'⟩, sSpy'⟩ => Machine.closeProgram
              ((corruptRouter C₀ (P.toProtocol κ C₀)).runFrom
                (runSchedWithSpySim S₁ uid sid κ (cont (extractServerNetR r))
                  (spySimSt S₁ uid sid κ sS₁' sSpy'))
                (plainSt P κ C₀ sSu sC)) >>=
            fun ⟨⟨_, stSpy⟩, _⟩ => pure (decide (spySimFirstGuess stSpy = some pw)))
          (fun ⟨r, sS₁'⟩ sF' hT' =>
            serverTrap_sched_zero P sampleKey keyDom S₁ sid κ (cont (extractServerNetR r))
              sS₁' sC hT')
          (fun ⟨r, sS₁'⟩ sSpy' hG' =>
            spyGuess_sched_one P S₁ uid sid κ pw (cont (extractServerNetR r)) sS₁' sSpy' sC sSu hG')
          (fun ⟨r, sS₁'⟩ => ih (extractServerNetR r) sS₁' sC sSu)
      · simp only [runSchedWithLocalClient, runSchedWithSpySim, PFunctor.FreeM.bind_eq_bind,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, StateT.run_lift]
        dsimp only [StateT.run]
        simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc,
          Machine.closeProgram_bind, Machine.closeProgram_sample, pure_bind,
          close_plain_net_client P κ C₀ q1 sSu sC, ProbComp.eval_bind, extractClientNetR]
        exact PMF.bind_apply_mono_on_support _ _ fun res _ => by
          simpa only [runSchedWithLocalClient, runSchedWithSpySim, ProbComp.eval_bind,
            StateT.run] using ih (some res.1) sS₁ res.2 sSu

private theorem fapake_server_poll_close {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (sid : PAKESessionId) (κ : ℕ)
    (st : (execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).State) :
    (Machine.closeProgram
        ((execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).runFrom
          (queryParty 0 (.poll sid)) st)).eval.bind
      (fun a => PMF.pure (isKeyOutput a.1)) =
    PMF.pure (isKeyOutput (fapakeOnInput 0 (.poll sid) st.2).1) := by
  obtain ⟨sS₁', sF, hst⟩ : ∃ sS₁' sF, st = fapakeESt sampleKey keyDom S₁ κ {1} sS₁' sF :=
    ⟨st.1, st.2, rfl⟩
  subst hst
  rw [close_execMachine_fapake_inl sampleKey keyDom S₁ κ
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) (.poll sid) sS₁' sF]
  simp [fapakeESt]

private theorem execMachine_fapake_init_corruptClient {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) :
    (execMachine (fapake sampleKey keyDom).toProtocol S₁ κ {1}).init =
    ((S₁ κ {1}).init >>= fun sS₁ => pure (fapakeESt sampleKey keyDom S₁ κ {1} sS₁
      { secParam := κ, serverCorrupt := false, clientCorrupt := true })) := pure_bind _ _

private theorem spySim_init_eq {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) : (spySim S₁ uid sid κ).init = ((S₁ κ {1}).init >>= fun sS₁ =>
      pure (spySimSt S₁ uid sid κ sS₁ (fapakeSpyInit Key uid sid κ))) := pure_bind _ _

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
  have hinitP : (corruptRouter C₀ (P.toProtocol κ C₀)).init = (P.initServer κ >>= fun sS =>
      P.initClient κ >>= fun sC => pure (plainSt P κ C₀ sS sC)) := rfl
  have hbody : corruptServerBody S₁ sched uid sid κ = (ProbOracleComp.sample
      (spySim S₁ uid sid κ).init >>= fun sim0 => runSchedWithSpySim S₁ uid sid κ (sched κ) sim0 >>=
      fun r => pure (spySimFirstGuess r.2)) := rfl
  rw [exec_dummyAdversary, exec, Machine.run, Machine.link, Machine.run, Machine.link,
    execMachine_fapake_init_corruptClient, hinitP]
  simp only [corruptClientEnvFixed, corruptServerEnvFixed, hbody, spySim_init_eq,
    Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure, bind_map_left, map_bind,
    bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
    Machine.closeProgram_pure, pure_bind, ProbComp.eval_bind]
  refine PMF.le_bind_apply_on_support _ fun sSu _ => ?_
  simp only [close_plain_inl_one P κ hC₀, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  conv_rhs =>
    arg 1
    arg 2
    ext sC0
    rw [PMF.bind_comm]
  conv_rhs =>
    arg 1
    rw [PMF.bind_comm]
  refine PMF.bind_apply_mono_on_support _ _ fun sS₁ _ => ?_
  have h12 : (fapakeOnInput 0 (.serverSession sid uid) (fapakeOnInput 0 (.storePwdFile uid pw)
      ({ secParam := κ, serverCorrupt := false, clientCorrupt := true } : APAKEState Key)).2).2 =
      serverInitState Key uid sid κ pw := by
    simp [fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile, APAKEState.setFile,
      APAKEState.getRecord, APAKEState.setRecord, serverInitState, ForMathlib.List.upsertAssoc]
  simp only [close_execMachine_fapake_inl sampleKey keyDom S₁ κ
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), ProbComp.eval_pure, PMF.pure_bind, h12]
  refine PMF.bind_apply_mono_on_support _ _ fun sC0 _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun cInit _ => ?_
  have hstep := serverSpy_sched_le P sampleKey keyDom S₁ uid sid κ pw (C₀ := C₀) (sched κ)
    sS₁ cInit.2 sSu
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map] at hstep ⊢
  simpa only [fapake_server_poll_close] using hstep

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
