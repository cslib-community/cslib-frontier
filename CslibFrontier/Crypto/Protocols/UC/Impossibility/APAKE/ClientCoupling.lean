/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.RealEquiv

/-!
# Universal `2 / (n + 1)` Ideal-World Bound on `corruptServerEnv` (`1 notin C0`)

Proves Link 3 of the plain-model UC impossibility proof for `fapake`: for every simulator `S0`
at any static corruption set `C0` with `1 notin C0` (including `C0 = {0}` and `C0 = empty`),
every corrupted-client simulator `S1`, every interactive schedule `sched`, and every injective
password dictionary `pwd : Fin (n + 1) -> List Bool`, the ideal success probability of
`corruptServerEnv S1 sched uid sid pwd` against `(fapake sampleKey keyDom, S0)` is at most
`2 / (n + 1)` -- unconditionally, independent of `S0`'s call budget, `sampleKey`, and `keyDom`.

All definitions and results are original library infrastructure (no external theorem claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.succProbability_ideal_corruptServerEnv_le`: universal
  `2 / (n + 1)` ideal upper bound on `corruptServerEnv` for any `S0` and `1 notin C0`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE.Internal
open scoped ENNReal NNReal

namespace Internal

/-- Typed state wrapper for `fapakeClientSpyMachine`. -/
@[expose] def cSpySt {Key : Type} (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) (st : FapakeClientSpyState Key) : (fapakeClientSpyMachine Key C₀ uid sid κ).State :=
  st

/-- Composed simulator-plus-client-spy machine independent of the hidden password `pw`. -/
@[expose] def compCSpy {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :=
  (S₀ κ C₀).comp (fapakeClientSpyMachine Key C₀ uid sid κ)

/-- Typed state wrapper for `compCSpy S0 C0 uid sid k`. -/
@[expose] def compCSpySt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (sS₀ : (S₀ κ C₀).State) (st : FapakeClientSpyState Key) :
    (compCSpy S₀ C₀ uid sid κ).State :=
  (sS₀, cSpySt C₀ uid sid κ st)

/-- Typed accessor for the recorded simulator guess in `compCSpy`'s state. -/
@[expose] def compCSpyGuess {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (st : (compCSpy S₀ C₀ uid sid κ).State) : Option (List Bool) :=
  st.2.simGuess

/-- Ideal `fapake` state with only the honest client session `(1, sid)` active. -/
@[expose] def clientState (Key : Type) (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (out : Option (APAKEOutput Key)) : APAKEState Key :=
  { secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C₀)
    clientCorrupt := false
    files := []
    pendingRegs := []
    sessions := [({ party := 1, sid := sid },
      { uid := uid, password := some pw, status := st, outcome := out })] }

/-- Lockstep coupling invariant between the true `fapake` state (holding `pw`) and the
password-independent client-spy state (holding `[]`) before any correct online guess. -/
@[expose] def ClientSpyRel {Key : Type} (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (sF : APAKEState Key) (sCSpy : FapakeClientSpyState Key) : Prop :=
  ∃ st out, st ≠ .compromised ∧
    (st = .fresh → sCSpy.simGuess = none) ∧
    sF = clientState Key C₀ uid sid κ pw st out ∧
    sCSpy.apake = clientState Key C₀ uid sid κ [] st out

/-- Unfolding a single step of `compCSpy`'s composed handler. -/
theorem close_compCSpy_handle {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ)
    (q : PlainAPAKERoutedQ NetQ0 NetQ1) (sS₀ : (S₀ κ C₀).State) (st : FapakeClientSpyState Key) :
    Machine.closeProgram
      (((compCSpy S₀ C₀ uid sid κ).handle q).run (compCSpySt S₀ C₀ uid sid κ sS₀ st)) =
    (fun ⟨⟨r, sS₀'⟩, st'⟩ => (r, compCSpySt S₀ C₀ uid sid κ sS₀' st')) <$>
      Machine.closeProgram
        ((fapakeClientSpyMachine Key C₀ uid sid κ).runFrom
          (((S₀ κ C₀).handle q).run sS₀) (cSpySt C₀ uid sid κ st)) := by
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
    (fapakeClientSpyMachine Key C₀ uid sid κ).runFrom
      (((S₀ κ C₀).handle q).run sS₀) (cSpySt C₀ uid sid κ st)) = _
  rw [Machine.closeProgram_map]; rfl

/-- Only session `(1, sid)` is present in `clientState`. -/
theorem getRecord_clientState_ne {Key : Type} (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid s' : PAKESessionId) (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (out : Option (APAKEOutput Key)) (p : Fin 2) (hne : ¬ (p = 1 ∧ s' = sid)) :
    (clientState Key C₀ uid sid κ pw st out).getRecord p s' = none := by
  simp only [clientState, APAKEState.getRecord, List.lookup]
  have hne' : ({ party := p, sid := s' } : PAKESessionKey) ≠ { party := 1, sid := sid } :=
    fun h => hne ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  simp [beq_false_of_ne hne']

/-- Once `simGuess = some pw`, every `fapakeClientSpyStep` preserves it. -/
theorem fapakeClientSpyStep_preserves_simGuess {Key : Type} (sid : PAKESessionId)
    (pw : List Bool) (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
    (st : FapakeClientSpyState Key) (h : st.simGuess = some pw) :
    (fapakeClientSpyStep sid q st).2.simGuess = some pw := by
  rcases q with _ | bq
  · exact h
  · cases bq with
    | testPwd s' p _ =>
      dsimp only [fapakeClientSpyStep]; split_ifs
      · cases st.apake.getRecord 1 sid with
        | none => exact h
        | some _ => dsimp only; split_ifs <;> simp [h]
      · exact h
    | abort s' p =>
      dsimp only [fapakeClientSpyStep]
      cases st.apake.getRecord p s' with
      | none => exact h
      | some _ => dsimp only; split_ifs <;> exact h
    | newKey s' p _ =>
      dsimp only [fapakeClientSpyStep]
      cases st.apake.getRecord p s' with
      | none => exact h
      | some _ => dsimp only; split_ifs <;> exact h
    | _ => exact h

/-- Once `simGuess = some pw`, `fapakeClientSpyMachine.runFrom` preserves it with mass `1`. -/
theorem fapakeClientSpyMachine_runFrom_preserves_simGuess {Key α : Type}
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (st : FapakeClientSpyState Key) (h : st.simGuess = some pw)
    (k : α × (fapakeClientSpyMachine Key C₀ uid sid κ).State → ProbComp Bool)
    (hk : ∀ a (st' : FapakeClientSpyState Key), st'.simGuess = some pw →
      (k (a, cSpySt C₀ uid sid κ st')).eval true = 1) :
    (Machine.closeProgram
      ((fapakeClientSpyMachine Key C₀ uid sid κ).runFrom prog (cSpySt C₀ uid sid κ st)) >>=
      k).eval true = 1 := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    rw [Machine.runFrom_pure, Machine.closeProgram_pure, pure_bind]; exact hk a st h
  | query_bind u cont ih =>
    rcases u with m | q
    · have hq : OracleComp.query (spec := probOracleSpec
          (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
            (RoutedNetR (APAKEOutput Key) APAKEBackR))) (Sum.inl m) =
          ProbOracleComp.sample (ProbComp.unifFin m) := rfl
      rw [PFunctor.FreeM.bind_eq_bind, hq, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc,
        ProbComp.eval_bind]
      exact pmf_bind_apply_eq_one_of_forall _ _ fun r => ih r st h
    · have hq : OracleComp.query (spec := probOracleSpec
          (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
            (RoutedNetR (APAKEOutput Key) APAKEBackR))) (Sum.inr q) =
          ProbOracleComp.query q := rfl
      rw [PFunctor.FreeM.bind_eq_bind, hq, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : ((fapakeClientSpyMachine Key C₀ uid sid κ).handle q).run
            (cSpySt C₀ uid sid κ st) =
          pure ((fapakeClientSpyStep sid q st).1,
            cSpySt C₀ uid sid κ (fapakeClientSpyStep sid q st).2) := rfl
      rw [hstep, pure_bind]
      exact ih (fapakeClientSpyStep sid q st).1 (fapakeClientSpyStep sid q st).2
        (fapakeClientSpyStep_preserves_simGuess sid pw q st h)

/-- Once `stC.simGuess = some pw`, `compCSpy.runFrom` triggers the disjunction with mass `1`. -/
theorem compCSpy_runFrom_preserves_simGuess {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (p : ProbOracleComp
      (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α)
    (stA : (S₀ κ C₀).State) (stC : FapakeClientSpyState Key) (hstC : stC.simGuess = some pw)
    (outOf : α → Option (List Bool)) :
    (Machine.closeProgram
        ((compCSpy S₀ C₀ uid sid κ).runFrom p (compCSpySt S₀ C₀ uid sid κ stA stC)) >>=
      fun x => pure (decide (outOf x.1 = some pw ∨
        compCSpyGuess S₀ C₀ uid sid κ x.2 = some pw))).eval true = 1 := by
  induction p using OracleComp.induction generalizing stA stC with
  | pure a =>
    rw [Machine.runFrom_pure, Machine.closeProgram_pure, pure_bind]
    simp [compCSpyGuess, compCSpySt, cSpySt, hstC]
  | query_bind u' c' ih' =>
    rcases u' with m' | q'
    · have hq : OracleComp.query (spec := probOracleSpec
          (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)))
          (Sum.inl m') = ProbOracleComp.sample (ProbComp.unifFin m') := rfl
      rw [PFunctor.FreeM.bind_eq_bind, hq, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc,
        ProbComp.eval_bind]
      exact pmf_bind_apply_eq_one_of_forall _ _ fun r' => ih' r' stA stC hstC
    · have hq : OracleComp.query (spec := probOracleSpec
          (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)))
          (Sum.inr q') = ProbOracleComp.query q' := rfl
      rw [PFunctor.FreeM.bind_eq_bind, hq, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeProgram_bind, bind_assoc, close_compCSpy_handle, bind_map_left]
      exact fapakeClientSpyMachine_runFrom_preserves_simGuess C₀ uid sid κ pw
        (((S₀ κ C₀).handle q').run stA) stC hstC
        (fun y => Machine.closeProgram
            ((compCSpy S₀ C₀ uid sid κ).runFrom (c' y.1.1)
              (compCSpySt S₀ C₀ uid sid κ y.1.2 y.2)) >>=
          fun x => pure (decide (outOf x.1 = some pw ∨
            compCSpyGuess S₀ C₀ uid sid κ x.2 = some pw)))
        (fun ⟨r', stA'⟩ stC' hstC' => ih' r' stA' stC' hstC')

/-- Single `testPwd` backdoor step in the client-spy coupling. -/
theorem clientSpy_testPwd_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid s' : PAKESessionId)
    (p : Fin 2) (κ : ℕ) (pw pwG : List Bool)
    {sF : APAKEState Key} {sCSpy : FapakeClientSpyState Key}
    (hRel : ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeClientSpyState Key → ProbComp Bool)
    (hGuess : ∀ r sC', sC'.simGuess = some pw → (k₂ (r, sC')).eval true = 1)
    (hSync : ∀ r sF' sC', ClientSpyRel C₀ uid sid κ pw sF' sC' →
      (k₁ (r, sF')).eval true ≤ (k₂ (r, sC')).eval true) :
    (fapakeOnBackdoor sampleKey (.testPwd s' p pwG) sF keyDom >>= fun x => k₁ (.inr x.1, x.2)).eval
      true ≤
    (k₂ (fapakeClientSpyStep sid (.inr (.testPwd s' p pwG)) sCSpy)).eval true := by
  rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
  have hkeep : ClientSpyRel C₀ uid sid κ pw (clientState Key C₀ uid sid κ pw st out) sCSpy :=
    ⟨st, out, hnc, hsg, rfl, hcs⟩
  by_cases he : p = 1 ∧ s' = sid
  · rcases he with ⟨rfl, rfl⟩
    have hget : ∀ p', (clientState Key C₀ uid s' κ p' st out).getRecord 1 s' =
        some { uid := uid, password := some p', status := st, outcome := out } := fun p' => by
      simp [clientState, APAKEState.getRecord]
    have hset : ∀ p' st' out',
        (clientState Key C₀ uid s' κ p' st out).setRecord 1 s'
          { uid := uid, password := some p', status := st', outcome := out' } =
        clientState Key C₀ uid s' κ p' st' out' := fun p' st' out' => by
      simp [clientState, APAKEState.setRecord, ForMathlib.List.upsertAssoc]
    have hpk : (clientState Key C₀ uid s' κ pw st out).hasPartnerKey 1 s' = false := by
      simp [APAKEState.hasPartnerKey, partner,
        getRecord_clientState_ne C₀ uid s' s' κ pw st out 0 (fun h => absurd h.1 (by decide))]
    have hspw : (clientState Key C₀ uid s' κ pw st out).sessionPassword 1
        { uid := uid, password := some pw, status := st, outcome := out } = some pw := by
      simp [APAKEState.sessionPassword]
    simp only [fapakeOnBackdoor, fapakeClientSpyStep, hcs, hget, hpk, hspw, Bool.not_false,
      Bool.and_true, and_self, ↓reduceIte, pure_bind]
    by_cases hcond : (st == .fresh && out.isNone) = true
    · simp only [hcond, ↓reduceIte]
      have hfr : st = .fresh := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
      by_cases hpw : pwG = pw
      · subst hpw; rw [hGuess _ _ (by simp [hsg hfr])]; exact PMF.coe_le_one _ _
      · simp only [beq_false_of_ne hpw, Bool.false_eq_true, ↓reduceIte, hset]
        exact hSync _ _ _ ⟨.interrupted, out, PAKEStatus.noConfusion,
          fun h => absurd h PAKEStatus.noConfusion, rfl, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hSync _ _ _ hkeep
  · have hnone := getRecord_clientState_ne C₀ uid sid s' κ pw st out p he
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, hnone, he, ↓reduceIte, pure_bind] using
      hSync _ _ _ hkeep

/-- Single `abort` backdoor step in the client-spy coupling. -/
theorem clientSpy_abort_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid s' : PAKESessionId)
    (p : Fin 2) (κ : ℕ) (pw : List Bool)
    {sF : APAKEState Key} {sCSpy : FapakeClientSpyState Key}
    (hRel : ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeClientSpyState Key → ProbComp Bool)
    (hSync : ∀ r sF' sC', ClientSpyRel C₀ uid sid κ pw sF' sC' →
      (k₁ (r, sF')).eval true ≤ (k₂ (r, sC')).eval true) :
    (fapakeOnBackdoor sampleKey (.abort s' p) sF keyDom >>= fun x => k₁ (.inr x.1, x.2)).eval true ≤
    (k₂ (fapakeClientSpyStep sid (.inr (.abort s' p)) sCSpy)).eval true := by
  rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
  have hkeep : ClientSpyRel C₀ uid sid κ pw (clientState Key C₀ uid sid κ pw st out) sCSpy :=
    ⟨st, out, hnc, hsg, rfl, hcs⟩
  by_cases he : p = 1 ∧ s' = sid
  · rcases he with ⟨rfl, rfl⟩
    have hget : ∀ p', (clientState Key C₀ uid s' κ p' st out).getRecord 1 s' =
        some { uid := uid, password := some p', status := st, outcome := out } := fun p' => by
      simp [clientState, APAKEState.getRecord]
    have hset : ∀ p' st' out',
        (clientState Key C₀ uid s' κ p' st out).setRecord 1 s'
          { uid := uid, password := some p', status := st', outcome := out' } =
        clientState Key C₀ uid s' κ p' st' out' := fun p' st' out' => by
      simp [clientState, APAKEState.setRecord, ForMathlib.List.upsertAssoc]
    simp only [fapakeOnBackdoor, fapakeClientSpyStep, hcs, hget, pure_bind]
    split_ifs
    · simp only [APAKESessionRecord.toView, hset]
      exact hSync _ _ _ ⟨st, some .abort, hnc, hsg, rfl, rfl⟩
    · simp only [APAKESessionRecord.toView]; exact hSync _ _ _ hkeep
  · have hnone := getRecord_clientState_ne C₀ uid sid s' κ pw st out p he
    have hnone' : sCSpy.apake.getRecord p s' = none :=
      hcs ▸ getRecord_clientState_ne C₀ uid sid s' κ [] st out p he
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, hnone, hnone', pure_bind] using
      hSync _ _ _ hkeep

/-- Single `newKey` backdoor step in the client-spy coupling. -/
theorem clientSpy_newKey_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid s' : PAKESessionId)
    (p : Fin 2) (chosen? : Option Key) (κ : ℕ) (pw : List Bool)
    {sF : APAKEState Key} {sCSpy : FapakeClientSpyState Key}
    (hRel : ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeClientSpyState Key → ProbComp Bool)
    (hSync : ∀ r sF' sC', ClientSpyRel C₀ uid sid κ pw sF' sC' →
      (k₁ (r, sF')).eval true ≤ (k₂ (r, sC')).eval true) :
    (fapakeOnBackdoor sampleKey (.newKey s' p chosen?) sF keyDom >>=
      fun x => k₁ (.inr x.1, x.2)).eval true ≤
    (k₂ (fapakeClientSpyStep sid (.inr (.newKey s' p chosen?)) sCSpy)).eval true := by
  rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
  have hkeep : ClientSpyRel C₀ uid sid κ pw (clientState Key C₀ uid sid κ pw st out) sCSpy :=
    ⟨st, out, hnc, hsg, rfl, hcs⟩
  by_cases he : p = 1 ∧ s' = sid
  · rcases he with ⟨rfl, rfl⟩
    have hget : ∀ p', (clientState Key C₀ uid s' κ p' st out).getRecord 1 s' =
        some { uid := uid, password := some p', status := st, outcome := out } := fun p' => by
      simp [clientState, APAKEState.getRecord]
    have hset : ∀ p' st' out',
        (clientState Key C₀ uid s' κ p' st out).setRecord 1 s'
          { uid := uid, password := some p', status := st', outcome := out' } =
        clientState Key C₀ uid s' κ p' st' out' := fun p' st' out' => by
      simp [clientState, APAKEState.setRecord, ForMathlib.List.upsertAssoc]
    simp only [fapakeOnBackdoor, fapakeClientSpyStep, hcs, hget]
    split_ifs
    · simp only [APAKESessionRecord.toView, pure_bind]; exact hSync _ _ _ hkeep
    · cases st with
      | compromised => exact absurd rfl hnc
      | interrupted =>
        simp only [APAKESessionRecord.toView, hset, pure_bind]
        exact hSync _ _ _ ⟨.interrupted, some .abort, hnc, hsg, rfl, rfl⟩
      | fresh =>
        have hfo : (clientState Key C₀ uid s' κ pw .fresh out).freshPartnerOutcome 1 s'
            { uid := uid, password := some pw, status := .fresh, outcome := out } =
            some .abort := by
          simp [APAKEState.freshPartnerOutcome, partner,
            getRecord_clientState_ne C₀ uid s' s' κ pw .fresh out 0
              (fun h => absurd h.1 (by decide))]
        simp only [hfo, APAKESessionRecord.toView, hset, pure_bind]
        exact hSync _ _ _ ⟨.fresh, some .abort, hnc, hsg, rfl, rfl⟩
  · have hnone := getRecord_clientState_ne C₀ uid sid s' κ pw st out p he
    have hnone' : sCSpy.apake.getRecord p s' = none :=
      hcs ▸ getRecord_clientState_ne C₀ uid sid s' κ [] st out p he
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, hnone, hnone', pure_bind] using
      hSync _ _ _ hkeep

/-- Single backdoor step coupling under `ClientSpyRel`. -/
theorem clientSpy_single_backdoor_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId)
    (κ : ℕ) (pw : List Bool) (bq : APAKEBackQ Key)
    {sF : APAKEState Key} {sCSpy : FapakeClientSpyState Key}
    (hRel : ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeClientSpyState Key → ProbComp Bool)
    (hGuess : ∀ r sC', sC'.simGuess = some pw → (k₂ (r, sC')).eval true = 1)
    (hSync : ∀ r sF' sC', ClientSpyRel C₀ uid sid κ pw sF' sC' →
      (k₁ (r, sF')).eval true ≤ (k₂ (r, sC')).eval true) :
    (fapakeOnBackdoor sampleKey bq sF keyDom >>= fun p => k₁ (.inr p.1, p.2)).eval true ≤
    (k₂ (fapakeClientSpyStep sid (.inr bq) sCSpy)).eval true := by
  cases bq with
  | testPwd s' p pwG =>
    exact clientSpy_testPwd_le sampleKey keyDom C₀ uid sid s' p κ pw pwG hRel k₁ k₂ hGuess hSync
  | abort s' p =>
    exact clientSpy_abort_le sampleKey keyDom C₀ uid sid s' p κ pw hRel k₁ k₂ hSync
  | newKey s' p chosen? =>
    exact clientSpy_newKey_le sampleKey keyDom C₀ uid sid s' p chosen? κ pw hRel k₁ k₂ hSync
  | listFiles | listPendingRegs | readFile _ | readPendingReg _ | deliverRegister _
  | stealPwdFile _ | offlineTestPwd _ _ | impersonate _ _ =>
    rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, hcs, clientState, APAKEState.fileViews,
      APAKEState.pendingRegViews, APAKEState.getFile, APAKEState.getPendingReg, List.lookup,
      ite_self, pure_bind] using hSync _ _ _ ⟨st, out, hnc, hsg, rfl, hcs⟩
  | listSessions =>
    rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, hcs, clientState, APAKEState.sessionViews,
      APAKESessionRecord.toView, List.map, pure_bind] using
      hSync _ _ _ ⟨st, out, hnc, hsg, rfl, hcs⟩
  | readSession s' p =>
    rcases hRel with ⟨st, out, hnc, hsg, rfl, hcs⟩
    have hrs :
        (clientState Key C₀ uid sid κ pw st out).getView p s' = sCSpy.apake.getView p s' := by
      rw [hcs]; by_cases he : p = 1 ∧ s' = sid
      · rcases he with ⟨rfl, rfl⟩
        simp [APAKEState.getView, clientState, APAKEState.getRecord, APAKESessionRecord.toView]
      · simp [APAKEState.getView, getRecord_clientState_ne C₀ uid sid s' κ _ st out p he]
    simpa only [fapakeOnBackdoor, fapakeClientSpyStep, pure_bind, hrs] using
      hSync _ _ _ ⟨st, out, hnc, hsg, rfl, hcs⟩

/-- Program-level client-spy coupling over one simulator handler call. -/
theorem clientSpy_sim_runFrom_le {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (sF : APAKEState Key) (sCSpy : FapakeClientSpyState Key)
    (hRel : sCSpy.simGuess = some pw ∨ ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (k₁ : α × (corruptRouter C₀ ((fapake sampleKey keyDom).toProtocol κ C₀)).State →
      ProbComp Bool)
    (k₂ : α × (fapakeClientSpyMachine Key C₀ uid sid κ).State → ProbComp Bool)
    (hGuess : ∀ a (sC' : FapakeClientSpyState Key), sC'.simGuess = some pw →
      (k₂ (a, cSpySt C₀ uid sid κ sC')).eval true = 1)
    (hSync : ∀ a (sF' : APAKEState Key) (sC' : FapakeClientSpyState Key),
      ClientSpyRel C₀ uid sid κ pw sF' sC' →
      (k₁ (a, fapakeRSt sampleKey keyDom κ C₀ sF')).eval true ≤
        (k₂ (a, cSpySt C₀ uid sid κ sC')).eval true) :
    (Machine.closeProgram
      ((corruptRouter C₀ ((fapake sampleKey keyDom).toProtocol κ C₀)).runFrom
        (liftNet prog) (fapakeRSt sampleKey keyDom κ C₀ sF)) >>= k₁).eval true ≤
    (Machine.closeProgram
      ((fapakeClientSpyMachine Key C₀ uid sid κ).runFrom prog (cSpySt C₀ uid sid κ sCSpy)) >>=
      k₂).eval true := by
  induction prog using OracleComp.induction generalizing sF sCSpy with
  | pure a =>
    rw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      Machine.closeProgram_pure, Machine.closeProgram_pure, pure_bind, pure_bind]
    rcases hRel with hG | hR
    · rw [hGuess a sCSpy hG]; exact PMF.coe_le_one _ _
    · exact hSync a sF sCSpy hR
  | query_bind u cont ih =>
    rcases hRel with hG | hR
    · rw [fapakeClientSpyMachine_runFrom_preserves_simGuess C₀ uid sid κ pw _ sCSpy hG k₂ hGuess]
      exact PMF.coe_le_one _ _
    · rcases u with m | q
      · have hq : OracleComp.query (spec := probOracleSpec
            (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
              (RoutedNetR (APAKEOutput Key) APAKEBackR))) (Sum.inl m) =
            ProbOracleComp.sample (ProbComp.unifFin m) := rfl
        rw [PFunctor.FreeM.bind_eq_bind, hq, liftNet, Machine.liftRightProgram_bind,
          Machine.liftRightProgram_sample, Machine.runFrom_bind, Machine.runFrom_sample,
          Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_map_left,
          Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_bind,
          Machine.closeProgram_sample, bind_assoc, bind_assoc, ProbComp.eval_bind,
          ProbComp.eval_bind]
        exact pmf_bind_apply_le_of_forall _ _ _ true fun r => ih r sF sCSpy (Or.inr hR)
      · have hq : OracleComp.query (spec := probOracleSpec
            (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
              (RoutedNetR (APAKEOutput Key) APAKEBackR))) (Sum.inr q) =
            ProbOracleComp.query q := rfl
        rw [PFunctor.FreeM.bind_eq_bind, hq, liftNet, Machine.liftRightProgram_bind,
          Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.runFrom_bind, Machine.runFrom_query]
        have hcspy : ((fapakeClientSpyMachine Key C₀ uid sid κ).handle q).run
              (cSpySt C₀ uid sid κ sCSpy) =
            pure ((fapakeClientSpyStep sid q sCSpy).1,
              cSpySt C₀ uid sid κ (fapakeClientSpyStep sid q sCSpy).2) := rfl
        rw [hcspy, pure_bind, Machine.closeProgram_bind, bind_assoc]
        rcases q with ⟨i, x⟩ | bq
        · have hcor : i ∈ C₀ → sF.isCorrupt i = true := fun hi => by
            have hi0 : i = 0 := by
              fin_cases i
              · rfl
              · exact absurd hi hC₀
            subst hi0
            rcases hR with ⟨_, _, _, _, rfl, _⟩
            simp [APAKEState.isCorrupt, clientState, hi]
          rw [close_corruptRouter_fapake_inr_inl sampleKey keyDom κ C₀ i x sF hcor, pure_bind]
          exact ih (.inl none) sF sCSpy (Or.inr hR)
        · rw [close_corruptRouter_fapake_inr_inr, bind_map_left]
          exact clientSpy_single_backdoor_le sampleKey keyDom C₀ uid sid κ pw bq hR
            (fun x => Machine.closeProgram
              ((corruptRouter C₀ ((fapake sampleKey keyDom).toProtocol κ C₀)).runFrom
                (liftNet (cont x.1)) (fapakeRSt sampleKey keyDom κ C₀ x.2)) >>= k₁)
            (fun x => Machine.closeProgram
              ((fapakeClientSpyMachine Key C₀ uid sid κ).runFrom
                (cont x.1) (cSpySt C₀ uid sid κ x.2)) >>= k₂)
            (fun r sC' hG' => fapakeClientSpyMachine_runFrom_preserves_simGuess C₀ uid sid κ pw
              (cont r) sC' hG' k₂ hGuess)
            (fun r sF' sC' hR' => ih r sF' sC' (Or.inr hR'))

/-- Translates an adversary-only `execSpec` program into a `netSpec` program for `compCSpy`. -/
@[expose] def stripPartyToNet {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (prog : ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α) :
    ProbOracleComp
      (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      fun q => match q with | .inl _ => pure none | .inr aq => ProbOracleComp.query aq)
    prog

/-- Body-level coupling: any adversary-only program succeeds at matching `pw` in the ideal world
at most with the probability that either its output or `compCSpy`'s first `testPwd` guess equals
`pw`. -/
theorem clientSpy_body_le {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α)
    (hnoP : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True))) prog)
    (sS₀ : (S₀ κ C₀).State) (sF : APAKEState Key) (sCSpy : FapakeClientSpyState Key)
    (hRel : sCSpy.simGuess = some pw ∨ ClientSpyRel C₀ uid sid κ pw sF sCSpy)
    (outOf : α → Option (List Bool)) :
    (Machine.closeProgram
        ((execMachine (fapake sampleKey keyDom).toProtocol S₀ κ C₀).runFrom prog
          (fapakeESt sampleKey keyDom S₀ κ C₀ sS₀ sF)) >>=
      fun x => pure (decide (outOf x.1 = some pw))).eval true ≤
    (Machine.closeProgram
        ((compCSpy S₀ C₀ uid sid κ).runFrom (stripPartyToNet prog)
          (compCSpySt S₀ C₀ uid sid κ sS₀ sCSpy)) >>=
      fun x => pure (decide (outOf x.1 = some pw ∨
        compCSpyGuess S₀ C₀ uid sid κ x.2 = some pw))).eval true := by
  induction prog using OracleComp.induction generalizing sS₀ sF sCSpy with
  | pure a =>
    rw [stripPartyToNet, OracleComp.interpret_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      Machine.closeProgram_pure, Machine.closeProgram_pure, pure_bind, pure_bind]
    rcases hRel with hG | _
    · simp only [compCSpyGuess, compCSpySt, cSpySt, hG, or_true, decide_true, ProbComp.eval_pure,
        PMF.pure_apply, ↓reduceIte]
      split_ifs <;> simp
    · by_cases h : outOf a = some pw <;> simp [h]
  | query_bind u cont ih =>
    obtain ⟨hu, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hnoP
    rcases u with m | q
    · have hq : OracleComp.query (spec := probOracleSpec
          (execSpec 2 APAKEInput (APAKEOutput Key)
            (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1))) (Sum.inl m) =
          ProbOracleComp.sample (ProbComp.unifFin m) := rfl
      have hstrip : stripPartyToNet
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r => stripPartyToNet (cont r) := by
        simp [stripPartyToNet, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler]
      rw [hstrip, PFunctor.FreeM.bind_eq_bind, hq, Machine.runFrom_bind, Machine.runFrom_sample,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_map_left,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_bind,
        Machine.closeProgram_sample, bind_assoc, bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
      exact pmf_bind_apply_le_of_forall _ _ _ true fun r => ih r (hcont r) sS₀ sF sCSpy hRel
    · rcases q with pq | aq
      · exact False.elim hu
      · have hq : OracleComp.query (spec := probOracleSpec
            (execSpec 2 APAKEInput (APAKEOutput Key)
              (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)))
            (Sum.inr (Sum.inr aq)) = queryAdv aq := rfl
        have hstrip : stripPartyToNet
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr aq))) cont) =
            ProbOracleComp.query aq >>= fun r => stripPartyToNet (cont r) := by
          simp [stripPartyToNet, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler]
        rw [hstrip, PFunctor.FreeM.bind_eq_bind, hq, queryAdv, Machine.runFrom_bind,
          Machine.runFrom_query, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.closeProgram_bind, Machine.closeProgram_bind, bind_assoc, bind_assoc,
          close_execMachine_fapake_inr, close_compCSpy_handle, bind_map_left, bind_map_left]
        exact clientSpy_sim_runFrom_le sampleKey keyDom hC₀ uid sid κ pw
          (((S₀ κ C₀).handle aq).run sS₀) sF sCSpy hRel
          (fun y => Machine.closeProgram
              ((execMachine (fapake sampleKey keyDom).toProtocol S₀ κ C₀).runFrom
                (cont y.1.1) (fapakeESt sampleKey keyDom S₀ κ C₀ y.1.2 y.2)) >>=
            fun x => pure (decide (outOf x.1 = some pw)))
          (fun y => Machine.closeProgram
              ((compCSpy S₀ C₀ uid sid κ).runFrom
                (stripPartyToNet (cont y.1.1)) (compCSpySt S₀ C₀ uid sid κ y.1.2 y.2)) >>=
            fun x => pure (decide (outOf x.1 = some pw ∨
              compCSpyGuess S₀ C₀ uid sid κ x.2 = some pw)))
          (fun ⟨r, sS₀'⟩ sC' hG' =>
            compCSpy_runFrom_preserves_simGuess S₀ C₀ uid sid κ pw
              (stripPartyToNet (cont r)) sS₀' sC' hG' outOf)
          (fun ⟨r, sS₀'⟩ sF' sC' hR' => ih r (hcont r) sS₀' sF' sC' (Or.inr hR'))

/-- Sampling from a `ProbComp` issues no party-input queries. -/
theorem queriesSatisfy_sample_noParty {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (p : ProbComp α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (ProbOracleComp.sample (spec := execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) p) := by
  induction p using OracleComp.induction with
  | pure a => exact .pure a
  | query_bind m cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind]
    exact (OracleComp.QueriesSatisfy.query (by trivial)).bind ih

/-- `corruptServerBody` issues only random samples and adversary-port queries (no party inputs). -/
theorem corruptServerBody_noParty {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (corruptServerBody S₁ sched uid sid κ) := by
  unfold corruptServerBody
  refine (queriesSatisfy_sample_noParty _).bind fun sim0 => ?_
  have hrun : ∀ (prog : ProbOracleComp (plainNetSpec NetQ0 NetR0 NetQ1 NetR1) PUnit)
      (st : (spySim S₁ uid sid κ).State),
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ : ℕ => True)
          (Sum.elim (fun _ : Fin 2 × APAKEInput => False)
            (fun _ : PlainAPAKERoutedQ NetQ0 NetQ1 => True)))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            fun q =>
              match q with
              | Sum.inl q0 => fun st => do
                let res ← ProbOracleComp.sample
                  (Machine.closeProgram (((spySim S₁ uid sid κ).handle
                    (Sum.inr (Sum.inl q0))).run st))
                return (extractServerNetR res.1, res.2)
              | Sum.inr q1 => StateT.lift (extractClientNetR <$>
                  queryAdv (n := 2) (In := APAKEInput) (Out := APAKEOutput Key)
                    (AdvQ := PlainAPAKERoutedQ NetQ0 NetQ1)
                    (AdvR := PlainAPAKERoutedR Key NetR0 NetR1)
                    (Sum.inr (Sum.inr q1))))
          prog).run st) := by
    intro prog
    induction prog using OracleComp.induction with
    | pure a => intro st; exact .pure (a, st)
    | query_bind u cont ih =>
      intro st
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, StateT.run_bind]
      rcases u with m | q
      · dsimp only [StateT.run_lift]
        exact ((queriesSatisfy_sample_noParty _).bind fun _ => .pure _).bind fun p => ih p.1 p.2
      · rcases q with q0 | q1
        · dsimp only [StateT.run]
          exact ((queriesSatisfy_sample_noParty _).bind fun _ => .pure _).bind fun p => ih p.1 p.2
        · dsimp only [StateT.run_lift]
          exact (((OracleComp.queriesSatisfy_map_iff _ _).mpr
            (OracleComp.QueriesSatisfy.query (by trivial))).bind fun _ => .pure _).bind
            fun p => ih p.1 p.2
  exact (hrun (sched κ) sim0).bind fun _ => .pure _

/-- Summing a `PMF` over the image of an injective map is at most `1`. -/
theorem sum_pmf_injective_le_one {α : Type} {n : ℕ} (μ : PMF α)
    (f : Fin (n + 1) → α) (hf : Function.Injective f) :
    (∑ i : Fin (n + 1), μ (f i)) ≤ 1 := by
  classical
  calc
    ∑ i : Fin (n + 1), μ (f i) = ∑ a ∈ Finset.univ.image f, μ a := by
      rw [Finset.sum_image (fun x _ y _ h => hf h)]
    _ ≤ ∑' a, μ a := sum_le_tsum _
    _ = 1 := PMF.tsum_coe μ

/-- Fixed-password upper bound in terms of the two marginals of the password-independent
failure-guess distribution `muFail`. -/
theorem eval_ideal_corruptServerFixed_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀) (κ : ℕ) (z : List Bool) (pw : List Bool) :
    let body := corruptServerBody S₁ sched uid sid κ
    let μFail : PMF (Option (List Bool) × Option (List Bool)) :=
      ((S₀ κ C₀).init >>= fun sS₀ =>
        (fun x => (x.1, compCSpyGuess S₀ C₀ uid sid κ x.2)) <$>
          Machine.closeProgram ((compCSpy S₀ C₀ uid sid κ).runFrom (stripPartyToNet body)
            (compCSpySt S₀ C₀ uid sid κ sS₀ (fapakeClientSpyInit Key C₀ uid sid κ)))).eval
    (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
      (corruptServerEnvFixed S₁ sched uid sid pw) κ z).eval true ≤
      μFail.map Prod.fst (some pw) + μFail.map Prod.snd (some pw) := by
  intro body μFail
  let sF0 : APAKEState Key :=
    { secParam := κ, serverCorrupt := decide ((0 : Fin 2) ∈ C₀), clientCorrupt := false }
  let sF0' : APAKEState Key :=
    { secParam := κ, serverCorrupt := decide ((0 : Fin 2) ∈ C₀),
      clientCorrupt := decide ((1 : Fin 2) ∈ C₀) }
  have hinitI : (execMachine (fapake sampleKey keyDom).toProtocol S₀ κ C₀).init =
      ((S₀ κ C₀).init >>= fun sS₀ => pure (fapakeESt sampleKey keyDom S₀ κ C₀ sS₀ sF0)) := by
    have hsEq : sF0' = sF0 := by simp [sF0, sF0', hC₀]
    change (pure sF0' >>= fun sP => (S₀ κ C₀).init >>= fun sA => pure (sA, sP)) = _
    rw [hsEq, pure_bind]; rfl
  have hcs : (fapakeOnInput 1 (.clientSession sid uid pw) sF0).2 =
      clientState Key C₀ uid sid κ pw .fresh none := by
    simp [sF0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord, APAKEState.setRecord,
      clientState, ForMathlib.List.upsertAssoc]
  have h1 : (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
        (corruptServerEnvFixed S₁ sched uid sid pw) κ z).eval true ≤
      (μFail.map fun p => decide (p.1 = some pw ∨ p.2 = some pw)) true := by
    rw [exec, Machine.run, Machine.link, hinitI]
    simp only [corruptServerEnvFixed, Machine.runFrom_bind, Machine.runFrom_pure, map_bind,
      bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      Machine.closeProgram_pure, pure_bind, ProbComp.eval_bind,
      close_execMachine_fapake_inl sampleKey keyDom S₀ κ hC₀, hcs, ProbComp.eval_pure,
      PMF.pure_map, μFail, ProbComp.eval_map, PMF.map_bind, PMF.map_comp]
    refine pmf_bind_apply_le_of_forall _ _ _ true fun sS₀ => ?_
    have hb := clientSpy_body_le sampleKey keyDom S₀ hC₀ uid sid κ pw body
      (corruptServerBody_noParty S₁ sched uid sid κ) sS₀
      (clientState Key C₀ uid sid κ pw .fresh none) (fapakeClientSpyInit Key C₀ uid sid κ)
      (Or.inr ⟨.fresh, none, PAKEStatus.noConfusion, fun _ => rfl, rfl, rfl⟩) _root_.id
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
      _root_.id] using hb
  refine h1.trans ?_
  simp only [PMF.map_apply, ← tsum_add]
  refine tsum_le_tsum fun p => ?_
  by_cases hp1 : p.1 = some pw <;> by_cases hp2 : p.2 = some pw <;>
    simp [hp1, hp2, eq_comm]

end Internal

open Internal

/-- **Universal ideal-world single-online-guess bound (`<= 2 / (n + 1)`):** for every simulator
`S0` at `C0` (`1 notin C0`, e.g. `C0 = {0}` or `C0 = empty`), every simulator `S1`, every schedule
`sched`, and every injective dictionary `pwd : Fin (n + 1) -> List Bool`, the ideal success
probability of `corruptServerEnv S1 sched uid sid pwd` against `(fapake sampleKey keyDom, S0)` is
at most `2 / (n + 1)` (independent of `S0`'s call budget, `sampleKey`, and `keyDom`). -/
theorem succProbability_ideal_corruptServerEnv_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval ≤
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) := by
  let body := corruptServerBody S₁ sched uid sid κ
  let μFail : PMF (Option (List Bool) × Option (List Bool)) :=
    ((S₀ κ C₀).init >>= fun sS₀ =>
      (fun x => (x.1, compCSpyGuess S₀ C₀ uid sid κ x.2)) <$>
        Machine.closeProgram ((compCSpy S₀ C₀ uid sid κ).runFrom (stripPartyToNet body)
          (compCSpySt S₀ C₀ uid sid κ sS₀ (fapakeClientSpyInit Key C₀ uid sid κ)))).eval
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  change (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
    (fun κ' z' => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
      corruptServerEnvFixed S₁ sched uid sid (pwd i) κ' z') κ z).eval true ≤
    (((2 : ℝ≥0) / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)
  rw [eval_exec_unifFin_gen, PMF.bind_apply, tsum_fintype]
  have hunif : ∀ i : Fin (n + 1), (ProbComp.unifFin n).eval i = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i; simp [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply]
  simp only [hunif, ← Finset.mul_sum]
  have hsum : ∑ i : Fin (n + 1),
      (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
        (corruptServerEnvFixed S₁ sched uid sid (pwd i)) κ z).eval true ≤ 2 := by
    calc
      ∑ i : Fin (n + 1),
          (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
            (corruptServerEnvFixed S₁ sched uid sid (pwd i)) κ z).eval true
        ≤ ∑ i : Fin (n + 1),
            (μFail.map Prod.fst (some (pwd i)) + μFail.map Prod.snd (some (pwd i))) :=
          Finset.sum_le_sum fun i _ =>
            eval_ideal_corruptServerFixed_le sampleKey keyDom S₁ S₀ sched uid sid hC₀ κ z (pwd i)
      _ = (∑ i : Fin (n + 1), μFail.map Prod.fst (some (pwd i))) +
          (∑ i : Fin (n + 1), μFail.map Prod.snd (some (pwd i))) := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add
          (sum_pmf_injective_le_one (μFail.map Prod.fst) (fun i => some (pwd i))
            (Option.some_injective _ |>.comp hpwd))
          (sum_pmf_injective_le_one (μFail.map Prod.snd) (fun i => some (pwd i))
            (Option.some_injective _ |>.comp hpwd))
      _ = 2 := by norm_num
  have hdiv : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * 2 = (((2 : ℝ≥0) / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by positivity : (n + 1 : ℝ≥0) ≠ 0), mul_comm, div_eq_mul_inv]
    simp
  exact (mul_le_mul_right hsum _).trans_eq hdiv

end Cslib.Crypto.Protocols.UC.APAKE
