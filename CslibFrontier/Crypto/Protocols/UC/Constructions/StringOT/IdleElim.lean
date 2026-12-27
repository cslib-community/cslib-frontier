/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Machine.Truncate
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Tactic.UpdateSimp

/-!
# Idle-Session Elimination for Composed Word-State String OT

Library infrastructure for #1212 (no cited result): bounds the dummy-adversary distinguishing
advantage when composing an arbitrary per-activation call-bounded
`Cslib.Crypto.Protocols.UC.DynHybridProtocol` with
`Cslib.Crypto.Protocols.UC.stringOTWordProtocol` in place of
`Cslib.Crypto.Protocols.UC.fotFixedLen`, with no query bound on the environment.

When `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`, every single string-OT session has exact zero simulation
error, so depth truncation (`Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_queryBounded`) yields
exact execution equality. When `(0 : Fin 2) ∉ C` and `(1 : Fin 2) ∈ C`, and every honest
subroutine call of the outer hybrid targets a session identifier strictly below `m : ℕ`, every
session at or above `m` receives only network-port queries. Passing to the eager real machine
`Cslib.Crypto.Protocols.UC.StringOT.stringOTRealEager` and the abstract simulator
`Cslib.Crypto.Protocols.UC.stringOTSim`, those idle sessions evolve identically and
deterministically without ever triggering sender-side messages or delivery. Factoring them into a
shared deterministic wrapper leaves only `m` active sessions, bounding the unconditional advantage
by `m * 2⁻¹ ^ (κ + 1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_composeDynWord_stringOT_eq_of_not_corruptReceiver`: exact
  zero-error execution equality whenever `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`.
* `Cslib.Crypto.Protocols.UC.advantage_composeDynWord_stringOT_le_of_corruptReceiver`: unconditional
  pointwise advantage bound `m * 2⁻¹ ^ (κ + 1)` when `(0 : Fin 2) ∉ C`, `(1 : Fin 2) ∈ C`, and all
  outer-hybrid subroutine calls target session identifiers strictly below `m`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto StringOT
open scoped NNReal

private abbrev OTRoutedQ : Type :=
  RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ

private abbrev OTRoutedR : Type :=
  RoutedNetR (OTOutput (List Bool)) StringOTCompNetR

private abbrev OTSessionSpec :=
  protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR

private abbrev IdleAbove (m : ℕ) :
    ℕ × ((Fin 2 × OTInput (List Bool)) ⊕ OTRoutedQ) → Prop :=
  fun q => m ≤ q.1 → ∃ sq, q.2 = .inr sq

/-! ### Query-predicate propagation through `absorbDynHybrid` -/

private theorem queriesSatisfy_stateT_map {ι α β σ : Type} {sp : ι → Type} {P : ι → Prop}
    (f : α → β) (x : StateT σ (ProbOracleComp sp) α) (t : σ) (hx : (x.run t).QueriesSatisfy P) :
    ((f <$> x).run t).QueriesSatisfy P := by
  rw [StateT.run_map]
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr hx

private theorem queriesSatisfy_liftDynParty {α : Type} (m : ℕ)
    {prog : ProbOracleComp (dynPartySpec ℕ 2 (OTInput (List Bool)) (OTOutput (List Bool))) α}
    (h : prog.QueriesSatisfy fun c => c.sid < m) :
    (liftDynParty (NQ := OTRoutedQ) (NR := OTRoutedR) prog).QueriesSatisfy (IdleAbove m) := by
  classical
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with n | c
  · exact (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (SSP.dynSessionSpec ℕ OTSessionSpec))
      (cost := fun x => if Sum.elim (fun _ => True) (IdleAbove m) x then 0 else 1)
      (Sum.inl n)).mono (by simp)
  · refine (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (SSP.dynSessionSpec ℕ OTSessionSpec))
      (cost := fun x => if Sum.elim (fun _ => True) (IdleAbove m) x then 0 else 1)
      (Sum.inr (c.sid, Sum.inl (c.party, c.input)))).mono ?_
    by_cases hc : c.sid < m
    · simp [hc]
    · simp [hc, IdleAbove, Nat.le_of_not_lt hc]

private theorem queriesSatisfy_absorbDynHybrid {In Out NetQ NetR : Type}
    (C : Finset (Fin 2))
    (ρ : DynHybridProtocol ℕ 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (Z : Environment 2 In Out
      (RoutedNetQ 2 In (DynNetQ ℕ NetQ OTRoutedQ)) (RoutedNetR Out (NetR ⊕ OTRoutedR)))
    (κ m : ℕ) (z : List Bool)
    (hρ : ∀ q s, (((ρ κ C).handle q).run s).QueriesSatisfy fun c => c.sid < m) :
    (absorbDynHybrid C ρ Z κ z).QueriesSatisfy (IdleAbove m) := by
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun s =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.simulateState_queriesSatisfy _ (fun q st => ?_) _ s)
  have hwrap (wq : (Fin 2 × In) ⊕ DynNetQ ℕ NetQ OTRoutedQ) :
      (((dynHybridWrap (NQ := OTRoutedQ) (NR := OTRoutedR) (ρ κ C)).handle wq).run
        st).QueriesSatisfy (IdleAbove m) := by
    rcases wq with p | (nq | ⟨sid, sq⟩)
    · exact queriesSatisfy_liftDynParty m (hρ (.inl p) st)
    · exact queriesSatisfy_liftDynParty m (queriesSatisfy_stateT_map Sum.inl _ st (hρ (.inr nq) st))
    · exact ((OracleComp.queriesSatisfy_map_iff _ _).mpr
        (ProbOracleComp.QueriesSatisfy.query (q := (sid, Sum.inr sq))
          fun _ => ⟨sq, rfl⟩)).bind fun _ => .pure _
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | nq)
  · dsimp only [routeCorrupt]
    split_ifs
    · exact .pure _
    · exact hwrap (.inl (i, x))
  · dsimp only [routeCorrupt]
    rw [routeNet_inl]
    split_ifs
    · exact queriesSatisfy_stateT_map Sum.inl _ st (hwrap (.inl (i, x)))
    · exact .pure _
  · exact queriesSatisfy_stateT_map Sum.inr _ st (hwrap (.inr nq))

/-! ### Deterministic idle-session step for `C = {1}` -/

private def idleOTStep (q : OTRoutedQ) (f : ℕ → OTState Bool) :
    OTRoutedR × (ℕ → OTState Bool) :=
  match q with
  | .inl _ => (.inl none, f)
  | .inr (.outer .readCipher) => (.inr (.inl (.cipher none)), f)
  | .inr (.outer .deliverCipher) | .inr (.outer (.corruptCipher _))
  | .inr (.outer .abort) => (.inr (.inl .ack), f)
  | .inr (.sub sid (.inl (i, x))) =>
    if i = 1 then
      let res := fotBoolInput 1 x (f sid)
      (.inr (.inr (.inl res.1)), Function.update f sid res.2)
    else (.inr (.inr (.inl none)), f)
  | .inr (.sub sid (.inr .query)) => (.inr (.inr (.inr (.status (f sid).status))), f)
  | .inr (.sub _ (.inr .deliver)) => (.inr (.inr (.inr .ack)), f)
  | .inr (.sub sid (.inr .abort)) =>
    (.inr (.inr (.inr .ack)), Function.update f sid { f sid with aborted := true })

private def IdleOT (f : ℕ → OTState Bool) : Prop :=
  ∀ j, (f j).senderMsgs = none ∧ (f j).delivered = false

private theorem idleOT_update {f : ℕ → OTState Bool} (hf : IdleOT f) (sid : ℕ)
    {st : OTState Bool} (hm : st.senderMsgs = none) (hd : st.delivered = false) :
    IdleOT (Function.update f sid st) := fun j => by
  by_cases h : j = sid
  · subst h
    simp [hm, hd]
  · simpa [Function.update_of_ne h] using hf j

private theorem idleOT_idleOTStep (sq : OTRoutedQ) {f : ℕ → OTState Bool} (hf : IdleOT f) :
    IdleOT (idleOTStep sq f).2 := by
  rcases sq with _ | ((_ | _ | _ | _) | ⟨sid, ⟨i, x⟩ | (_ | _ | _)⟩)
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · fin_cases i
    · exact hf
    · exact idleOT_update hf sid
        ((fotBoolInput_senderMsgs_of_one x (f sid)).trans (hf sid).1)
        ((fotBoolInput_delivered 1 x (f sid)).trans (hf sid).2)
  · exact hf
  · exact hf
  · exact idleOT_update hf sid (hf sid).1 (hf sid).2

private theorem realStep_idleOT (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sq : OTRoutedQ)
    (f : ℕ → OTState Bool) (hf : IdleOT f) :
    realStep len κ C (.inr sq) ({}, f) =
      PMF.pure ((idleOTStep sq f).1, ({}, (idleOTStep sq f).2)) := by
  rcases sq with ⟨i, x⟩ | (nq | ⟨sid, rq⟩)
  · exact realStep_inr_inl len κ C i x _
  · cases nq with
    | readCipher => exact realStep_outer_readCipher_noop len κ C (Or.inr rfl)
    | deliverCipher => simp [realStep_outer_deliverCipher_eq, h1, idleOTStep]
    | corruptCipher c => exact realStep_outer_corruptCipher_noop len κ h0 c _
    | abort => exact realStep_outer_abort_noop len κ C (by simp [h1])
  · rcases rq with ⟨i, x⟩ | (_ | _ | _)
    · fin_cases i
      · exact realStep_sub_in_of_notMem len κ sid h0 x _
      · simp [realStep_sub, routedPure_inl, h1, idleOTStep]
    · exact realStep_sub_query_eq len κ C sid _
    · simp [realStep_sub, routedPure_inr, fotBoolBackdoor, (hf sid).1, idleOTStep]
    · simp [realStep_sub, routedPure_inr, fotBoolBackdoor, (hf sid).2, idleOTStep]

private theorem idealStep_idleOT (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sq : OTRoutedQ)
    (f : ℕ → OTState Bool) (hf : IdleOT f) :
    idealStep len κ C (.inr sq) ({ sub := f }, { msgLen := len κ }) =
      PMF.pure ((idleOTStep sq f).1,
        ({ sub := (idleOTStep sq f).2 }, { msgLen := len κ })) := by
  rcases sq with ⟨i, x⟩ | (nq | ⟨sid, rq⟩)
  · exact idealStep_inr_inl len κ C i x _ _
  · cases nq with
    | readCipher => exact idealStep_outer_readCipher_noop len κ C (Or.inr rfl)
    | deliverCipher =>
      simp [idealStep_inr, stringOTSim, simDeliverCipher, h1, stringot_simps, idleOTStep]
    | corruptCipher c => exact idealStep_outer_corruptCipher_noop len κ h0 c _ _
    | abort => exact idealStep_outer_abort_noop len κ C _ (by simp [h1])
  · obtain ⟨hm, hd⟩ := hf sid
    rcases rq with ⟨i, x⟩ | (_ | _ | _)
    · fin_cases i
      · exact idealStep_sub_in_of_notMem len κ sid h0 x _ _
      · exact idealStep_sub_in_of_mem len κ sid h1 x _ _
    · by_cases hlt : sid < stringOTCount len κ
      · rw [idealStep_sub_query_of_lt len κ sid hlt (Or.inl h0)]
        simp [h0, h1, OTState.status, hm, idleOTStep]
      · exact idealStep_sub_query_of_ge len κ C sid hlt _ _
    · simp only [idealStep_inr, stringOTSim, simDeliverSub, hd, Bool.false_or, h0, h1, ↓reduceIte,
        decide_false, Bool.false_and, Bool.false_eq_true]
      split_ifs
      · simp [stringot_simps, idleOTStep]
      · dsimp only [simDeliverSubCorruptRecv]
        cases (f sid).receiverChoice <;> simp [stringot_simps, OTState.status, idleOTStep]
      · simp [stringot_simps, idleOTStep]
    · simp [idealStep_inr, stringOTSim, hd, h1, stringot_simps, idleOTStep]

/-! ### Splitting idle sessions out of `SSP.parFinLazy` -/

private def splitIdle (m : ℕ) :
    Machine (SSP.sessionSpec m OTSessionSpec) (SSP.dynSessionSpec ℕ OTSessionSpec) where
  State := ℕ → ℕ → OTState Bool
  init := pure fun _ _ => {}
  handle
    | (sid, q) => fun tbl =>
      if h : sid < m then
        (·, tbl) <$> ProbOracleComp.query (spec := SSP.sessionSpec m OTSessionSpec) (⟨sid, h⟩, q)
      else match q with
        | .inl _ => pure (none, tbl)
        | .inr sq =>
          let res := idleOTStep sq (tbl sid)
          pure (res.1, Function.update tbl sid res.2)

private def SplitRel {S : Type} (m : ℕ) (emb : (ℕ → OTState Bool) → S)
    (sL : ℕ → Option S) (tbl : ℕ → ℕ → OTState Bool) (sR : Fin m → Option S) : Prop :=
  (∀ j : Fin m, sL j.val = sR j) ∧
    ∀ sid, m ≤ sid → IdleOT (tbl sid) ∧
      match sL sid with
      | none => tbl sid = fun _ => {}
      | some st => st = emb (tbl sid)

private theorem splitRel_update_lt {S : Type} {m : ℕ} {emb : (ℕ → OTState Bool) → S}
    {sL : ℕ → Option S} {tbl : ℕ → ℕ → OTState Bool} {sR : Fin m → Option S}
    (hr : SplitRel m emb sL tbl sR) {sid : ℕ} (h : sid < m) (st' : S) :
    SplitRel m emb (Function.update sL sid (some st')) tbl
      (Function.update sR ⟨sid, h⟩ (some st')) := by
  refine ⟨fun j => ?_, fun k hk => ?_⟩
  · by_cases hj : j = ⟨sid, h⟩
    · subst hj
      simp
    · have hne : j.val ≠ sid := fun he => hj (Fin.ext he)
      update_simp
      exact hr.1 j
  · update_simp
    exact hr.2 k hk

private theorem splitRel_update_ge {S : Type} {m : ℕ} {emb : (ℕ → OTState Bool) → S}
    {sL : ℕ → Option S} {tbl : ℕ → ℕ → OTState Bool} {sR : Fin m → Option S}
    (hr : SplitRel m emb sL tbl sR) {sid : ℕ} (h : m ≤ sid) {f' : ℕ → OTState Bool}
    (hf' : IdleOT f') :
    SplitRel m emb (Function.update sL sid (some (emb f'))) (Function.update tbl sid f') sR := by
  refine ⟨fun j => ?_, fun k hk => ?_⟩
  · update_simp
    exact hr.1 j
  · by_cases hks : k = sid
    · subst hks
      simpa using hf'
    · update_simp
      exact hr.2 k hk

private theorem closeEval_splitIdle_lt (m : ℕ) (M : Machine OracleSpec.empty OTSessionSpec)
    {sid : ℕ} (hlt : sid < m) (e : (Fin 2 × OTInput (List Bool)) ⊕ OTRoutedQ)
    (tbl : (splitIdle m).State) (sR : (SSP.parFinLazy fun _ : Fin m => M).State)
    (g : OTSessionSpec e × ((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).State →
      PMF Bool) :
    (Machine.closeEval ((((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).handle
      (sid, e)).run (tbl, sR))).bind g =
      (Machine.closeEval (((SSP.parFinLazy fun _ : Fin m => M).handle (⟨sid, hlt⟩, e)).run
        sR)).bind fun x => g (x.1, (tbl, x.2)) := by
  let MR : Machine OracleSpec.empty (SSP.sessionSpec m OTSessionSpec) :=
    SSP.parFinLazy fun _ : Fin m => M
  have hsp : ((splitIdle m).handle (sid, e)).run tbl =
      (fun x : OTSessionSpec e => (x, tbl)) <$>
        ProbOracleComp.query (spec := SSP.sessionSpec m OTSessionSpec) (⟨sid, hlt⟩, e) :=
    dite_eq_left hlt
  have h1 : (((splitIdle m).comp MR).handle (sid, e)).run (tbl, sR) =
      (fun x : OTSessionSpec e × MR.State => (x.1, (tbl, x.2))) <$>
        (MR.handle (⟨sid, hlt⟩, e)).run sR := by
    change Equiv.prodAssoc _ _ _ <$> MR.runFrom (((splitIdle m).handle (sid, e)).run tbl) sR = _
    rw [hsp, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    rfl
  exact (congrArg (fun p => (Machine.closeEval p).bind g) h1).trans
    ((congrArg (·.bind g) (Machine.closeEval_map _ _)).trans (PMF.bind_map _ _ _))

private theorem closeEval_splitIdle_ge (m : ℕ) (M : Machine OracleSpec.empty OTSessionSpec)
    {sid : ℕ} (hlt : ¬ sid < m) (sq : OTRoutedQ)
    (tbl : ℕ → ℕ → OTState Bool) (sR : (SSP.parFinLazy fun _ : Fin m => M).State)
    (g : OTRoutedR × ((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).State → PMF Bool) :
    (Machine.closeEval ((((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).handle
      (sid, .inr sq)).run (tbl, sR))).bind g =
      g ((idleOTStep sq (tbl sid)).1, (Function.update tbl sid (idleOTStep sq (tbl sid)).2, sR)) :=
  by
    let MR := SSP.parFinLazy fun _ : Fin m => M
    let out : OTRoutedR × ((splitIdle m).comp MR).State :=
      ((idleOTStep sq (tbl sid)).1, (Function.update tbl sid (idleOTStep sq (tbl sid)).2, sR))
    have h1 : (((splitIdle m).comp MR).handle (sid, .inr sq)).run (tbl, sR) = pure out := by
      change Equiv.prodAssoc _ _ _ <$> MR.runFrom
        (if h : sid < m then _ else pure ((idleOTStep sq (tbl sid)).1,
          Function.update tbl sid (idleOTStep sq (tbl sid)).2)) sR = _
      rw [dite_eq_right hlt, Machine.runFrom_pure, map_pure]
      rfl
    exact (congrArg (fun p => (Machine.closeEval p).bind g) h1).trans
      ((congrArg (·.bind g) (Machine.closeEval_pure out)).trans (PMF.pure_bind out g))

private theorem closeEval_splitIdle_runFrom (m : ℕ) (M : Machine OracleSpec.empty OTSessionSpec)
    (emb : (ℕ → OTState Bool) → M.State)
    (hinit : M.init.eval = PMF.pure (emb fun _ => {}))
    (hstep : ∀ sq f, IdleOT f → Machine.closeEval ((M.handle (.inr sq)).run (emb f)) =
      PMF.pure ((idleOTStep sq f).1, emb (idleOTStep sq f).2))
    (prog : ProbOracleComp (SSP.dynSessionSpec ℕ OTSessionSpec) Bool)
    (hprog : prog.QueriesSatisfy (IdleAbove m)) :
    ∀ (sL : (SSP.parFinLazy fun _ : ℕ => M).State)
      (sC : ((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).State),
      SplitRel m emb sL sC.1 sC.2 →
      (Machine.closeEval ((SSP.parFinLazy fun _ : ℕ => M).runFrom prog sL)).map Prod.fst =
        (Machine.closeEval (((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).runFrom
          prog sC)).map Prod.fst := by
  induction prog using OracleComp.induction with
  | pure b =>
    intro sL sC _
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | query_bind q k ih =>
    intro sL sC hr
    obtain ⟨hq, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_bind,
      Machine.closeEval_bind, Machine.closeEval_bind, PMF.map_bind, PMF.map_bind]
    rcases q with n | ⟨sid, e⟩
    · rw [runFrom_query_sample, runFrom_query_sample, Machine.closeEval_map,
        Machine.closeEval_map, PMF.bind_map, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r (hk r) sL sC hr)
    · change (Machine.closeEval ((SSP.parFinLazy fun _ : ℕ => M).runFrom
          (ProbOracleComp.query (sid, e)) sL)).bind _ =
        (Machine.closeEval (((splitIdle m).comp (SSP.parFinLazy fun _ : Fin m => M)).runFrom
          (ProbOracleComp.query (sid, e)) sC)).bind _
      rw [Machine.runFrom_query, Machine.runFrom_query]
      rcases sC with ⟨tbl, sR⟩
      dsimp only at hr
      by_cases hlt : sid < m
      · refine Eq.trans ?_ (closeEval_splitIdle_lt m M hlt e tbl sR _).symm
        dsimp only [SSP.parFinLazy, StateT.run]
        rw [← hr.1 ⟨sid, hlt⟩]
        cases sL sid with
        | some st =>
          simp only [pure_bind, Machine.closeEval_bind, Machine.closeEval_pure, PMF.bind_bind,
            PMF.pure_bind]
          exact congrArg _ (funext fun ⟨r, st'⟩ =>
            ih r (hk r) _ (tbl, _) (splitRel_update_lt hr hlt st'))
        | none =>
          simp only [Machine.closeEval_bind, Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind]
          exact congrArg _ (funext fun _ => congrArg _ (funext fun ⟨r, st'⟩ =>
            ih r (hk r) _ (tbl, _) (splitRel_update_lt hr hlt st')))
      · have hge : m ≤ sid := Nat.le_of_not_lt hlt
        obtain ⟨sq, rfl⟩ := hq hge
        refine Eq.trans ?_ (closeEval_splitIdle_ge m M hlt sq tbl sR _).symm
        obtain ⟨hinv, hhi⟩ := hr.2 sid hge
        have hce := hstep sq (tbl sid) hinv
        dsimp only [StateT.run] at hce
        have hnext := ih (idleOTStep sq (tbl sid)).1 (hk _) _
          (Function.update tbl sid (idleOTStep sq (tbl sid)).2, sR)
          (splitRel_update_ge hr hge (idleOT_idleOTStep sq hinv))
        dsimp only [SSP.parFinLazy, StateT.run] at hnext ⊢
        cases hls : sL sid with
        | some st =>
          rw [hls] at hhi
          simp only [hhi, pure_bind, Machine.closeEval_bind, Machine.closeEval_pure,
            PMF.pure_bind, hce]
          exact hnext
        | none =>
          rw [hls] at hhi
          simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
            hinit, ← hhi, PMF.pure_bind, hce]
          exact hnext

private theorem eval_run_parFinLazy_eq_splitIdle (m : ℕ)
    (M : Machine OracleSpec.empty OTSessionSpec)
    (emb : (ℕ → OTState Bool) → M.State)
    (hinit : M.init.eval = PMF.pure (emb fun _ => {}))
    (hstep : ∀ sq f, IdleOT f → Machine.closeEval ((M.handle (.inr sq)).run (emb f)) =
      PMF.pure ((idleOTStep sq f).1, emb (idleOTStep sq f).2))
    {prog : ProbOracleComp (SSP.dynSessionSpec ℕ OTSessionSpec) Bool}
    (hprog : prog.QueriesSatisfy (IdleAbove m)) :
    ((SSP.parFinLazy fun _ : ℕ => M).run prog).eval =
      ((SSP.parFin fun _ : Fin m => M).run ((splitIdle m).link prog)).eval := by
  rw [← SSP.run_parFinLazy_eq_parFin, ← Machine.run_comp,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  simp only [SSP.parFinLazy, Machine.comp, splitIdle, ProbComp.eval_pure, ProbComp.eval_bind,
    PMF.pure_bind]
  exact closeEval_splitIdle_runFrom m M emb hinit hstep prog hprog
    (fun _ => none) (fun _ _ => {}, fun _ => none)
    ⟨fun _ => rfl, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩⟩

private theorem eval_run_parFinLazy_congr {SID ι : Type} [DecidableEq SID] {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E)
    {prog : ProbOracleComp (SSP.dynSessionSpec SID E) Bool} {b : ℕ}
    (hb : OracleComp.IsQueryBounded prog b)
    (heq : ∀ D : ProbOracleComp E Bool, (M₁.run D).eval = (M₂.run D).eval) :
    ((SSP.parFinLazy fun _ : SID => M₁).run prog).eval =
      ((SSP.parFinLazy fun _ : SID => M₂).run prog).eval := by
  rw [SSP.eval_run_parFinLazy_eq_parFin_alloc M₁ b hb,
    SSP.eval_run_parFinLazy_eq_parFin_alloc M₂ b hb]
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ?_)
  refine (SSP.advantage_parFin_le_sum (fun _ : Fin (b + 1) => M₁) (fun _ => M₂) _).trans_eq ?_
  exact Finset.sum_eq_zero fun _ _ => by
    change Game.advantage (M₁.run _).eval (M₂.run _).eval = 0
    rw [heq, Game.advantage_self]

private theorem eval_run_stringOTWord_eq_protocol (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (D : ProbOracleComp OTSessionSpec Bool) :
    ((corruptRouter C (stringOTWordProtocol len κ C)).run D).eval =
      ((corruptRouter C (stringOTProtocol len κ C)).run D).eval := by
  let Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR :=
    fun _ _ => D
  rw [← exec_dummyAdversary (stringOTWordProtocol len) C Z κ [],
    ← exec_dummyAdversary (stringOTProtocol len) C Z κ [],
    stringOTWordProtocol, exec_composeDynWord]

/-! ### Unconditional composition bounds over `stringOTWordProtocol` -/

/-- Exact zero-error execution equality when replacing `fotFixedLen len` by
`stringOTWordProtocol len` under any per-activation call-bounded outer hybrid `ρ`, whenever
`0 ∈ C ∨ 1 ∉ C`, for every (possibly unbounded) environment `Z` and auxiliary input `z`. -/
theorem eval_exec_composeDynWord_stringOT_eq_of_not_corruptReceiver
    {SID In Out NetQ NetR : Type} [DecidableEq SID]
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (len : ℕ → ℕ) {C : Finset (Fin 2)} {κ qρ : ℕ}
    (hρ : (ρ κ C).IsBounded qρ) (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)))
    (z : List Bool) :
    (exec (composeDynWord ρ (stringOTWordProtocol len)) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (composeDyn ρ (fotFixedLen len).toProtocol)
        (dynHybridSimWord (stringOTSimWord len)) C Z κ z).eval := by
  refine Machine.eval_run_eq_of_queryBounded
    (execMachine _ _ κ C) (execMachine _ _ κ C) (Z κ z) fun n q hq => ?_
  let Zₙ : Environment 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ OTRoutedQ)) (RoutedNetR Out (NetR ⊕ OTRoutedR)) :=
    fun _ _ => q
  have hb := isQueryBounded_absorbDynHybrid_concrete C hρ (Z := Zₙ) (z := z) hq
  change (exec (composeDynWord ρ (stringOTWordProtocol len)) (dummyAdversary 2 _ _) C Zₙ κ z).eval =
    (exec (composeDyn ρ (fotFixedLen len).toProtocol)
      (dynHybridSimWord (stringOTSimWord len)) C Zₙ κ z).eval
  rw [exec_composeDynWord, exec_composeDyn_dummy, dynSessionRouter, exec_dynHybridSimWord,
    eval_exec_composeDyn_dynHybridSim_eq_parFin _ _ _ C Zₙ κ z hb,
    ← SSP.eval_run_parFinLazy_eq_parFin_alloc _ _ hb]
  refine eval_run_parFinLazy_congr _ _ hb fun D => ?_
  let ZD : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR :=
    fun _ _ => D
  rw [eval_run_stringOTWord_eq_protocol, ← exec_dummyAdversary (stringOTProtocol len) C ZD κ z]
  exact (eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC ZD κ z).trans
    (eval_exec_stringOTSimWord_eq len C ZD κ z).symm

/-- Unconditional pointwise distinguishing advantage at most `m * 2⁻¹ ^ (κ + 1)` when replacing
`fotFixedLen len` by `stringOTWordProtocol len` under any per-activation call-bounded outer hybrid
`ρ` whose subroutine calls all satisfy `c.sid < m`, when `0 ∉ C` and `1 ∈ C`, for every (possibly
unbounded) environment `Z` and auxiliary input `z`. -/
theorem advantage_composeDynWord_stringOT_le_of_corruptReceiver
    {In Out NetQ NetR : Type}
    (ρ : DynHybridProtocol ℕ 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (len : ℕ → ℕ) {C : Finset (Fin 2)} {κ qρ m : ℕ}
    (hρ : (ρ κ C).IsBounded qρ)
    (hsid : ∀ q s, (((ρ κ C).handle q).run s).QueriesSatisfy fun c => c.sid < m)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 In Out
      (RoutedNetQ 2 In (DynNetQ ℕ NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)))
    (z : List Bool) :
    advantage (composeDynWord ρ (stringOTWordProtocol len))
      (composeDyn ρ (fotFixedLen len).toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSimWord (stringOTSimWord len)) C Z κ z ≤
      (m : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  let R' := stringOTRealEager len κ C
  let I' := execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C
  refine Machine.advantage_run_le_of_queryBounded
    (execMachine _ _ κ C) (execMachine _ _ κ C) (Z κ z) fun n q hq => ?_
  let Zₙ : Environment 2 In Out
      (RoutedNetQ 2 In (DynNetQ ℕ NetQ OTRoutedQ)) (RoutedNetR Out (NetR ⊕ OTRoutedR)) :=
    fun _ _ => q
  let P := absorbDynHybrid C ρ Zₙ κ z
  have hb := isQueryBounded_absorbDynHybrid_concrete C hρ (Z := Zₙ) (z := z) hq
  have hP := queriesSatisfy_absorbDynHybrid C ρ Zₙ κ m z hsid
  have hR : (exec (composeDynWord ρ (stringOTWordProtocol len))
        (dummyAdversary 2 _ _) C Zₙ κ z).eval =
      ((SSP.parFin fun _ : Fin m => R').run ((splitIdle m).link P)).eval := by
    rw [exec_composeDynWord, exec_composeDyn_dummy, dynSessionRouter]
    exact (eval_run_parFinLazy_congr _ R' hb fun D =>
      (eval_run_stringOTWord_eq_protocol len κ C D).trans
        (eval_run_corruptRouter_stringOTProtocol_eq_eager len κ C D)).trans
      (eval_run_parFinLazy_eq_splitIdle m R' (fun f => ({}, f))
        (eval_init_stringOTRealEager len κ C) (realStep_idleOT len κ h0 h1) hP)
  have hI : (exec (composeDyn ρ (fotFixedLen len).toProtocol)
        (dynHybridSimWord (stringOTSimWord len)) C Zₙ κ z).eval =
      ((SSP.parFin fun _ : Fin m => I').run ((splitIdle m).link P)).eval := by
    rw [exec_dynHybridSimWord, eval_exec_composeDyn_dynHybridSim_eq_parFin _ _ _ C Zₙ κ z hb,
      ← SSP.eval_run_parFinLazy_eq_parFin_alloc _ _ hb]
    exact (eval_run_parFinLazy_congr _ I' hb fun D =>
      eval_exec_stringOTSimWord_eq len C (fun _ _ => D) κ z).trans
      (eval_run_parFinLazy_eq_splitIdle m I' (fun f => ({ sub := f }, { msgLen := len κ }))
        (eval_init_stringOTIdeal len κ C) (idealStep_idleOT len κ h0 h1) hP)
  change Game.advantage (exec (composeDynWord ρ (stringOTWordProtocol len))
      (dummyAdversary 2 _ _) C Zₙ κ z).eval
    (exec (composeDyn ρ (fotFixedLen len).toProtocol)
      (dynHybridSimWord (stringOTSimWord len)) C Zₙ κ z).eval ≤ _
  rw [hR, hI]
  refine (SSP.advantage_parFin_le_sum (fun _ : Fin m => R') (fun _ => I') _).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul] :
      ∑ _j : Fin m, (2 : ℝ≥0)⁻¹ ^ (κ + 1) = (m : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1))
  let Dj : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR :=
    fun _ _ => SSP.hybridDistinguisher (fun _ => R') (fun _ => I') ((splitIdle m).link P) j
  change Game.advantage (R'.run (Dj κ z)).eval (I'.run (Dj κ z)).eval ≤ _
  rw [← eval_run_corruptRouter_stringOTProtocol_eq_eager len κ C (Dj κ z),
    ← exec_dummyAdversary (stringOTProtocol len) C Dj κ z]
  exact advantage_stringOT_dummy_le len C Dj κ z

end Cslib.Crypto.Protocols.UC

end
