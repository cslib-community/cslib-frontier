/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-World Zero-Acceptance Theorems for Plain-Model `fAuthGMW` Impossibility

This module proves exact ideal-world `PMF.pure false` theorems against `fAuthGMW n cap` at
`C = empty` for every simulator `Sim` (even computationally unbounded), reusing
`execMachine_fAuthGMW_inv` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean`),
`execMachine_ideal_invariant_of_mem_support_runFrom` (`ConcreteNorm.lean`), and the frame lemmas of
`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean` without duplicating wire/opening
invariants.

Also includes closed non-vacuous `private example` witnesses showing that `fAuthGMW 2 (fun _ => 1)`
with an explicit simulator achieves `PMF.pure true` on honest two-party runs (`queryWire 0` and
`queryOpen 0` for both `b = false` and `b = true`), contrasting with `PMF.pure false` on `forgeEnv`
and `mitmEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.eval_exec_fAuthGMW_forgeEnv_eq_pure_false`:
  single-session impersonation (`forgeEnv`, `peer != (sc k).target`, `(sc k).pred none = false`)
  always outputs `false` against `fAuthGMW n cap` for every unbounded simulator `Sim`.
* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false`:
  two-session MITM wire-bit equivocation (`mitmEnv`, `owner != target`, `b1 != b0`) always outputs
  `false` against `fAuthGMW n cap` for every unbounded simulator `Sim`.
-/

namespace Cslib.Crypto.Protocols.UC.AuthGMWImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

/-! ### Query-footprint and invariant-lifting helpers -/

private theorem queriesSatisfy_forgeDeliverStep {n : ℕ} {S Msg : Type}
    (P : PlainAuthGMWProtocol n S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (loc : Fin n → Option S)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (forgeDeliverStep P κ active src dst m loc) := by
  dsimp only [forgeDeliverStep]
  by_cases hd : dst = active
  · simp only [hd, ↓reduceIte]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hAdv _))
      fun _ => OracleComp.QueriesSatisfy.pure _
  · simp only [hd, ↓reduceIte]
    cases loc dst with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun _ => OracleComp.QueriesSatisfy.pure _

private theorem queriesSatisfy_forgeSchedStep {n : ℕ} {S Msg : Type}
    (P : PlainAuthGMWProtocol n S Msg) (κ : ℕ) (active src dst : Fin n) (loc : Fin n → Option S)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (forgeSchedStep P κ active src dst loc) := by
  dsimp only [forgeSchedStep]
  by_cases hs : src = active
  · simp only [hs, ↓reduceIte]
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hAdv _)) ?_
    rintro (_ | (_ | m))
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.pure _
    · exact queriesSatisfy_forgeDeliverStep P κ active active dst m loc Q hAdv
  · simp only [hs, ↓reduceIte]
    cases loc src with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨m?, s'⟩ => ?_
      cases m? with
      | none => exact OracleComp.QueriesSatisfy.pure _
      | some m => exact queriesSatisfy_forgeDeliverStep P κ active src dst m _ Q hAdv

private theorem queriesSatisfy_runForgeSched {n : ℕ} {S Msg : Type}
    (P : PlainAuthGMWProtocol n S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n)) (loc : Fin n → Option S)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeSched P κ active sched loc) := by
  induction sched generalizing loc with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    exact OracleComp.QueriesSatisfy.bind
      (queriesSatisfy_forgeSchedStep P κ active src dst loc Q hAdv) ih

private theorem queriesSatisfy_runForgeInputs {n : ℕ} {S Msg : Type}
    (P : PlainAuthGMWProtocol n S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × AuthGMWInput n)) (loc : Fin n → Option S)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hIn : ∀ p ∈ ops, p.1 = active → Q (.inl (active, p.2))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeInputs P κ active ops loc) := by
  induction ops generalizing loc with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs]
    have hrest : ∀ q ∈ rest, q.1 = active → Q (.inl (active, q.2)) :=
      fun q hq => hIn q (List.mem_cons_of_mem _ hq)
    by_cases hi : i = active
    · subst hi
      simp only [↓reduceIte]
      exact OracleComp.QueriesSatisfy.bind
        (ProbOracleComp.QueriesSatisfy.query (hIn (i, x) List.mem_cons_self rfl))
        fun _ => ih loc hrest
    · simp only [hi, ↓reduceIte]
      cases loc i with
      | none => exact ih loc hrest
      | some _ =>
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun ⟨_, _⟩ => ih _ hrest

private theorem queriesSatisfy_runForgeSession {n : ℕ} {S Msg : Type}
    (P : PlainAuthGMWProtocol n S Msg) (κ : ℕ) (active : Fin n) (sc : AuthGMWScenario n)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hAdv : ∀ nq, Q (.inr (.inr nq)))
    (hIn : ∀ p ∈ sc.inputs, p.1 = active → Q (.inl (active, p.2)))
    (hPoll : sc.target = active → Q (.inl (active, sc.poll.toInput))) :
    ProbOracleComp.QueriesSatisfy Q (runForgeSession P κ active sc) := by
  dsimp only [runForgeSession]
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun loc =>
    OracleComp.QueriesSatisfy.bind (queriesSatisfy_runForgeSched P κ active sc.preSched loc Q hAdv)
      fun loc1 =>
        OracleComp.QueriesSatisfy.bind
          (queriesSatisfy_runForgeInputs P κ active sc.inputs loc1 Q hIn) fun loc2 =>
            OracleComp.QueriesSatisfy.bind
              (queriesSatisfy_runForgeSched P κ active sc.postSched loc2 Q hAdv) fun loc3 => ?_
  by_cases ht : sc.target = active
  · simp only [ht, ↓reduceIte]
    exact OracleComp.QueriesSatisfy.bind
      (ProbOracleComp.QueriesSatisfy.query (hPoll ht)) fun _ => OracleComp.QueriesSatisfy.pure _
  · simp only [ht, ↓reduceIte]
    cases loc3 sc.target with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun ⟨_, _⟩ => OracleComp.QueriesSatisfy.pure _

private theorem fAuthGMW_stepInv {n : ℕ} {Msg α : Type} (cap : ℕ → ℕ)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (Inv : AuthGMWState n → Prop)
    (Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) → Prop)
    (hH : ∀ i x s, Q (.inl (i, x)) → Inv s → Inv (s.onInput i x).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor bq).2)
    (prog : ProbOracleComp _ α) (hq : ProbOracleComp.QueriesSatisfy Q prog)
    {st₀ st₁ : (execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).State} {a : α}
    (hs₀ : Inv st₀.2)
    (hrun : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).runFrom prog st₀)).support) :
    Inv st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fAuthGMW n cap) Sim κ ∅ Q Inv
    (fun i x s hi _ hs r hr => by
      have hre : r = s.onInput i x := by
        change r ∈ (PMF.pure (s.onInput i x)).support at hr
        exact (PMF.mem_support_pure_iff _ _).mp hr
      exact hre ▸ hH i x s hi hs)
    (fun _ _ _ hi => absurd hi (Finset.notMem_empty _))
    (fun bq s hs r hr => by
      have hre : r = s.onBackdoor bq := by
        change r ∈ (PMF.pure (s.onBackdoor bq)).support at hr
        exact (PMF.mem_support_pure_iff _ _).mp hr
      exact hre ▸ hBack bq s hs)
    prog hq hs₀ hrun

private theorem onBackdoor_noAbort {n : ℕ} (bq : AuthGMWBackQ n) {s : AuthGMWState n}
    (hc : s.canAbort = false) (ha : s.aborted = false) :
    (s.onBackdoor bq).2.canAbort = false ∧ (s.onBackdoor bq).2.aborted = false := by
  cases bq with
  | abort =>
    rw [AuthGMWState.onBackdoor_abort_of_not_canAbort hc]
    exact ⟨hc, ha⟩
  | deliverWire _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs
    · cases s.evalWireOp _ _ <;> exact ⟨hc, ha⟩
    · exact ⟨hc, ha⟩
  | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨hc, ha⟩

private theorem runForgeSession_target_false {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (active : Fin n) (sc : AuthGMWScenario n) (ht : sc.target = active)
    (Inv : AuthGMWState n → Prop)
    (hH : ∀ p ∈ sc.inputs, p.1 = active → ∀ s, Inv s → Inv (s.onInput active p.2).2)
    (hBack : ∀ bq s, Inv s → Inv (s.onBackdoor bq).2)
    (hPred : ∀ s, Inv s → AuthGMWExecInv n (cap κ) s →
      sc.pred (s.onInput active sc.poll.toInput).1 = false)
    {st₀ st₁ : (execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).State} {b : Bool}
    (hs₀ : Inv st₀.2)
    (hExec : ∀ (pre : ProbOracleComp _ (Fin n → Option S)) a st',
      (a, st') ∈ (Machine.closeEval
        ((execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).runFrom pre st₀)).support →
      AuthGMWExecInv n (cap κ) st'.2)
    (hrun : (b, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).runFrom
        (runForgeSession P κ active sc) st₀)).support) :
    b = false := by
  let preProg : ProbOracleComp _ (Fin n → Option S) := do
    let loc ← ProbOracleComp.sample (initMap P κ ((List.finRange n).erase active) (fun _ => none))
    let loc ← runForgeSched P κ active sc.preSched loc
    let loc ← runForgeInputs P κ active sc.inputs loc
    runForgeSched P κ active sc.postSched loc
  let Q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg) →
      Prop := Sum.elim (fun q => q.1 = active ∧ (q.1, q.2) ∈ sc.inputs) (fun _ => True)
  have hQpre : ProbOracleComp.QueriesSatisfy Q preProg :=
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun loc =>
      OracleComp.QueriesSatisfy.bind
        (queriesSatisfy_runForgeSched P κ active sc.preSched loc Q fun _ => trivial) fun loc1 =>
          OracleComp.QueriesSatisfy.bind
            (queriesSatisfy_runForgeInputs P κ active sc.inputs loc1 Q fun p hp hi => by
              rcases p with ⟨j, y⟩
              change j = active at hi
              subst hi
              exact ⟨rfl, hp⟩) fun loc2 =>
              queriesSatisfy_runForgeSched P κ active sc.postSched loc2 Q fun _ => trivial
  have hrun' : (b, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol Sim κ ∅).runFrom
        (preProg >>= fun _ => do
          let out ← queryParty active sc.poll.toInput
          pure (sc.pred out)) st₀)).support := by
    simpa only [runForgeSession, ht, ↓reduceIte, preProg, bind_assoc] using hrun
  supp_cases hrun' [Machine.runFrom_bind, Machine.closeEval_bind] with
    ⟨⟨loc3, st3⟩, hpre, ⟨out, st4⟩, hq, heq⟩
  have hInv3 : Inv st3.2 := fAuthGMW_stepInv cap Sim κ Inv Q
    (fun i x s ⟨hi, hm⟩ hs => by
      change i = active at hi
      subst hi
      exact hH (i, x) hm rfl s hs)
    hBack preProg hQpre hs₀ hpre
  have hExec3 : AuthGMWExecInv n (cap κ) st3.2 := hExec preProg loc3 st3 hpre
  rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
  obtain ⟨hout, _, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fAuthGMW n cap) (Finset.notMem_empty active) rfl hq
  rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hout]
  exact hPred st3.2 hInv3 hExec3

/-! ### Main ideal-world zero-acceptance theorems -/

/-- Exact ideal-world single-session impersonation theorem: against `fAuthGMW n cap` at `C = empty`,
whenever some peer `peer != (sc k).target` exists and `(sc k).pred none = false`, every simulator
`Sim` (even computationally unbounded) makes `forgeEnv` output `false` with probability `1`.
Covers both `queryWire` (`hasWireReady`) and `queryOpen` (`hasOpenedBit b`) across all wire ops. -/
public theorem eval_exec_fAuthGMW_forgeEnv_eq_pure_false {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : Fin n)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : peer ≠ (sc κ).target) (hpred : (sc κ).pred none = false) :
    (exec (fAuthGMW n cap).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    obtain ⟨st₀, _, hF₀, hst₀, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := fAuthGMW n cap) rfl hb
    refine runForgeSession_target_false cap P Sim κ (sc κ).target (sc κ) rfl
      (fun s => s.canAbort = false ∧ s.aborted = false ∧ ∀ w, s.wireCmd w peer = none)
      (fun p _ _ s ⟨hc, ha, hw⟩ => by
        have hf := AuthGMWState.onInput_frame (sc κ).target p.2 s
        exact ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc, hf.2.2.2.1.trans ha,
          fun w => (hf.2.2.2.2.1 w peer hne).trans (hw w)⟩)
      (fun bq s ⟨hc, ha, hw⟩ => by
        obtain ⟨hc', ha'⟩ := onBackdoor_noAbort bq hc ha
        exact ⟨hc', ha', fun w => by rw [(AuthGMWState.onBackdoor_fields bq s).2.1, hw w]⟩)
      (fun s ⟨_, ha, hw⟩ hex => ?_)
      ⟨by simp [hF₀], by simp [hF₀], fun _ => by simp [hF₀]⟩
      (fun pre _ _ hpre => execMachine_fAuthGMW_inv cap Sim κ ∅ pre hst₀ hpre) hrun
    have hwireNone (w : ℕ) : s.wires w = none := by
      cases h : s.wires w with
      | none => rfl
      | some v =>
        obtain ⟨_, op, _, hall, _⟩ := hex.wires_spec w v h
        have h1 := hall peer
        rw [hw w] at h1
        cases h1
    cases hp : (sc κ).poll with
    | wire w => simp [AuthGMWPoll.toInput, AuthGMWState.onInput, hwireNone w, ha, hpred]
    | openWire w =>
      have hop : s.opened w (sc κ).target = false := by
        cases h : s.opened w (sc κ).target with
        | false => rfl
        | true =>
          have hws := (hex.opened_spec w (sc κ).target h).2.1
          simp [hwireNone w] at hws
      simp [AuthGMWPoll.toInput, AuthGMWState.onInput, hop, ha, hpred]

private theorem wireBitInv_onInput_owner {n : ℕ} {w : ℕ} {owner : Fin n} {b₀ : Bool}
    {x : AuthGMWInput n} (hx : WireCommittedTo w owner b₀ x) {s : AuthGMWState n}
    (hcmd : s.wireCmd w owner = none ∨ s.wireCmd w owner = some (.input owner))
    (hin : s.inputVal w owner = none ∨ s.inputVal w owner = some b₀) :
    ((s.onInput owner x).2.wireCmd w owner = none ∨
        (s.onInput owner x).2.wireCmd w owner = some (.input owner)) ∧
      ((s.onInput owner x).2.inputVal w owner = none ∨
        (s.onInput owner x).2.inputVal w owner = some b₀) := by
  cases x with
  | commitInput w' o' b' =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1 h2
    · by_cases hw : w = w'
      · obtain ⟨rfl, rfl⟩ := hx hw.symm
        subst hw
        exact ⟨Or.inr (by simp), Or.inr (by simp)⟩
      · exact ⟨by simpa [hw] using hcmd, by simpa [hw] using hin⟩
    · by_cases hw : w = w'
      · obtain ⟨rfl, rfl⟩ := hx hw.symm
        exact absurd rfl h2
      · exact ⟨by simpa [hw] using hcmd, hin⟩
    · exact ⟨hcmd, hin⟩
  | gate w' op =>
    dsimp only [AuthGMWState.onInput]
    split_ifs
    · exact ⟨by simpa [Ne.symm hx] using hcmd, hin⟩
    · exact ⟨hcmd, hin⟩
  | openTo _ _ | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact ⟨hcmd, hin⟩

/-- Exact ideal-world two-session MITM wire-bit equivocation theorem: against `fAuthGMW n cap` at
`C = empty`, when `owner != target`, `b1 != b0`, Session A's inputs at `owner` satisfy
`WireCommittedTo w owner b0`, and Session B polls `openWire w` checking `hasOpenedBit b1` at
`target`, every simulator `Sim` (even computationally unbounded) makes `mitmEnv` output `false`
with probability `1`. -/
public theorem eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false {n : ℕ} {S Msg : Type}
    (cap : ℕ → ℕ) (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : owner ≠ target) (hb : b₁ ≠ b₀)
    (htB : (scB κ).target = target) (hpollB : (scB κ).poll = .openWire w)
    (hpredB : (scB κ).pred = hasOpenedBit b₁)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo w owner b₀ q.2) :
    (exec (fAuthGMW n cap).toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval =
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hmem => by
    obtain ⟨st₀, _, hF₀, hst₀, hrun⟩ :=
      mem_support_execMachine_run_ideal_of_init_pure (F := fAuthGMW n cap) rfl hmem
    supp_cases hrun [mitmEnv, Machine.runFrom_bind, Machine.closeEval_bind] with
      ⟨⟨okA, stA⟩, hrunA, ⟨okB, _⟩, hrunB, heq⟩
    let Inv (s : AuthGMWState n) : Prop :=
      s.canAbort = false ∧ s.aborted = false ∧
        (s.wireCmd w owner = none ∨ s.wireCmd w owner = some (.input owner)) ∧
        (s.inputVal w owner = none ∨ s.inputVal w owner = some b₀)
    have hBack : ∀ bq s, Inv s → Inv (s.onBackdoor bq).2 := fun bq s ⟨hc, ha, hcmd, hin⟩ =>
      let ⟨hc', ha'⟩ := onBackdoor_noAbort bq hc ha
      let hf := AuthGMWState.onBackdoor_fields bq s
      ⟨hc', ha', hf.2.1.symm ▸ hcmd, hf.2.2.1.symm ▸ hin⟩
    have hInvA : Inv stA.2 := fAuthGMW_stepInv cap Sim κ Inv
      (Sum.elim (fun q => q.1 = owner ∧ WireCommittedTo w owner b₀ q.2) fun _ => True)
      (fun i x s ⟨hi, hx⟩ ⟨hc, ha, hcmd, hin⟩ => by
        cases hi
        obtain ⟨hcmd', hin'⟩ := wireBitInv_onInput_owner hx hcmd hin
        exact ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc,
          (AuthGMWState.onInput_frame i x s).2.2.2.1.trans ha, hcmd', hin'⟩)
      hBack _ (queriesSatisfy_runForgeSession P κ owner (scA κ) _ (fun _ => trivial)
        (fun p hp hi => ⟨rfl, hA p hp hi⟩) (fun _ => ⟨rfl, by cases (scA κ).poll <;> trivial⟩))
      ⟨by simp [hF₀], by simp [hF₀], Or.inl (by simp [hF₀]), Or.inl (by simp [hF₀])⟩ hrunA
    have hokB : okB = false := runForgeSession_target_false cap P Sim κ target (scB κ) htB Inv
      (fun p _ _ s ⟨hc, ha, hcmd, hin⟩ =>
        let hf := AuthGMWState.onInput_frame target p.2 s
        ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc, hf.2.2.2.1.trans ha,
          (hf.2.2.2.2.1 w owner hne).symm ▸ hcmd, (hf.2.2.2.2.2.1 w owner hne).symm ▸ hin⟩)
      hBack
      (fun s ⟨_, ha, hcmd, hin⟩ hex => by
        simp only [hpollB, hpredB, AuthGMWPoll.toInput, AuthGMWState.onInput, ha,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · cases hw : s.wires w with
          | none => rfl
          | some v =>
            obtain ⟨_, op, _, hall, hev⟩ := hex.wires_spec w v hw
            rcases hcmd with hnone | hsome
            · exact absurd (hnone.symm.trans (hall owner)) (by simp)
            · cases hsome.symm.trans (hall owner)
              rcases hin with hnone | hval
              · exact absurd (hnone.symm.trans hev) (by simp)
              · cases hval.symm.trans hev
                simp [hasOpenedBit, Ne.symm hb]
        · rfl)
      hInvA
      (fun pre _ _ hpre => execMachine_fAuthGMW_inv cap Sim κ ∅
        (runForgeSession P κ owner (scA κ) >>= fun _ => pre) hst₀
        (by
          rw [Machine.runFrom_bind, Machine.closeEval_bind]
          exact (_root_.PMF.mem_support_bind_iff _ _ _).mpr ⟨(okA, stA), hrunA, hpre⟩))
      hrunB
    rw [Machine.runFrom_pure, Machine.closeEval_pure] at heq
    rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1, hokB, Bool.and_false]

/-! ### Non-degenerate ideal-world honesty witness -/

/-- Explicit ideal-world simulator that delivers wire `0` (input of party `0`) and opens wire `0`
to party `1` whenever queried on the network port. -/
private def idealDeliverSim :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      (RoutedNetQ 2 (AuthGMWInput 2) (PlainAuthGMWNetQ 2 Unit))
      (RoutedNetR AuthGMWOutput (Option Unit)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun _ _ => do
        let _ ← queryNet (.inr (.deliverWire 0 (.input 0)))
        let _ ← queryNet (.inr (.deliverOpen 0 1))
        pure (.inr none, ()) }

private noncomputable abbrev idealDeliverM :=
  execMachine (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim 0 ∅

private noncomputable abbrev idealDeliverSt (s : AuthGMWState 2) : idealDeliverM.State := ((), s)

private theorem idealDeliver_stepIn {α : Type} (i : Fin 2) (x : AuthGMWInput 2)
    (s : AuthGMWState 2) (k : Option AuthGMWOutput → ProbOracleComp _ α) :
    idealDeliverM.runFrom (queryParty i x >>= k) (idealDeliverSt s) =
      idealDeliverM.runFrom (k (s.onInput i x).1) (idealDeliverSt (s.onInput i x).2) := by
  have hIn : (idealDeliverM.handle (.inl (i, x))).run (idealDeliverSt s) =
      pure ((s.onInput i x).1, idealDeliverSt (s.onInput i x).2) :=
    execMachine_ideal_handle_inl_of_pure (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅
      (Finset.notMem_empty i) x (idealDeliverSt s) rfl
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query, hIn, pure_bind]

private theorem idealDeliver_stepAdv {α : Type}
    (q : RoutedNetQ 2 (AuthGMWInput 2) (PlainAuthGMWNetQ 2 Unit)) (s : AuthGMWState 2)
    (k : RoutedNetR AuthGMWOutput (Option Unit) → ProbOracleComp _ α) :
    idealDeliverM.runFrom (queryAdv q >>= k) (idealDeliverSt s) =
      idealDeliverM.runFrom (k (.inr none))
        (idealDeliverSt ((s.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
          (.deliverOpen 0 1)).2) := by
  have hAdv : (idealDeliverM.handle (.inr q)).run (idealDeliverSt s) =
      pure (.inr none, idealDeliverSt ((s.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2) := by
    refine (execMachine_handle_inr (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim 0 ∅ q
      (idealDeliverSt s)).trans ?_
    uc_norm [idealDeliverSim, queryNet, liftNet, corruptRouter_handle_inr_inr, fAuthGMW,
      IdealFunctionality.toProtocol, idealDeliverSt]
  rw [queryAdv, Machine.runFrom_bind, Machine.runFrom_query, hAdv, pure_bind]

-- Closed non-vacuous ideal-world witness: when both honest parties participate in `fAuthGMW 2`
-- with `cap = fun _ => 1`, `idealDeliverSim` makes `honestEnv` output `true` with probability `1`
-- for both `b = false` and `b = true` on `openWire 0`.
private example (b : Bool) :
    (exec (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim ∅
      (honestEnv Unit fun _ =>
        { preSched := []
          inputs := [(0, .commitInput 0 0 b), (1, .commitInput 0 0 false),
            (0, .openTo 0 1), (1, .openTo 0 1)]
          postSched := [(0, 1)]
          target := 1
          poll := .openWire 0
          pred := hasOpenedBit b }) 0 []).eval = PMF.pure true := by
  have hInit : idealDeliverM.init = pure (idealDeliverSt { cap := 1, canAbort := false }) :=
    execMachine_ideal_init_of_pure_pair (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅ rfl rfl
  rw [exec, Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample idealDeliverM.init >>= fun st =>
    Prod.fst <$> idealDeliverM.runFrom _ st)).eval = PMF.pure true
  rw [hInit, ProbOracleComp.sample_pure, pure_bind]
  simp only [honestEnv, runHonestSched, runHonestInputs, bind_assoc, pure_bind]
  rw [idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepIn,
    idealDeliver_stepAdv]
  dsimp only
  rw [pure_bind, idealDeliver_stepIn, Machine.runFrom_pure]
  have hres :
      (((((((AuthGMWState.onInput 0 (.commitInput 0 0 b)
        ({ cap := 1 } : AuthGMWState 2)).2.onInput 1
        (.commitInput 0 0 false)).2.onInput 0 (.openTo 0 1)).2.onInput 1
        (.openTo 0 1)).2.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2.onInput 1 (.queryOpen 0)).1 = some (.opened b) := by
    cases b <;> simp [AuthGMWState.onInput, AuthGMWState.onBackdoor, AuthGMWState.evalWireOp,
      AuthGMWWireOp.inBounds, Fin.forall_fin_two]
  simp [AuthGMWPoll.toInput, hres, hasOpenedBit]

-- Closed non-vacuous ideal-world witness for `wire 0` (`hasWireReady`) on `fAuthGMW 2`.
private example :
    (exec (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim ∅
      (honestEnv Unit fun _ =>
        { preSched := []
          inputs := [(0, .commitInput 0 0 true), (1, .commitInput 0 0 false)]
          postSched := [(0, 1)]
          target := 1
          poll := .wire 0
          pred := hasWireReady }) 0 []).eval = PMF.pure true := by
  have hInit : idealDeliverM.init = pure (idealDeliverSt { cap := 1, canAbort := false }) :=
    execMachine_ideal_init_of_pure_pair (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅ rfl rfl
  rw [exec, Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample idealDeliverM.init >>= fun st =>
    Prod.fst <$> idealDeliverM.runFrom _ st)).eval = PMF.pure true
  rw [hInit, ProbOracleComp.sample_pure, pure_bind]
  simp only [honestEnv, runHonestSched, runHonestInputs, bind_assoc, pure_bind]
  rw [idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepAdv]
  dsimp only
  rw [pure_bind, idealDeliver_stepIn, Machine.runFrom_pure]
  have hres :
      (((((AuthGMWState.onInput 0 (.commitInput 0 0 true)
        ({ cap := 1 } : AuthGMWState 2)).2.onInput 1
        (.commitInput 0 0 false)).2.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2.onInput 1 (.queryWire 0)).1 = some .wireReady := by
    simp [AuthGMWState.onInput, AuthGMWState.onBackdoor, AuthGMWState.evalWireOp,
      AuthGMWWireOp.inBounds, Fin.forall_fin_two]
  simp [AuthGMWPoll.toInput, hres, hasWireReady]

end Cslib.Crypto.Protocols.UC.AuthGMWImpossibility
