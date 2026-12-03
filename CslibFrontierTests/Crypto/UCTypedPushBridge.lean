/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge

/-!
# Tests for Statically Typed Pull-to-Push Bridge (`UC.TypedPush.PullBridge`)

End-to-end test suite exercising `Cslib.Crypto.Protocols.UC.TypedPush`:

* **Step-by-step concrete execution on `fauth`**: verifies exact 13-step `runTrace`, `run`,
  `exec`, decision stability for all `fuel ≥ 13`, under-fueled timeout at `fuel = 12`, static
  corruption separation (`C = ∅` vs. `C = {0}`), and agreement with `UC.exec` via
  `eval_exec_ucTypedPushSystem`.
* **Reachable port-capability isolation**: exhibits the genuinely reachable `fuel = 1`
  (`.partyQuery`) and `fuel = 4` (`.netQuery`) states of the honest `fauth` run and applies
  `support_pushWiring_proto_partyQuery_from_env` and
  `support_pushWiring_proto_netQuery_from_adv` to verify their wire-log senders.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPushBridge

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Concrete 13-step `fauth` typed-push execution and separation -/

private def authDom : ℕ → List Bool → Bool :=
  fun κ w => decide (w.length = κ)

private def authAdv :
    UC.ExecAdversary 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool))
      Bool (Option (List Bool)) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | false => fun s => do
        let r ← UC.queryNet (.inr .leak)
        match r with
        | .inr w => return (w, s)
        | .inl _ => return (none, s)
      | true => fun s => do
        let r ← UC.queryNet (.inr .release)
        match r with
        | .inr w => return (w, s)
        | .inl _ => return (none, s)
  }

private theorem authAdv_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (authAdv κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  cases q with
  | false =>
    refine OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr UC.AuthBackdoor.leak)) _ 0
      fun r => ?_
    cases r <;> exact .pure _ 0
  | true =>
    refine OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr UC.AuthBackdoor.release)) _ 0
      fun r => ?_
    cases r <;> exact .pure _ 0

private def authEnv (w : List Bool) :
    UC.Environment 2 UC.AuthInput (List Bool) Bool (Option (List Bool)) :=
  fun _ _ => do
    let _ ← UC.queryParty (0 : Fin 2) (.send w)
    let leaked ← UC.queryAdv false
    let _ ← UC.queryAdv true
    let recvd ← UC.queryParty (1 : Fin 2) .recv
    return decide (leaked = some w ∧ recvd = some w)

private theorem authEnv_isQueryBounded (w : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (authEnv w κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

private def expectedAuthTrace : List (Option PushRole) :=
  [none, some .proto, none, some .adv, some .proto, some .adv, none, some .adv, some .proto,
    some .adv, none, some .proto, none]

private def authEnvEndCont (leaked : Option (List Bool)) :
    Option (List Bool) →
      ProbOracleComp (UC.execSpec 2 UC.AuthInput (List Bool) Bool (Option (List Bool))) Bool :=
  fun recvd => pure (decide (leaked = some [true, false] ∧ recvd = some [true, false]))

private def authEnvAfterLeakCont :
    Option (List Bool) →
      ProbOracleComp (UC.execSpec 2 UC.AuthInput (List Bool) Bool (Option (List Bool))) Bool :=
  fun leaked => do
    let _ ← UC.queryAdv true
    let recvd ← UC.queryParty (1 : Fin 2) .recv
    return decide (leaked = some [true, false] ∧ recvd = some [true, false])

private def authEnvAfterSendCont :
    Option (List Bool) →
      ProbOracleComp (UC.execSpec 2 UC.AuthInput (List Bool) Bool (Option (List Bool))) Bool :=
  fun _ => UC.queryAdv false >>= authEnvAfterLeakCont

private def expectedAuthStep1Sched :
    SchedulerState (ucEnvSig 2 UC.AuthInput (List Bool) Bool (Option (List Bool)))
      (ucNodeSig 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool)) Bool
        (Option (List Bool))) where
  token := .node .proto ⟨.partyQuery, (0, .send [true, false])⟩
  halted := ∅
  trace := [none]
  wireLog := [.fromEnv .partyQuery (0, .send [true, false])]
  output := none

private def expectedAuthStep4Sched :
    SchedulerState (ucEnvSig 2 UC.AuthInput (List Bool) Bool (Option (List Bool)))
      (ucNodeSig 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool)) Bool
        (Option (List Bool))) where
  token := .node .proto ⟨.netQuery, .inr .leak⟩
  halted := ∅
  trace := [none, some .proto, none, some .adv]
  wireLog :=
    [ .fromEnv .partyQuery (0, .send [true, false]),
      .fromNode .proto .partyReply none,
      .fromEnv .advQuery false,
      .fromNode .adv .netQuery (.inr .leak) ]
  output := none

private def expectedAuthStep6Sched :
    SchedulerState (ucEnvSig 2 UC.AuthInput (List Bool) Bool (Option (List Bool)))
      (ucNodeSig 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool)) Bool
        (Option (List Bool))) where
  token := .env (.deliver ⟨.advReply, some [true, false]⟩)
  halted := ∅
  trace := [none, some .proto, none, some .adv, some .proto, some .adv]
  wireLog :=
    [ .fromEnv .partyQuery (0, .send [true, false]),
      .fromNode .proto .partyReply none,
      .fromEnv .advQuery false,
      .fromNode .adv .netQuery (.inr .leak),
      .fromNode .proto .netReply (.inr (some [true, false])),
      .fromNode .adv .advReply (some [true, false]) ]
  output := none

private def expectedAuthMidSched :
    SchedulerState (ucEnvSig 2 UC.AuthInput (List Bool) Bool (Option (List Bool)))
      (ucNodeSig 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool)) Bool
        (Option (List Bool))) where
  token := .env (.deliver ⟨.partyReply, some [true, false]⟩)
  halted := ∅
  trace := [none, some .proto, none, some .adv, some .proto, some .adv, none,
    some .adv, some .proto, some .adv, none, some .proto]
  wireLog :=
    [ .fromEnv .partyQuery (0, .send [true, false]),
      .fromNode .proto .partyReply none,
      .fromEnv .advQuery false,
      .fromNode .adv .netQuery (.inr .leak),
      .fromNode .proto .netReply (.inr (some [true, false])),
      .fromNode .adv .advReply (some [true, false]),
      .fromEnv .advQuery true,
      .fromNode .adv .netQuery (.inr .release),
      .fromNode .proto .netReply (.inr none),
      .fromNode .adv .advReply none,
      .fromEnv .partyQuery (1, .recv),
      .fromNode .proto .partyReply (some [true, false]) ]
  output := none

private theorem auth_honest_step1 (z : List Bool) (f : ℕ) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    runFrom S (f + 1) (SchedulerState.initial z)
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } =
      runFrom S f expectedAuthStep1Sched
        { env := some ⟨.inl (0, .send [true, false]), authEnvAfterSendCont⟩
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } := by
  intro S
  rw [runFrom_succ_env_of_pure S f rfl rfl rfl]
  rfl

private theorem auth_honest_step4 (z : List Bool) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    ∃ st₄ : SystemState S,
      runFrom S 4 (SchedulerState.initial z)
          { env := none
            node
              | .adv => .idle PUnit.unit
              | .proto => ({ secParam := 2 } : UC.AuthState) } =
        pure (expectedAuthStep4Sched, st₄) := by
  intro S
  refine ⟨?st₄, ?_⟩
  swap
  · rw [show (4 : ℕ) = 3 + 1 by rfl, auth_honest_step1 z 3,
      runFrom_succ_node_of_pure S 2 rfl rfl (Finset.notMem_empty _)
        (i := .proto) (out := PushOutcome.emit PushProtoOut.partyReply none)
        (s' := ({ secParam := 2, slot := { msg := some [true, false], released := false } } :
          UC.AuthState))
        (by simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
              UC.corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _),
              UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.input, UC.AuthSlot.submit,
              authDom]
            dsimp only [StateT.run]
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.isNone_none,
              ↓reduceIte, ProbOracleComp.sample_pure, bind_pure_comp]
            erw [UC.Machine.closeProgram_pure]
            rfl),
      runFrom_succ_env_of_pure S 1 rfl rfl (by rfl),
      runFrom_succ_node_of_pure S 0 rfl rfl (Finset.notMem_empty _) (by rfl),
      runFrom_zero]
    rfl

private theorem auth_honest_step6 (z : List Bool) (f : ℕ) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    runFrom S (f + 6) (SchedulerState.initial z)
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } =
      runFrom S f expectedAuthStep6Sched
        { env := some ⟨.inr false, authEnvAfterLeakCont⟩
          node
            | .adv => .idle PUnit.unit
            | .proto =>
              ({ secParam := 2, slot := { msg := some [true, false], released := false } } :
                UC.AuthState) } := by
  intro S
  rw [show f + 6 = (f + 5) + 1 by omega, auth_honest_step1 z (f + 5),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.partyReply none)
      (s' := ({ secParam := 2, slot := { msg := some [true, false], released := false } } :
        UC.AuthState))
      (by simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
            UC.corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _),
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.input, UC.AuthSlot.submit,
            authDom]
          dsimp only [StateT.run]
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.isNone_none,
            ↓reduceIte, ProbOracleComp.sample_pure, bind_pure_comp]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_env_of_pure S _ rfl rfl (by rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.netReply (.inr (some [true, false])))
      (s' := ({ secParam := 2, slot := { msg := some [true, false], released := false } } :
        UC.AuthState))
      (by simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update, UC.corruptRouter_handle_inr_inr,
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.backdoor]
          dsimp only [StateT.run, Functor.map, StateT.map]
          simp only [ProbOracleComp.sample_pure, reduceCtorEq, ↓reduceDIte,
            bind_pure_comp, map_pure]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _) (by rfl)]
  congr 1
  dsimp only [SystemState.updateNode]
  refine congrArg (SystemState.mk (S := S) (some ⟨.inr false, authEnvAfterLeakCont⟩))
    (funext fun j => ?_)
  cases j <;> rfl

private theorem auth_honest_runFrom_prefix (z : List Bool) (f : ℕ) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    runFrom S (f + 12) (SchedulerState.initial z)
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } =
      runFrom S f expectedAuthMidSched
        { env := some ⟨.inl (1, .recv), authEnvEndCont (some [true, false])⟩
          node
            | .adv => .idle PUnit.unit
            | .proto =>
              ({ secParam := 2, slot := { msg := some [true, false], released := true } } :
                UC.AuthState) } := by
  intro S
  rw [show f + 12 = (f + 6) + 6 by omega, auth_honest_step6 z (f + 6),
    runFrom_succ_env_of_pure S _ rfl rfl
      (d := .deliver ⟨.advReply, some [true, false]⟩) (by rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.netReply (.inr none))
      (s' := ({ secParam := 2, slot := { msg := some [true, false], released := true } } :
        UC.AuthState))
      (by simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update, UC.corruptRouter_handle_inr_inr,
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.backdoor,
            UC.AuthSlot.release]
          dsimp only [StateT.run, Functor.map, StateT.map]
          simp only [ProbOracleComp.sample_pure, reduceCtorEq, ↓reduceDIte,
            Option.isSome_some, ↓reduceIte, bind_pure_comp, map_pure]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_env_of_pure S _ rfl rfl
      (d := .deliver ⟨.advReply, none⟩) (by rfl),
    runFrom_succ_node_of_pure S _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.partyReply (some [true, false]))
      (s' := ({ secParam := 2, slot := { msg := some [true, false], released := true } } :
        UC.AuthState))
      (by simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update,
            UC.corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _),
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.input, UC.AuthSlot.read]
          dsimp only [StateT.run]
          simp only [Fin.isValue, ProbOracleComp.sample_pure, ↓reduceIte, reduceCtorEq,
            ↓reduceDIte, bind_pure_comp]
          erw [UC.Machine.closeProgram_pure]
          rfl)]
  congr 1
  dsimp only [SystemState.updateNode]
  refine congrArg (SystemState.mk (S := S)
    (some ⟨.inl (1, .recv), authEnvEndCont (some [true, false])⟩)) (funext fun j => ?_)
  cases j <;> rfl

private theorem fauth_typedPush_trace_and_exec (z : List Bool) (extra : ℕ) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    (runTrace S z (13 + extra)).eval = PMF.pure (expectedAuthTrace, some true) ∧
      (run S z (13 + extra)).eval = PMF.pure (some true) ∧
      (exec S z (13 + extra)).eval = PMF.pure true ∧
      (UC.exec (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2 z).eval =
        PMF.pure true := by
  intro S
  let st₀ : SystemState S :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  let stF : SystemState S :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto =>
          ({ secParam := 2, slot := { msg := some [true, false], released := true } } :
            UC.AuthState) }
  have hNode : ∀ i, (S.comp i).init = pure (st₀.node i) := by
    intro i; cases i <;> rfl
  have hF : runFrom S (13 + extra) (SchedulerState.initial z) st₀ =
      pure ({ expectedAuthMidSched with
        trace := expectedAuthTrace, output := some true }, stF) := by
    rw [show 13 + extra = (extra + 1) + 12 by omega, auth_honest_runFrom_prefix z (extra + 1),
      runFrom_succ_env_of_pure S extra rfl rfl (by rfl), runFrom_of_output_isSome S extra rfl]
    rfl
  have hEx : (exec S z (13 + extra)).eval = PMF.pure true := by
    rw [eval_exec, eval_run, eval_initSystem_of_pure S st₀ rfl hNode, PMF.pure_bind, hF,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
    rfl
  refine ⟨?_, ?_, hEx, ?_⟩
  · simp only [runTrace, ProbComp.eval_map,
      eval_runFull_of_pure_init S z (13 + extra) st₀ rfl hNode, hF,
      ProbComp.eval_pure, PMF.pure_map]
  · rw [eval_run, eval_initSystem_of_pure S st₀ rfl hNode, PMF.pure_bind, hF,
      ProbComp.eval_pure, PMF.pure_map]
  · have hEq := eval_exec_ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅
      (authEnv [true, false]) 2 z (authEnv_isQueryBounded [true, false] 2 z)
      (authAdv_isBounded 2 ∅) (by omega : 2 * 4 * (1 + 1) + 1 ≤ 13 + (extra + 4))
    have hStab : (exec S z (13 + (extra + 4))).eval = (exec S z (13 + extra)).eval := by
      have hNone : (run S z (13 + extra)).eval none = 0 := by
        rw [eval_run, eval_initSystem_of_pure S st₀ rfl hNode, PMF.pure_bind, hF,
          ProbComp.eval_pure, PMF.pure_map]
        simp [PMF.pure_apply]
      exact eval_exec_eq_of_none_eq_zero S z hNone (by omega)
    exact hEq.symm.trans (hStab.trans hEx)

private theorem fauth_typedPush_underfueled (z : List Bool) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    (run S z 12).eval = PMF.pure none ∧ (exec S z 12).eval = PMF.pure false := by
  intro S
  let st₀ : SystemState S :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  let stMid : SystemState S :=
    { env := some ⟨.inl (1, .recv), authEnvEndCont (some [true, false])⟩
      node
        | .adv => .idle PUnit.unit
        | .proto =>
          ({ secParam := 2, slot := { msg := some [true, false], released := true } } :
            UC.AuthState) }
  have hNode : ∀ i, (S.comp i).init = pure (st₀.node i) := by
    intro i; cases i <;> rfl
  have h12 : (runFrom S 12 (SchedulerState.initial z) st₀).eval =
      PMF.pure (expectedAuthMidSched, stMid) := by
    rw [show (12 : ℕ) = 0 + 12 by rfl, auth_honest_runFrom_prefix z 0, runFrom_zero,
      ProbComp.eval_pure]
  refine ⟨?_, ?_⟩
  · rw [eval_run, eval_initSystem_of_pure S st₀ rfl hNode, PMF.pure_bind, h12, PMF.pure_map]
    rfl
  · rw [eval_exec, eval_run, eval_initSystem_of_pure S st₀ rfl hNode, PMF.pure_bind, h12,
      PMF.pure_map, PMF.pure_map]
    rfl

private def expectedCorrupt0Step6Sched :
    SchedulerState (ucEnvSig 2 UC.AuthInput (List Bool) Bool (Option (List Bool)))
      (ucNodeSig 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool)) Bool
        (Option (List Bool))) where
  token := .env (.deliver ⟨.advReply, none⟩)
  halted := ∅
  trace := [none, some .proto, none, some .adv, some .proto, some .adv]
  wireLog :=
    [ .fromEnv .partyQuery (0, .send [true, false]),
      .fromNode .proto .partyReply none,
      .fromEnv .advQuery false,
      .fromNode .adv .netQuery (.inr .leak),
      .fromNode .proto .netReply (.inr none),
      .fromNode .adv .advReply none ]
  output := none

private theorem auth_corrupt0_step6 (z : List Bool) (f : ℕ) :
    let S_cor := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv {0}
      (authEnv [true, false]) 2
    runFrom S_cor (f + 6) (SchedulerState.initial z)
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } =
      runFrom S_cor f expectedCorrupt0Step6Sched
        { env := some ⟨.inr false, authEnvAfterLeakCont⟩
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } := by
  intro S_cor
  rw [runFrom_succ_env_of_pure S_cor _ rfl rfl rfl,
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.partyReply none)
      (s' := ({ secParam := 2 } : UC.AuthState))
      (by simp only [S_cor, ucTypedPushSystem, execSystem, ucProtoComp,
            UC.corruptRouter_handle_inl_of_mem _ _ (Finset.mem_singleton_self _)]
          dsimp only [StateT.run, Pure.pure, StateT.pure]
          simp),
    runFrom_succ_env_of_pure S_cor _ rfl rfl (by rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.netReply (.inr none))
      (s' := ({ secParam := 2 } : UC.AuthState))
      (by simp only [S_cor, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update, UC.corruptRouter_handle_inr_inr,
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.backdoor]
          dsimp only [StateT.run, Functor.map, StateT.map]
          simp only [Fin.isValue, ProbOracleComp.sample_pure, reduceCtorEq, ↓reduceDIte,
            bind_pure_comp, map_pure]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _) (by rfl)]
  congr 1
  dsimp only [SystemState.updateNode]
  refine congrArg (SystemState.mk (S := S_cor) (some ⟨.inr false, authEnvAfterLeakCont⟩))
    (funext fun j => ?_)
  cases j <;> rfl

private theorem auth_corrupt0_runFrom_prefix (z : List Bool) (f : ℕ) :
    let S_cor := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv {0}
      (authEnv [true, false]) 2
    runFrom S_cor (f + 13) (SchedulerState.initial z)
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } =
      runFrom S_cor f
        { token := .env (.deliver ⟨.partyReply, none⟩)
          halted := ∅
          trace := expectedAuthTrace
          wireLog :=
            [ .fromEnv .partyQuery (0, .send [true, false]),
              .fromNode .proto .partyReply none,
              .fromEnv .advQuery false,
              .fromNode .adv .netQuery (.inr .leak),
              .fromNode .proto .netReply (.inr none),
              .fromNode .adv .advReply none,
              .fromEnv .advQuery true,
              .fromNode .adv .netQuery (.inr .release),
              .fromNode .proto .netReply (.inr none),
              .fromNode .adv .advReply none,
              .fromEnv .partyQuery (1, .recv),
              .fromNode .proto .partyReply none ]
          output := some false }
        { env := none
          node
            | .adv => .idle PUnit.unit
            | .proto => ({ secParam := 2 } : UC.AuthState) } := by
  intro S_cor
  rw [show f + 13 = (f + 7) + 6 by omega, auth_corrupt0_step6 z (f + 7),
    runFrom_succ_env_of_pure S_cor _ rfl rfl (by rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.netReply (.inr none))
      (s' := ({ secParam := 2 } : UC.AuthState))
      (by simp only [S_cor, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update, UC.corruptRouter_handle_inr_inr,
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.backdoor,
            UC.AuthSlot.release]
          dsimp only [StateT.run, Functor.map, StateT.map]
          simp only [Fin.isValue, ProbOracleComp.sample_pure, reduceCtorEq, ↓reduceDIte,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, map_pure]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_env_of_pure S_cor _ rfl rfl (by rfl),
    runFrom_succ_node_of_pure S_cor _ rfl rfl (Finset.notMem_empty _)
      (i := .proto) (out := PushOutcome.emit PushProtoOut.partyReply none)
      (s' := ({ secParam := 2 } : UC.AuthState))
      (by simp only [S_cor, ucTypedPushSystem, execSystem, ucProtoComp,
            SystemState.updateNode, Function.update,
            UC.corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset _)),
            UC.IdealFunctionality.toProtocol, UC.fauth, UC.AuthState.input, UC.AuthSlot.read]
          dsimp only [StateT.run]
          simp only [Fin.isValue, ProbOracleComp.sample_pure, ↓reduceIte, reduceCtorEq,
            ↓reduceDIte, Bool.false_eq_true, bind_pure_comp]
          erw [UC.Machine.closeProgram_pure]
          rfl),
    runFrom_succ_env_of_pure S_cor _ rfl rfl
      (out := .decide false) (e' := none)
      (by dsimp only [S_cor, ucTypedPushSystem, execSystem, ucEnvComp,
            SystemState.updateNode, UC.advance, ucEnvAction]
          simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
          rfl)]
  congr 1
  dsimp only [SystemState.updateNode]
  refine congrArg (SystemState.mk (S := S_cor) none) (funext fun j => ?_)
  cases j <;> rfl

private theorem fauth_typedPush_corrupt0_separates (z : List Bool) (extra : ℕ) :
    let S_hon := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅
      (authEnv [true, false]) 2
    let S_cor := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv {0}
      (authEnv [true, false]) 2
    (exec S_cor z (13 + extra)).eval = PMF.pure false ∧
      (exec S_hon z (13 + extra)).eval ≠ (exec S_cor z (13 + extra)).eval := by
  intro S_hon S_cor
  let st₀ : SystemState S_cor :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  have hNode : ∀ i, (S_cor.comp i).init = pure (st₀.node i) := by
    intro i; cases i <;> rfl
  have hF : runFrom S_cor (13 + extra) (SchedulerState.initial z) st₀ =
      pure ({ token := .env (.deliver ⟨.partyReply, none⟩)
              halted := ∅
              trace := expectedAuthTrace
              wireLog :=
                [ .fromEnv .partyQuery (0, .send [true, false]),
                  .fromNode .proto .partyReply none,
                  .fromEnv .advQuery false,
                  .fromNode .adv .netQuery (.inr .leak),
                  .fromNode .proto .netReply (.inr none),
                  .fromNode .adv .advReply none,
                  .fromEnv .advQuery true,
                  .fromNode .adv .netQuery (.inr .release),
                  .fromNode .proto .netReply (.inr none),
                  .fromNode .adv .advReply none,
                  .fromEnv .partyQuery (1, .recv),
                  .fromNode .proto .partyReply none ]
              output := some false }, st₀) := by
    rw [show 13 + extra = extra + 13 by omega, auth_corrupt0_runFrom_prefix z extra,
      runFrom_of_output_isSome S_cor extra rfl]
  have hCor : (exec S_cor z (13 + extra)).eval = PMF.pure false := by
    rw [eval_exec, eval_run, eval_initSystem_of_pure S_cor st₀ rfl hNode, PMF.pure_bind, hF,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
    rfl
  obtain ⟨_, _, hHon, _, _⟩ := fauth_typedPush_trace_and_exec z extra
  refine ⟨hCor, fun heq => ?_⟩
  rw [hHon, hCor] at heq
  have h := congrArg (fun p : PMF Bool => p true) heq
  simp [PMF.pure_apply] at h

/-! ### Reachable port-capability isolation on `fauth` -/

private theorem fauth_fuel1_partyQuery_from_env (z : List Bool) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    ∃ st₁ : SystemState S,
      (expectedAuthStep1Sched, st₁) ∈ (runFull S z 1).eval.support ∧
        ∃ e, expectedAuthStep1Sched.wireLog.getLast? = some e ∧
          expectedAuthStep1Sched.token =
            e.toToken (ucWiring 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool))
              Bool (Option (List Bool))) ∧
          e.sender = none ∧
          e = .fromEnv .partyQuery (0, .send [true, false]) := by
  intro S
  let st₀ : SystemState S :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  let st₁ : SystemState S :=
    { env := some ⟨.inl (0, .send [true, false]), authEnvAfterSendCont⟩
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  have hNode : ∀ i, (S.comp i).init = pure (st₀.node i) := by
    intro i; cases i <;> rfl
  have hmem : (expectedAuthStep1Sched, st₁) ∈ (runFull S z 1).eval.support := by
    rw [eval_runFull_of_pure_init S z 1 st₀ rfl hNode,
      show (1 : ℕ) = 0 + 1 by rfl, auth_honest_step1 z 0, runFrom_zero, ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨e, heLast, heTok, heSend⟩ := support_pushWiring_proto_partyQuery_from_env
    S rfl z 1 ((0 : Fin 2), .send [true, false]) hmem rfl
  have heEq : e = .fromEnv .partyQuery (0, .send [true, false]) := by
    change some (.fromEnv .partyQuery (0, .send [true, false])) = some e at heLast
    exact (Option.some.inj heLast).symm
  exact ⟨st₁, hmem, e, heLast, heTok, heSend, heEq⟩

private theorem fauth_fuel4_netQuery_from_adv (z : List Bool) :
    let S := ucTypedPushSystem (UC.fauth authDom).toProtocol authAdv ∅ (authEnv [true, false]) 2
    ∃ st₄ : SystemState S,
      (expectedAuthStep4Sched, st₄) ∈ (runFull S z 4).eval.support ∧
        ∃ e, expectedAuthStep4Sched.wireLog.getLast? = some e ∧
          expectedAuthStep4Sched.token =
            e.toToken (ucWiring 2 UC.AuthInput (List Bool) UC.AuthBackdoor (Option (List Bool))
              Bool (Option (List Bool))) ∧
          e.sender = some .adv ∧
          e = .fromNode .adv .netQuery (.inr .leak) := by
  intro S
  let st₀ : SystemState S :=
    { env := none
      node
        | .adv => .idle PUnit.unit
        | .proto => ({ secParam := 2 } : UC.AuthState) }
  have hNode : ∀ i, (S.comp i).init = pure (st₀.node i) := by
    intro i; cases i <;> rfl
  obtain ⟨st₄, hstep4⟩ := auth_honest_step4 z
  have hmem : (expectedAuthStep4Sched, st₄) ∈ (runFull S z 4).eval.support := by
    rw [eval_runFull_of_pure_init S z 4 st₀ rfl hNode, hstep4, ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨e, heLast, heTok, heSend⟩ := support_pushWiring_proto_netQuery_from_adv
    S rfl z 4 (.inr .leak) hmem rfl
  have heEq : e = .fromNode .adv .netQuery (.inr .leak) := by
    change some (.fromNode .adv .netQuery (.inr .leak)) = some e at heLast
    exact (Option.some.inj heLast).symm
  exact ⟨st₄, hmem, e, heLast, heTok, heSend, heEq⟩

end CslibFrontierTests.Crypto.UCTypedPushBridge
