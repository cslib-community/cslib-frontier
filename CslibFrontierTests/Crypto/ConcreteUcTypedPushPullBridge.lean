/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete

/-!
# Concrete tests for `UC.TypedPush.PullBridgeConcrete`

Exercises all seven public declarations in `UC.TypedPush.PullBridgeConcrete`:
`ucPullBridgeFuel`, `isBounded_ucProtoComp`, `isQueryBounded_ucEnvComp_handle`,
`isQueryBounded_ucAdvComp_handle`, `isQueryBounded_step_ucTypedPushSystem`,
`isQueryBounded_run_ucTypedPushSystem`, and `eval_run_ucTypedPushSystem_none_eq_zero`, across both
`C = ∅` and `C = {(0 : Fin 1)}` and a coin-flipping environment distinguishing the sufficient
scheduler step budget (`ucPullBridgeFuel 1 1 = 5`) from total sampling calls (`tZ = 2`), since
private draws inside an activation do not consume extra scheduler steps.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcTypedPushPullBridge

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.TypedPush

private def echoProto : Protocol 1 Unit Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, ()) => pure (some true)
        | .inr b => pure (!b) }

private def netEchoAdv : ExecAdversary 1 Unit Bool Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () =>
        ProbOracleComp.query (.inr false) >>= fun _ => pure (true, ()) }

private theorem netEchoAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (netEchoAdv κ C).IsBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure () 1, fun () () => by
    change OracleComp.IsCostBounded (fun _ => 1)
      (OracleComp.query (spec := probOracleSpec
        (netSpec (RoutedNetQ 1 Unit Bool) (RoutedNetR Bool Bool))) (.inr (.inr false)) >>=
        fun _ => pure (true, ())) 1
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec
      (netSpec (RoutedNetQ 1 Unit Bool) (RoutedNetR Bool Bool))) (.inr (.inr false))).bind
        fun _ => OracleComp.IsCostBounded.pure (true, ()) 0).mono (by omega)⟩

private def coinQueryEnv : Environment 1 Unit Bool Unit Bool :=
  fun _ _ =>
    ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun c =>
      if c.val == 0 then
        ProbOracleComp.query (.inr ()) >>= fun _ => pure true
      else
        pure false

private theorem coinQueryEnv_totalBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (coinQueryEnv κ z) 2 := by
  have hbranch : ∀ c : Fin 2, OracleComp.IsQueryBounded
      (if c.val == 0 then
        ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool) (.inr ()) >>=
          fun _ => pure true
      else pure false) 1 := fun c => by
    split_ifs
    · change OracleComp.IsCostBounded (fun _ => 1)
        (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool))
          (.inr (.inr ())) >>= fun _ => pure true) 1
      exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool)) (.inr (.inr ()))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0
    · exact OracleComp.IsCostBounded.pure false 1
  change OracleComp.IsCostBounded (fun _ => 1)
    (PFunctor.FreeM.liftBind (Sum.inl 1) fun c =>
      if c.val == 0 then
        ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool) (.inr ()) >>=
          fun _ => pure true
      else pure false) 2
  exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, hbranch⟩

private theorem coinQueryEnv_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (coinQueryEnv κ z) 1 := by
  have h1 := ProbOracleComp.IsQueryBounded.sample
    (spec := execSpec 1 Unit Bool Unit Bool) (ProbComp.unifFin 1)
  refine (h1.bind fun c => ?_).mono (Nat.zero_add 1).le
  split_ifs
  · change OracleComp.IsCostBounded (fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
      (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool))
        (.inr (.inr ())) >>= fun _ => pure true) 1
    exact ((OracleComp.IsCostBounded.query (cost := fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool)) (.inr (.inr ()))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact OracleComp.IsCostBounded.pure false 1

private theorem concrete_budgets_and_completion (κ : ℕ) (z : List Bool) :
    (ucProtoComp echoProto κ ∅).IsBounded 0 ∧
      (ucProtoComp echoProto κ {(0 : Fin 1)}).IsBounded 0 ∧
      ((ucEnvComp coinQueryEnv κ).handle (.start z) none).IsQueryBounded 2 ∧
      ((ucAdvComp netEchoAdv κ {(0 : Fin 1)}).handle ⟨.advQuery, ()⟩ (.idle ())).IsQueryBounded 1 ∧
      (step (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} coinQueryEnv κ)
        (SchedulerState.initial z)
        (SystemState.mk none (fun j =>
          match j with | .adv => .idle () | .proto => ()))).IsQueryBounded 2 ∧
      (run (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} coinQueryEnv κ) z
        (ucPullBridgeFuel 1 1)).IsQueryBounded 11 ∧
      (run (ucTypedPushSystem echoProto netEchoAdv ∅ coinQueryEnv κ) z
        (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      (run (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} coinQueryEnv κ) z
        (ucPullBridgeFuel 1 1)).eval none = 0 := by
  have hP0 : (echoProto κ ∅).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hP1 : (echoProto κ {(0 : Fin 1)}).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hA : (netEchoAdv κ {(0 : Fin 1)}).IsBounded 1 := netEchoAdv_isBounded κ {(0 : Fin 1)}
  have hE := isQueryBounded_ucEnvComp_handle (Z := coinQueryEnv) (κ := κ) (tZ := 2)
    (d := .start z) (sE := none)
    (fun z' hz => by
      cases hz
      exact coinQueryEnv_totalBounded κ z)
    (fun _ _ h => by cases h)
  have hAdv := isQueryBounded_ucAdvComp_handle hA ⟨.advQuery, ()⟩ (.idle ()) (fun _ h => by
    cases h)
  let st₀ : SystemState (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} coinQueryEnv κ) :=
    SystemState.mk none (fun j => match j with | .adv => .idle () | .proto => ())
  have hStep := isQueryBounded_step_ucTypedPushSystem hP1 hA
    (coinQueryEnv_totalBounded κ z) (SchedulerState.initial z, st₀)
    ⟨(fun _ hz => by
      cases hz
      rfl), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  have hRun := isQueryBounded_run_ucTypedPushSystem hP1 hA (coinQueryEnv_totalBounded κ z)
    (ucPullBridgeFuel 1 1)
  have hAext : ∀ (C : Finset (Fin 1)) (q : Unit) (s : (netEchoAdv κ C).State),
      ProbOracleComp.IsQueryBounded (((netEchoAdv κ C).handle q).run s) 1 := fun C q s =>
    ((netEchoAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp
  have hComp0 := eval_run_ucTypedPushSystem_none_eq_zero echoProto netEchoAdv ∅ coinQueryEnv κ z
    (coinQueryEnv_extBounded κ z) (hAext ∅) le_rfl
  have hComp1 := eval_run_ucTypedPushSystem_none_eq_zero echoProto netEchoAdv {(0 : Fin 1)}
    coinQueryEnv κ z (coinQueryEnv_extBounded κ z) (hAext {(0 : Fin 1)}) le_rfl
  exact ⟨isBounded_ucProtoComp hP0, isBounded_ucProtoComp hP1, hE.1, hAdv.1, hStep.1, hRun,
    hComp0, hComp1⟩

end CslibFrontierTests.Crypto.ConcreteUcTypedPushPullBridge
