/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentDefs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Execution Laws for Native Push Commitment Impossibility

This module proves the exact real, ideal, and man-in-the-middle equivocation execution laws in
`pushExec` for the native four-emission environments `pushCorruptReceiverEnv` (`C = {1}`) and
`pushCorruptCommitterEnv` (`C = {0}`) defined in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentDefs.lean`.

It is consumed by `CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/Commitment.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_ucPush_eq_bind`: unfolds
  `pushExec (ucPushProtocol π C)` into sequential binds of the initializers followed by `runFrom`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_real_pushCorruptReceiverEnv`: real execution
  with `C = {1}` and `pushDummyAdversary` equals `scheme.acceptGame κ b`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_fcom_pushCorruptReceiverEnv`: ideal execution
  with `fcom`, `C = {1}`, and any cascade-bounded native push simulator `S₁` equals the pull-model
  execution with `pullOfPushSim S₁ t₁`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom`:
  man-in-the-middle equivocation identity between the corrupted-committer real execution (`C = {0}`)
  and the corrupted-receiver ideal execution (`C = {1}`) with native push simulator `S₁`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section ExecutionLaws

private def ucState {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State) :
    SystemState (execSystem (ucProtoComp P κ C) A Z) := ⟨sE, fun i => PushRole.casesOn i sA sP⟩

private theorem updateNode_uc_adv {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (sE : Z.State) (sA sA' : A.State)
    (sP : (P κ C).State) :
    (ucState P κ C A Z sE sA sP).updateNode PushRole.adv sA' = ucState P κ C A Z sE sA' sP :=
  congrArg (SystemState.mk (S := execSystem (ucProtoComp P κ C) A Z) sE) (funext fun i => by
    cases i
    · exact SystemState.updateNode_node_self (ucState P κ C A Z sE sA sP) PushRole.adv sA'
    · exact SystemState.updateNode_node_ne (ucState P κ C A Z sE sA sP)
        (by decide : PushRole.proto ≠ PushRole.adv) sA')

private theorem updateNode_uc_proto {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (sE : Z.State) (sA : A.State)
    (sP sP' : (P κ C).State) :
    (ucState P κ C A Z sE sA sP).updateNode PushRole.proto sP' = ucState P κ C A Z sE sA sP' :=
  congrArg (SystemState.mk (S := execSystem (ucProtoComp P κ C) A Z) sE) (funext fun i => by
    cases i
    · exact SystemState.updateNode_node_ne (ucState P κ C A Z sE sA sP)
        (by decide : PushRole.adv ≠ PushRole.proto) sP'
    · exact SystemState.updateNode_node_self (ucState P κ C A Z sE sA sP) PushRole.proto sP')

private theorem uc_stepEnv_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE sE' : Z.State) (sA : A.State) (sP : (P κ C).State) (d : EnvDelivery _) (out : EnvOutcome _)
    (ho : ts.output = none) (ht : ts.token = .env d) (hh : Z.handle d sE = pure (out, sE')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepEnv (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) ts out)
        (ucState P κ C A Z sE' sA sP) :=
  runFrom_succ_env_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht hh

private theorem uc_stepEnv_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State) (d : EnvDelivery _)
    (ho : ts.output = none) (ht : ts.token = .env d) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (Z.handle d sE).eval.bind fun (out, sE') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepEnv (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) ts out)
        (ucState P κ C A Z sE' sA sP)).eval).map fun x => x.1.output.getD false := by
  rw [runFrom_succ_env (execSystem (ucProtoComp P κ C) A Z) f ho ht, ProbComp.eval_bind,
    PMF.map_bind]
  rfl

private theorem uc_stepAdv_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA sA' : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)) (out : PushOutcome _)
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅)
    (hstep : A.handle inp sA = pure (out, sA')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts out)
        (ucState P κ C A Z sE sA' sP) := by
  have hs : ((execSystem (ucProtoComp P κ C) A Z).comp PushRole.adv).handle inp
      ((ucState P κ C A Z sE sA sP).node PushRole.adv) = pure (out, sA') := hstep
  rw [runFrom_succ_node_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]) hs]
  exact congrArg (runFrom (execSystem (ucProtoComp P κ C) A Z) f _)
    (updateNode_uc_adv P κ C A Z sE sA sA' sP)

private theorem uc_stepAdv_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (A.handle inp sA).eval.bind fun (out, sA') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts out)
        (ucState P κ C A Z sE sA' sP)).eval).map fun x => x.1.output.getD false := by
  rw [runFrom_succ_node (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]),
    ProbComp.eval_bind, PMF.map_bind]
  exact congrArg _ (funext fun ⟨_, sA'⟩ =>
    congrArg (fun st => ((runFrom (execSystem (ucProtoComp P κ C) A Z) f _ st).eval).map _)
      (updateNode_uc_adv P κ C A Z sE sA sA' sP))

private theorem uc_stepProto_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP sP' : (P κ C).State)
    (inp : PortInput (ucProtoSig n In Out NetQ NetR)) (out : PushOutcome _)
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (hstep : (ucProtoComp P κ C).handle inp sP = pure (out, sP')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto ts out)
        (ucState P κ C A Z sE sA sP') := by
  have hs : ((execSystem (ucProtoComp P κ C) A Z).comp PushRole.proto).handle inp
      ((ucState P κ C A Z sE sA sP).node PushRole.proto) = pure (out, sP') := hstep
  rw [runFrom_succ_node_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]) hs]
  exact congrArg (runFrom (execSystem (ucProtoComp P κ C) A Z) f _)
    (updateNode_uc_proto P κ C A Z sE sA sP sP')

private theorem uc_stepProto_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucProtoSig n In Out NetQ NetR))
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    ((ucProtoComp P κ C).handle inp sP).eval.bind fun (out, sP') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto ts out)
        (ucState P κ C A Z sE sA sP')).eval).map fun x => x.1.output.getD false := by
  rw [runFrom_succ_node (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]),
    ProbComp.eval_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨out, sP'⟩ => ?_)
  exact congrArg (fun st => ((runFrom (execSystem (ucProtoComp P κ C) A Z) f _ st).eval).map _)
    (updateNode_uc_proto P κ C A Z sE sA sP sP')

private theorem uc_stepProto_bind_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucProtoSig n In Out NetQ NetR))
    (rhs : ProbComp (PushOutcome (ucProtoSig n In Out NetQ NetR) × (P κ C).State))
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (hstep : (ucProtoComp P κ C).handle inp sP = rhs) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    rhs.eval.bind fun (out, sP') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto ts out)
        (ucState P κ C A Z sE sA sP')).eval).map fun x => x.1.output.getD false := by
  rw [← hstep]
  exact uc_stepProto_bind P κ C A Z f ts sE sA sP inp ho ht hh

private theorem uc_decide {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (bit : Bool) (ho : ts.output = some bit) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) = PMF.pure bit := by
  rw [runFrom_of_output_isSome _ f (by simp [ho]), ProbComp.eval_pure, PMF.pure_map]
  simp [ho]

/-- Unfold `pushExec (ucPushProtocol π C)` into sequential binds of the initializers followed by
`runFrom`. -/
theorem eval_pushExec_ucPush_eq_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      (Z κ).init.eval.bind fun sE => (A κ).init.eval.bind fun sA =>
        (π κ C).init.eval.bind fun sP =>
          ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
            (SchedulerState.initial z) ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map
              fun x => x.1.output.getD false := by
  simp only [pushExec, ucPushProtocol, eval_exec, eval_run, eval_initSystem_execSystem,
    PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rfl

private theorem eval_pushExec_pure_init {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (sE : (Z κ).State) (sA : (A κ).State) (sP : (π κ C).State)
    (hE : (Z κ).init = pure sE) (hA : (A κ).init = pure sA) (hP : (π κ C).init = pure sP) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
        (SchedulerState.initial z) (ucState π κ C (A κ) (Z κ) sE sA sP)).eval).map
          fun x => x.1.output.getD false := by
  rw [eval_pushExec_ucPush_eq_bind, hE, hA, hP]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rfl

private theorem eval_pushExec_pure_env_proto {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (sE : (Z κ).State) (sP : (π κ C).State)
    (hE : (Z κ).init = pure sE) (hP : (π κ C).init = pure sP) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      (A κ).init.eval.bind fun sA =>
        ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
          (SchedulerState.initial z) (ucState π κ C (A κ) (Z κ) sE sA sP)).eval).map
            fun x => x.1.output.getD false := by
  rw [eval_pushExec_ucPush_eq_bind, hE, hP]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rfl

private theorem eval_runFrom_resume_false {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (hresume : ∀ e, ∃ e', Z.handle .resume e = pure (.decide false, e'))
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    {f : ℕ} (hf : 1 ≤ f) (ts : SchedulerState _ _) (ho : ts.output = none)
    (ht : ts.token = .env .resume) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts
      (ucState P κ C A Z sE sA sP)).eval).map
      (fun x => x.1.output.getD false) = PMF.pure false := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨e', he'⟩ := hresume sE
  rw [uc_stepEnv_pure P κ C A Z f' ts sE e' sA sP .resume (.decide false) ho ht he',
    uc_decide P κ C A Z f' _ e' sA sP false rfl]

private theorem runFrom_corruptRouter_pure {n : ℕ} {In Out NetQ NetR α : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n)) (a : α) (s : (P κ C).State) :
    (UC.corruptRouter C (P κ C)).runFrom (pure a) s = pure (a, s) := rfl

private theorem runFrom_corruptRouter_query_bind {n : ℕ} {In Out NetQ NetR α : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (q : UC.RoutedNetQ n In NetQ)
    (k : UC.RoutedNetR Out NetR →
      ProbOracleComp (UC.partySpec n In Out ⊕ₒ UC.netSpec (UC.RoutedNetQ n In NetQ)
        (UC.RoutedNetR Out NetR)) α)
    (s : (P κ C).State) :
    (UC.corruptRouter C (P κ C)).runFrom (ProbOracleComp.query (Sum.inr q) >>= k) s =
      ((UC.corruptRouter C (P κ C)).handle (.inr q)).run s >>= fun x =>
        (UC.corruptRouter C (P κ C)).runFrom (k x.1) x.2 :=
  Machine.runFrom_call_bind (UC.corruptRouter C (P κ C)) (.inr q) k s

private theorem eval_runFrom_adv_netQuery_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (sE : Z.State) (cont : AdvR × A.State × (P κ C).State → PMF Bool) (k : ℕ)
    (m : UC.RoutedNetQ n In NetQ) (sA' : A.State) (sP : (P κ C).State) (f'' : ℕ)
    (ts : SchedulerState _ _) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hrec : ∀ nr' sP',
      (nr', sP') ∈ (Machine.closeProgram
        (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP)).eval.support →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f''
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto
          (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
            (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts (.emit .netQuery m))
          (.emit .netReply nr'))
        (ucState P κ C A Z sE sA' sP')).eval).map (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨.netReply, nr'⟩ sA')) sP')).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f'' + 1)
      (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
        (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts (.emit .netQuery m))
      (ucState P κ C A Z sE sA' sP)).eval).map (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (ProbOracleComp.query
        (spec := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) m >>=
        fun nr => pullOfPushAdvLoop? A k ⟨.netReply, nr⟩ sA')) sP)).eval.bind
      fun ((o, sA''), sP'') => match o with
        | some r => cont (r, sA'', sP'') | none => PMF.pure false := by
  have hnet : (ucProtoComp P κ C).handle ⟨.netQuery, m⟩ sP =
      Machine.closeProgram (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP) >>=
        fun y => pure (.emit .netReply y.1, y.2) := by
    rw [ucProtoComp_handle_net P C κ m sP, map_eq_bind_pure_comp]; rfl
  rw [uc_stepProto_bind_eq P κ C A Z f'' _ sE sA' sP ⟨.netQuery, m⟩ _
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) hnet]
  have hR : (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (ProbOracleComp.query
        (spec := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) m >>=
        fun nr => pullOfPushAdvLoop? A k ⟨.netReply, nr⟩ sA')) sP)).eval.bind
      (fun ((o, sA''), sP'') => match o with
        | some r => cont (r, sA'', sP'') | none => PMF.pure false) =
    (Machine.closeProgram (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP)).eval.bind
      fun y => (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨.netReply, y.1⟩ sA')) y.2)).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false := by
    dsimp only [UC.liftNet]
    rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      runFrom_corruptRouter_query_bind P κ C m _ sP, Machine.closeProgram_bind,
      ProbComp.eval_bind, PMF.bind_bind]
  refine (congrFun (congrArg PMF.bind (ProbComp.eval_bind _ _)) _).trans
    ((PMF.bind_bind _ _ _).trans ((PMF.bind_congr_on_support _ _ _ fun y hsup => ?_).trans hR.symm))
  change (PMF.pure (PushOutcome.emit
    (sig := ucProtoSig n In Out NetQ NetR) PushProtoOut.netReply y.1, y.2)).bind _ = _
  exact (PMF.pure_bind _ _).trans (hrec y.1 y.2 hsup)

private theorem eval_runFrom_adv_step {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (hresume : ∀ e, ∃ e', Z.handle .resume e = pure (.decide false, e'))
    (P_st : (P κ C).State → Prop)
    (hPstep : ∀ nq s x, P_st s → x ∈ (Machine.closeProgram
      (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run s)).eval.support → P_st x.2)
    (fMin : ℕ) (hfMin : 1 ≤ fMin) (sE : Z.State)
    (cont : AdvR × A.State × (P κ C).State → PMF Bool)
    (k : ℕ) (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : A.State) (sP : (P κ C).State) (fuel : ℕ) (ts : SchedulerState _ _)
    (hP : P_st sP) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv inp) (hf : fMin + 2 * (k + 1) ≤ fuel)
    (hret : ∀ r sA' f', (.emit PushAdvOut.advReply r, sA') ∈ (A.handle inp sA).eval.support →
      fMin ≤ f' → ∀ ts', ts'.output = none → ts'.halted = ∅ →
      ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f' ts'
        (ucState P κ C A Z sE sA' sP)).eval).map (fun x => x.1.output.getD false) =
        cont (r, sA', sP))
    (hrec : ∀ nq sA' nr' sP' f'',
      (.emit PushAdvOut.netQuery nq, sA') ∈ (A.handle inp sA).eval.support →
      (nr', sP') ∈ (Machine.closeProgram
        (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run sP)).eval.support →
      P_st sP' → fMin + 2 * k ≤ f'' → ∀ ts'', ts''.output = none → ts''.halted = ∅ →
      ts''.token = .node .adv ⟨PushAdvIn.netReply, nr'⟩ →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f'' ts''
        (ucState P κ C A Z sE sA' sP')).eval).map (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨PushAdvIn.netReply, nr'⟩ sA')) sP')).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (pullOfPushAdvLoop? A (k + 1) inp sA)) sP)).eval.bind
      fun ((o, sA'), sP') => match o with
        | some r => cont (r, sA', sP') | none => PMF.pure false := by
  let body : PushOutcome (pushAdvSig AdvQ AdvR (UC.RoutedNetQ n In NetQ)
      (UC.RoutedNetR Out NetR)) × A.State →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (Option AdvR × A.State) := fun x => match x.1 with
    | .emit .advReply r => pure (some r, x.2)
    | .emit .netQuery nq => ProbOracleComp.query
        (spec := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) nq >>=
        fun nr => pullOfPushAdvLoop? A k ⟨.netReply, nr⟩ x.2
    | .yield | .halt => pure (none, x.2)
  have hstepL : (UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A (k + 1) inp sA)) sP =
      ProbOracleComp.sample (A.handle inp sA) >>= fun x =>
        (UC.corruptRouter C (P κ C)).runFrom (UC.liftNet (body x)) sP := by
    rw [pullOfPushAdvLoop?, UC.liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_sample]
    refine (Machine.runFrom_sample_bind (UC.corruptRouter C (P κ C)) _ _ sP).trans
      (congrArg _ (funext fun ⟨out, _⟩ => by
        rcases out with ⟨p, _⟩ | _ | _ <;> [cases p; skip; skip] <;> rfl))
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [uc_stepAdv_bind P κ C A Z f' ts sE sA sP inp ho ht hh, hstepL,
    Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun x hmem => ?_
  rcases x with ⟨out, sA'⟩
  have hpure (o : Option AdvR) : (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pure (o, sA') :
          ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
            (Option AdvR × A.State))) sP)).eval.bind
        (fun ((o', sA''), sP'') => match o' with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) =
      match o with | some r => cont (r, sA', sP) | none => PMF.pure false := by
    rw [UC.liftNet, Machine.liftRightProgram_pure, runFrom_corruptRouter_pure P κ C _ sP]
    exact (congrFun (congrArg PMF.bind (show (Machine.closeProgram
      (pure ((o, sA'), sP) : ProbOracleComp OracleSpec.empty _)).eval =
        PMF.pure ((o, sA'), sP) from ProbComp.eval_pure _)) _).trans (PMF.pure_bind _ _)
  rcases out with ⟨p, m⟩ | _ | _
  · cases p
    · rw [show body (.emit .advReply m, sA') = pure (some m, sA') from rfl, hpure (some m)]
      exact hret m sA' f' hmem (by omega) _
        (by simpa [SchedulerState.stepNode] using ho) (by simpa [SchedulerState.stepNode] using hh)
        rfl
    · obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      exact eval_runFrom_adv_netQuery_eq P κ C A Z sE cont k m sA' sP f'' ts ho hh
        fun nr' sP' hsup => hrec m sA' nr' sP' f'' hmem hsup (hPstep m sP (nr', sP') hP hsup)
          (by omega) _ (by simpa [SchedulerState.stepNode] using ho)
          (by simpa [SchedulerState.stepNode] using hh) rfl
  · rw [show body (.yield, sA') = pure (none, sA') from rfl, hpure none]
    exact eval_runFrom_resume_false P κ C A Z hresume sE sA' sP (by omega) _
      (by simpa [SchedulerState.stepNode] using ho) rfl
  · rw [show body (.halt, sA') = pure (none, sA') from rfl, hpure none]
    exact eval_runFrom_resume_false P κ C A Z hresume sE sA' sP (by omega) _
      (by simpa [SchedulerState.stepNode] using ho) rfl

private theorem eval_runFrom_adv_reply_eq_loop {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (hresume : ∀ e, ∃ e', Z.handle .resume e = pure (.decide false, e'))
    {t : ℕ} {InvA : ℕ → A.State → Prop}
    (hStepA : CascadeStep A (pushAdvCascadeSpec AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) t InvA)
    (P_st : (P κ C).State → Prop)
    (hPstep : ∀ nq s x, P_st s → x ∈ (Machine.closeProgram
      (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run s)).eval.support → P_st x.2)
    (fMin : ℕ) (hfMin : 1 ≤ fMin) (sE : Z.State)
    (cont : AdvR × A.State × (P κ C).State → PMF Bool)
    (hcont : ∀ r sA' sP' f, InvA t sA' → P_st sP' → fMin ≤ f → ∀ ts',
      ts'.output = none → ts'.halted = ∅ → ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts'
        (ucState P κ C A Z sE sA' sP')).eval).map
        (fun x => x.1.output.getD false) = cont (r, sA', sP')) :
    ∀ k (nr : UC.RoutedNetR Out NetR) (sA : A.State) (sP : (P κ C).State)
      (fuel : ℕ) (ts : SchedulerState _ _),
      InvA k sA → P_st sP → ts.output = none → ts.halted = ∅ →
      ts.token = .node .adv ⟨PushAdvIn.netReply, nr⟩ → fMin + 2 * (k + 1) ≤ fuel →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
        (ucState P κ C A Z sE sA sP)).eval).map
        (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A (k + 1) ⟨PushAdvIn.netReply, nr⟩ sA)) sP)).eval.bind
        fun ((o, sA'), sP') => match o with
          | some r => cont (r, sA', sP')
          | none => PMF.pure false := by
  intro k
  induction k with
  | zero =>
    intro nr sA sP fuel ts hInv hP ho hh ht hf
    exact eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin hfMin sE cont 0
      ⟨.netReply, nr⟩ sA sP fuel ts hP ho hh ht hf
      (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
      (fun _ _ _ _ _ hm => by
        have hs := hStepA hInv hm
        simp [pushAdvCascadeSpec] at hs)
  | succ k ih =>
    intro nr sA sP fuel ts hInv hP ho hh ht hf
    exact eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin hfMin sE cont (k + 1)
      ⟨.netReply, nr⟩ sA sP fuel ts hP ho hh ht hf
      (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
      (fun _ sA' nr' sP' f'' hm _ hP' hfb _ ho'' hh'' ht'' =>
        ih nr' sA' sP' f'' _ (by simpa [pushAdvCascadeSpec] using (hStepA hInv hm).2)
          hP' ho'' hh'' ht'' hfb)

private theorem eval_runFrom_adv_query_eq_loop {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (hresume : ∀ e, ∃ e', Z.handle .resume e = pure (.decide false, e'))
    {t : ℕ} {InvA : ℕ → A.State → Prop}
    (hStepA : CascadeStep A (pushAdvCascadeSpec AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) t InvA)
    (P_st : (P κ C).State → Prop)
    (hPstep : ∀ nq s x, P_st s → x ∈ (Machine.closeProgram
      (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run s)).eval.support → P_st x.2)
    (fMin : ℕ) (hfMin : 1 ≤ fMin) (sE : Z.State)
    (cont : AdvR × A.State × (P κ C).State → PMF Bool)
    (hcont : ∀ r sA' sP' f, InvA t sA' → P_st sP' → fMin ≤ f → ∀ ts',
      ts'.output = none → ts'.halted = ∅ → ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts'
        (ucState P κ C A Z sE sA' sP')).eval).map
        (fun x => x.1.output.getD false) = cont (r, sA', sP'))
    (q : AdvQ) (sA : A.State) (sP : (P κ C).State) (fuel : ℕ) (ts : SchedulerState _ _)
    (hInv : InvA t sA) (hP : P_st sP) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, q⟩) (hf : fMin + 2 * (t + 2) ≤ fuel) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
      (ucState P κ C A Z sE sA sP)).eval).map
      (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (pullOfPushAdvLoop? A (t + 2) ⟨PushAdvIn.advQuery, q⟩ sA)) sP)).eval.bind
      fun ((o, sA'), sP') => match o with
        | some r => cont (r, sA', sP')
        | none => PMF.pure false :=
  eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin hfMin sE cont (t + 1)
    ⟨.advQuery, q⟩ sA sP fuel ts hP ho hh ht hf
    (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
    (fun _ sA' nr' sP' f'' hm _ hP' hfb _ ho'' hh'' ht'' =>
      eval_runFrom_adv_reply_eq_loop P κ C A Z hresume hStepA P_st hPstep fMin hfMin sE cont
        hcont t nr' sA' sP' f'' _ (by simpa [pushAdvCascadeSpec] using hStepA hInv hm)
        hP' ho'' hh'' ht'' hfb)

variable {CommitMsg OpenMsg : Type}

private theorem ucProtoComp_handle_commit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) (κ : ℕ) :
    (ucProtoComp scheme.toProtocol κ {1}).handle ⟨.partyQuery, (0, .commit b)⟩
      (.idle, .waiting) =
    scheme.commit κ b >>= fun co =>
      pure (.emit .partyReply none, (.committed co.1 co.2, .waiting)) := by
  simp only [ucProtoComp, UC.corruptRouter_handle_inl_of_notMem _ _
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    PlainCommitmentScheme.toProtocol, StateT.run,
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), ↓reduceIte]
  change (Machine.closeProgram
    (ProbOracleComp.sample (scheme.commit κ b) >>= fun co =>
      pure (none, CommitterState.committed co.1 co.2, ReceiverState.waiting)) >>=
    fun y : Option CommitmentOutput ×
        (CommitterState CommitMsg OpenMsg × ReceiverState CommitMsg) =>
      pure (PushOutcome.emit
        (sig := ucProtoSig 2 CommitmentInput CommitmentOutput
          (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg))
        PushProtoOut.partyReply y.1, y.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    bind_assoc, pure_bind]

private theorem ucProtoComp_handle_deliverOpen [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (cs : CommitterState CommitMsg OpenMsg) (c : CommitMsg) (o : OpenMsg)
    (sP : (scheme.toProtocol κ {0}).State) (hP : sP = (cs, .committed c)) :
    (ucProtoComp scheme.toProtocol κ {0}).handle ⟨.netQuery, .inr (.deliverOpen o)⟩ sP =
    scheme.verify κ c o >>= fun res =>
      pure (.emit .netReply (.inr .ack), (cs, .finished res)) := by
  rw [ucProtoComp_handle_net_inr]
  subst hP
  change (fun y => (PushOutcome.emit
      (sig := ucProtoSig 2 CommitmentInput CommitmentOutput
        (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg))
      PushProtoOut.netReply (Sum.inr y.1), y.2)) <$>
    Machine.closeProgram (ProbOracleComp.sample (scheme.verify κ c o) >>= fun res =>
      pure (PlainNetR.ack, (cs, ReceiverState.finished res))) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_bind, map_pure]

/-- In the real execution with `C = {1}` and `pushDummyAdversary`, `pushCorruptReceiverEnv scheme b`
evaluates to `scheme.acceptGame κ b` for every fuel at least `pushExecFuel 4 0`. -/
theorem eval_pushExec_real_pushCorruptReceiverEnv [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool)
    {fuel : ℕ} (hfuel : pushExecFuel 4 0 ≤ fuel) :
    (pushExec (ucPushProtocol scheme.toProtocol {1}) (pushDummyAdversary _ _)
      (pushCorruptReceiverEnv scheme b) κ z fuel).eval = scheme.acceptGame κ b := by
  obtain ⟨d, hd⟩ : ∃ d, fuel = d + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 :=
    ⟨fuel - 13, by simp only [pushExecFuel, reactiveGlobalFuel] at hfuel; omega⟩
  rw [eval_pushExec_pure_init scheme.toProtocol (pushDummyAdversary _ _) {1}
      (pushCorruptReceiverEnv scheme b) κ z fuel .start () (.idle, .waiting) rfl rfl rfl, hd,
    uc_stepEnv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .start .afterCommit () (.idle, .waiting)
      (.start z) (.emit .partyQuery (0, .commit b)) rfl rfl rfl,
    uc_stepProto_bind_eq scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterCommit () (.idle, .waiting)
      ⟨.partyQuery, (0, .commit b)⟩
      (scheme.commit κ b >>= fun co =>
        pure (.emit .partyReply none, (.committed co.1 co.2, .waiting)))
      rfl rfl rfl (ucProtoComp_handle_commit scheme b κ),
    ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure, PMF.pure_bind, PlainCommitmentScheme.acceptGame,
    ProbComp.eval_bind]
  refine congrArg ((scheme.commit κ b).eval.bind) (funext fun co => ?_)
  rw [uc_stepEnv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterCommit .afterReadCommit ()
      (.committed co.1 co.2, .waiting) (.deliver ⟨.partyReply, none⟩) _ rfl rfl rfl,
    uc_stepAdv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterReadCommit () ()
      (.committed co.1 co.2, .waiting) ⟨.advQuery, .inr .readCommit⟩ _ rfl rfl rfl rfl,
    uc_stepProto_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterReadCommit ()
      (.committed co.1 co.2, .waiting) (.committed co.1 co.2, .waiting)
      ⟨.netQuery, .inr .readCommit⟩ _ rfl rfl rfl rfl,
    uc_stepAdv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterReadCommit () ()
      (.committed co.1 co.2, .waiting) ⟨.netReply, .inr (.commitMsg (some co.1))⟩ _ rfl rfl rfl rfl,
    uc_stepEnv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ .afterReadCommit (.afterOpen co.1) ()
      (.committed co.1 co.2, .waiting) (.deliver ⟨.advReply, .inr (.commitMsg (some co.1))⟩) _
      rfl rfl rfl,
    uc_stepProto_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterOpen co.1) ()
      (.committed co.1 co.2, .waiting) (.opened co.1 co.2, .waiting)
      ⟨.partyQuery, (0, .openCom)⟩ _ rfl rfl rfl rfl,
    uc_stepEnv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterOpen co.1) (.afterReadOpen co.1) ()
      (.opened co.1 co.2, .waiting) (.deliver ⟨.partyReply, none⟩) _ rfl rfl rfl,
    uc_stepAdv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterReadOpen co.1) () ()
      (.opened co.1 co.2, .waiting) ⟨.advQuery, .inr .readOpen⟩ _ rfl rfl rfl rfl,
    uc_stepProto_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterReadOpen co.1) ()
      (.opened co.1 co.2, .waiting) (.opened co.1 co.2, .waiting)
      ⟨.netQuery, .inr .readOpen⟩ _ rfl rfl rfl rfl,
    uc_stepAdv_pure scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterReadOpen co.1) () ()
      (.opened co.1 co.2, .waiting) ⟨.netReply, .inr (.openMsg (some co.2))⟩ _ rfl rfl rfl rfl,
    uc_stepEnv_bind scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
      (pushCorruptReceiverEnv scheme b κ) _ _ (.afterReadOpen co.1) ()
      (.opened co.1 co.2, .waiting) (.deliver ⟨.advReply, .inr (.openMsg (some co.2))⟩) rfl rfl]
  simp only [pushCorruptReceiverEnv, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg ((scheme.verify κ co.1 co.2).eval.bind) (funext fun res => ?_)
  exact uc_decide scheme.toProtocol κ {1} (pushDummyAdversary _ _ κ)
    (pushCorruptReceiverEnv scheme b κ) d _ .done () (.opened co.1 co.2, .waiting) _ rfl

private theorem eval_pushExec_fcom_open_phase
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) {InvA : ℕ → (S₁ κ).State → Prop}
    (hStepA : CascadeStep (S₁ κ) (pushAdvCascadeSpec _ _ _ _) (t₁ κ) InvA)
    (c : CommitMsg) (sA₁ : (S₁ κ).State) (recDel₁ : Bool) (f : ℕ)
    (hf : 2 * (t₁ κ) + 8 ≤ f) (ts₁ : SchedulerState _ _)
    (ho : ts₁.output = none) (hh : ts₁.halted = ∅)
    (ht : ts₁.token = .env (.deliver ⟨PushEnvIn.advReply, Sum.inr (.commitMsg (some c))⟩))
    (hI : InvA (t₁ κ) sA₁) :
    ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {1}) (S₁ κ)
      (pushCorruptReceiverEnv scheme b κ)) f ts₁
      (ucState fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
        .afterReadCommit sA₁ (.committed b recDel₁))).eval).map
      (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter {1} (fcom.toProtocol κ {1})).runFrom
      (UC.liftNet (pullOfPushAdvLoop? (S₁ κ) (t₁ κ + 2) ⟨.advQuery, .inr .readOpen⟩ sA₁))
      (.opened b recDel₁))).eval.bind fun ((o₂, _), _) => match o₂ with
        | some (.inr (.openMsg (some o))) =>
          (scheme.verify κ c o).eval.map fun res => decide (res = some b)
        | _ => PMF.pure false := by
  have hres : ∀ e, ∃ e', (pushCorruptReceiverEnv scheme b κ).handle .resume e =
      pure (.decide false, e') := fun e => ⟨.done, by cases e <;> rfl⟩
  obtain ⟨f₁, rfl⟩ : ∃ f₁, f = f₁ + 1 + 1 + 1 := ⟨f - 3, by omega⟩
  rw [uc_stepEnv_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      (f₁ + 1 + 1) ts₁ .afterReadCommit (.afterOpen c) sA₁ (.committed b recDel₁)
      (.deliver ⟨.advReply, .inr (.commitMsg (some c))⟩) (.emit .partyQuery (0, .openCom))
      ho ht rfl,
    uc_stepProto_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      (f₁ + 1) _ (.afterOpen c) sA₁ (.committed b recDel₁) (.opened b recDel₁)
      ⟨.partyQuery, (0, .openCom)⟩ (.emit .partyReply none)
      (by simpa [SchedulerState.stepEnv] using ho) rfl
      (by simpa [SchedulerState.stepEnv] using hh) rfl,
    uc_stepEnv_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      f₁ _ (.afterOpen c) (.afterReadOpen c) sA₁ (.opened b recDel₁)
      (.deliver ⟨.partyReply, none⟩) (.emit .advQuery (.inr .readOpen))
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl rfl]
  refine (eval_runFrom_adv_query_eq_loop fcom.toProtocol κ {1} (S₁ κ)
    (pushCorruptReceiverEnv scheme b κ) hres hStepA (fun _ => True) (fun _ _ _ _ _ => trivial)
    1 le_rfl (.afterReadOpen c)
    (fun (r, _, _) => match r with
      | .inr (.openMsg (some o)) =>
        (scheme.verify κ c o).eval.map fun res => decide (res = some b)
      | _ => PMF.pure false)
    (fun r sA' sP' f' _ _ hf' ts' ho' _ ht' => by
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      rw [uc_stepEnv_bind fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
        f'' ts' (.afterReadOpen c) sA' sP' _ ho' ht']
      rcases r with _ | ⟨_ | (_ | o) | _⟩ <;>
        simp only [pushCorruptReceiverEnv, ProbComp.eval_bind, PMF.bind_bind,
          ProbComp.eval_pure, PMF.pure_bind]
      case inr.openMsg.some =>
        exact PMF.bind_congr_on_support _ _ _ fun res _ =>
          uc_decide fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
            f'' _ .done sA' sP' (decide (res = some b)) rfl
      all_goals
        exact uc_decide fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
          f'' _ .done sA' sP' false rfl)
    (.inr .readOpen) sA₁ (.opened b recDel₁) f₁ _ hI trivial
    (by simpa [SchedulerState.stepEnv, SchedulerState.stepNode] using ho)
    (by simpa [SchedulerState.stepEnv, SchedulerState.stepNode] using hh)
    rfl (by omega)).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₂, _⟩, _⟩ _ => ?_
  rcases o₂ with _ | (_ | ⟨_ | (_ | o) | _⟩) <;> rfl

private theorem runFrom_map_bind {ι : Type} {E : OracleSpec ι} {α β γ : Type}
    (M : Machine OracleSpec.empty E) (f : α → β) (p : ProbOracleComp E α) (s : M.State)
    (g : β × M.State → PMF γ) :
    (Machine.closeProgram (M.runFrom (f <$> p) s)).eval.bind g =
      (Machine.closeProgram (M.runFrom p s)).eval.bind (fun x => g (f x.1, x.2)) := by
  have hm := congrArg (fun q => (Machine.closeProgram q).eval) (Machine.runFrom_map M f p s)
  refine (congrFun (congrArg PMF.bind hm) g).trans ?_
  rw [Machine.closeProgram_map, ProbComp.eval_map]
  change ((Machine.closeProgram (M.runFrom p s)).eval.bind (PMF.pure ∘ Prod.map f id)).bind g = _
  rw [PMF.bind_bind]
  simp only [Function.comp_def, PMF.pure_bind, Prod.map, id_eq]

private theorem fcom_committed_step_preserves (b : Bool) (κ : ℕ)
    (nq : UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (s : CommitmentState)
    (x : UC.RoutedNetR CommitmentOutput (Option CommitmentOutput) × CommitmentState)
    (hs : ∃ rd, s = .committed b rd)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {1} (fcom.toProtocol κ {1})).handle (.inr nq)).run s)).eval.support) :
    ∃ rd', x.2 = .committed b rd' := by
  obtain ⟨rd, rfl⟩ := hs
  rw [handle_corruptRouter_fcom_committed] at hx
  dsimp only [fcomCommittedView, StateT.run] at hx
  simp only [map_pure, Machine.closeProgram_pure, ProbComp.eval_pure] at hx
  have hx' : x = Prod.map _root_.id (ValComState.committed b) (fcomCommittedStep nq rd) := by
    classical
    by_contra hne
    exact hx ((PMF.pure_apply _ _).trans (ite_eq_right_iff.mpr fun h => (hne h).elim))
  subst hx'; exact ⟨_, rfl⟩

/-- **Ideal corrupted-receiver bridge:** for any native push simulator `S₁` with cascade budget
`t₁ κ` and any `fuel ≥ pushExecFuel 4 (t₁ κ)`, running `pushCorruptReceiverEnv scheme b` against
`fcom` with `S₁` has the exact same distribution as pull-model `UC.exec` against `fcom` with
`pullOfPushSim S₁ t₁`. -/
theorem eval_pushExec_fcom_pushCorruptReceiverEnv
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hC : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hfuel : pushExecFuel 4 (t₁ κ) ≤ fuel) :
    (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
      (pushCorruptReceiverEnv scheme b) κ z fuel).eval =
      (UC.exec fcom.toProtocol (pullOfPushSim S₁ t₁) {1}
        (corruptReceiverEnv scheme b) κ z).eval := by
  obtain ⟨InvA, hInitA, hStepA⟩ := hC
  rw [eval_pushExec_pure_env_proto fcom.toProtocol S₁ {1} (pushCorruptReceiverEnv scheme b)
      κ z fuel .start .idle rfl rfl, exec_fcom_corruptReceiverEnv_eq]
  simp only [simulatedTranscriptGame, simCommit, simOpen, pullOfPushSim, ProbComp.eval_bind,
    PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sA₀ hsA₀ => ?_
  obtain ⟨f₀, rfl⟩ : ∃ f₀, fuel = f₀ + 1 + 1 + 1 :=
    ⟨fuel - 3, by simp only [pushExecFuel, reactiveGlobalFuel] at hfuel; omega⟩
  rw [uc_stepEnv_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      (f₀ + 1 + 1) _ .start .afterCommit sA₀ .idle (.start z) _ rfl rfl rfl,
    uc_stepProto_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      (f₀ + 1) _ .afterCommit sA₀ .idle (.committed b false) ⟨.partyQuery, (0, .commit b)⟩ _
      rfl rfl rfl rfl,
    uc_stepEnv_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      f₀ _ .afterCommit .afterReadCommit sA₀ (.committed b false) (.deliver ⟨.partyReply, none⟩) _
      rfl rfl rfl,
    eval_runFrom_adv_query_eq_loop fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
      (fun e => ⟨.done, by cases e <;> rfl⟩) hStepA (fun s => ∃ rd, s = .committed b rd)
      (fcom_committed_step_preserves b κ) (2 * (t₁ κ) + 8) (by omega) .afterReadCommit
      (fun (r, sA₁, sP₁) => match r, sP₁ with
        | .inr (.commitMsg (some c)), .committed b' rd => if b' = b then
            (Machine.closeProgram ((UC.corruptRouter {1} (fcom.toProtocol κ {1})).runFrom
              (UC.liftNet (pullOfPushAdvLoop? (S₁ κ) (t₁ κ + 2) ⟨.advQuery, .inr .readOpen⟩ sA₁))
              (.opened b rd))).eval.bind fun ((o₂, _), _) => match o₂ with
            | some (.inr (.openMsg (some o))) =>
              (scheme.verify κ c o).eval.map fun res => decide (res = some b)
            | _ => PMF.pure false
          else PMF.pure false | _, _ => PMF.pure false)
      (fun r sA₁ sP₁ f' hI ⟨rd, hrd⟩ hf' ts' ho' hh' ht' => by
        subst hrd; rcases r with _ | ⟨(_ | c) | o | _⟩
        case inr.commitMsg.some =>
          simpa only [ValComState.committed, ↓reduceIte] using eval_pushExec_fcom_open_phase
            scheme S₁ t₁ b κ hStepA c sA₁ rd f' (by omega) ts' ho' hh' ht' hI
        all_goals
          obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
          rw [uc_stepEnv_pure fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ) f''
              ts' .afterReadCommit .done sA₁ (.committed b rd) _ (.decide false) ho' ht'
              (by first | rfl | (cases o <;> rfl)),
            uc_decide fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ) f'' _ .done
              sA₁ (.committed b rd) false rfl])
      (.inr .readCommit) sA₀ (.committed b false) f₀ _ (hInitA sA₀ hsA₀) ⟨false, rfl⟩ rfl rfl rfl
      (by simp only [pushExecFuel, reactiveGlobalFuel] at hfuel; omega),
    runFrom_fcom_committed κ b]
  simp only [Machine.closeProgram_map, ProbComp.eval_map, StateT.run]
  let getD := fun x : Option (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) ×
      (S₁ κ).State => (x.1.getD (.inl none), x.2)
  refine (Eq.trans ?_ (runFrom_map_bind fcomCommittedView getD _
    (false : fcomCommittedView.State) _).symm)
  refine (PMF.bind_bind _ _ _).trans (PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₁, sA₁⟩, rd⟩ _ => ?_)
  simp only [Function.comp_def, PMF.pure_bind, Prod.map, id_eq, getD]
  rcases o₁ with _ | (_ | ⟨(_ | c) | _ | _⟩) <;> try rfl
  simp only [Option.getD_some, ValComState.committed, ↓reduceIte, UC.liftNet,
    Machine.liftRightProgram_map, ProbComp.eval_map, ProbComp.eval_bind]
  refine (Eq.trans ?_ (PMF.bind_bind _ _ _).symm)
  simp only [Function.comp_def, PMF.pure_bind]
  refine (Eq.trans ?_ (runFrom_map_bind (UC.corruptRouter {1} (fcom.toProtocol κ {1}))
    getD _ (.opened b rd) _).symm)
  exact PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₂, _⟩, _⟩ _ => by
    rcases o₂ with _ | (_ | ⟨_ | (_ | o) | _⟩) <;> try rfl
    simp only [getD, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure]; rfl

private theorem eval_runFrom_real_committer_open [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) (κ : ℕ)
    (c : CommitMsg) (o : OpenMsg) (d : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, Sum.inr (.deliverOpen o)⟩) :
    ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ)) (d + 7) ts
      (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv S₁ b κ) .afterDeliverOpen () (.idle, .committed c))).eval).map
      (fun x => x.1.output.getD false) =
    (scheme.verify κ c o).eval.map fun res => decide (res = some b) := by
  rw [show d + 7 = (d + 6) + 1 by omega,
    uc_stepAdv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 6) ts .afterDeliverOpen () () (.idle, .committed c)
      ⟨.advQuery, .inr (.deliverOpen o)⟩ (.emit .netQuery (.inr (.deliverOpen o))) ho ht hh rfl,
    show d + 6 = (d + 5) + 1 by omega,
    uc_stepProto_bind_eq scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 5) _ .afterDeliverOpen () (.idle, .committed c)
      ⟨.netQuery, .inr (.deliverOpen o)⟩
      (scheme.verify κ c o >>= fun res =>
        pure (.emit .netReply (.inr .ack), (.idle, .finished res)))
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh)
      (ucProtoComp_handle_deliverOpen scheme κ .idle c o _ rfl),
    ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg ((scheme.verify κ c o).eval.bind) (funext fun res => ?_)
  let outO : Option CommitmentOutput :=
    match res with | some b' => some (.opened b') | none => some .receipt
  rw [show d + 5 = (d + 4) + 1 by omega,
    uc_stepAdv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 4) _ .afterDeliverOpen () () (.idle, .finished res)
      ⟨.netReply, .inr .ack⟩ (.emit .advReply (.inr .ack))
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) rfl,
    show d + 4 = (d + 3) + 1 by omega,
    uc_stepEnv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 3) _ .afterDeliverOpen .afterOpenQuery ()
      (.idle, .finished res) (.deliver ⟨.advReply, .inr .ack⟩) (.emit .partyQuery (1, .query))
      (by simpa [SchedulerState.stepNode] using ho) rfl rfl,
    show d + 3 = (d + 2) + 1 by omega,
    uc_stepProto_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 2) _ .afterOpenQuery () (.idle, .finished res)
      (.idle, .finished res) ⟨.partyQuery, (1, .query)⟩ (.emit .partyReply outO)
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using hh)
      (by rcases res with _ | _ <;> rfl),
    show d + 2 = (d + 1) + 1 by omega,
    uc_stepEnv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 1) _ .afterOpenQuery .done () (.idle, .finished res)
      (.deliver ⟨.partyReply, outO⟩) (.decide (decide (outO = some (.opened b))))
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl
      (by rcases res with _ | _ <;> rfl),
    uc_decide scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 1) _ .done () (.idle, .finished res)
      (decide (outO = some (.opened b)))
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode])]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

private theorem eval_runFrom_real_committer_commit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) (κ : ℕ)
    (c : CommitMsg) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) (d : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, Sum.inr (.deliverCommit c)⟩) :
    ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ)) (d + 13) ts
      (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv S₁ b κ) (.afterDeliverCommit st₁ recDel₁) ()
        (.idle, .waiting))).eval).map (fun x => x.1.output.getD false) =
    (simOpen S₁ b κ st₁ recDel₁).eval.bind fun r₂ => match r₂ with
      | .inr (.openMsg (some o)) =>
        (scheme.verify κ c o).eval.map fun res => decide (res = some b)
      | _ => PMF.pure false := by
  rw [show d + 13 = (d + 12) + 1 by omega,
    uc_stepAdv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 12) ts (.afterDeliverCommit st₁ recDel₁) () ()
      (.idle, .waiting) ⟨.advQuery, .inr (.deliverCommit c)⟩
      (.emit .netQuery (.inr (.deliverCommit c))) ho ht hh rfl,
    show d + 12 = (d + 11) + 1 by omega,
    uc_stepProto_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 11) _ (.afterDeliverCommit st₁ recDel₁) ()
      (.idle, .waiting) (.idle, .committed c) ⟨.netQuery, .inr (.deliverCommit c)⟩
      (.emit .netReply (.inr .ack)) (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) rfl,
    show d + 11 = (d + 10) + 1 by omega,
    uc_stepAdv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 10) _ (.afterDeliverCommit st₁ recDel₁) () ()
      (.idle, .committed c) ⟨.netReply, .inr .ack⟩ (.emit .advReply (.inr .ack))
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) rfl,
    show d + 10 = (d + 9) + 1 by omega,
    uc_stepEnv_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 9) _ (.afterDeliverCommit st₁ recDel₁)
      (.afterRecQuery st₁ recDel₁) () (.idle, .committed c) (.deliver ⟨.advReply, .inr .ack⟩)
      (.emit .partyQuery (1, .query)) (by simpa [SchedulerState.stepNode] using ho) rfl rfl,
    show d + 9 = (d + 8) + 1 by omega,
    uc_stepProto_pure scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 8) _ (.afterRecQuery st₁ recDel₁) ()
      (.idle, .committed c) (.idle, .committed c) ⟨.partyQuery, (1, .query)⟩
      (.emit .partyReply (some .receipt))
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using hh) rfl,
    show d + 8 = (d + 7) + 1 by omega,
    uc_stepEnv_bind scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 7) _ (.afterRecQuery st₁ recDel₁) ()
      (.idle, .committed c) (.deliver ⟨.partyReply, some .receipt⟩)
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl,
    show (pushCorruptCommitterEnv S₁ b κ).handle
      (.deliver ⟨.partyReply, some .receipt⟩) (.afterRecQuery st₁ recDel₁) =
      simOpen S₁ b κ st₁ recDel₁ >>= fun r₂ => match r₂ with
        | .inr (.openMsg (some o)) =>
          pure (.emit .advQuery (.inr (.deliverOpen o)), .afterDeliverOpen)
        | _ => pure (.decide false, .done) from rfl,
    ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r₂ _ => ?_
  have hdec : ∀ ts', ts'.output = some false →
      ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv S₁ b κ)) (d + 7) ts'
        (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
          (pushCorruptCommitterEnv S₁ b κ) .done () (.idle, .committed c))).eval).map
        (fun x => x.1.output.getD false) = PMF.pure false := fun ts' h =>
    uc_decide scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ) (d + 7) ts' .done () (.idle, .committed c) false h
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.openMsg.some =>
    exact eval_runFrom_real_committer_open scheme S₁ b κ c o d _
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode, ho])
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode, hh]) rfl
  all_goals exact hdec _ (by simp [SchedulerState.stepEnv, SchedulerState.stepNode])

/-- In the real execution with `C = {0}` and `pushDummyAdversary`, running
`pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b` agrees identically with running
`pushCorruptReceiverEnv scheme b` against `fcom` and native push simulator `S₁`. -/
theorem eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z₁ z₂ : List Bool) {fuel₁ fuel₂ : ℕ}
    (hC : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hf₁ : pushExecFuel 4 0 ≤ fuel₁) (hf₂ : pushExecFuel 4 (t₁ κ) ≤ fuel₂) :
    (pushExec (ucPushProtocol scheme.toProtocol {0}) (pushDummyAdversary _ _)
      (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b) κ z₁ fuel₁).eval =
      (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
        (pushCorruptReceiverEnv scheme b) κ z₂ fuel₂).eval := by
  rw [eval_pushExec_fcom_pushCorruptReceiverEnv scheme S₁ t₁ b κ z₂ hC hf₂,
    exec_fcom_corruptReceiverEnv_eq,
    eval_pushExec_pure_init scheme.toProtocol (pushDummyAdversary _ _) {0}
      (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b) κ z₁ fuel₁ .start () (.idle, .waiting)
      rfl rfl rfl]
  simp only [simulatedTranscriptGame]
  obtain ⟨d, hd⟩ : ∃ d, fuel₁ = d + 14 := ⟨fuel₁ - 14, by
    simp only [pushExecFuel, reactiveGlobalFuel] at hf₁; omega⟩
  rw [hd, show d + 14 = (d + 13) + 1 by omega,
    uc_stepEnv_bind scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b κ) (d + 13) _ .start () (.idle, .waiting)
      (.start z₁) rfl rfl,
    show (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b κ).handle (.start z₁) .start =
      simCommit (pullOfPushSim S₁ t₁) κ >>= fun ((r₁, st₁), recDel₁) => match r₁ with
        | .inr (.commitMsg (some c)) =>
          pure (.emit .advQuery (.inr (.deliverCommit c)), .afterDeliverCommit st₁ recDel₁)
        | _ => pure (.decide false, .done) from rfl,
    ProbComp.eval_bind, PMF.bind_bind]
  conv_rhs => rw [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨r₁, st₁⟩, recDel₁⟩ _ => ?_
  have hdec : ∀ ts', ts'.output = some false →
      ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b κ)) (d + 13) ts'
        (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
          (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b κ) .done () (.idle, .waiting))).eval).map
        (fun x => x.1.output.getD false) = PMF.pure false := fun ts' h =>
    uc_decide scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b κ) (d + 13) ts' .done ()
      (.idle, .waiting) false h
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.commitMsg.some =>
    refine (eval_runFrom_real_committer_commit scheme (pullOfPushSim S₁ t₁) b κ c st₁ recDel₁ d _
      rfl rfl rfl).trans ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun r₂ _ => ?_
    rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact (ProbComp.eval_pure false).symm
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  all_goals exact hdec _ rfl

end ExecutionLaws

end Cslib.Crypto.Protocols.UC.TypedPush
