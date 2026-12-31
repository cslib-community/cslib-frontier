/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete

/-!
# Exact `11`-Step `.nonErasing` Real Execution Law for `otpSepEnv` in `UC.TypedPush.Adaptive`

This module establishes the exact scheduler-fuel behavior of `UC.otpReal.withWriteOnce .nonErasing`
with the empty-initial-corruption adaptive dummy adversary against `UC.otpSepEnv` in
`adaptiveTypedPushSystem`:

* `eval_run_adaptiveTypedPushSystem_otpSep_real`: deterministic `PMF.pure none` for `fuel < 11` and
  deterministic `PMF.pure (some true)` for `11 ≤ fuel`.
* `succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one` and
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: success probability `1` for
  `11 ≤ fuel` and `0` for `fuel < 11`.

## Model and scope

All theorems are original library infrastructure (no cited theorem) in the wrapper-only,
fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`) and pull-bridge wrapper (`adaptiveAdvComp`, `adaptiveEnvComp`). No PPT
or Word-RAM claim is made.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpSep_real`: exact
  `11`-step real `Option Bool` execution law against `UC.otpSepEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: exact success probability
  threshold at `11` scheduler steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

private abbrev OtpWOView := UC.WriteOnceView Bool Bool Unit
private abbrev OtpNetQ := UC.AdaptiveNetQ 2 Bool Unit
private abbrev OtpNetR := UC.AdaptiveNetR Bool Unit OtpWOView
private abbrev OtpRS (S : Type) :=
  UC.AdaptiveRouterState (UC.WriteOnceState S Bool Bool Unit 2) OtpWOView 2

private abbrev OtpRealSys (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
    (UC.adaptiveDummyAdversary (n := 2) (In := Bool) (Out := Bool) (View := OtpWOView)
      (fun _ => ∅) Unit Unit) UC.otpSepEnv κ

private abbrev OtpSched :=
  SchedulerState (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)
    (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)

private def otpSepMatch (r₁ : OtpNetR) (cor : Finset (Fin 2)) (c : Bool) : Bool :=
  match r₁ with
  | .corrupt (some rep₁) =>
      decide ((0 : Fin 2) ∉ cor) &&
        (UC.firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
  | _ => false

private def otpRec1 (k : Fin 2) : UC.PartyActivationRecord Bool Bool Unit :=
  { input := false, output := some true, coins := [⟨1, k⟩], postView := () }

private def otpRec0 (k : Fin 2) : UC.PartyActivationRecord Bool Bool Unit :=
  { input := false, output := some (decide (k.val = 0)), coins := [], postView := () }

private def otpRealRS0 : OtpRS (Bool × Option Bool) :=
  ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩

private def otpRealRS1 (k : Fin 2) : OtpRS (Bool × Option Bool) :=
  ⟨⟨(false, some (decide (k.val = 0))), fun j => if j = 1 then [otpRec1 k] else []⟩, ∅,
    fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then [otpRec1 k] else [])⟩]⟩

private def otpRealRS2 (k : Fin 2) : OtpRS (Bool × Option Bool) :=
  ⟨⟨(true, none), fun j => if j = 0 then [otpRec0 k] else [otpRec1 k]⟩, ∅,
    fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then [otpRec1 k] else [])⟩,
      ⟨(), some (if j = 0 then [otpRec0 k] else [otpRec1 k])⟩]⟩

private def otpSepCont0 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 1 false), fun _ =>
    ProbOracleComp.query (.inl (.party 0 false)) >>= fun (out₀ : Option Bool) =>
    ProbOracleComp.query (.inr (.corrupt 1)) >>= fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont1 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 0 false), fun (out₀ : Option Bool) =>
    ProbOracleComp.query (.inr (.corrupt 1)) >>= fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont2 (out₀ : Option Bool) : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inr (.corrupt 1), fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont3 (out₀ : Option Bool) (r₁ : OtpNetR) :
    AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.status (In := Bool)), fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private theorem adaptiveEnvComp_otpSepStart (κ : ℕ) (z : List Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.start z) none =
      pure ((.emit .partyQuery (.party 1 false), some otpSepCont0) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont0 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩) (some otpSepCont0) =
      pure ((.emit .partyQuery (.party 0 false), some otpSepCont1) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont1 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩) (some otpSepCont1) =
      pure ((.emit .advQuery (.corrupt 1), some (otpSepCont2 o)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont2 (κ : ℕ) (o : Option Bool) (r₁ : OtpNetR) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.advReply, r₁⟩) (some (otpSepCont2 o)) =
      pure ((.emit .partyQuery .status, some (otpSepCont3 o r₁)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont3 (κ : ℕ) (o : Option Bool) (r₁ : OtpNetR)
    (cor : Finset (Fin 2)) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .status cor⟩)
      (some (otpSepCont3 o r₁)) =
      pure ((.decide (o.elim false (otpSepMatch r₁ cor)), none) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem otpSep_real_step_ite {κ : ℕ} (fuel k : ℕ) (ts : OtpSched)
    (st : SystemState (OtpRealSys κ)) (y : OtpSched × SystemState (OtpRealSys κ))
    (ho : ts.output = none) (hstep : step (OtpRealSys κ) ts st = pure y)
    (hcont : ∀ f, ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f y.1 y.2).eval =
      if f < k then PMF.pure none else PMF.pure (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel ts st).eval =
      if fuel < k + 1 then PMF.pure none else PMF.pure (some true) := by
  cases fuel with
  | zero => simp [runFrom_zero, ho]
  | succ f =>
    rw [runFrom_succ, hstep, pure_bind]
    simpa only [Nat.add_lt_add_iff_right] using hcont f

private theorem otpSep_real_env_step {κ : ℕ} (fuel k : ℕ) (ts : OtpSched)
    (st : SystemState (OtpRealSys κ)) (d : EnvDelivery (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR))
    (o : EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR))
    (e' : (OtpRealSys κ).env.State)
    (ho : ts.output = none) (ht : ts.token = .env d)
    (hh : ((OtpRealSys κ).env.handle d st.env) = pure (o, e'))
    (hcont : ∀ f, ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f
      (ts.stepEnv (OtpRealSys κ).wiring o) ⟨e', st.node⟩).eval =
      if f < k then PMF.pure none else PMF.pure (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel ts st).eval =
      if fuel < k + 1 then PMF.pure none else PMF.pure (some true) := by
  refine otpSep_real_step_ite fuel k ts st
    (ts.stepEnv (OtpRealSys κ).wiring o, ⟨e', st.node⟩) ho ?_ hcont
  rw [step_env _ ho ht, hh, pure_bind]

private theorem otpSep_real_node_step {κ : ℕ} (fuel k : ℕ) (ts : OtpSched)
    (st : SystemState (OtpRealSys κ)) (r : PushRole)
    (inp : PortInput (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR r))
    (o : PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR r))
    (s' : ((OtpRealSys κ).comp r).State)
    (ho : ts.output = none) (ht : ts.token = .node r inp) (hnh : r ∉ ts.halted)
    (hh : ((OtpRealSys κ).comp r).handle inp (st.node r) = pure (o, s'))
    (hcont : ∀ f, ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f
      (ts.stepNode (OtpRealSys κ).wiring r o) (st.updateNode r s')).eval =
      if f < k then PMF.pure none else PMF.pure (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel ts st).eval =
      if fuel < k + 1 then PMF.pure none else PMF.pure (some true) := by
  refine otpSep_real_step_ite fuel k ts st
    (ts.stepNode (OtpRealSys κ).wiring r o, st.updateNode r s') ho ?_ hcont
  rw [step_node_of_not_mem_halted _ ho ht hnh, hh, pure_bind]

private theorem otpReal_init_eval (κ : ℕ) :
    (initSystem (OtpRealSys κ)).eval =
      PMF.pure (SystemState.mk none (fun
        | PushRole.adv => AdaptiveAdvState.idle ()
        | PushRole.proto => otpRealRS0) : SystemState (OtpRealSys κ)) := by
  rw [eval_init_adaptiveTypedPushSystem]
  refine (PMF.pure_bind _ _).trans ?_
  have hproto : (UC.adaptiveRouter .adaptive (UC.otpReal.withWriteOnce .nonErasing) κ
        (∅ : Finset (Fin 2))).init.eval = PMF.pure otpRealRS0 := by
    simp [UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
      UC.otpReal, UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange, otpRealRS0]
  rw [show ((UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit).initial κ : Finset (Fin 2)) = ∅
    from rfl, hproto]
  exact (PMF.pure_map (fun sP : OtpRS (Bool × Option Bool) =>
      ({ env := none, node := fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) sP } :
        SystemState (OtpRealSys κ))) otpRealRS0).trans
    (congrArg PMF.pure (by congr 1; funext i; cases i <;> rfl))

private theorem otpReal_handle_party1_eval (κ : ℕ) :
    ((OtpRealSys κ).comp .proto).handle
      ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 1 false⟩ otpRealRS0 =
    ProbComp.unifFin 1 >>= fun k =>
      pure (PushOutcome.emit PushProtoOut.partyReply (AdaptivePartyR.party (some true)),
        (otpRealRS1 k : ((OtpRealSys κ).comp PushRole.proto).State)) := by
  simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce, UC.otpReal,
    UC.recordCoins, UC.AdaptiveProtocol.recordSnapshot, StateT.run, otpRealRS0, otpRealRS1,
    otpRec1, Finset.notMem_empty, ↓reduceIte, map_eq_pure_bind, UC.recordCoinsFrom_bind,
    UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure, Machine.closeProgram_bind,
    Machine.closeProgram_pure, bind_assoc, pure_bind, AdaptivePartyR.ofSpec]
  rfl

private theorem otpReal_handle_party0_eval (κ : ℕ) (k : Fin 2) :
    ((OtpRealSys κ).comp .proto).handle
      ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 0 false⟩ (otpRealRS1 k) =
    pure (PushOutcome.emit PushProtoOut.partyReply
      (AdaptivePartyR.party (some (decide (k.val = 0)))), otpRealRS2 k) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
    UC.otpReal, UC.recordCoins, UC.AdaptiveProtocol.recordSnapshot, StateT.run,
    otpRealRS1, h01, ↓reduceIte, Finset.notMem_empty, Bool.false_xor,
    UC.recordCoinsFrom_pure, Machine.closeProgram_pure, pure_bind, AdaptivePartyR.ofSpec,
    Fin.isValue, Fin.val_eq_zero_iff, List.nil_append, List.cons_append]
  refine congrArg (fun x => pure (_, x)) ?_
  dsimp only [otpRealRS2]
  congr 1
  · congr 1; funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

private theorem otpReal_handle_corrupt1 (κ : ℕ) (k : Fin 2) :
    let rep1 : UC.CorruptionReport OtpWOView :=
      ⟨⟨(), some (if (1 : Fin 2) = 0 then [otpRec0 k] else [otpRec1 k])⟩,
        some ((otpRealRS2 k).trace 1)⟩
    ((OtpRealSys κ).comp .proto).handle ⟨.netQuery, .corrupt 1⟩ (otpRealRS2 k) =
      pure (.emit .netReply (.corrupt (some rep1)),
        ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩) := by
  simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
    UC.otpReal, UC.AdaptiveProtocol.corruptionReport, StateT.run,
    Machine.closeProgram_pure, otpRealRS2]
  rfl

private theorem otpReal_handle_status1 (κ : ℕ) (k : Fin 2) :
    let rs3 : OtpRS (Bool × Option Bool) := ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩
    ((OtpRealSys κ).comp .proto).handle ⟨.partyQuery, .status⟩ rs3 =
      pure (.emit .partyReply (.status {1}), rs3) := by
  simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
    Machine.closeProgram_pure, AdaptivePartyR.ofSpec, pure_bind]
  rfl

private theorem otpReal_handle_adv_wait (κ : ℕ) :
    ((OtpRealSys κ).comp .adv).handle ⟨.advQuery, .corrupt 1⟩ (.idle ()) =
      pure (.emit .netQuery (.corrupt 1), .waiting fun u => pure (u, ())) := rfl

private theorem otpReal_handle_adv_reply (κ : ℕ) (r : OtpNetR) :
    ((OtpRealSys κ).comp .adv).handle ⟨.netReply, r⟩ (.waiting fun u => pure (u, ())) =
      pure (.emit .advReply r, .idle ()) := by
  simp [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveAdvComp,
    UC.adaptiveDummyAdversary, Machine.id, UC.advance_pure, adaptiveAdvAction]

private theorem otpSep_real_after_party1 {κ : ℕ} (k : Fin 2) (fuel : ℕ)
    (ts : OtpSched) (st : SystemState (OtpRealSys κ))
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .env (.deliver ⟨.partyReply, .party (some true)⟩))
    (he : st.env = some otpSepCont0) (ha : st.node .adv = .idle ())
    (hp : st.node .proto = otpRealRS1 k) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel ts st).eval =
      if fuel < 9 then PMF.pure none else PMF.pure (some true) := by
  let rep1 : UC.CorruptionReport OtpWOView :=
    ⟨⟨(), some (if (1 : Fin 2) = 0 then [otpRec0 k] else [otpRec1 k])⟩,
      some ((otpRealRS2 k).trace 1)⟩
  let rs3 : OtpRS (Bool × Option Bool) := ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩
  refine otpSep_real_env_step fuel 8 ts st _ _ _ ho ht
    (by rw [he]; exact adaptiveEnvComp_otpSepCont0 κ (some true)) fun f₁ => ?_
  refine otpSep_real_node_step f₁ 7 _ _ .proto _ _ (otpRealRS2 k) (by simp [typed_push_simps, ho])
    rfl (by simp [typed_push_simps, hh]) (by simp only [hp]; exact otpReal_handle_party0_eval κ k)
    fun f₂ => ?_
  refine otpSep_real_env_step f₂ 6 _ _ _ _ _ (by simp [typed_push_simps, ho]) rfl
    (adaptiveEnvComp_otpSepCont1 κ _) fun f₃ => ?_
  refine otpSep_real_node_step f₃ 5 _ _ .adv _ _ _ (by simp [typed_push_simps, ho]) rfl
    (by simp [typed_push_simps, hh])
    (by simp only [SystemState.updateNode, Function.update, ha]; exact otpReal_handle_adv_wait κ)
    fun f₄ => ?_
  refine otpSep_real_node_step f₄ 4 _ _ .proto _ _ rs3 (by simp [typed_push_simps, ho]) rfl
    (by simp [typed_push_simps, hh])
    (by simp only [SystemState.updateNode, Function.update]; exact otpReal_handle_corrupt1 κ k)
    fun f₅ => ?_
  refine otpSep_real_node_step f₅ 3 _ _ .adv _ _ _ (by simp [typed_push_simps, ho]) rfl
    (by simp [typed_push_simps, hh])
    (by simp only [SystemState.updateNode, Function.update]; exact otpReal_handle_adv_reply κ _)
    fun f₆ => ?_
  refine otpSep_real_env_step f₆ 2 _ _ _ _ _ (by simp [typed_push_simps, ho]) rfl
    (adaptiveEnvComp_otpSepCont2 κ _ _) fun f₇ => ?_
  refine otpSep_real_node_step f₇ 1 _ _ .proto _ _ rs3 (by simp [typed_push_simps, ho]) rfl
    (by simp [typed_push_simps, hh])
    (by simp only [SystemState.updateNode, Function.update]; exact otpReal_handle_status1 κ k)
    fun f₈ => ?_
  cases f₈ with
  | zero => simp [runFrom_zero, typed_push_simps, ho]
  | succ f₉ =>
    rw [runFrom_succ, step_env _ (by simp [typed_push_simps, ho]) rfl]
    dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, SystemState.updateNode]
    rw [adaptiveEnvComp_otpSepCont3, pure_bind, pure_bind,
      runFrom_of_output_isSome _ f₉ (by simp [typed_push_simps])]
    fin_cases k <;> simp [otpSepMatch, UC.firstLoggedCoin, otpRec1]

/-- **Exact `11`-step real execution law for `otpSepEnv`:** running `otpReal.withWriteOnce
.nonErasing` with the empty-initial-corruption adaptive dummy adversary against `otpSepEnv` times
out deterministically for every `fuel < 11` and outputs `some true` deterministically for every
`11 ≤ fuel`. -/
theorem eval_run_adaptiveTypedPushSystem_otpSep_real (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval =
      if fuel < 11 then PMF.pure none else PMF.pure (some true) := by
  let s0 : SystemState (OtpRealSys κ) :=
    { env := none, node := fun | .adv => .idle () | .proto => otpRealRS0 }
  change (run (OtpRealSys κ) z fuel).eval = _
  rw [eval_run, otpReal_init_eval κ, PMF.pure_bind, ← ProbComp.eval_map]
  refine otpSep_real_env_step fuel 10 (SchedulerState.initial z) s0 _ _ _ rfl rfl
    (adaptiveEnvComp_otpSepStart κ z) fun f₁ => ?_
  cases f₁ with
  | zero => simp [runFrom_zero, SchedulerState.initial, typed_push_simps]
  | succ f₂ =>
    let ts1 := (SchedulerState.initial z).stepEnv (OtpRealSys κ).wiring
      (.emit .partyQuery (.party 1 false))
    let st1 : SystemState (OtpRealSys κ) := { env := some otpSepCont0, node := s0.node }
    let cont (p : PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView
        OtpNetQ OtpNetR PushRole.proto) × OtpRS (Bool × Option Bool)) :=
      ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f₂
        (ts1.stepNode (OtpRealSys κ).wiring PushRole.proto p.1)
        (st1.updateNode PushRole.proto p.2)).eval
    have h1e : ((ProbComp.unifFin 1 >>= fun k =>
          pure (PushOutcome.emit PushProtoOut.partyReply
            (AdaptivePartyR.party (some true)), otpRealRS1 k)).eval.bind cont) =
        (ProbComp.unifFin 1).eval.bind fun k =>
          cont (PushOutcome.emit PushProtoOut.partyReply
            (AdaptivePartyR.party (some true)), otpRealRS1 k) := by
      rw [ProbComp.eval_bind, PMF.bind_bind]; simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [runFrom_succ, step_node_of_not_mem_halted _
      (by simp [SchedulerState.initial, typed_push_simps]) rfl
      (by simp [SchedulerState.initial, typed_push_simps]),
      show st1.node .proto = otpRealRS0 from rfl, bind_assoc, map_bind, ProbComp.eval_bind]
    simp only [pure_bind, show (f₂ + 1 < 10) ↔ (f₂ < 9) by omega]
    refine (congrArg (fun p : ProbComp _ => p.eval.bind cont)
      (otpReal_handle_party1_eval κ)).trans (h1e.trans ?_)
    refine (congrArg (ProbComp.unifFin 1).eval.bind (funext fun k => ?_)).trans
      (PMF.bind_const _ _)
    exact otpSep_real_after_party1 k f₂ _ _
      (by simp [ts1, SchedulerState.initial, typed_push_simps])
      (by simp [ts1, SchedulerState.initial, typed_push_simps]) rfl rfl
      (by simp [st1, SystemState.updateNode, Function.update, s0]; rfl)
      (by simp [st1, SystemState.updateNode, Function.update]; rfl)

/-- For `11 ≤ fuel`, `otpSepEnv` accepts `otpReal.withWriteOnce .nonErasing` with probability
`1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : 11 ≤ fuel) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 1 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel,
    ite_eq_right (not_lt_of_ge hf), PMF.pure_map]
  simp [Game.succProbability]

/-- For `fuel < 11`, `otpSepEnv` times out and `exec` returns `false` with probability `1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 11) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 0 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel, ite_eq_left hf,
    PMF.pure_map]
  simp [Game.succProbability]

end Cslib.Crypto.Protocols.UC.TypedPush
