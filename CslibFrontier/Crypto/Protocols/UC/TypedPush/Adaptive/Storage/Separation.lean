/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Game.PRHL
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SuppCases

/-!
# Unconditional `≥ 1 / 2` `.nonErasing` Coin-Exposure Separation in `UC.TypedPush.Adaptive`

This module establishes the exact `11`-step real scheduler-fuel threshold and the unconditional
ideal-side `≤ 1 / 2` upper bound and `≥ 1 / 2` distinguishing advantage separation for
`UC.otpReal.withWriteOnce .nonErasing` vs. `UC.otpIdeal.withWriteOnce .nonErasing` against
`UC.otpSepEnv` in `adaptiveTypedPushSystem`:

* `eval_run_adaptiveTypedPushSystem_otpSep_real`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: deterministic timeout
  (`PMF.pure none`, success probability `0`) for `fuel < 11` and deterministic acceptance
  (`PMF.pure (some true)`, success probability `1`) for `11 ≤ fuel`.
* `succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half`,
  `advantage_adaptiveTypedPushSystem_otpSep_ge_half`: ideal success probability at most `1 / 2`
  against every unbounded simulator and every ideal fuel, giving `≥ 1 / 2` separation.

## Model and scope

All theorems are original library infrastructure (no cited theorem) in the wrapper-only,
fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`) and pull-bridge wrappers (`adaptiveAdvComp`, `adaptiveEnvComp`); under
`.nonErasing`, `UC.adaptiveRouter` populates `CorruptionReport.history`. No PPT or Word-RAM claim
is made.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpSep_real`: exact
  `11`-step real `Option Bool` execution law against `UC.otpSepEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`: exact real success-probability
  threshold at `11` scheduler steps.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half`
  and `advantage_adaptiveTypedPushSystem_otpSep_ge_half`: unconditional `≤ 1 / 2` ideal-side bound
  and `≥ 1 / 2` coin-exposure separation under `.nonErasing`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Game.PRHL
open scoped NNReal ENNReal

private abbrev OtpWOView := UC.WriteOnceView Bool Bool Unit
private abbrev OtpNetQ := UC.AdaptiveNetQ 2 Bool Unit
private abbrev OtpNetR := UC.AdaptiveNetR Bool Unit OtpWOView
private abbrev OtpRS (S : Type) :=
  UC.AdaptiveRouterState (UC.WriteOnceState S Bool Bool Unit 2) OtpWOView 2
private abbrev OtpRealSys (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
    (UC.adaptiveDummyAdversary (n := 2) (In := Bool) (Out := Bool) (View := OtpWOView)
      (fun _ => ∅) Unit Unit) UC.otpSepEnv κ
private abbrev OtpIdealSys (κ : ℕ)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) :=
  adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ
private abbrev OtpSched :=
  SchedulerState (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)
    (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
private abbrev OtpIdealHideRel (a₁ a₂ : OtpRS (Bool × Bool)) : Prop :=
  a₁.corrupted = a₂.corrupted ∧ a₁.inner.inner = a₂.inner.inner ∧
    a₁.inner.tapes 1 = a₂.inner.tapes 1 ∧ a₁.trace 1 = a₂.trace 1
private abbrev OtpEnvRes (κ : ℕ) :=
  EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) × (adaptiveEnvComp UC.otpSepEnv κ).State

private def otpSepMatch (r₁ : OtpNetR) (cor : Finset (Fin 2)) (c : Bool) : Bool :=
  match r₁ with
  | .corrupt (some rep₁) =>
      decide ((0 : Fin 2) ∉ cor) &&
        (UC.firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
  | _ => false

private def otpSepTail (out₀ : Option Bool) (r₁ : OtpNetR) :
    ProbOracleComp (adaptiveExecSpec 2 Bool Bool OtpNetQ OtpNetR) Bool :=
  ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun cor =>
    pure (out₀.elim false (otpSepMatch r₁ cor))

private def otpSepCont3 (out₀ : Option Bool) (r₁ : OtpNetR) :
    AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.status (In := Bool)), fun cor => pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont2 (out₀ : Option Bool) : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inr (.corrupt 1), otpSepTail out₀⟩

private def otpSepCont1 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 0 false), fun out₀ => ProbOracleComp.query (.inr (.corrupt 1)) >>= otpSepTail out₀⟩

private def otpSepCont0 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 1 false), fun _ => ProbOracleComp.query (.inl (.party 0 false)) >>= fun out₀ =>
    ProbOracleComp.query (.inr (.corrupt 1)) >>= otpSepTail out₀⟩

private theorem adaptiveEnvComp_otpSepCont1 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩) (some otpSepCont1) =
      pure ((.emit .advQuery (.corrupt 1), some (otpSepCont2 o)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

section RealExecution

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

end RealExecution

section IdealUpperBound

private abbrev otpSepPostEnv (o : Option Bool) (ts : OtpSched)
    (e : Option (AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR)) : Prop :=
  (∀ z', ts.token ≠ .env (.start z')) ∧
    (e = some (otpSepCont2 o) ∨ ∃ r₁, e = some (otpSepCont3 o r₁))

private theorem stepNode_ne_start (ts : OtpSched) (j : PushRole)
    (o : PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR j))
    (z' : List Bool) :
    (ts.stepNode (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) j o).token ≠
      .env (.start z') := by
  cases o with
  | emit p _ => cases j <;> cases p <;> simp [typed_push_simps, pushWiring, ActiveToken.ofDest]
  | _ => simp [typed_push_simps]

private theorem stepEnv_ne_start (ts : OtpSched) (hns : ∀ z', ts.token ≠ .env (.start z'))
    (o : EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)) (z' : List Bool) :
    (ts.stepEnv (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) o).token ≠
      .env (.start z') := by
  cases o with
  | emit p _ => cases p <;> simp [typed_push_simps, pushWiring, ActiveToken.ofDest]
  | decide _ => simpa [typed_push_simps] using hns z'

private theorem proto_handle_status_reply {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (inp : PortInput (adaptiveProtoSig 2 Bool Bool Unit Unit OtpWOView))
    (s : OtpRS (Bool × Bool)) {cor : Finset (Fin 2)} {s' : OtpRS (Bool × Bool)}
    (hs : (((OtpIdealSys κ S).comp .proto).handle inp s).eval
      (PushOutcome.emit PushProtoOut.partyReply (AdaptivePartyR.status cor), s') ≠ 0) :
    cor = s.corrupted := by
  replace hs := (PMF.mem_support_iff _ _).mpr hs
  rcases inp with ⟨_ | _, pq⟩ <;> dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
    adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
  · cases pq with
    | status => supp_cases hs [Machine.closeProgram_pure, AdaptivePartyR.ofSpec]; rfl
    | party i _ => by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hs <;>
        supp_cases hs [Machine.closeProgram_bind, Machine.closeProgram_pure, AdaptivePartyR.ofSpec]
  · rcases pq with ⟨i, _⟩ | i | _ <;> first
      | (by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hs <;>
          supp_cases hs [Machine.closeProgram_bind, Machine.closeProgram_pure])
      | supp_cases hs [Machine.closeProgram_bind, Machine.closeProgram_pure]

private theorem status_reply_mem_of_step {κ : ℕ} {P : Finset (Fin 2) → Prop}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    {ts ts' : OtpSched} {st st' : SystemState (OtpIdealSys κ S)}
    (ho : ts.output = none)
    (hstat : ∀ cor, ts.token = .env (.deliver ⟨.partyReply, .status cor⟩) → P cor)
    (hcur : P (st.node .proto).corrupted)
    (hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support)
    {cor : Finset (Fin 2)} (htok : ts'.token = .env (.deliver ⟨.partyReply, .status cor⟩)) :
    P cor := by
  cases ht : ts.token with
  | env _ =>
    supp_cases hmem [step, ho, ht] with ⟨⟨o, _⟩, _, rfl, _⟩
    cases o with
    | decide _ => exact hstat cor (by simpa [typed_push_simps] using htok)
    | emit p _ => cases p <;> simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
        typed_push_simps, pushWiring, ActiveToken.ofDest] at htok
  | node j inp =>
    by_cases hh : j ∈ ts.halted
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]; simp at htok
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o, _⟩, hs, rfl, _⟩
      obtain ⟨p, m, rfl⟩ : ∃ p m, o = .emit p m := by
        cases o <;> simp [typed_push_simps] at htok ⊢
      cases j with
      | adv => cases p <;> simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
          typed_push_simps, pushWiring, ActiveToken.ofDest] at htok
      | proto => cases p with
        | netReply => simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem, typed_push_simps,
            pushWiring, ActiveToken.ofDest] at htok
        | partyReply =>
          have hm : m = .status cor := by
            simpa [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveWiring,
              typed_push_simps, pushWiring, ActiveToken.ofDest] using htok
          subst hm
          exact (proto_handle_status_reply inp (st.node .proto)
            ((PMF.mem_support_iff _ _).mp hs)) ▸ hcur

private theorem otpSep_env_cont2_pair (κ : ℕ)
    (d : EnvDelivery (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)) (hns : ∀ z', d ≠ .start z') :
    (∃ m, ∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont2 o)) =
      pure ((.emit .partyQuery .status, some (otpSepCont3 o m)) : OtpEnvRes κ)) ∨
    (∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont2 o)) =
      pure ((.decide false, some (otpSepCont2 o)) : OtpEnvRes κ)) := by
  rcases d with z' | ⟨_ | _, m⟩ | _
  · exact (hns z' rfl).elim
  · exact Or.inr fun _ => by cases m <;> rfl
  · exact Or.inl ⟨m, fun _ => rfl⟩
  · exact Or.inr fun _ => rfl

private theorem otpSep_env_cont3_pair (κ : ℕ) (r₁ : OtpNetR)
    (d : EnvDelivery (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)) (hns : ∀ z', d ≠ .start z') :
    (∃ cor, d = .deliver ⟨.partyReply, .status cor⟩ ∧
      ∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont3 o r₁)) =
        pure ((.decide (o.elim false (otpSepMatch r₁ cor)), none) : OtpEnvRes κ)) ∨
    (∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont3 o r₁)) =
      pure ((.decide false, some (otpSepCont3 o r₁)) : OtpEnvRes κ)) := by
  rcases d with z' | ⟨_ | _, m⟩ | _
  · exact (hns z' rfl).elim
  · cases m with
    | party _ => exact Or.inr fun _ => rfl
    | status cor => exact Or.inl ⟨cor, rfl, fun o => by
        simp only [adaptiveEnvComp, otpSepCont3, adaptiveEnvAction, UC.advance_pure, map_pure]⟩
  · exact Or.inr fun _ => rfl
  · exact Or.inr fun _ => rfl

private theorem otpSep_postEnv_step_ok {κ : ℕ} {o : Option Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    {ts ts' : OtpSched} {st st' : SystemState (OtpIdealSys κ S)}
    (hE : otpSepPostEnv o ts st.env) (ho : ts.output = none)
    (hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support) :
    ts'.output = some false ∨ (ts'.output = none ∧ otpSepPostEnv o ts' st'.env) ∨
      (∃ r₁ cor, ts'.output = some (o.elim false (otpSepMatch r₁ cor)) ∧
        st.env = some (otpSepCont3 o r₁) ∧
        ts.token = .env (.deliver ⟨.partyReply, .status cor⟩)) := by
  cases ht : ts.token with
  | node j _ =>
    by_cases hh : j ∈ ts.halted
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]
      exact Or.inr (Or.inl ⟨rfl, fun _ hz => by simp [typed_push_simps] at hz, hE.2⟩)
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o', _⟩, _, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨by cases o' <;> simp [typed_push_simps, ho], stepNode_ne_start ts j o',
        hE.2⟩)
  | env d =>
    supp_cases hmem [step, ho, ht] with ⟨⟨_, _⟩, hs, rfl, rfl⟩
    have hnsd : ∀ z', d ≠ .start z' := fun z' hz => hE.1 z' (ht.trans (congrArg ActiveToken.env hz))
    rcases hE.2 with he | ⟨r₁, he⟩ <;> rw [he] at hs
    · rcases otpSep_env_cont2_pair κ d hnsd with ⟨m, hS⟩ | hS <;>
        supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, hS]
      · exact Or.inr (Or.inl ⟨by simp [typed_push_simps, ho], stepEnv_ne_start ts hE.1 _,
          Or.inr ⟨m, rfl⟩⟩)
      · exact Or.inl (by simp [typed_push_simps])
    · rcases otpSep_env_cont3_pair κ r₁ d hnsd with ⟨cor, rfl, hS⟩ | hS <;>
        supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, hS]
      · exact Or.inr (Or.inr ⟨r₁, cor, by simp [typed_push_simps], he, rfl⟩)
      · exact Or.inl (by simp [typed_push_simps])

private theorem otpSep_ideal_zero {κ : ℕ} {o : Option Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st : SystemState (OtpIdealSys κ S))
    (hc : o = none ∨ ((0 : Fin 2) ∈ (st.node .proto).corrupted ∧
      ∀ cor, ts.token = .env (.deliver ⟨.partyReply, .status cor⟩) → (0 : Fin 2) ∈ cor))
    (ho : ts.output ≠ some true) (hE : otpSepPostEnv o ts st.env) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) = 0 := by
  induction f generalizing ts st with
  | zero => simp [runFrom_zero, ho.symm]
  | succ f ih =>
    cases hto : ts.output with
    | some b =>
      have hb : b = false := by cases b <;> simp_all
      rw [runFrom_of_output_isSome _ (f + 1) (by simp [hto])]; simp [hto, hb]
    | none =>
      rw [runFrom_succ, map_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun ⟨ts', st'⟩ => ?_
      by_cases hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support
      · have hrun1' : (ts', st') ∈ (runFrom (OtpIdealSys κ S) 1 ts st).eval.support := by
          simpa only [runFrom_succ, runFrom_zero, Prod.mk.eta, bind_pure] using hmem
        have hsub := (support_runFrom_adaptiveProtoComp_mono .adaptive
          (UC.otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ) (adaptiveAdvComp S κ)
          (adaptiveEnvComp UC.otpSepEnv κ) 1 (show (ts', st') ∈ (runFrom (execSystem
            (adaptiveProtoComp .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ))
            (adaptiveAdvComp S κ) (adaptiveEnvComp UC.otpSepEnv κ)) 1 ts st).eval.support
            from hrun1')).1
        have hc' : o = none ∨ ((0 : Fin 2) ∈ (st'.node .proto).corrupted ∧
            ∀ cor, ts'.token = .env (.deliver ⟨.partyReply, .status cor⟩) → (0 : Fin 2) ∈ cor) :=
          hc.imp id fun ⟨h0, hstat⟩ => ⟨hsub h0, fun cor htok =>
            status_reply_mem_of_step (P := fun d => (0 : Fin 2) ∈ d) hto hstat h0 hmem htok⟩
        rcases otpSep_postEnv_step_ok hE hto hmem with hfalse | ⟨hne, hE'⟩ | ⟨r₁, cor, hres, _, htk⟩
        · rw [runFrom_of_output_isSome _ f (by simp [hfalse])]; simp [hfalse]
        · rw [ih ts' st' hc' (by simp [hne]) hE', mul_zero]
        · rw [runFrom_of_output_isSome _ f (by simp [hres])]
          have hm : o.elim false (otpSepMatch r₁ cor) = false := by
            rcases hc with rfl | ⟨_, hstat⟩
            · rfl
            · cases o with
              | none => rfl
              | some _ => cases r₁ with
                | corrupt rep => cases rep <;> simp [otpSepMatch, hstat cor htk]
                | _ => rfl
          simp [hres, hm]
      · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]

private theorem coupled_otpIdeal_hideZero_party {κ : ℕ} (i : Fin 2) (x : Bool)
    {s₁ s₂ : OtpRS (Bool × Bool)} (hR : OtpIdealHideRel s₁ s₂) :
    Coupled (Machine.closeProgram ((((UC.otpIdeal.withWriteOnce .nonErasing).machine κ).handle
        (.inl (i, x))).run s₁.inner)).eval
      (Machine.closeProgram ((((UC.otpIdeal.withWriteOnce .nonErasing).machine κ).handle
        (.inl (i, x))).run s₂.inner)).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧ OtpIdealHideRel
        ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ y₁.2 s₁.corrupted s₁.trace)
        ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ y₂.2 s₂.corrupted s₂.trace) := by
  rcases hR with ⟨hcor, hinn, ht1, htr1⟩
  simp only [UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.recordCoins, StateT.run,
    UC.AdaptiveProtocol.recordSnapshot]
  rcases hs2 : s₂.inner.inner with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
    simp only [hinn, hs2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      UC.recordCoinsFrom_bind, UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure,
      bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  case false.true.«0» =>
    exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩
  all_goals exact rhl_pure ⟨rfl, hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩

private theorem coupled_otpIdeal_hideZero_proto {κ : ℕ}
    (C₀ : Finset (Fin 2)) (inp : PortInput (adaptiveProtoSig 2 Bool Bool Unit Unit OtpWOView))
    (s₁ s₂ : OtpRS (Bool × Bool)) (hR : OtpIdealHideRel s₁ s₂)
    (hne0 : inp ≠ ⟨.netQuery, .corrupt 0⟩) :
    Coupled ((adaptiveProtoComp .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
        inp s₁).eval
      ((adaptiveProtoComp .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
        inp s₂).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧ OtpIdealHideRel y₁.2 y₂.2 := by
  rcases hR with ⟨hc, hinn, ht1, htr1⟩
  have hR : OtpIdealHideRel s₁ s₂ := ⟨hc, hinn, ht1, htr1⟩
  rcases inp with ⟨_ | _, pq⟩ <;>
    dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
  · rcases pq with ⟨i, x⟩ | _
    · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hc ▸ hi, ↓reduceIte]
      · simp only [Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure]
        exact rhl_pure ⟨rfl, hR⟩
      · simp only [Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, bind_assoc, pure_bind]
        exact rhl_bind (coupled_otpIdeal_hideZero_party i x hR) fun _ _ ⟨ho, hr⟩ =>
          rhl_pure ⟨by rw [ho], hr⟩
    · simp only [Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure, hc]
      exact rhl_pure ⟨rfl, hR⟩
  · rcases pq with ⟨i, x⟩ | i | _
    · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hc ▸ hi, ↓reduceIte]
      · simp only [Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, bind_assoc, pure_bind]
        exact rhl_bind (coupled_otpIdeal_hideZero_party i x hR) fun _ _ ⟨ho, hr⟩ =>
          rhl_pure ⟨by rw [ho], hr⟩
      · simp only [Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure]
        exact rhl_pure ⟨rfl, hR⟩
    · fin_cases i
      · exact (hne0 rfl).elim
      · by_cases h1 : (1 : Fin 2) ∈ s₁.corrupted <;> simp only [Fin.mk_one, h1, hc ▸ h1,
          ↓reduceIte, UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal,
          UC.AdaptiveProtocol.corruptionReport, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure]
        · exact rhl_pure ⟨by simp [ht1, htr1], hc, hinn, ht1, htr1⟩
        · exact rhl_pure ⟨by simp [ht1, htr1], congrArg (insert 1) hc, hinn, ht1, htr1⟩
    · simp only [UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.AdaptiveProtocol.recordSnapshot]
      exact rhl_pure ⟨rfl, hc, hinn, ht1, by simp [htr1, ht1]⟩

private theorem otpSep_ideal_corrupt0_zero {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st₁ : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (ht : ts.token = .node .proto ⟨.netQuery, .corrupt 0⟩)
    (hh : .proto ∉ ts.halted) (hE : otpSepPostEnv (some c) ts st₁.env) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₁).eval (some true) = 0 := by
  rw [runFrom_succ, map_bind, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun ⟨ts', st'⟩ => ?_
  by_cases hm : (ts', st') ∈ (step (OtpIdealSys κ S) ts st₁).eval.support
  · supp_cases hm [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o, p'⟩, hs, rfl, rfl⟩
    have h0' : (0 : Fin 2) ∈ p'.corrupted ∧ ∃ r, o = .emit .netReply r := by
      dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
      by_cases h0 : (0 : Fin 2) ∈ (st₁.node .proto).corrupted <;>
        simp only [h0, ↓reduceIte] at hs <;> supp_cases hs [Machine.closeProgram_pure]
      · exact ⟨h0, _, rfl⟩
      · exact ⟨Finset.mem_insert_self 0 _, _, rfl⟩
    rcases h0' with ⟨h0', r, rfl⟩
    let ts' := ts.stepNode (OtpIdealSys κ S).wiring .proto (.emit .netReply r)
    exact mul_eq_zero_of_right _ (otpSep_ideal_zero f ts' (st₁.updateNode .proto p')
      (Or.inr ⟨by simpa using h0', fun cor htk => by
        simp [ts', OtpIdealSys, adaptiveTypedPushSystem, execSystem, typed_push_simps,
          pushWiring, ActiveToken.ofDest] at htk⟩)
      (by simp [ts', typed_push_simps, ho])
      ⟨by dsimp only [ts', OtpIdealSys, adaptiveTypedPushSystem, execSystem]
          exact stepNode_ne_start ts .proto (.emit .netReply r), hE.2⟩)
  · rw [PMF.mem_support_iff, not_not] at hm; simp [hm]

private theorem otpSep_hideZero_step_le {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (hto : ts.output = none) (hE : otpSepPostEnv (some c) ts st₁.env)
    (hstep : Coupled (step (OtpIdealSys κ S) ts st₁).eval (step (OtpIdealSys κ S) ts st₂).eval
      fun x₁ x₂ => x₁.1 = x₂.1 ∧ x₁.2.env = x₂.2.env ∧ x₁.2.node .adv = x₂.2.node .adv ∧
        OtpIdealHideRel (x₁.2.node .proto) (x₂.2.node .proto))
    (ih : ∀ ts' s₁' s₂', s₁'.env = s₂'.env → s₁'.node .adv = s₂'.node .adv →
      OtpIdealHideRel (s₁'.node .proto) (s₂'.node .proto) → otpSepPostEnv (some c) ts' s₁'.env →
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts' s₁').eval (some true) ≤
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts' s₂').eval (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₁).eval (some true) ≤
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₂).eval (some true) := by
  obtain ⟨ω, ⟨hL, hR⟩, hsupp⟩ := hstep
  rw [runFrom_succ, runFrom_succ, map_bind, map_bind, ProbComp.eval_bind, ProbComp.eval_bind,
    ← hL, ← hR, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨ts₁, s₁'⟩, ⟨ts₂, s₂'⟩⟩ => ?_
  by_cases hmem : ((ts₁, s₁'), (ts₂, s₂')) ∈ ω.support
  · obtain ⟨hts, he', ha', hp'⟩ := hsupp _ hmem
    have hm1 : (ts₁, s₁') ∈ (step (OtpIdealSys κ S) ts st₁).eval.support := by
      rw [← hL, PMF.mem_support_map_iff]; exact ⟨_, hmem, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_apply] at *
    rw [← hts]
    rcases otpSep_postEnv_step_ok hE hto hm1 with hfl | ⟨_, hE'⟩ | ⟨_, _, hres, _, _⟩
    · rw [runFrom_of_output_isSome _ f (by simp [hfl]),
        runFrom_of_output_isSome _ f (by simp [hfl])]; exact le_rfl
    · exact ih ts₁ s₁' s₂' he' ha' hp' hE'
    · rw [runFrom_of_output_isSome _ f (by simp [hres]),
        runFrom_of_output_isSome _ f (by simp [hres])]; exact le_rfl
  · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]

private theorem otpSep_ideal_hideZero_le {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (he : st₁.env = st₂.env) (ha : st₁.node .adv = st₂.node .adv)
    (hp : OtpIdealHideRel (st₁.node .proto) (st₂.node .proto))
    (hE : otpSepPostEnv (some c) ts st₁.env) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st₁).eval (some true) ≤
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st₂).eval (some true) := by
  induction f generalizing ts st₁ st₂ with
  | zero => simp [runFrom_zero]
  | succ f ih =>
    cases hto : ts.output with
    | some _ =>
      rw [runFrom_of_output_isSome _ (f + 1) (by simp [hto]),
        runFrom_of_output_isSome _ (f + 1) (by simp [hto])]; simp [hto]
    | none =>
      cases ht : ts.token with
      | env _ =>
        refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
        rw [step_env _ hto ht, step_env _ hto ht, he, ProbComp.eval_bind, ProbComp.eval_bind]
        exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, rfl, ha, hp⟩
      | node j inp =>
        by_cases hh : j ∈ ts.halted
        · refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
          rw [step_node_of_mem_halted _ hto ht hh, step_node_of_mem_halted _ hto ht hh]
          exact rhl_pure ⟨rfl, he, ha, hp⟩
        · cases j with
          | adv =>
            refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
            rw [step_node_of_not_mem_halted _ hto ht hh, step_node_of_not_mem_halted _ hto ht hh,
              ha, ProbComp.eval_bind, ProbComp.eval_bind]
            exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, he, rfl, hp⟩
          | proto =>
            by_cases hcor0 : inp = ⟨.netQuery, .corrupt 0⟩
            · subst hcor0
              exact (otpSep_ideal_corrupt0_zero f ts st₁ hto ht hh hE).le.trans zero_le
            · refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
              rw [step_node_of_not_mem_halted _ hto ht hh, step_node_of_not_mem_halted _ hto ht hh,
                ProbComp.eval_bind, ProbComp.eval_bind]
              exact rhl_bind (coupled_otpIdeal_hideZero_proto (S.initial κ) inp _ _ hp hcor0)
                fun _ _ ⟨ho', hp'⟩ => rhl_pure ⟨by rw [ho'], he, by simp [ha], by simpa using hp'⟩

private theorem otpSep_match_disjoint (r₁ : OtpNetR) (cor : Finset (Fin 2)) :
    ¬ (otpSepMatch r₁ cor true = true ∧ otpSepMatch r₁ cor false = true) := by
  rintro ⟨h1, h2⟩
  rcases r₁ with _ | ⟨_ | rep₁⟩ | _ <;>
    simp only [otpSepMatch, Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at h1 h2
  case corrupt.some => cases Option.some_injective _ (h1.2.symm.trans h2.2)
  all_goals contradiction

private theorem otpIdeal_coupled_false {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f' : ℕ) (t₁ t₂ : OtpSched) (u₁ u₂ : SystemState (OtpIdealSys κ S))
    (h1 : t₁.output = some false) (h2 : t₂.output = some false) :
    Coupled ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' t₁ u₁).eval
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' t₂ u₂).eval
      fun o₁ o₂ => ¬ (o₁ = some true ∧ o₂ = some true) := by
  rw [runFrom_of_output_isSome _ f' (by simp [h1]), runFrom_of_output_isSome _ f' (by simp [h2])]
  simp only [map_pure, ProbComp.eval_pure, h1, h2]; exact rhl_pure (by simp)

private theorem otpSep_ideal_coupled_disjoint {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts₁ ts₂ : OtpSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (hinv : ts₁.output = none ∧ ts₂.output = none ∧ ts₁.token = ts₂.token ∧
      ts₁.halted = ts₂.halted ∧ (∀ z', ts₁.token ≠ .env (.start z')) ∧ st₁.node = st₂.node ∧
      ((st₁.env = some (otpSepCont2 (some true)) ∧ st₂.env = some (otpSepCont2 (some false))) ∨
       (∃ r₁, st₁.env = some (otpSepCont3 (some true) r₁) ∧
              st₂.env = some (otpSepCont3 (some false) r₁)))) :
    Coupled ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts₁ st₁).eval
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts₂ st₂).eval
      fun o₁ o₂ => ¬ (o₁ = some true ∧ o₂ = some true) := by
  induction f generalizing ts₁ ts₂ st₁ st₂ with
  | zero =>
    simp only [runFrom_zero, map_pure, ProbComp.eval_pure]; exact rhl_pure (by simp [hinv.1])
  | succ f ih =>
    obtain ⟨ho1, ho2, htk, hhl, hns, hnd, henv⟩ := hinv
    cases ht : ts₁.token with
    | node j inp =>
      rw [runFrom_succ, runFrom_succ, map_bind, map_bind, ProbComp.eval_bind, ProbComp.eval_bind]
      by_cases hh : j ∈ ts₁.halted
      · rw [step_node_of_mem_halted _ ho1 ht hh,
          step_node_of_mem_halted _ ho2 (htk.symm.trans ht) (hhl ▸ hh)]
        simp only [ProbComp.eval_pure, PMF.pure_bind, ho1, ho2]
        exact ih _ _ st₁ st₂ ⟨rfl, rfl, rfl, hhl, (fun _ hz => nomatch hz), hnd, henv⟩
      · rw [step_node_of_not_mem_halted _ ho1 ht hh,
          step_node_of_not_mem_halted _ ho2 (htk.symm.trans ht) (hhl ▸ hh)]
        simp only [congrFun hnd j, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
          PMF.pure_bind]
        refine rhl_bind_same _ fun ⟨o, _⟩ _ => ih _ _ _ _ ⟨?_, ?_, ?_, ?_,
          stepNode_ne_start ts₁ j o, funext fun j' => by
            by_cases hj : j' = j <;> simp [SystemState.updateNode, hj, hnd], henv⟩
        all_goals cases o <;> simp [typed_push_simps, ho1, ho2, hhl]
    | env d =>
      rw [runFrom_succ, runFrom_succ, step_env _ ho1 ht, step_env _ ho2 (htk.symm.trans ht)]
      have hnsd : ∀ z', d ≠ .start z' :=
        fun z' hz => hns z' (ht.trans (congrArg ActiveToken.env hz))
      rcases henv with ⟨he₁, he₂⟩ | ⟨r₁, he₁, he₂⟩ <;> rw [he₁, he₂] <;>
        dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
      · rcases otpSep_env_cont2_pair κ d hnsd with ⟨m, hE⟩ | hE <;>
          rw [hE (some true), hE (some false)] <;> simp only [pure_bind]
        · refine ih _ _ _ _ ⟨?_, ?_, ?_, ?_, stepEnv_ne_start ts₁ hns _, hnd,
            Or.inr ⟨m, rfl, rfl⟩⟩ <;> simp [typed_push_simps, ho1, ho2, hhl]
        · exact otpIdeal_coupled_false f _ _ _ _ (by simp [typed_push_simps])
            (by simp [typed_push_simps])
      · rcases otpSep_env_cont3_pair κ r₁ d hnsd with ⟨cor, _, hE⟩ | hE <;>
          rw [hE (some true), hE (some false)] <;> simp only [pure_bind]
        · rw [runFrom_of_output_isSome _ f (by simp [typed_push_simps]),
            runFrom_of_output_isSome _ f (by simp [typed_push_simps])]
          simpa [typed_push_simps] using rhl_pure (by simpa using otpSep_match_disjoint r₁ cor)
        · exact otpIdeal_coupled_false f _ _ _ _ (by simp [typed_push_simps])
            (by simp [typed_push_simps])

private theorem otpSep_ideal_after_party0_none {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (ht : ts.token = .env (.deliver ⟨.partyReply, .party none⟩))
    (he : st.env = some otpSepCont1) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f =>
    rw [runFrom_succ, step_env _ ho ht, he]
    dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
    rw [adaptiveEnvComp_otpSepCont1, pure_bind]
    exact (otpSep_ideal_zero (o := none) f
      (ts.stepEnv (OtpIdealSys κ S).wiring (.emit .advQuery (.corrupt 1)))
      ⟨some (otpSepCont2 none), st.node⟩ (Or.inl rfl)
      (by simp [typed_push_simps, ho]) ⟨stepEnv_ne_start ts (by simp [ht]) _, Or.inl rfl⟩).le.trans
      zero_le

private theorem otpSep_ideal_after_party0_coin_step {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f' : ℕ) (ts : OtpSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (he : st.env = some otpSepCont1) (k : Fin 2) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f' + 1)
      (ts.stepNode (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) .proto
        (.emit .partyReply (.party (some (decide (k.val = 0))))))
      (st.updateNode .proto ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ
        ⟨(true, false), fun j => if j = 0 then (st.node .proto).inner.tapes 0 ++
          [{ input := false, output := some (decide (k.val = 0)), coins := [⟨1, k⟩],
             postView := () }] else (st.node .proto).inner.tapes j⟩
        (st.node .proto).corrupted (st.node .proto).trace))).eval (some true) ≤
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f'
      ((ts.stepNode (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) .proto
        (.emit .partyReply (.party (some (decide (k.val = 0)))))).stepEnv
        (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
        (.emit .advQuery (.corrupt 1)))
      { st.updateNode .proto ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ
          ⟨(true, false), (st.node .proto).inner.tapes⟩
          (st.node .proto).corrupted (st.node .proto).trace) with
        env := some (otpSepCont2 (some (decide (k.val = 0)))) }).eval (some true) := by
  rw [runFrom_succ, step_env _ (by simp [typed_push_simps, ho]) rfl]
  dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, SystemState.updateNode]
  rw [he, adaptiveEnvComp_otpSepCont1, pure_bind]
  exact otpSep_ideal_hideZero_le f' _ _ _ rfl (by simp [Function.update])
    ⟨rfl, rfl,
      by simp [Function.update, UC.AdaptiveProtocol.recordSnapshot,
        UC.AdaptiveProtocol.withWriteOnce],
      by simp [Function.update, UC.AdaptiveProtocol.recordSnapshot,
        UC.AdaptiveProtocol.withWriteOnce]⟩
    ⟨stepEnv_ne_start _ (stepNode_ne_start ts .proto _) _, Or.inl rfl⟩

private theorem otpSep_ideal_after_party0_coin {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (he : st.env = some otpSepCont1) :
    let Pwo := UC.otpIdeal.withWriteOnce .nonErasing
    let rs := st.node .proto
    let W := adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR
    ((fun x => x.1.output) <$> (ProbComp.unifFin 1 >>= fun k =>
      runFrom (OtpIdealSys κ S) f
        (ts.stepNode W .proto (.emit .partyReply (.party (some (decide (k.val = 0))))))
        (st.updateNode .proto (Pwo.recordSnapshot κ
          ⟨((true, false) : (UC.otpIdeal.machine κ).State), fun j =>
            if j = 0 then rs.inner.tapes 0 ++
              [{ input := false, output := some (decide (k.val = 0)), coins := [⟨1, k⟩],
                 postView := () }] else rs.inner.tapes j⟩
          rs.corrupted rs.trace)))).eval (some true) ≤ (2 : ℝ≥0∞)⁻¹ := by
  intro Pwo rs W
  rw [map_bind, ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin]
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f' =>
    let ts' (c : Bool) := (ts.stepNode W .proto (.emit .partyReply (.party (some c)))).stepEnv
      W (.emit .advQuery (.corrupt 1))
    let st2 (c : Bool) := { st.updateNode .proto (Pwo.recordSnapshot κ
      ⟨(true, false), rs.inner.tapes⟩ rs.corrupted rs.trace) with
      env := some (otpSepCont2 (some c)) }
    let μ₂ :=
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' (ts' false) (st2 false)).eval
    have hle := rhl_prob_le (otpSep_ideal_coupled_disjoint f' (ts' true) (ts' false) (st2 true)
      (st2 false) ⟨by simp [ts', typed_push_simps, ho], by simp [ts', typed_push_simps, ho],
        by simp [ts', typed_push_simps], by simp [ts', typed_push_simps],
        stepEnv_ne_start _ (stepNode_ne_start ts .proto _) _, rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (P := (· ∈ ({some true} : Set (Option Bool))))
      (Q := (· ∈ ({some true} : Set (Option Bool))ᶜ)) fun _ _ hn h1 h2 => hn ⟨h1, h2⟩
    rw [Set.ofPred_mem_eq, Set.ofPred_mem_eq, PMF.toOuterMeasure_apply_singleton] at hle
    have hdisj : ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' (ts' true)
          (st2 true)).eval (some true) + μ₂ (some true) ≤ 1 := by
      calc _ ≤ μ₂.toOuterMeasure ({some true}ᶜ) + μ₂ (some true) := add_le_add_left hle _
        _ = μ₂.toOuterMeasure {some true} + μ₂.toOuterMeasure ({some true}ᶜ) := by
          rw [← PMF.toOuterMeasure_apply_singleton μ₂ (some true), add_comm]
        _ = 1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ₂ {some true}
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (otpSep_ideal_after_party0_coin_step f' ts st ho he 0) zero_le)
      (mul_le_mul_of_nonneg_left (otpSep_ideal_after_party0_coin_step f' ts st ho he 1)
        zero_le)).trans ?_
    rw [← mul_add]
    simpa [ts', st2, μ₂] using mul_le_mul_of_nonneg_left hdisj (zero_le (a := (2 : ℝ≥0∞)⁻¹))

private theorem otpSep_ideal_after_party1 (κ : ℕ)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
    (f : ℕ) (ts : OtpSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .proto ⟨.partyQuery, .party 0 false⟩)
    (he : st.env = some otpSepCont1) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f =>
    rw [runFrom_succ, step_node_of_not_mem_halted _ ho ht (by simp [hh])]
    by_cases h0 : (0 : Fin 2) ∈ (st.node .proto).corrupted <;>
      rcases hs : (st.node .proto).inner.inner with ⟨_ | _, _ | _⟩ <;> simp only [OtpIdealSys,
        adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp, map_pure,
        UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.recordCoins,
        UC.AdaptiveProtocol.recordSnapshot, StateT.run, h0, ↓reduceIte, hs, Bool.not_false,
        Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, UC.recordCoinsFrom_bind,
        UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure, bind_map_left, pure_bind,
        Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, AdaptivePartyR.ofSpec] <;>
      first | exact otpSep_ideal_after_party0_coin f ts st ho he |
        exact otpSep_ideal_after_party0_none f _ _ (by simp [typed_push_simps, ho]) rfl he

private theorem otpIdeal_party1_reply {κ : ℕ}
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
    (s : OtpRS (Bool × Bool)) {o s'}
    (hs : (((OtpIdealSys κ S).comp .proto).handle ⟨.partyQuery, .party 1 false⟩ s).eval
      (o, s') ≠ 0) : ∃ o₁, o = .emit .partyReply (.party o₁) := by
  replace hs := (PMF.mem_support_iff _ _).mpr hs
  dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
  by_cases h1 : (1 : Fin 2) ∈ s.corrupted <;> simp only [h1, ↓reduceIte] at hs <;>
    supp_cases hs [Machine.closeProgram_bind, Machine.closeProgram_pure, AdaptivePartyR.ofSpec]
  · exact ⟨none, rfl⟩
  · exact ⟨_, rfl⟩

private theorem otpSep_ideal_after_init_le_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
    (fuel : ℕ) (node₀ : ∀ j, ((OtpIdealSys κ S).comp j).State) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) fuel (SchedulerState.initial z)
      ⟨(none : Option (AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR)), node₀⟩).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  cases fuel with
  | zero => simp [runFrom_zero, SchedulerState.initial]
  | succ fuel =>
    have hstart : (OtpIdealSys κ S).env.handle (.start z) none = pure ((.emit .partyQuery
        (.party 1 false), some otpSepCont0) : EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ
          OtpNetR) × (OtpIdealSys κ S).env.State) := rfl
    rw [runFrom_succ, step_env _ rfl rfl, hstart]; simp only [pure_bind]
    cases fuel with
    | zero => simp [runFrom_zero, SchedulerState.initial, typed_push_simps]
    | succ fuel =>
      rw [runFrom_succ, step_node_of_not_mem_halted _
        (by simp [SchedulerState.initial, typed_push_simps]) rfl
        (by simp [SchedulerState.initial, typed_push_simps]), map_bind, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun ⟨ts₂, st₂⟩ hm => ?_
      supp_cases hm with ⟨⟨o, _⟩, hs, rfl, rfl⟩
      cases fuel with
      | zero => simp [runFrom_zero, SchedulerState.initial, typed_push_simps]; cases o <;> simp
      | succ f' =>
        obtain ⟨o₁, rfl⟩ := otpIdeal_party1_reply S (node₀ .proto) ((PMF.mem_support_iff _ _).mp hs)
        have hcont0 : (OtpIdealSys κ S).env.handle (.deliver ⟨.partyReply, .party o₁⟩)
            (some otpSepCont0) = pure ((.emit .partyQuery (.party 0 false), some otpSepCont1) :
              EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
                (OtpIdealSys κ S).env.State) := rfl
        rw [runFrom_succ, step_env _ (by simp [SchedulerState.initial, typed_push_simps]) rfl]
        dsimp only [SystemState.updateNode]; rw [hcont0]; simp only [pure_bind]
        exact otpSep_ideal_after_party1 κ S f' _ _ (by simp [SchedulerState.initial,
          typed_push_simps]) (by simp [SchedulerState.initial, typed_push_simps]) rfl rfl

/-- **Unconditional ideal-side upper bound for ALL simulators and ALL ideal fuels:** against
`otpIdeal.withWriteOnce .nonErasing`, every simulator `S` (even computationally unbounded, with no
query or polynomial bound) and every ideal scheduler fuel `fuel : ℕ` achieves success probability
at most `1 / 2` on `otpSepEnv`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half
    (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit))) (fuel : ℕ) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ) z fuel).eval ≤ 1 / 2 := by
  have hprob : (run (OtpIdealSys κ S) z fuel).eval (some true) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [eval_run]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun st₀ hinit => ?_
    rw [eval_init_adaptiveTypedPushSystem] at hinit
    supp_cases hinit with ⟨_, _, _, _, rfl⟩
    simpa only [ProbComp.eval_map] using otpSep_ideal_after_init_le_half κ z S fuel _
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by norm_num]
  change typedPushGame (OtpIdealSys κ S) z fuel true ≤ _
  rw [eval_typedPushGame_true]
  exact hprob

/-- **Unconditional `≥ 1 / 2` coin-exposure separation in `adaptiveTypedPushSystem`:** under
`withWriteOnce .nonErasing`, `otpSepEnv` achieves distinguishing advantage at least `1 / 2` at any
real fuel `f₁ ≥ 11` against *every* simulator `S` (unbounded) and *every* ideal fuel `f₂ : ℕ`. -/
theorem advantage_adaptiveTypedPushSystem_otpSep_ge_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit)))
    {f₁ : ℕ} (hf₁ : 11 ≤ f₁) (f₂ : ℕ) :
    1 / 2 ≤ Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z f₁).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing)
        S UC.otpSepEnv κ) z f₂).eval := by
  have h1 := succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one κ z hf₁
  have h2 := succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half κ z S f₂
  have h2R : (Game.succProbability (exec (OtpIdealSys κ S) z f₂).eval : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [← NNReal.coe_le_coe, Game.coe_advantage, h1, NNReal.coe_one, abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; linarith

end IdealUpperBound

end Cslib.Crypto.Protocols.UC.TypedPush
