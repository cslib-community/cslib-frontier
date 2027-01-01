/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Typed-Push (`UC.TypedPush`) Lift of the Plain-Network UC Impossibility for `fact`

This module lifts the spend-linking lower bound, the completeness-vs-unlinkability trade-off, and
the asymptotic impossibility of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousCreditToken.lean` into the statically
typed three-role pull-to-push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`).

## Model and scope

* **Embedded pull components only:** all statements quantify over `ucTypedPushSystem`
  (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`), not arbitrary native `PushComponent` adversaries or
  `EnvComponent` environments, and not computational ITM UC [Canetti2020].
* **External-query budgets and fuels:** the spend-linking environment makes at most `bPre + 5`
  external queries when the issuance prefix makes at most `bPre` (private coins are free). Only the
  real `c1`-spend run requires the sufficient fuel `ucPullBridgeFuel (bPre + 5) 1`; the real
  swapped-spender run equals `PMF.pure false` at every fuel
  (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`), and the ideal-world spend-linking
  equality holds unconditionally for every simulator `S` (no query bound) and every ideal fuel
  `fuelI`.

## Main results

* `Cslib.Crypto.Protocols.UC.ACT.emitProb_le_typedPush_advantage_add`: spend-linking lower bound
  in `ucTypedPushGame` for arbitrary simulators and ideal fuels.
* `Cslib.Crypto.Protocols.UC.ACT.deliverProb_sum_le_one_add_typedPush_advantage`: quantitative
  trade-off in `ucTypedPushGame` for arbitrary simulators and ideal fuels.
* `Cslib.Crypto.Protocols.UC.ACT.not_typedPush_indistinguishableWithin_fact_of_lt`: concrete
  `ucTypedPushGame` refutation for arbitrary simulators and ideal fuels.
* `Cslib.Crypto.Protocols.UC.ACT.not_typedPush_realizes_fact`: asymptotic embedded typed-push
  impossibility with per-`(C, Z)` negligible error and arbitrary per-`(C, Z)` simulator fuel
  thresholds.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.ACT.eval_exec_ucTypedPush_fact_spendProbeEnv_swap`: unconditional
  ideal-world spend-linking equality in `TypedPush.exec` for every simulator and every fuel.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit tokens and spend unlinkability.
-/

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped NNReal

variable {n : ℕ} {LState Msg : Type}

/-! ### Unconditional ideal-world spend-linking invariance in `ucTypedPushSystem` -/

private abbrev actWiring (n : ℕ) :=
  ucWiring (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
    (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))

private abbrev ActSched (n : ℕ) :=
  UCSched (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
    (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))

private abbrev actState (mc cb : ℕ → ℕ) (κ : ℕ) (s : ACTState n) :
    ((fact n mc cb).toProtocol κ ∅).State := s

private abbrev actRun (mc cb : ℕ → ℕ) (κ : ℕ) (tr : List (ACTActivation n))
    (sP₀ : ACTState n) : ((fact n mc cb).toProtocol κ ∅).State :=
  factRun mc cb tr sP₀

private theorem ucTypedPush_env_handle_congr {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol m In Out NetQ NetR) (A : ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z₁ Z₂ : Environment m In Out AdvQ AdvR) (κ : ℕ)
    (sE : Option (UCEnvCont m In Out AdvQ AdvR)) (d : EnvDelivery (ucEnvSig m In Out AdvQ AdvR))
    (hd : ∀ z', d ≠ .start z') :
    (ucTypedPushSystem π A C Z₁ κ).env.handle d sE =
      (ucTypedPushSystem π A C Z₂ κ).env.handle d sE := by
  rcases d with z' | ⟨p, _⟩ | _
  · exact absurd rfl (hd z')
  · cases p <;> rcases sE with _ | ⟨⟨_ | _, _⟩⟩ <;> rfl
  · rcases sE with _ | ⟨⟨_ | _, _⟩⟩ <;> rfl

private theorem ucTypedPush_stepEnv_ne_start {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol m In Out NetQ NetR) (A : ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z : Environment m In Out AdvQ AdvR) (κ : ℕ)
    (ts : UCSched m In Out NetQ NetR AdvQ AdvR) (d : EnvDelivery (ucEnvSig m In Out AdvQ AdvR))
    (hd : ∀ z', d ≠ .start z') (ht : ts.token = .env d)
    (out : EnvOutcome (ucEnvSig m In Out AdvQ AdvR)) (z' : List Bool) :
    (ts.stepEnv (ucTypedPushSystem π A C Z κ).wiring out).token ≠ .env (.start z') := by
  cases out with
  | decide _ => simp [typed_push_simps, ht, hd z']
  | emit p _ => cases p <;> simp [typed_push_simps, ucTypedPushSystem, execSystem, pushWiring,
    ActiveToken.ofDest]

private theorem runFrom_ucTypedPush_env_congr {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol m In Out NetQ NetR) (A : ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z₁ Z₂ : Environment m In Out AdvQ AdvR) (κ : ℕ) :
    ∀ (f : ℕ) (ts : UCSched m In Out NetQ NetR AdvQ AdvR)
      (sE : Option (UCEnvCont m In Out AdvQ AdvR))
      (sA : UCAdvState m In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State),
      (∀ z', ts.token ≠ .env (.start z')) →
      (fun x => x.1) <$> runFrom (ucTypedPushSystem π A C Z₁ κ) f ts
          (ucSysState π A C Z₁ κ sE sA sP) =
        (fun x => x.1) <$> runFrom (ucTypedPushSystem π A C Z₂ κ) f ts
          (ucSysState π A C Z₂ κ sE sA sP)
  | 0, _, _, _, _, _ => by simp only [runFrom_zero, map_pure]
  | f + 1, ts, sE, sA, sP, hns => by
    cases ho : ts.output with
    | some _ =>
      rw [runFrom_of_output_isSome _ (f + 1) (by simp [ho]),
        runFrom_of_output_isSome _ (f + 1) (by simp [ho]), map_pure, map_pure]
    | none =>
      rw [runFrom_succ, runFrom_succ, map_bind, map_bind]
      cases ht : ts.token with
      | env d =>
        rcases d with z' | inp | _
        · exact absurd ht (hns z')
        · rw [step_env _ ho ht, step_env _ ho ht, bind_assoc, bind_assoc,
            ucTypedPush_env_handle_congr π A C Z₁ Z₂ κ sE (.deliver inp) (by simp)]
          exact bind_congr fun ⟨out, e'⟩ => runFrom_ucTypedPush_env_congr π A C Z₁ Z₂ κ f _ e' sA sP
            (ucTypedPush_stepEnv_ne_start π A C Z₁ κ ts (.deliver inp) (by simp) ht out)
        · rw [step_env _ ho ht, step_env _ ho ht, bind_assoc, bind_assoc,
            ucTypedPush_env_handle_congr π A C Z₁ Z₂ κ sE .resume (by simp)]
          exact bind_congr fun ⟨out, e'⟩ => runFrom_ucTypedPush_env_congr π A C Z₁ Z₂ κ f _ e' sA sP
            (ucTypedPush_stepEnv_ne_start π A C Z₁ κ ts .resume (by simp) ht out)
      | node i inp =>
        by_cases hh : i ∈ ts.halted
        · rw [step_node_of_mem_halted _ ho ht hh, step_node_of_mem_halted _ ho ht hh, pure_bind,
            pure_bind]
          exact runFrom_ucTypedPush_env_congr π A C Z₁ Z₂ κ f _ sE sA sP fun _ h => by cases h
        · rw [step_node_of_not_mem_halted _ ho ht hh, step_node_of_not_mem_halted _ ho ht hh,
            bind_assoc, bind_assoc]
          cases i with
          | adv =>
            refine bind_congr fun ⟨out, sA'⟩ => ?_
            let sA'' : UCAdvState m In Out NetQ NetR AdvR (A κ C).State := sA'
            change (fun y => y.1) <$> runFrom _ f _
                ((ucSysState π A C Z₁ κ sE sA sP).updateNode .adv sA'') =
              (fun y => y.1) <$> runFrom _ f _
                ((ucSysState π A C Z₂ κ sE sA sP).updateNode .adv sA'')
            rw [ucSysState_updateAdv, ucSysState_updateAdv]
            exact runFrom_ucTypedPush_env_congr π A C Z₁ Z₂ κ f _ sE sA'' sP fun z' => by
              cases out with
              | yield | halt => simp [typed_push_simps]
              | emit p _ => cases p <;> simp [typed_push_simps, ucTypedPushSystem, execSystem,
                pushWiring, ActiveToken.ofDest]
          | proto =>
            refine bind_congr fun ⟨out, sP'⟩ => ?_
            let sP'' : (π κ C).State := sP'
            change (fun y => y.1) <$> runFrom _ f _
                ((ucSysState π A C Z₁ κ sE sA sP).updateNode .proto sP'') =
              (fun y => y.1) <$> runFrom _ f _
                ((ucSysState π A C Z₂ κ sE sA sP).updateNode .proto sP'')
            rw [ucSysState_updateProto, ucSysState_updateProto]
            exact runFrom_ucTypedPush_env_congr π A C Z₁ Z₂ κ f _ sE sA sP'' fun z' => by
              cases out with
              | yield | halt => simp [typed_push_simps]
              | emit p _ => cases p <;> simp [typed_push_simps, ucTypedPushSystem, execSystem,
                pushWiring, ActiveToken.ofDest]

private def truncSub {StateA : Type}
    (sub : ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × StateA)) (rem : ℕ) :
    ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × Unit) :=
  match sub with
  | .pure (r, _) => match rem with | 0 => pure (.inl none, ()) | _ + 1 => pure (r, ())
  | .liftBind (.inl k) kA =>
    match rem with
    | 0 => pure (.inl none, ())
    | _ + 1 =>
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => truncSub (kA a) rem
  | .liftBind (.inr rq) kA =>
    match rem with
    | 0 => pure (.inl none, ())
    | 1 => pure (.inl none, ())
    | rem' + 2 => ProbOracleComp.query rq >>= fun rr => truncSub (kA rr) rem'

private theorem truncSub_zero {StateA : Type}
    (sub : ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × StateA)) :
    truncSub sub 0 = pure (.inl none, ()) := by
  cases sub with
  | pure p => rfl
  | liftBind u _ => cases u <;> rfl

private theorem truncSub_pure_succ {StateA : Type} (r : RoutedNetR (ACTOutput n) (PlainACTNetR n))
    (sA' : StateA) (rem : ℕ) : truncSub (pure (r, sA')) (rem + 1) = pure (r, ()) := rfl

private theorem truncSub_sample_succ {StateA : Type} (k : ℕ)
    (kA : Fin (k + 1) → ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × StateA)) (rem : ℕ) :
    truncSub (PFunctor.FreeM.bind (OracleComp.query (.inl k)) kA) (rem + 1) =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => truncSub (kA a) (rem + 1) := rfl

private theorem truncSub_query_one {StateA : Type}
    (rq : RoutedNetQ (n + 1) ACTInput ACTBackQ)
    (kA : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × StateA)) :
    truncSub (PFunctor.FreeM.bind (OracleComp.query (.inr rq)) kA) 1 = pure (.inl none, ()) := rfl

private theorem truncSub_query_succ {StateA : Type}
    (rq : RoutedNetQ (n + 1) ACTInput ACTBackQ)
    (kA : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × StateA)) (rem : ℕ) :
    truncSub (PFunctor.FreeM.bind (OracleComp.query (.inr rq)) kA) (rem + 2) =
      ProbOracleComp.query rq >>= fun rr => truncSub (kA rr) rem := rfl

private theorem ucSysState_proto_handle_party {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol m In Out NetQ NetR) (A : ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z : Environment m In Out AdvQ AdvR) (κ : ℕ)
    (i : Fin m) (x : In) (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.partyQuery, (i, x)⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
        Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) := by
  simp only [ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp]
  rfl

private theorem ucSysState_proto_handle_net {m : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol m In Out NetQ NetR) (A : ExecAdversary m In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin m)) (Z : Environment m In Out AdvQ AdvR) (κ : ℕ)
    (rq : RoutedNetQ m In NetQ) (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, rq⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
        Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr rq)).run sP) :=
  ucProtoComp_handle_net π C κ rq sP

private theorem ucTypedPush_proto_party_bind {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (i : Fin (n + 1)) (x : ACTInput) (sP : ACTState n)
    (f : PushOutcome (ucNodeSig (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
        (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n)) .proto) ×
        ((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).State →
      ProbComp α) :
    (((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).handle
        ⟨.partyQuery, (i, x)⟩ (actState mc cb κ sP) >>= f) =
      f (.emit .partyReply (factOnInput mc cb i x sP).1,
        actState mc cb κ (factOnInput mc cb i x sP).2) := by
  have h1 : (((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).handle (.inl (i, x))).run
      (actState mc cb κ sP)) =
      pure ((factOnInput mc cb i x sP).1, (factOnInput mc cb i x sP).2) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl
  have h2 : ((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).handle
      ⟨.partyQuery, (i, x)⟩ (actState mc cb κ sP) =
      pure (.emit .partyReply (factOnInput mc cb i x sP).1,
        actState mc cb κ (factOnInput mc cb i x sP).2) := by
    rw [ucSysState_proto_handle_party, h1]; rfl
  exact (congrArg (· >>= f) h2).trans (pure_bind _ _)

private theorem ucTypedPush_proto_net_bind {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (rq : RoutedNetQ (n + 1) ACTInput ACTBackQ) (sP : ACTState n)
    (f : PushOutcome (ucNodeSig (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
        (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n)) .proto) ×
        ((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).State →
      ProbComp α) :
    (((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).handle
        ⟨.netQuery, rq⟩ (actState mc cb κ sP) >>= f) =
      f (.emit .netReply
          (match rq with
          | .inl _ => .inl none
          | .inr bq => .inr (factOnBackdoor mc bq sP).1),
        actState mc cb κ
          (match rq with
          | .inl _ => sP
          | .inr bq => (factOnBackdoor mc bq sP).2)) := by
  have h1 : ((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .proto).handle
      ⟨.netQuery, rq⟩ (actState mc cb κ sP) =
      pure (.emit .netReply
          (match rq with
          | .inl _ => .inl none
          | .inr bq => .inr (factOnBackdoor mc bq sP).1),
        actState mc cb κ
          (match rq with
          | .inl _ => sP
          | .inr bq => (factOnBackdoor mc bq sP).2)) := by
    rw [ucSysState_proto_handle_net]
    rcases rq with ⟨i, x⟩ | bq
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl
    · rw [corruptRouter_handle_inr_inr]; rfl
  exact (congrArg (· >>= f) h1).trans (pure_bind _ _)

private theorem ucTypedPush_adv_bind_update (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sA : (S κ ∅).State) (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (aq : RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) :
    (((ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ).comp .adv).handle
        ⟨.advQuery, aq⟩ (.idle sA) >>= fun x =>
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
        (ts.stepNode (actWiring n) .adv x.1)
        ((ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE (.idle sA) sP).updateNode .adv x.2)) =
      ((ucAdvAction <$> UC.advance (((S κ ∅).handle aq).run sA)) >>= fun x =>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepNode (actWiring n) .adv x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE x.2 sP)) := by
  refine bind_congr fun x => ?_
  let x₂ : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State := x.2
  exact congrArg (runFrom _ f _) (ucSysState_updateAdv _ S ∅ Z₀ κ sE (.idle sA) x₂ sP)

private theorem runFrom_ucTypedPush_act_party (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) {ts : ActSched n} (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sA : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State)
    (i : Fin (n + 1)) (x : ACTInput) (sP : ACTState n)
    (ht : ts.token = .node .proto ⟨.partyQuery, (i, x)⟩) :
    runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (f + 1) ts
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA (actState mc cb κ sP)) =
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
        (ts.stepNode (actWiring n) .proto (.emit .partyReply (factOnInput mc cb i x sP).1))
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA
          (actState mc cb κ (factOnInput mc cb i x sP).2)) := by
  rw [runFrom_succ_node _ f ho ht (by simp [hh]), ucSysState_node_proto]
  refine (ucTypedPush_proto_party_bind mc cb S Z₀ κ i x sP _).trans ?_
  exact congrArg (runFrom _ f _) (ucSysState_updateProto _ S ∅ Z₀ κ sE sA (actState mc cb κ sP) _)

private theorem runFrom_ucTypedPush_act_net_inl (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) {ts : ActSched n} (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sA : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State)
    (i : Fin (n + 1)) (inp : ACTInput) (sP : ACTState n)
    (ht : ts.token = .node .proto ⟨.netQuery, .inl (i, inp)⟩) :
    runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (f + 1) ts
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA (actState mc cb κ sP)) =
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
        (ts.stepNode (actWiring n) .proto (.emit .netReply (.inl none)))
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA (actState mc cb κ sP)) := by
  rw [runFrom_succ_node _ f ho ht (by simp [hh]), ucSysState_node_proto]
  refine (ucTypedPush_proto_net_bind mc cb S Z₀ κ (.inl (i, inp)) sP _).trans ?_
  exact congrArg (runFrom _ f _) (ucSysState_updateProto _ S ∅ Z₀ κ sE sA (actState mc cb κ sP)
    (actState mc cb κ sP))

private theorem runFrom_ucTypedPush_act_net_inr (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) {ts : ActSched n} (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sA : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State)
    (bq : ACTBackQ) (sP : ACTState n) (ht : ts.token = .node .proto ⟨.netQuery, .inr bq⟩) :
    runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (f + 1) ts
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA (actState mc cb κ sP)) =
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
        (ts.stepNode (actWiring n) .proto (.emit .netReply (.inr (factOnBackdoor mc bq sP).1)))
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE sA
          (actState mc cb κ (factOnBackdoor mc bq sP).2)) := by
  rw [runFrom_succ_node _ f ho ht (by simp [hh]), ucSysState_node_proto]
  refine (ucTypedPush_proto_net_bind mc cb S Z₀ κ (.inr bq) sP _).trans ?_
  let sP' : ((fact n mc cb).toProtocol κ ∅).State :=
    actState mc cb κ (factOnBackdoor mc bq sP).2
  exact congrArg (runFrom _ f _) (ucSysState_updateProto _ S ∅ Z₀ κ sE sA (actState mc cb κ sP) sP')

private theorem runFrom_ucTypedPush_act_adv (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) {ts : ActSched n} (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sA : (S κ ∅).State) (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (aq : RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (ht : ts.token = .node .adv ⟨.advQuery, aq⟩) :
    runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (f + 1) ts
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE (.idle sA) sP) =
      ((ucAdvAction <$> UC.advance (((S κ ∅).handle aq).run sA)) >>= fun x =>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepNode (actWiring n) .adv x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE x.2 sP)) := by
  rw [runFrom_succ_node _ f ho ht (by simp [hh]), ucSysState_node_adv]
  exact ucTypedPush_adv_bind_update mc cb S Z₀ κ f ts sE sA sP aq

private theorem runFrom_ucTypedPush_act_adv_wait (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) {ts : ActSched n} (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (kA : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × (S κ ∅).State))
    (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (resp : RoutedNetR (ACTOutput n) (ACTBackR n))
    (ht : ts.token = .node .adv ⟨.netReply, resp⟩) :
    runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (f + 1) ts
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE (.waiting kA) sP) =
      ((ucAdvAction <$> UC.advance (kA resp)) >>= fun x =>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepNode (actWiring n) .adv x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ sE x.2 sP)) := by
  rw [runFrom_succ_node _ f ho ht (by simp [hh]), ucSysState_node_adv]
  refine bind_congr fun x => ?_
  let x₂ : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State := x.2
  exact congrArg (runFrom _ f _) (ucSysState_updateAdv _ S ∅ Z₀ κ sE (.waiting kA) x₂ sP)

private theorem eval_ucTypedPush_adv_net_inl (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ rem : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sP : ACTState n) (i : Fin (n + 1)) (inp : ACTInput)
    (kA : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × (S κ ∅).State)) :
    (((ucAdvAction <$>
        UC.advance (PFunctor.FreeM.bind (OracleComp.query (.inr (.inl (i, inp)))) kA)) >>=
        fun x => (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (rem + 2)
            (ts.stepNode (actWiring n) .adv x.1)
            (ucSysState _ S ∅ Z₀ κ sE x.2 (actState mc cb κ sP)))).eval =
      (((ucAdvAction <$> UC.advance (kA (.inl none))) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
            (((ts.stepNode (actWiring n) .adv (.emit .netQuery (.inl (i, inp)))).stepNode
              (actWiring n) .proto (.emit .netReply (.inl none))).stepNode
              (actWiring n) .adv x.1)
            (ucSysState _ S ∅ Z₀ κ sE x.2 (actState mc cb κ sP)))).eval := by
  rw [UC.advance_query, map_pure, pure_bind]
  simp only [ucAdvAction]
  rw [runFrom_ucTypedPush_act_net_inl mc cb S Z₀ κ (rem + 1) (by simp [typed_push_simps, ho])
      (by simp [hh]) _ _ i inp sP rfl,
    runFrom_ucTypedPush_act_adv_wait mc cb S Z₀ κ rem (by simp [typed_push_simps, ho])
      (by simp [hh]) _ kA _ _ rfl,
    map_bind]

private theorem eval_ucTypedPush_adv_net_inr (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ rem : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))))
    (sP : ACTState n) (bq : ACTBackQ)
    (kA : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × (S κ ∅).State)) :
    (((ucAdvAction <$>
        UC.advance (PFunctor.FreeM.bind (OracleComp.query (.inr (.inr bq))) kA)) >>=
        fun x => (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (rem + 2)
            (ts.stepNode (actWiring n) .adv x.1)
            (ucSysState _ S ∅ Z₀ κ sE x.2 (actState mc cb κ sP)))).eval =
      (((ucAdvAction <$> UC.advance (kA (.inr (factOnBackdoor mc bq sP).1))) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
            (((ts.stepNode (actWiring n) .adv (.emit .netQuery (.inr bq))).stepNode
              (actWiring n) .proto
              (.emit .netReply (.inr (factOnBackdoor mc bq sP).1))).stepNode
              (actWiring n) .adv x.1)
            (ucSysState _ S ∅ Z₀ κ sE x.2
              (actState mc cb κ (factOnBackdoor mc bq sP).2)))).eval := by
  rw [UC.advance_query, map_pure, pure_bind]
  simp only [ucAdvAction]
  rw [runFrom_ucTypedPush_act_net_inr mc cb S Z₀ κ (rem + 1) (by simp [typed_push_simps, ho])
      (by simp [hh]) _ _ bq sP rfl,
    runFrom_ucTypedPush_act_adv_wait mc cb S Z₀ κ rem (by simp [typed_push_simps, ho])
      (by simp [hh]) _ kA _ _ rfl,
    map_bind]

private theorem closeEval_corruptRouter_pure (mc cb : ℕ → ℕ) (κ : ℕ) (c₁ : Fin (n + 1))
    (h₀ : RoutedNetR (ACTOutput n) (PlainACTNetR n))
    (x : RoutedNetR (ACTOutput n) (PlainACTNetR n) × Unit)
    (sP : ((fact n mc cb).toProtocol κ ∅).State) :
    (Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
        (liftNet (pure x)) sP)).map
        (fun y => decide (senderCount c₁ h₀ < senderCount c₁ y.1.1)) =
      PMF.pure (decide (senderCount c₁ h₀ < senderCount c₁ x.1)) := by
  let sP' : (corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).State := sP
  change (Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
      (liftNet (pure x)) sP')).map _ = _
  rw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]

private theorem closeEval_corruptRouter_sample (mc cb : ℕ → ℕ) (κ k : ℕ)
    (prog : Fin (k + 1) → ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × Unit))
    (sP : ((fact n mc cb).toProtocol κ ∅).State) :
    Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
        (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= prog)) sP) =
      (ProbComp.unifFin k).eval.bind fun a =>
        Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
          (liftNet (prog a)) sP) := by
  let sP' : (corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).State := sP
  change Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
      (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= prog)) sP') = _
  rw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample]

private theorem closeEval_corruptRouter_query (mc cb : ℕ → ℕ) (κ : ℕ)
    (rq : RoutedNetQ (n + 1) ACTInput ACTBackQ)
    (prog : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n)))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n) × Unit)) (sP : ACTState n) :
    Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
        (liftNet (ProbOracleComp.query rq >>= prog)) (actState mc cb κ sP)) =
      Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
        (liftNet (prog
          (match rq with
          | .inl _ => .inl none
          | .inr bq => .inr (factOnBackdoor mc bq sP).1)))
        (actState mc cb κ
          (match rq with
          | .inl _ => sP
          | .inr bq => (factOnBackdoor mc bq sP).2))) := by
  let sP' : (corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).State := sP
  change Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
      (liftNet (ProbOracleComp.query rq >>= prog)) sP') = _
  rw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  rcases rq with ⟨i, x⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i), StateT.run_pure,
      Machine.closeEval_pure, PMF.pure_bind]
  · let res : RoutedNetR (ACTOutput n) (ACTBackR n) ×
        (corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).State :=
      (.inr (factOnBackdoor mc bq sP).1, (factOnBackdoor mc bq sP).2)
    rw [show (((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).handle (.inr (.inr bq))).run sP') =
        pure res from (by rw [corruptRouter_handle_inr_inr]
                          rfl), Machine.closeEval_pure, PMF.pure_bind]

private theorem eval_runAdv_spend_eq (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (c₁ : Fin (n + 1)) (h₀ : RoutedNetR (ACTOutput n) (PlainACTNetR n))
    (sub : ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × (S κ ∅).State)) :
    ∀ (rem : ℕ) (ts : ActSched n)
      (_ : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
        (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State)
      (sP : ACTState n), ts.output = none → ts.halted = ∅ →
      (((ucAdvAction <$> UC.advance sub) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
            (ts.stepNode (actWiring n) .adv x.1)
            (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ
              (some ⟨.inr (.inr .headers),
                fun h₁ => pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))⟩)
              x.2 (actState mc cb κ sP)))).eval =
      (Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
          (liftNet (truncSub sub rem)) (actState mc cb κ sP))).map
        fun y => decide (senderCount c₁ h₀ < senderCount c₁ y.1.1) := by
  induction sub using OracleComp.induction with
  | pure res =>
    intro rem ts s₁ sP ho _
    rcases res with ⟨r, sA'⟩
    rcases rem with _ | rem
    · rw [truncSub_zero, closeEval_corruptRouter_pure]
      simp [UC.advance_pure, ucAdvAction, runFrom_zero, typed_push_simps, ho, senderCount]
    · simp only [UC.advance_pure, map_pure, pure_bind, ucAdvAction, truncSub_pure_succ]
      rw [closeEval_corruptRouter_pure, runFrom_succ_env_of_pure
          (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
          (by simp [typed_push_simps, ho]) (d := .deliver ⟨.advReply, r⟩) (out := .decide
          (decide (senderCount c₁ h₀ < senderCount c₁ r))) (e' := none) rfl (by
            simp only [ucTypedPushSystem, execSystem, ucEnvComp]
            rfl), runFrom_of_output_isSome _ rem (by simp [typed_push_simps])]
      simp [typed_push_simps]
  | query_bind u kA ih =>
    intro rem ts s₁ sP ho hh
    rcases u with k | rq
    · rw [UC.advance_sample, map_bind, bind_assoc, ProbComp.eval_bind]
      rcases rem with _ | rem
      · have hzero (a : Fin (k + 1)) : (((ucAdvAction <$> UC.advance (kA a)) >>= fun x =>
            (fun y => y.1.output.getD false) <$> runFrom (ucTypedPushSystem
              (fact n mc cb).toProtocol S ∅ Z₀ κ) 0 (ts.stepNode (actWiring n) .adv x.1)
              (ucSysState _ S ∅ Z₀ κ (some ⟨.inr (.inr .headers), fun h₁ =>
                pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))⟩) x.2
                (actState mc cb κ sP)))).eval = PMF.pure false :=
          (ProbComp.eval_bind _ _).trans
            (Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => by
              cases out <;> simp [runFrom_zero, typed_push_simps, ho])
        rw [congrArg (ProbComp.unifFin k).eval.bind (funext hzero), PMF.bind_const, truncSub_zero,
          closeEval_corruptRouter_pure]
        simp [senderCount]
      · rw [truncSub_sample_succ, closeEval_corruptRouter_sample, PMF.map_bind]
        exact congrArg _ (funext fun a => ih a (rem + 1) ts s₁ sP ho hh)
    · rcases rem with _ | _ | rem
      · rw [truncSub_zero, closeEval_corruptRouter_pure, UC.advance_query, map_pure, pure_bind]
        simp [ucAdvAction, runFrom_zero, typed_push_simps, ho, senderCount]
      · rw [Nat.zero_add, truncSub_query_one, closeEval_corruptRouter_pure, UC.advance_query,
          map_pure, pure_bind]
        simp only [ucAdvAction]
        rcases rq with ⟨i, inp⟩ | bq
        · rw [runFrom_ucTypedPush_act_net_inl mc cb S Z₀ κ 0 (by simp [typed_push_simps, ho])
              (by simp [hh]) _ _ i inp sP rfl, runFrom_zero, map_pure, ProbComp.eval_pure]
          simp [typed_push_simps, ho, senderCount]
        · rw [runFrom_ucTypedPush_act_net_inr mc cb S Z₀ κ 0 (by simp [typed_push_simps, ho])
              (by simp [hh]) _ _ bq sP rfl, runFrom_zero, map_pure, ProbComp.eval_pure]
          simp [typed_push_simps, ho, senderCount]
      · rw [truncSub_query_succ, closeEval_corruptRouter_query]
        rcases rq with ⟨i, inp⟩ | bq
        · rw [eval_ucTypedPush_adv_net_inl mc cb S Z₀ κ rem ts ho hh _ sP i inp kA]
          exact ih (.inl none) rem _ (.waiting fun r => kA r) sP (by simp [typed_push_simps, ho])
            (by simp [hh])
        · rw [eval_ucTypedPush_adv_net_inr mc cb S Z₀ κ rem ts ho hh _ sP bq kA]
          exact ih (.inr (factOnBackdoor mc bq sP).1) rem _ (.waiting fun r => kA r) _
            (by simp [typed_push_simps, ho]) (by simp [hh])

private theorem eval_spendStage_trunc (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (c₁ c' : Fin (n + 1)) (u' : ℕ) (ctx : List Bool) (d : ℕ)
    (h₀ : RoutedNetR (ACTOutput n) (PlainACTNetR n)) (f : ℕ) (ts : ActSched n)
    (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State) (s₂ : ACTState n) :
    let stage : ProbOracleComp (PlainACTEnvSpec n) Bool :=
      queryParty c' (.spendReq u' ctx d) >>= fun _ =>
        queryAdv (.inr .headers) >>= fun h₁ =>
          pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))
    (((ucEnvAction <$> UC.advance stage) >>= fun x =>
      (fun y => y.1.output.getD false) <$>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepEnv (actWiring n) x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ x.2 (.idle sA)
            (actState mc cb κ s₂)))).eval =
      match f with
      | 0 | 1 | 2 => PMF.pure false
      | rem + 3 =>
        (Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom
            (liftNet (truncSub (((S κ ∅).handle (.inr .headers)).run sA) rem))
            (actState mc cb κ (factOnInput mc cb c' (.spendReq u' ctx d) s₂).2))).map
          fun y => decide (senderCount c₁ h₀ < senderCount c₁ y.1.1) := by
  intro stage
  have hadv : UC.advance stage = pure (.wait (.inl (c', .spendReq u' ctx d)) fun _ =>
      queryAdv (.inr .headers) >>= fun h₁ =>
        pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))) := UC.advance_query _ _
  have hrun (rem : ℕ) : (((ucEnvAction <$> UC.advance stage) >>= fun x => (fun y => y.1.output.getD
      false) <$> runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (rem + 1)
      (ts.stepEnv (actWiring n) x.1) (ucSysState _ S ∅ Z₀ κ x.2 (.idle sA)
      (actState mc cb κ s₂)))).eval = ((fun y => y.1.output.getD false) <$> runFrom
      (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem ((ts.stepEnv (actWiring n)
      (.emit .partyQuery (c', .spendReq u' ctx d))).stepNode (actWiring n) .proto
      (.emit .partyReply (factOnInput mc cb c' (.spendReq u' ctx d) s₂).1)) (ucSysState _ S ∅ Z₀
      κ (some ⟨.inl (c', .spendReq u' ctx d), fun _ => queryAdv (.inr .headers) >>= fun h₁ =>
      pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))⟩) (.idle sA) (actState mc cb κ
      (factOnInput mc cb c' (.spendReq u' ctx d) s₂).2))).eval := (by
    rw [hadv, map_pure, pure_bind]
    simp only [ucEnvAction]
    rw [runFrom_ucTypedPush_act_party mc cb S Z₀ κ rem (by simp [typed_push_simps, ho])
      (by simp [hh]) _ (.idle sA) c' (.spendReq u' ctx d) s₂ rfl])
  match f with
  | 0 =>
    rw [hadv, map_pure, pure_bind]
    simp [ucEnvAction, runFrom_zero, typed_push_simps, ho]
  | 1 =>
    rw [hrun 0, runFrom_zero]
    simp [typed_push_simps, ho]
  | 2 =>
    rw [hrun 1, runFrom_succ_env_of_pure (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) 0
        (by simp [typed_push_simps, ho]) rfl (by
          simp only [ucTypedPushSystem, execSystem, ucEnvComp]
          rfl), runFrom_zero]
    simp [typed_push_simps, ho]
  | rem + 3 =>
    rw [hrun (rem + 2), runFrom_succ_env_of_pure
        (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (rem + 1)
        (by simp [typed_push_simps, ho]) rfl (by
          simp only [ucTypedPushSystem, execSystem, ucEnvComp]
          rfl), runFrom_ucTypedPush_act_adv mc cb S Z₀ κ rem (by simp [typed_push_simps, ho])
        (by simp [hh]) _ sA _ (.inr .headers) rfl, map_bind]
    exact eval_runAdv_spend_eq mc cb S Z₀ κ c₁ h₀ (((S κ ∅).handle (.inr .headers)).run sA) rem
      _ (.idle sA) _ (by simp [typed_push_simps, ho]) (by simp [hh])

private theorem eval_spendStage_swap (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) {c₁ c₂ : Fin (n + 1)} {u₁ u₂ : ℕ} {ctx : List Bool} {d : ℕ}
    (h₀ : RoutedNetR (ACTOutput n) (PlainACTNetR n)) (f : ℕ) (ts : ActSched n)
    (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State) {s₂ : ACTState n}
    (hInv : s₂.Inv mc) (hcor : s₂.corrupt = ∅) (hsp : s₂.spendReqs = [])
    (ha₁ : ACTSpendAdmissible mc cb s₂ c₁ u₁ ctx d)
    (ha₂ : ACTSpendAdmissible mc cb s₂ c₂ u₂ ctx d) :
    let stage (right : Bool) : ProbOracleComp (PlainACTEnvSpec n) Bool :=
      queryParty (if right then c₂ else c₁) (.spendReq (if right then u₂ else u₁) ctx d) >>=
        fun _ => queryAdv (.inr .headers) >>=
          fun h₁ => pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))
    (((ucEnvAction <$> UC.advance (stage false)) >>= fun x =>
      (fun y => y.1.output.getD false) <$>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepEnv (actWiring n) x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ x.2 (.idle sA) s₂))).eval =
    (((ucEnvAction <$> UC.advance (stage true)) >>= fun x =>
      (fun y => y.1.output.getD false) <$>
        runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          (ts.stepEnv (actWiring n) x.1)
          (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ x.2 (.idle sA) s₂))).eval := by
  intro stage
  dsimp only [stage]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_spendStage_trunc mc cb S Z₀ κ c₁ c₁ u₁ ctx d h₀ f ts ho hh sA s₂,
    eval_spendStage_trunc mc cb S Z₀ κ c₁ c₂ u₂ ctx d h₀ f ts ho hh sA s₂]
  match f with
  | 0 | 1 | 2 => rfl
  | rem + 3 =>
    let A' : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
        (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
        (RoutedNetR (ACTOutput n) (PlainACTNetR n)) := fun _ _ =>
      ⟨Unit, pure (), fun _ _ => truncSub (((S κ ∅).handle (.inr .headers)).run sA) rem⟩
    let guess : ℕ → List Bool → ℕ → ProbOracleComp (PlainACTEnvSpec n) Bool := fun _ _ _ =>
      queryAdv (.inr .headers) >>= fun h₁ => pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))
    have hLR := fact_spendLR_indistinguishableWithin mc cb A' ∅ s₂ ⟨c₁, u₁, ctx, d, c₂, u₂, ctx, d⟩
      [] (fun _ (_ : Unit) g => g = guess) hInv hcor (Finset.notMem_empty _)
      (Finset.notMem_empty _) rfl rfl ha₁ ha₂ (fun _ he => by simp [hsp] at he) fun _ _ g hg =>
        hg ▸ OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
          OracleComp.QueriesSatisfy.pure _
    have h0 := (Game.advantage_eq_zero_iff).mp (le_antisymm (hLR κ () guess rfl) zero_le)
    have hgame (right : Bool) : factSpendLRGame mc cb A' ∅ s₂ ⟨c₁, u₁, ctx, d, c₂, u₂, ctx, d⟩
          right [] guess κ = (Machine.closeEval ((corruptRouter ∅ ((fact n mc cb).toProtocol κ
          ∅)).runFrom (liftNet (truncSub (((S κ ∅).handle (.inr .headers)).run sA) rem))
          (actState mc cb κ (factOnInput mc cb (if right then c₂ else c₁) (.spendReq
          (if right then u₂ else u₁) ctx d) s₂).2))).map fun y =>
          decide (senderCount c₁ h₀ < senderCount c₁ y.1.1) := by
      dsimp only [factSpendLRGame]
      rw [show (A' κ ∅).init.eval = PMF.pure () from ProbComp.eval_pure _, PMF.pure_bind]
      let sA0 : (liftAdversary (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (A' κ ∅)).State :=
        ()
      let sP0 : (corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).State := (factOnInput mc cb
        (if right then c₂ else c₁) (.spendReq (if right then u₂ else u₁) ctx d) s₂).2
      have hsplit : (execMachine (fact n mc cb).toProtocol A' κ ∅).runFrom (guess κ []
          s₂.spendReqs.length) (sA0, sP0) = (corruptRouter ∅ ((fact n mc cb).toProtocol κ
          ∅)).runFrom (liftNet (((A' κ ∅).handle (.inr .headers)).run sA0)) sP0 >>=
          fun ((r, sA'), sP') => (execMachine (fact n mc cb).toProtocol A' κ ∅).runFrom
            (pure (decide (senderCount c₁ h₀ < senderCount c₁ r))) (sA', sP') :=
        execMachine_runFrom_adv_split (fact n mc cb).toProtocol A' κ ∅ (.inr .headers) _ sA0 sP0
      have hpur (x : Bool) (s : (execMachine (fact n mc cb).toProtocol A' κ ∅).State) :
          (Machine.closeEval ((execMachine (fact n mc cb).toProtocol A' κ ∅).runFrom (pure x)
            s)).map Prod.fst = PMF.pure x := by
        rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      have hLHS : PMF.map Prod.fst (Machine.closeEval ((execMachine (fact n mc cb).toProtocol A'
            κ ∅).runFrom (guess κ [] s₂.spendReqs.length) (sA0, sP0))) = (Machine.closeEval
            ((corruptRouter ∅ ((fact n mc cb).toProtocol κ ∅)).runFrom (liftNet (truncSub
            (((S κ ∅).handle (.inr .headers)).run sA) rem)) sP0)).map fun y =>
            decide (senderCount c₁ h₀ < senderCount c₁ y.1.1) := by
        rw [hsplit, Machine.closeEval_bind, PMF.map_bind]
        exact (congrArg _ (funext fun ⟨⟨r, sA'⟩, sP'⟩ => hpur _ (sA', sP'))).trans
          ((PMF.bind_pure_comp _ _).trans rfl)
      cases right <;> exact hLHS
    exact (hgame false).symm.trans (h0.trans (hgame true))

private noncomputable def evalEnvProg (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (sA : (S κ ∅).State)
    (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (prog : ProbOracleComp (PlainACTEnvSpec n) Bool) : PMF Bool :=
  ((ucEnvAction <$> UC.advance prog) >>= fun x =>
    (fun y => y.1.output.getD false) <$>
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
        (ts.stepEnv (actWiring n) x.1)
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ x.2 (.idle sA) sP)).eval

private theorem advance_sample_bind_cont {ι α β : Type} {spec : ι → Type} (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (k : α → ProbOracleComp spec β) :
    UC.advance (PFunctor.FreeM.bind (OracleComp.query (spec := probOracleSpec spec) (.inl m))
        cont >>= k) =
      ProbComp.unifFin m >>= fun a => UC.advance (cont a >>= k) := by
  change (ProbComp.unifFin m >>= fun a => UC.advance ((pure a >>= cont) >>= k)) = _
  simp only [pure_bind]

private theorem advance_query_bind_cont {ι α β : Type} {spec : ι → Type} (q₀ : ι)
    (cont : spec q₀ → ProbOracleComp spec α) (k : α → ProbOracleComp spec β) :
    UC.advance (PFunctor.FreeM.bind (OracleComp.query (spec := probOracleSpec spec) (.inr q₀))
        cont >>= k) =
      pure (CompStep.wait q₀ (fun r => cont r >>= k)) := by
  change pure (CompStep.wait q₀ (fun r => (pure r >>= cont) >>= k)) = _
  simp only [pure_bind]

private theorem evalEnvProg_query_zero {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (ts : ActSched n) (ho : ts.output = none) (sA : (S κ ∅).State)
    (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (q₀ : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (cont : PlainACTEnvSpec n q₀ → ProbOracleComp (PlainACTEnvSpec n) α)
    (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    evalEnvProg mc cb S Z₀ κ 0 ts sA sP
        (PFunctor.FreeM.bind (OracleComp.query (.inr q₀)) cont >>= k) =
      PMF.pure false := by
  unfold evalEnvProg
  rw [advance_query_bind_cont, map_pure, pure_bind, runFrom_zero]
  rcases q₀ with ⟨i, x⟩ | q <;> simp [ucEnvAction, typed_push_simps, ho]

private theorem evalEnvProg_party_one {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State)
    (sP : ACTState n) (i : Fin (n + 1)) (x : ACTInput)
    (cont : Option (ACTOutput n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    evalEnvProg mc cb S Z₀ κ 1 ts sA (actState mc cb κ sP)
        (PFunctor.FreeM.bind (OracleComp.query (.inr (.inl (i, x)))) cont >>= k) =
      PMF.pure false := by
  unfold evalEnvProg
  rw [advance_query_bind_cont, map_pure, pure_bind]
  simp only [ucEnvAction]
  rw [runFrom_ucTypedPush_act_party mc cb S Z₀ κ 0 (by simp [typed_push_simps, ho])
      (by simp [hh]) _ (.idle sA) i x sP rfl,
    runFrom_zero, map_pure, ProbComp.eval_pure]
  simp [typed_push_simps, ho]

private theorem evalEnvProg_party_succ {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State)
    (sP : ACTState n) (i : Fin (n + 1)) (x : ACTInput)
    (cont : Option (ACTOutput n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    evalEnvProg mc cb S Z₀ κ (f + 2) ts sA (actState mc cb κ sP)
        (PFunctor.FreeM.bind (OracleComp.query (.inr (.inl (i, x)))) cont >>= k) =
      evalEnvProg mc cb S Z₀ κ f
        ((ts.stepEnv (actWiring n) (.emit .partyQuery (i, x))).stepNode (actWiring n) .proto
          (.emit .partyReply (factOnInput mc cb i x sP).1))
        sA (actState mc cb κ (factOnInput mc cb i x sP).2)
        (cont (factOnInput mc cb i x sP).1 >>= k) := by
  unfold evalEnvProg
  rw [advance_query_bind_cont, map_pure, pure_bind]
  simp only [ucEnvAction]
  rw [runFrom_ucTypedPush_act_party mc cb S Z₀ κ (f + 1) (by simp [typed_push_simps, ho])
      (by simp [hh]) _ (.idle sA) i x sP rfl,
    runFrom_succ_env (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
      (d := .deliver ⟨.partyReply, (factOnInput mc cb i x sP).1⟩)
      (by simp [typed_push_simps, ho]) rfl,
    map_bind]
  rfl

private theorem evalEnvProg_adv_succ {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State)
    (sP : ((fact n mc cb).toProtocol κ ∅).State) (aq : RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (cont : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    evalEnvProg mc cb S Z₀ κ (f + 1) ts sA sP
        (PFunctor.FreeM.bind (OracleComp.query (.inr (.inr aq))) cont >>= k) =
      (((ucAdvAction <$> UC.advance (((S κ ∅).handle aq).run sA)) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
            ((ts.stepEnv (actWiring n) (.emit .advQuery aq)).stepNode (actWiring n) .adv x.1)
            (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ
              (some ⟨.inr aq, fun r => cont r >>= k⟩) x.2 sP))).eval := by
  unfold evalEnvProg
  rw [advance_query_bind_cont, map_pure, pure_bind]
  simp only [ucEnvAction]
  rw [runFrom_ucTypedPush_act_adv mc cb S Z₀ κ f (by simp [typed_push_simps, ho])
      (by simp [hh]) _ sA sP aq rfl,
    map_bind]

private theorem evalEnvProg_adv_deliver {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ rem : ℕ) (ts : ActSched n) (ho : ts.output = none) (sA' : (S κ ∅).State)
    (sP : ((fact n mc cb).toProtocol κ ∅).State)
    (aq : RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (r : RoutedNetR (ACTOutput n) (PlainACTNetR n))
    (cont : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    ((fun y => y.1.output.getD false) <$>
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) (rem + 1)
        (ts.stepNode (actWiring n) .adv (.emit .advReply r))
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ
          (some ⟨.inr aq, fun x => cont x >>= k⟩) (.idle sA') sP)).eval =
      evalEnvProg mc cb S Z₀ κ rem (ts.stepNode (actWiring n) .adv (.emit .advReply r)) sA' sP
        (cont r >>= k) := by
  rw [runFrom_succ_env (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
      (d := .deliver ⟨.advReply, r⟩) (by simp [typed_push_simps, ho]) rfl,
    map_bind]
  rfl

private theorem evalEnvProg_adv_bind {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (Q : Fin (n + 1) × ACTInput → Prop)
    (aq : RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    (cont : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (k₁ k₂ : α → ProbOracleComp (PlainACTEnvSpec n) Bool) (sP₀ : ACTState n)
    (hnext : ∀ r f ts sA tr, ts.output = none → ts.halted = ∅ →
      (∀ i x, .inl (i, x) ∈ tr → Q (i, x)) →
      evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (cont r >>= k₁) =
        evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (cont r >>= k₂))
    (sub : ProbOracleComp (netSpec (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n) × (S κ ∅).State)) :
    ∀ rem (ts' : ActSched n)
      (_ : UCAdvState (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
        (RoutedNetR (ACTOutput n) (PlainACTNetR n)) (S κ ∅).State) tr',
      ts'.output = none → ts'.halted = ∅ → (∀ i x, .inl (i, x) ∈ tr' → Q (i, x)) →
      (((ucAdvAction <$> UC.advance sub) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
            (ts'.stepNode (actWiring n) .adv x.1)
            (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ
              (some ⟨.inr aq, fun r => cont r >>= k₁⟩) x.2 (actRun mc cb κ tr' sP₀)))).eval =
      (((ucAdvAction <$> UC.advance sub) >>= fun x =>
        (fun y => y.1.output.getD false) <$>
          runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) rem
            (ts'.stepNode (actWiring n) .adv x.1)
            (ucSysState (fact n mc cb).toProtocol S ∅ Z₀ κ
              (some ⟨.inr aq, fun r => cont r >>= k₂⟩) x.2 (actRun mc cb κ tr' sP₀)))).eval := by
  induction sub using OracleComp.induction with
  | pure res =>
    intro rem ts' s₁ tr' ho' hh' htr'
    rcases res with ⟨r, sA'⟩
    rcases rem with _ | rem
    · simp [UC.advance_pure, ucAdvAction, runFrom_zero, typed_push_simps, ho']
    · simp only [UC.advance_pure, map_pure, pure_bind, ucAdvAction]
      rw [evalEnvProg_adv_deliver mc cb S Z₀ κ rem ts' ho' sA' _ aq r cont k₁,
        evalEnvProg_adv_deliver mc cb S Z₀ κ rem ts' ho' sA' _ aq r cont k₂]
      exact hnext r rem (ts'.stepNode (actWiring n) .adv (.emit .advReply r)) sA' tr'
        (by simp [typed_push_simps, ho']) (by simp [hh']) htr'
  | query_bind v kA ihA =>
    intro rem ts' s₁ tr' ho' hh' htr'
    rcases v with k | rq
    · rw [UC.advance_sample, map_bind, bind_assoc, bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_bind]
      exact congrArg _ (funext fun a => ihA a rem ts' s₁ tr' ho' hh' htr')
    · rcases rem with _ | _ | rem
      · rw [UC.advance_query, map_pure, pure_bind]
        simp [ucAdvAction, runFrom_zero, typed_push_simps, ho']
      · have hzero (k : α → ProbOracleComp (PlainACTEnvSpec n) Bool) :
            (((ucAdvAction <$> UC.advance (PFunctor.FreeM.bind (OracleComp.query (.inr rq)) kA)) >>=
              fun x => (fun y => y.1.output.getD false) <$>
                runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) 1
                  (ts'.stepNode (actWiring n) .adv x.1)
                  (ucSysState _ S ∅ Z₀ κ (some ⟨.inr aq, fun r => cont r >>= k⟩)
                    x.2 (actRun mc cb κ tr' sP₀)))).eval = PMF.pure false := by
          rw [UC.advance_query, map_pure, pure_bind]
          simp only [ucAdvAction]
          rcases rq with ⟨i, inp⟩ | bq
          · rw [runFrom_ucTypedPush_act_net_inl mc cb S Z₀ κ 0 (by simp [typed_push_simps, ho'])
                (by simp [hh']) _ _ i inp _ rfl,
              runFrom_zero, map_pure, ProbComp.eval_pure]
            simp [typed_push_simps, ho']
          · rw [runFrom_ucTypedPush_act_net_inr mc cb S Z₀ κ 0 (by simp [typed_push_simps, ho'])
                (by simp [hh']) _ _ bq _ rfl,
              runFrom_zero, map_pure, ProbComp.eval_pure]
            simp [typed_push_simps, ho']
        rw [hzero k₁, hzero k₂]
      · rcases rq with ⟨i, inp⟩ | bq
        · rw [eval_ucTypedPush_adv_net_inl mc cb S Z₀ κ rem ts' ho' hh' _ _ i inp kA,
            eval_ucTypedPush_adv_net_inl mc cb S Z₀ κ rem ts' ho' hh' _ _ i inp kA]
          exact ihA (.inl none) rem
            ((ts'.stepNode (actWiring n) .adv (.emit .netQuery (.inl (i, inp)))).stepNode
              (actWiring n) .proto (.emit .netReply (.inl none)))
            (.waiting fun r => kA r) tr' (by simp [typed_push_simps, ho']) (by simp [hh']) htr'
        · rw [eval_ucTypedPush_adv_net_inr mc cb S Z₀ κ rem ts' ho' hh' _ _ bq kA,
            eval_ucTypedPush_adv_net_inr mc cb S Z₀ κ rem ts' ho' hh' _ _ bq kA,
            show actState mc cb κ (factOnBackdoor mc bq (factRun mc cb tr' sP₀)).2 =
              actRun mc cb κ (tr' ++ [.inr bq]) sP₀ by
                simp only [actRun, actState, factRun, List.foldl_concat]
                rfl]
          exact ihA (.inr (factOnBackdoor mc bq (factRun mc cb tr' sP₀)).1) rem
            ((ts'.stepNode (actWiring n) .adv (.emit .netQuery (.inr bq))).stepNode
              (actWiring n) .proto
              (.emit .netReply (.inr (factOnBackdoor mc bq (factRun mc cb tr' sP₀)).1)))
            (.waiting fun r => kA r) (tr' ++ [.inr bq])
            (by simp [typed_push_simps, ho']) (by simp [hh']) fun j y hm =>
              (List.mem_append.mp hm).elim (htr' j y) fun hm' => by cases List.mem_singleton.mp hm'

private theorem evalEnvProg_bind {α : Type} (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) (Q : Fin (n + 1) × ACTInput → Prop)
    (p : ProbOracleComp (PlainACTEnvSpec n) α)
    (hp : ProbOracleComp.QueriesSatisfy (Sum.elim Q fun _ => True) p)
    (k₁ k₂ : α → ProbOracleComp (PlainACTEnvSpec n) Bool) (sP₀ : ACTState n)
    (hbase : ∀ a f ts sA tr, ts.output = none → ts.halted = ∅ →
      (∀ i x, .inl (i, x) ∈ tr → Q (i, x)) →
      evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (k₁ a) =
        evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (k₂ a)) :
    ∀ f ts sA tr, ts.output = none → ts.halted = ∅ →
      (∀ i x, .inl (i, x) ∈ tr → Q (i, x)) →
      evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (p >>= k₁) =
        evalEnvProg mc cb S Z₀ κ f ts sA (actRun mc cb κ tr sP₀) (p >>= k₂) := by
  induction p using OracleComp.induction with
  | pure a => exact fun f ts sA tr ho hh htr => hbase a f ts sA tr ho hh htr
  | query_bind u cont ih =>
    intro f ts sA tr ho hh htr
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    have hcont' (a) : ProbOracleComp.QueriesSatisfy (Sum.elim Q fun _ => True) (cont a) := by
      have ha := hcont a
      change OracleComp.IsCostBounded _ (cont a) _ at ha
      rw [Nat.zero_sub] at ha
      exact ha
    rcases u with m | (⟨i, x⟩ | aq)
    · simp only [evalEnvProg]
      rw [advance_sample_bind_cont, advance_sample_bind_cont, map_bind, map_bind, bind_assoc,
        bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
      exact congrArg ((ProbComp.unifFin m).eval.bind)
        (funext fun a => ih a (hcont' a) f ts sA tr ho hh htr)
    · rcases f with _ | _ | f
      · rw [evalEnvProg_query_zero (ho := ho), evalEnvProg_query_zero (ho := ho)]
      · rw [evalEnvProg_party_one (ho := ho) (hh := hh),
          evalEnvProg_party_one (ho := ho) (hh := hh)]
      · rw [evalEnvProg_party_succ (ho := ho) (hh := hh),
          evalEnvProg_party_succ (ho := ho) (hh := hh),
          show actState mc cb κ (factOnInput mc cb i x (actRun mc cb κ tr sP₀)).2 =
            actRun mc cb κ (tr ++ [.inl (i, x)]) sP₀ by
              simp only [actRun, actState, factRun, List.foldl_concat]; rfl]
        exact ih _ (hcont' _) f _ sA _ (by simp [typed_push_simps, ho])
          (by simp [hh]) fun j y hm => (List.mem_append.mp hm).elim (htr j y) fun hm' => by
            cases List.mem_singleton.mp hm'
            simpa only [Sum.elim_inr, Sum.elim_inl, ite_eq_left_iff, Nat.one_ne_zero, imp_false,
              not_not, Bool.not_eq_true] using by
                split_ifs at hq with hQ
                · exact hQ
                · omega
    · rcases f with _ | f
      · rw [evalEnvProg_query_zero (ho := ho), evalEnvProg_query_zero (ho := ho)]
      · rw [evalEnvProg_adv_succ (ho := ho) (hh := hh),
          evalEnvProg_adv_succ (ho := ho) (hh := hh)]
        exact evalEnvProg_adv_bind mc cb S Z₀ κ Q aq cont k₁ k₂ sP₀
          (fun r => ih r (hcont' r)) _ f _ (.idle sA) tr
          (by simp [typed_push_simps, ho]) (by simp [hh]) htr

private theorem evalEnvProg_pollNote (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State)
    (sP : ACTState n) (c : Fin (n + 1)) (r : ℕ)
    (k : Option (ACTOutput n) → ProbOracleComp (PlainACTEnvSpec n) Bool) :
    evalEnvProg mc cb S Z₀ κ f ts sA (actState mc cb κ sP) (queryParty c (.pollIssue r) >>= k) =
      match f with
      | 0 | 1 => PMF.pure false
      | f' + 2 =>
        evalEnvProg mc cb S Z₀ κ f'
          ((ts.stepEnv (actWiring n) (.emit .partyQuery (c, .pollIssue r))).stepNode (actWiring n)
            .proto (.emit .partyReply (factOnInput mc cb c (.pollIssue r) sP).1))
          sA (actState mc cb κ sP) (k (factOnInput mc cb c (.pollIssue r) sP).1) := by
  have hpoll : (factOnInput mc cb c (.pollIssue r) sP).2 = sP := by
    by_cases hc : c = 0
    · simp [factOnInput, hc]
    · simp only [factOnInput, hc, ↓reduceIte]
      split
      · split_ifs <;> rfl
      · rfl
  rcases f with _ | _ | f'
  · exact evalEnvProg_query_zero mc cb S Z₀ κ ts ho sA _ (.inl (c, .pollIssue r)) pure k
  · exact evalEnvProg_party_one mc cb S Z₀ κ ts ho hh sA sP c (.pollIssue r) pure k
  · rw [show queryParty c (.pollIssue r) >>= k =
        PFunctor.FreeM.bind (OracleComp.query (.inr (.inl (c, .pollIssue r)))) pure >>= k from rfl,
      evalEnvProg_party_succ (ho := ho) (hh := hh), pure_bind, hpoll]

private theorem evalEnvProg_pollNotes (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (ts : ActSched n) (ho : ts.output = none) (hh : ts.halted = ∅) (sA : (S κ ∅).State)
    (sP : ACTState n) (c₁ c₂ : Fin (n + 1)) (r₁ r₂ : ℕ)
    (k₁ k₂ : ℕ → ℕ → ProbOracleComp (PlainACTEnvSpec n) Bool)
    (heq : ∀ u₁ u₂ f',
      (factOnInput mc cb c₁ (.pollIssue r₁) sP).1 = some (.issueResult (some u₁)) →
      (factOnInput mc cb c₂ (.pollIssue r₂) sP).1 = some (.issueResult (some u₂)) →
      evalEnvProg mc cb S Z₀ κ f'
        (((ts.stepEnv (actWiring n) (.emit .partyQuery (c₁, .pollIssue r₁))).stepNode
          (actWiring n) .proto (.emit .partyReply (factOnInput mc cb c₁ (.pollIssue r₁) sP).1)
          |>.stepEnv (actWiring n) (.emit .partyQuery (c₂, .pollIssue r₂))).stepNode
          (actWiring n) .proto (.emit .partyReply (factOnInput mc cb c₂ (.pollIssue r₂) sP).1))
        sA (actState mc cb κ sP) (k₁ u₁ u₂) =
      evalEnvProg mc cb S Z₀ κ f'
        (((ts.stepEnv (actWiring n) (.emit .partyQuery (c₁, .pollIssue r₁))).stepNode
          (actWiring n) .proto (.emit .partyReply (factOnInput mc cb c₁ (.pollIssue r₁) sP).1)
          |>.stepEnv (actWiring n) (.emit .partyQuery (c₂, .pollIssue r₂))).stepNode
          (actWiring n) .proto (.emit .partyReply (factOnInput mc cb c₂ (.pollIssue r₂) sP).1))
        sA (actState mc cb κ sP) (k₂ u₁ u₂)) :
    evalEnvProg mc cb S Z₀ κ f ts sA (actState mc cb κ sP)
        (pollNotes c₁ c₂ r₁ r₂ >>= onIssued k₁) =
      evalEnvProg mc cb S Z₀ κ f ts sA (actState mc cb κ sP)
        (pollNotes c₁ c₂ r₁ r₂ >>= onIssued k₂) := by
  simp only [pollNotes, bind_assoc, pure_bind]
  rw [evalEnvProg_pollNote mc cb S Z₀ κ f ts ho hh sA sP c₁ r₁ _,
    evalEnvProg_pollNote mc cb S Z₀ κ f ts ho hh sA sP c₁ r₁ _]
  match f with
  | 0 | 1 => rfl
  | f₂ + 2 =>
    dsimp only
    rw [evalEnvProg_pollNote mc cb S Z₀ κ f₂ _ (by simp [typed_push_simps, ho]) (by simp [hh]) sA
      sP c₂ r₂ _, evalEnvProg_pollNote mc cb S Z₀ κ f₂ _ (by simp [typed_push_simps, ho])
      (by simp [hh]) sA sP c₂ r₂ _]
    match f₂ with
    | 0 | 1 => rfl
    | _ + 2 =>
      dsimp only
      match hp : issuedPair (factOnInput mc cb c₁ (.pollIssue r₁) sP).1
          (factOnInput mc cb c₂ (.pollIssue r₂) sP).1 with
      | none => rfl
      | some (u₁, u₂) =>
        unfold issuedPair at hp
        split at hp
        · simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          dsimp only [onIssued]
          exact heq _ _ _ ‹_› ‹_›
        · cases hp

private theorem eval_ucTypedPush_start_congr (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ Z₁ : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (z : List Bool) (sA : (S κ ∅).State)
    (s₀ : ((fact n mc cb).toProtocol κ ∅).State) :
    ((fun y => y.1.output.getD false) <$>
      runFrom (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₁ κ) (f + 1)
        (SchedulerState.initial z)
        (ucSysState (fact n mc cb).toProtocol S ∅ Z₁ κ none (.idle sA) s₀)).eval =
      evalEnvProg mc cb S Z₀ κ f (SchedulerState.initial z) sA s₀ (Z₁ κ z) := by
  rw [runFrom_succ_env (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₁ κ) f
      (d := .start z) rfl rfl,
    map_bind]
  refine congrArg ProbComp.eval (bind_congr fun ⟨out, e'⟩ => ?_)
  have hmap (Z : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
      (p : ProbComp (ActSched n × SystemState (ucTypedPushSystem (fact n mc cb).toProtocol
        S ∅ Z κ))) :
      (fun y => y.1.output.getD false) <$> p =
        (fun x : ActSched n => x.output.getD false) <$> (Prod.fst <$> p) := by
    simp only [Functor.map_map]
  rw [hmap Z₁, hmap Z₀]
  cases out with
  | decide b =>
    rw [runFrom_of_output_isSome _ f (by simp [typed_push_simps]),
      runFrom_of_output_isSome _ f (by simp [typed_push_simps])]
    simp [typed_push_simps]
  | emit p msg =>
    dsimp only [ucEnvAction]
    change (fun x : ActSched n => x.output.getD false) <$> (Prod.fst <$> runFrom
        (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₁ κ) f
          ((SchedulerState.initial z).stepEnv (actWiring n) (.emit p msg))
          (ucSysState _ S ∅ Z₁ κ e' (.idle sA) s₀)) =
      (fun x : ActSched n => x.output.getD false) <$> (Prod.fst <$> runFrom
        (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z₀ κ) f
          ((SchedulerState.initial z).stepEnv (actWiring n) (.emit p msg))
          (ucSysState _ S ∅ Z₀ κ e' (.idle sA) s₀))
    rw [runFrom_ucTypedPush_env_congr (fact n mc cb).toProtocol S ∅ Z₁ Z₀ κ f _ e' (.idle sA) s₀
      fun z' => by cases p <;> simp [SchedulerState.initial, typed_push_simps, actWiring,
        ucWiring, pushWiring, ActiveToken.ofDest]]

private theorem eval_exec_ucTypedPush_succ (mc cb : ℕ → ℕ)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (Z₀ Z : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ f : ℕ) (z : List Bool) :
    (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol S ∅ Z κ) z (f + 1)).eval =
      (S κ ∅).init.eval.bind fun sA =>
        evalEnvProg mc cb S Z₀ κ f (SchedulerState.initial z) sA
          ({ secParam := κ, corrupt := ∅ } : ACTState n) (Z κ z) := by
  rw [TypedPush.exec, ProbComp.eval_map, eval_run, eval_init_ucTypedPushSystem, PMF.map_bind,
    PMF.bind_bind]
  refine congrArg (S κ ∅).init.eval.bind (funext fun sA => ?_)
  let s₀ : ((fact n mc cb).toProtocol κ ∅).State := ({ secParam := κ, corrupt := ∅ } : ACTState n)
  rw [PMF.bind_map, show ((fact n mc cb).toProtocol κ ∅).init.eval = PMF.pure s₀ from
      ProbComp.eval_pure _,
    PMF.pure_bind]
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, ← ProbComp.eval_map]
  exact eval_ucTypedPush_start_congr mc cb S Z₀ Z κ f z sA s₀

/-- **Unconditional ideal-world spend-linking equality in `TypedPush.exec` (`fact`, `C = empty`):**
for every simulator `S` (no query bound), every ideal fuel `fuel`, every issuance prefix `pre`
satisfying `IssueOnlyQuery ctx dmax`, and every debit `d <= dmax`, the two spend-linking
environments have identical output distributions in `ucTypedPushSystem`. -/
public theorem eval_exec_ucTypedPush_fact_spendProbeEnv_swap (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {ctx : List Bool}
    {dmax d : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    (hd : d ≤ dmax) (c₁ c₂ : Fin (n + 1))
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (fuel : ℕ) :
    (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol S ∅
      (spendProbeEnv pre c₁ c₂ ctx d false) κ) z fuel).eval =
    (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol S ∅
      (spendProbeEnv pre c₁ c₂ ctx d true) κ) z fuel).eval := by
  let Z₀ := spendProbeEnv pre c₁ c₂ ctx d false
  let Z₁ := spendProbeEnv pre c₁ c₂ ctx d true
  rcases fuel with _ | f
  · simp [TypedPush.exec, eval_run, runFrom_zero]
  · rw [eval_exec_ucTypedPush_succ mc cb S Z₀ Z₀ κ f z,
      eval_exec_ucTypedPush_succ mc cb S Z₀ Z₁ κ f z]
    refine congrArg (S κ ∅).init.eval.bind (funext fun sA => ?_)
    refine evalEnvProg_bind mc cb S Z₀ κ (fun q => IssueOnlyQuery (AdvQ := Empty) ctx dmax (.inl q))
      (pre κ z) (hpre.mono fun q hq => by
        cases q with
        | inl q =>
          simp only [Sum.elim_inl]
          rcases q with ⟨i, (_ | _ | _ | _ | _)⟩ <;> exact hq
        | inr _ => exact trivial)
      (fun rs => pollNotes c₁ c₂ rs.1 rs.2 >>= onIssued (spendProbeStage c₁ c₂ ctx d false))
      (fun rs => pollNotes c₁ c₂ rs.1 rs.2 >>= onIssued (spendProbeStage c₁ c₂ ctx d true))
      ({ secParam := κ, corrupt := ∅ } : ACTState n) (fun rs f₁ ts₁ sA₁ tr₁ ho₁ hh₁ htr₁ => ?_) f
      (SchedulerState.initial z) sA [] rfl rfl (fun _ _ h => nomatch h)
    refine evalEnvProg_pollNotes mc cb S Z₀ κ f₁ ts₁ ho₁ hh₁ sA₁
      (factRun mc cb tr₁ ({ secParam := κ, corrupt := ∅ } : ACTState n)) c₁ c₂ rs.1 rs.2 _ _
      fun u₁ u₂ f₃ h₁ h₂ => ?_
    refine evalEnvProg_bind mc cb S Z₀ κ (fun _ => False) (queryAdv (.inr .headers))
      (ProbOracleComp.QueriesSatisfy.query trivial) _ _ _ (fun h₀ f₄ ts₄ sA₄ tr₂ ho₄ hh₄ htr₂ => ?_)
      f₃ _ sA₁ [] (by simp [typed_push_simps, ho₁]) (by simp [hh₁]) (fun _ _ h => nomatch h)
    obtain ⟨hInv, hcor, hsp, -, -, ha₁, ha₂⟩ :=
      factRun_issueOnly_spendAdmissible (mc := mc) (cb := cb) hd κ tr₁ tr₂ htr₁ htr₂ h₁ h₂
    exact eval_spendStage_swap mc cb S Z₀ κ h₀ f₄ ts₄ ho₄ hh₄ sA₄ hInv hcor hsp ha₁ ha₂

/-! ### Lifted bounds and impossibility in `ucTypedPushGame` / `ucTypedPushSystem` -/

/-- **Spend-linking lower bound in `ucTypedPushGame`:** for every simulator `S` (no query bound),
every ideal fuel `fuelI`, and sufficient real fuel `ucPullBridgeFuel (bPre + 5) 1 <= fuelR kappa z`,
the emission probability of client `c1`'s spend activation is at most the sum of the two typed-push
spend-linking advantages. -/
public theorem emitProb_le_typedPush_advantage_add (P : PlainACTProtocol n LState Msg)
    (mc cb : ℕ → ℕ) (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    {ctx : List Bool} {dmax d : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    (hd : d ≤ dmax) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {fuelR fuelI : ℕ → List Bool → ℕ} {κ bPre : ℕ} {z : List Bool}
    (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre)
    (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z) :
    emitProb P pre c₁ c₂ ctx d κ z ≤
      Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ)
          (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ) +
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ)
          (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ) := by
  have hZ : ProbOracleComp.IsQueryBounded (spendProbeEnv pre c₁ c₂ ctx d false κ z) (bPre + 5) :=
    isCostBounded_spendProbeEnv (fun _ => le_rfl) pre c₁ c₂ ctx d false hpreE
  have hRf := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
    (test := ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩) hZ (Machine.isExtQueryBounded_id _) hfR
  have hRt : ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
      ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ _ _ _ κ z
      (eval_exec_real_spendProbeEnv_right P pre hne ctx d κ z) (fuelR κ z)
  have hI := eval_exec_ucTypedPush_fact_spendProbeEnv_swap mc cb pre (hpre κ z) hd c₁ c₂ S
    (fuelI κ z)
  change emitProb P pre c₁ c₂ ctx d κ z ≤
    Game.advantage (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
        ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ)
      (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
        ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ) +
    Game.advantage (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
        ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ)
      (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
        ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ)
  rw [hRf, hRt, Game.advantage_pure_false_left]
  change emitProb P pre c₁ c₂ ctx d κ z ≤
    Game.advantage (ucGame P.toProtocol (dummyAdversary (n + 1) _ _)
        ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ)
      (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol S ∅
        (spendProbeEnv pre c₁ c₂ ctx d false) κ) z (fuelI κ z)).eval +
    Game.succProbability (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol S ∅
      (spendProbeEnv pre c₁ c₂ ctx d true) κ) z (fuelI κ z)).eval
  rw [← hI]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans_eq (add_comm _ _)

/-- **Quantitative trade-off in `ucTypedPushGame`:** for every simulator `S` (no query bound),
every ideal fuel `fuelI`, and sufficient real fuel `ucPullBridgeFuel (bPre + 5) 1 <= fuelR kappa z`,
`sum_j deliverProb (d j) <= 1 + sum_j (adv_j + adv_j')` with typed-push advantages. -/
public theorem deliverProb_sum_le_one_add_typedPush_advantage (P : PlainACTProtocol n LState Msg)
    (mc cb : ℕ → ℕ) (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {fuelR fuelI : ℕ → List Bool → ℕ} {κ bPre : ℕ} {z : List Bool}
    (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre)
    (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z) :
    ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z ≤
      1 + ∑ j ∈ J,
        (Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ κ)
            (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ κ) +
          Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ κ)
            (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ κ)) :=
  (deliverProb_sum_le_one_add_emitProb P pre post c₁ c₂ ctx hpost J d hd κ z).trans
    (add_le_add_right (Finset.sum_le_sum fun j hj =>
      emitProb_le_typedPush_advantage_add P mc cb pre hpre (hdm j hj) hne S hpreE hfR) 1)

/-- **Concrete `ucTypedPushGame` refutation:** if `Within kappa r` admits all `2 * |J|`
spend-linking tests at `z` with sufficient real fuel and
`1 + 2 * |J| * eps kappa r < sum_j deliverProb (d j)`, no simulator `S` achieves
`(Within, eps)`-indistinguishability at any ideal fuel `fuelI`. -/
public theorem not_typedPush_indistinguishableWithin_fact_of_lt {Resource : Type*}
    (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)) →
      Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bPre : ℕ} {r : Resource}
    {z : List Bool} (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre)
    (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z)
    (hW : ∀ j ∈ J, ∀ b, Within κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) b, z⟩)
    (hlt : 1 + 2 * J.card * ε κ r < ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR)
        (ucTypedPushGame (fact n mc cb).toProtocol S fuelI) Within ε := fun hInd => by
  refine not_le_of_gt hlt ((deliverProb_sum_le_one_add_typedPush_advantage P mc cb pre post hpre
    hne hpost J d hd hdm S (fuelI := fuelI) hpreE hfR).trans ?_)
  have hsum := Finset.sum_le_sum fun j hj => add_le_add
    (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ (hW j hj false))
    (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ (hW j hj true))
  refine (add_le_add_right hsum 1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Asymptotic embedded typed-push impossibility:** no `PlainACTProtocol` admits an arbitrary
simulator `Sim` (with no query bound and arbitrary per-`(C, Z)` fuel thresholds `fuel0`) for
`fact` with per-`(C, Z)` negligible error in `ucTypedPushSystem`, if for some polynomially
call-bounded issuance prefix, follow-up schedules avoiding `c1`, and pairwise distinct debits
`d j <= dmax`, the issuer eventually reports `c1`'s pending spend with total probability at least
`1 + c` (`0 < c`). -/
public theorem not_typedPush_realizes_fact (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {pPre : Polynomial ℕ} (hpreB : ∀ κ z, OracleComp.IsQueryBounded (pre κ z) (pPre.eval κ))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (z₀ : List Bool) {c : ℝ≥0} (hc : 0 < c)
    (hcompl : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z₀) :
    ¬ ∃ (Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
          (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
          (RoutedNetR (ACTOutput n) (PlainACTNetR n))),
        ∀ (C : Finset (Fin (n + 1)))
          (Z : Environment (n + 1) ACTInput (ACTOutput n)
            (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
            (RoutedNetR (ACTOutput n) (PlainACTNetR n))) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ →
            ∃ (ν : ℕ → ℝ≥0) (fuel₀ : ℕ → List Bool → ℕ), Negligible ν ∧
              ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
                fuel₀ κ z ≤ fuel →
                Game.advantage
                  (TypedPush.exec (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _)
                    C Z κ) z fuel).eval
                  (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol Sim C Z κ) z
                    fuel).eval ≤ ν κ := by
  rintro ⟨Sim, hsim⟩
  have hZ (j : ι) (b : Bool) : (spendProbeEnv pre c₁ c₂ ctx (d j) b).PolyBounded (pPre + 5) :=
    fun κ z => by
      simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
        isCostBounded_spendProbeEnv (fun _ => le_rfl) pre c₁ c₂ ctx (d j) b (hpreB κ z)
  choose ν fuel₀ hν hbd using fun (j : ι) (b : Bool) => hsim ∅ _ _ (hZ j b)
  have hneg := Negligible.sum J fun j _ => (hν j false).add (hν j true)
  have hlim : Filter.Tendsto (fun κ => ∑ j ∈ J, (ν j false κ + ν j true κ)) Filter.atTop
      (nhds 0) := by
    simpa [Finset.sum_apply] using hneg 0
  obtain ⟨κ, hκ₁, hκ₂⟩ := (hcompl.and (hlim.eventually_lt_const hc)).exists
  refine absurd (hκ₁.trans ((deliverProb_sum_le_one_add_emitProb P pre post c₁ c₂ ctx hpost
    J d hd κ z₀).trans ?_)) (not_le.mpr (by simpa [add_comm] using add_lt_add_left hκ₂ 1))
  have hsum : ∑ j ∈ J, emitProb P pre c₁ c₂ ctx (d j) κ z₀ ≤
      ∑ j ∈ J, (ν j false κ + ν j true κ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    let fuel : ℕ → List Bool → ℕ := fun κ' z' =>
      max (ucPullBridgeFuel (pPre.eval κ' + 5) 1) (max (fuel₀ j false κ' z') (fuel₀ j true κ' z'))
    have hpreE : ProbOracleComp.IsQueryBounded (pre κ z₀) (pPre.eval κ) :=
      (hpreB κ z₀).of_le fun q => by cases q <;> simp
    refine (emitProb_le_typedPush_advantage_add P mc cb pre hpre (hdm j hj) hne Sim
      (fuelR := fuel) (fuelI := fuel) hpreE (le_max_left _ _)).trans ?_
    exact add_le_add
      (hbd j false κ z₀ ((le_max_left _ _).trans (le_max_right _ _)))
      (hbd j true κ z₀ ((le_max_right _ _).trans (le_max_right _ _)))
  exact add_le_add_right hsum 1

/-! ### Closed non-vacuous witnesses -/

-- The honest relay emits on every spend; in `ucTypedPushGame` at real fuel
-- `21 = ucPullBridgeFuel 5 1` and arbitrary ideal fuel `fuelI`, every simulator (bounded or not)
-- suffers total advantage at least `1` on the two spend-linking tests.
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2)))
    (fuelI : ℕ → List Bool → ℕ) :
    1 ≤ Game.advantage
          (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 false, []⟩ 0)
          (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S fuelI
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 false, []⟩ 0) +
        Game.advantage
          (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 true, []⟩ 0)
          (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S fuelI
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 true, []⟩ 0) := by
  have h := emitProb_le_typedPush_advantage_add (relayACT 2) (fun _ => 4) (fun _ => 2)
    (relayPre 2) (relayPre_issueOnly 2 [] 0) le_rfl (c₁ := 1) (c₂ := 2) (by decide) S
    (fuelR := fun _ _ => 21) (fuelI := fuelI) (κ := 0) (bPre := 0) (z := [])
    (OracleComp.IsCostBounded.pure _ _) (by decide)
  rwa [emitProb_relayACT] at h

-- Concrete `ucTypedPushGame` refutation on the honest relay with debits `0` and `1` against every
-- simulator at arbitrary ideal fuel `fuelI` and error `1/5`.
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2)))
    (fuelI : ℕ → List Bool → ℕ) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21))
        (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S fuelI)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_typedPush_indistinguishableWithin_fact_of_lt (relayACT 2) _ _ (relayPre 2)
    (relayPost 2) (relayPre_issueOnly 2 [] 1) (c₁ := 1) (c₂ := 2) (by decide)
    (relayPost_avoids (by decide)) ({0, 1} : Finset ℕ) id (Set.injOn_id _)
    (fun j hj => by
      simp at hj ⊢
      omega) S (fuelR := fun _ _ => 21) (fuelI := fuelI)
    (κ := 0) (bPre := 0) (r := ()) (z := []) (OracleComp.IsCostBounded.pure _ _)
    (by decide) (fun _ _ _ => trivial) ?_
  simp only [id, deliverProb_relayACT, Finset.sum_const,
    Finset.card_pair (by decide : (0 : ℕ) ≠ 1), nsmul_eq_mul]
  norm_num

end Cslib.Crypto.Protocols.UC.ACT
