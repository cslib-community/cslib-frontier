/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTWordRealize
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush.Budgets
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Asymmetric Fuel-Timeout Sharpness for Typed-Push `HCom`

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) establishing exact scheduler-fuel timeout thresholds and
advantage-`1` truncation separations for `hComProtocol0Word` and `hComBitOTWordProtocol` against
`(fHComWord 0 cap).toProtocol` (with `hComSim0Word` and `hComBitOTSimWord`) in `ucTypedPushSystem`.

* **Party-query probe (`repeatPushProbeEnv (.inl p) bZ`):** for every `cap`, `C`, `p`, `bZ`, `κ`,
  and `z`, both simulators answer without network hops (threshold `ucPullBridgeFuel bZ 0 = 2 * bZ
  + 1`), while both real runs under `dummyAdversary` require `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`.
  Thus every `fuelR < ucPullBridgeFuel bZ 1` and `fuelI ≥ ucPullBridgeFuel bZ 0` (including equal
  fuel `4 * bZ` for `bZ ≥ 1`) gives advantage `1`.
* **Asymmetric `sendCommit` probe (`hComSendCommitProbeEnv bZ`):** sends `startCommitterSetup`
  followed by `bZ` copies of `sendCommit 0` (`bZ + 1` queries total). Whenever `0 ∉ C` (`C = ∅` or
  `C = {1}`), `startCommitterSetup` takes `0` ideal hops (`2` steps) and each `sendCommit 0` issues
  `1` ideal `queryCommit 0` hop (`4` steps), giving exact ideal threshold `4 * bZ + 3` (strictly
  above `ucPullBridgeFuel (bZ + 1) 0 = 2 * bZ + 3` for `bZ ≥ 1`), whereas both real runs take
  `4` steps on every query, giving exact real threshold `4 * bZ + 5 = ucPullBridgeFuel (bZ + 1) 1`.
  Thus both truncation directions yield advantage `1`: ideal-only completion at `fuelR ∈
  [4 * bZ + 3, 4 * bZ + 4]` and `fuelI ≥ 4 * bZ + 3`, and real-only completion at
  `fuelI < 4 * bZ + 3` and `fuelR ≥ 4 * bZ + 5`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.hComSendCommitProbeEnv`: `(bZ + 1)`-query probe issuing
  `startCommitterSetup` followed by `bZ` copies of `sendCommit 0`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.hComWord_typedPush_party_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.TypedPush.hComBitOTWord_typedPush_party_fuel_sharpness`: exact
  `ucPullBridgeFuel bZ 0` vs. `ucPullBridgeFuel bZ 1` separations on party-query probes.
* `Cslib.Crypto.Protocols.UC.TypedPush.hComWord_typedPush_sendCommit_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.TypedPush.hComBitOTWord_typedPush_sendCommit_fuel_sharpness`: exact
  asymmetric `4 * bZ + 3` vs. `4 * bZ + 5` separations on `hComSendCommitProbeEnv bZ` for `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_hComWord_typedPush_indistinguishableWithin_of_fuel_lt`,
  `not_hComBitOTWord_typedPush_indistinguishableWithin_of_fuel_lt`:
  refutations of any `ε κ r < 1` bound when `fuelR` drops below `ucPullBridgeFuel bZ 1`.

## Scope and model boundary

Applies strictly to embedded pull-model wrappers in `ucTypedPushSystem`, not native `PushComponent`
or `EnvComponent` participants or ITM UC [Canetti2020]. All separations arise from scheduler
timeout truncation (`none` mapped to `false`), not from protocol attacks. For `C = {0}`, the
`2`-query `recvOpen` simulator branch requires prior `setupPassed = true` state, so `4 * bZ + 3`
covers `0 ∉ C` while `hComSimExtQueries {0} = 2` remains a sufficient upper bound.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC HCom Cslib.Probability
open scoped NNReal

/-- `(bZ + 1)`-query probe environment issuing `.inr (.outer .startCommitterSetup)` once followed
by `bZ` copies of `.inr (.outer (.sendCommit 0))`, then outputting `true`. -/
@[expose] def hComSendCommitProbeEnv {SubQ SubR : Type} (bZ : ℕ) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ))
      (RoutedNetR HComOutput (HComNetR ⊕ SubR)) :=
  fun κ z =>
    queryAdv (.inr (.outer .startCommitterSetup)) >>= fun _ =>
      repeatPushProbeEnv (.inr (.outer (.sendCommit 0))) bZ κ z

private theorem eval_run_party_sharpness {NQ NR : Type}
    (π : Protocol 2 HComInput HComOutput NQ NR) (cap : ℕ → ℕ)
    (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (C : Finset (Fin 2)) (p : Fin 2 × HComInput) (bZ κ : ℕ) (z : List Bool)
    (hS : ∀ sA, ∃ r sA', ((S κ C).handle (.inl p)).run sA = pure (r, sA')) :
    let Z := repeatPushProbeEnv (.inl p) bZ
    let SR := ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol S C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 := by
  have hR := (eval_run_repeatPushProbeEnv_dummy π C (.inl p) κ z bZ).1
  have hI := eval_run_repeatPushProbeEnv_of_reply (fHComWord 0 cap).toProtocol S C (.inl p) κ z bZ
    hS
  exact ⟨hI.1, hI.2, fun fR fI hfR hfI =>
    advantage_typedPushGame_of_eval_run_eq_pure (hR fR hfR) (hI.2 fI hfI)⟩

private theorem eval_run_sendCommit_loop {SubQ SubR : Type} (cap : ℕ → ℕ)
    (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ))
      (RoutedNetR HComOutput (HComNetR ⊕ SubR)))
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (bZ : ℕ) (sReady : (S κ C).State)
    (hSetup : ∀ sA ∈ (S κ C).init.eval.support,
      ((S κ C).handle (.inr (.outer .startCommitterSetup))).run sA =
        pure (.inr (.inl .ack), sReady))
    (hSend : ∃ k, ((S κ C).handle (.inr (.outer (.sendCommit 0)))).run sReady =
        qIdeal (.inr (.queryCommit 0)) >>= k ∧
      k (.inr none) = pure (.inr (.inl (.commitBit none)), sReady)) :
    let Z := hComSendCommitProbeEnv (SubQ := SubQ) (SubR := SubR) bZ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol S C Z κ
    (∀ f, f < 4 * bZ + 3 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 3 ≤ f → (run SI z f).eval = PMF.pure (some true)) := by
  let Z := hComSendCommitProbeEnv (SubQ := SubQ) (SubR := SubR) bZ
  let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol S C Z κ
  let q0 : RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ) := .inr (.outer .startCommitterSetup)
  let q1 : RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ) := .inr (.outer (.sendCommit 0))
  let sF0 := HComWordState.init (cap κ)
  obtain ⟨kSend, hSendEq, hkNone⟩ := hSend
  have hP0 : ((corruptRouter C ((fHComWord 0 cap).toProtocol κ C)).handle
      (.inr (.inr (.queryCommit 0)))).run sF0 = pure (.inr none, sF0) := by
    rw [corruptRouter_handle_inr_inr]
    change (fun p => (Sum.inr p.1, p.2)) <$>
      ((fHComWord 0 cap).toProtocol κ C).handle (.inr (.queryCommit 0)) sF0 = pure (.inr none, sF0)
    simp only [IdealFunctionality.toProtocol, fHComWord, sF0, HComWordState.init,
      HComWordState.stepBackdoor, StateT.run, ProbOracleComp.sample_pure, map_pure,
      List.lookup_nil, Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
  have hloop (done : Bool) (k : ℕ) : ∀ (ts : SchedulerState _ _) (st : SystemState SI) d,
      ts.output = none → ts.halted = ∅ → ts.token = .env d →
      SI.env.handle d st.env = ucEnvAction <$> UC.advance (repeatPushProbeEnv q1 k κ z) →
      st.node .adv = .idle sReady → st.node .proto = sF0 →
      (runFrom SI (4 * k + done.toNat) ts st).eval.map (fun x => x.1.output) =
        PMF.pure (if done then some true else none) := by
    induction k with
    | zero =>
      intro ts st d ho _ ht hE _ _
      cases done
      · simp [runFrom_zero, ho]
      · rw [Nat.mul_zero, Nat.zero_add, Bool.toNat_true, runFrom_succ_env_of_pure SI 0 ho ht hE,
          runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | succ k ih =>
      intro ts st d ho hh ht hE hAs hPs
      rw [show 4 * (k + 1) + done.toNat = (4 * k + done.toNat) + 4 by ring,
        runFrom_adv_round (f := 4 * k + done.toNat) (sA := sReady) (sA' := sReady) (sP' := sF0)
          ho hh ht hAs hE hSendEq (by rwa [hPs]) hkNone]
      exact ih _ _ _ ho (by simp [hh]) rfl rfl
        ((SystemState.updateNode_node_ne _ (by decide : PushRole.adv ≠ .proto) _).trans
          (SystemState.updateNode_node_self _ _ _)) (SystemState.updateNode_node_self _ _ _)
  have hat (done : Bool) : (run SI z (4 * bZ + done.toNat + 2)).eval =
      PMF.pure (if done then some true else none) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, hsA, sP, hsP, rfl⟩
    have hsP_eq : sP = sF0 := by
      change sP ∈ (pure sF0 : ProbComp HComWordState).eval.support at hsP
      exact (PMF.mem_support_pure_iff sF0 sP).mp (by rwa [ProbComp.eval_pure] at hsP)
    have hA0 : (SI.comp .adv).handle ⟨.advQuery, q0⟩ (.idle sA) =
        pure (.emit .advReply (.inr (.inl .ack)), .idle sReady) := by
      change ucAdvAction <$> UC.advance (((S κ C).handle q0).run sA) = _
      rw [hSetup sA hsA, UC.advance_pure, map_pure]
      rfl
    rw [show 4 * bZ + done.toNat + 2 = (4 * bZ + done.toNat) + 1 + 1 by ring,
      runFrom_succ_env_of_pure SI _ rfl rfl rfl,
      runFrom_succ_node_of_pure SI _ rfl rfl (by simp [SchedulerState.initial]) hA0]
    exact hloop done bZ _ _ _ rfl (by simp [SchedulerState.initial]) rfl rfl
      (SystemState.updateNode_node_self _ _ _)
      ((SystemState.updateNode_node_ne _ (by decide : PushRole.proto ≠ .adv) _).trans hsP_eq)
  exact ⟨fun f hf => eval_run_eq_pure_none_of_le SI z (Nat.le_of_lt_succ hf) (hat false),
    fun f hf => (eval_run_eq_of_none_eq_zero SI z (fuel₀ := 4 * bZ + 3)
      (by simp [show (run SI z (4 * bZ + 3)).eval = PMF.pure (some true) from hat true])
      hf).trans (hat true)⟩

private theorem eval_run_dummy_step {SubQ SubR : Type}
    (π : Protocol 2 HComInput HComOutput (DynNetQ ℕ HComNetQ SubQ) (HComNetR ⊕ SubR))
    (C : Finset (Fin 2)) (κ : ℕ)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ)) (RoutedNetR HComOutput (HComNetR ⊕ SubR)))
    (q : RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ)) (f : ℕ)
    (ts : SchedulerState _ _) (st : SystemState (ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ))
    (d) (cont : _ → ProbOracleComp _ Bool)
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = .env d)
    (hE : (ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ).env.handle d st.env =
      pure (.emit .advQuery q, some ⟨.inr q, cont⟩))
    (hAs : st.node .adv = .idle ()) (done : Option Bool)
    (hnext : ∀ (y : RoutedNetR HComOutput (HComNetR ⊕ SubR) × (π κ C).State),
      let SR := ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ
      let W := ucWiring 2 HComInput HComOutput (DynNetQ ℕ HComNetQ SubQ) (HComNetR ⊕ SubR)
        (RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ))
        (RoutedNetR HComOutput (HComNetR ⊕ SubR))
      let ts' := (((ts.stepEnv W (.emit .advQuery q)).stepNode W .adv
        (.emit PushAdvOut.netQuery q))
        |>.stepNode W .proto (.emit PushProtoOut.netReply y.1)).stepNode W .adv
          (.emit PushAdvOut.advReply y.1)
      let st' := (({ st with env := some ⟨.inr q, cont⟩ } : SystemState SR).updateNode .adv
        (.idle ())).updateNode .proto y.2
      (runFrom SR f ts' st').eval.map (fun x => x.1.output) = PMF.pure done) :
    (runFrom (ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ) (f + 4) ts st).eval.map
      (fun x => x.1.output) = PMF.pure done := by
  let SR := ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ
  let s1 : SystemState SR := { st with env := some ⟨.inr q, cont⟩ }
  let wA : UCAdvState 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ SubQ) (HComNetR ⊕ SubR)
      (RoutedNetR HComOutput (HComNetR ⊕ SubR)) Unit := .waiting fun r => pure (r, ())
  let s2 : SystemState SR := s1.updateNode .adv wA
  have hA1 : (SR.comp .adv).handle ⟨.advQuery, q⟩ (s1.node .adv) =
      pure (PushOutcome.emit PushAdvOut.netQuery q, wA) := by
    have : s1.node .adv = .idle () := hAs
    rw [this]
    rfl
  let p : ProbComp (RoutedNetR HComOutput (HComNetR ⊕ SubR) × (SR.comp .proto).State) :=
    Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr q)).run (s2.node .proto))
  have hP : (SR.comp .proto).handle ⟨PushProtoIn.netQuery, q⟩ (s2.node .proto) =
      (p >>= fun y => pure (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) := rfl
  rw [runFrom_succ_env_of_pure SR (f + 3) ho ht hE,
    runFrom_succ_node_of_pure SR (f + 2) (st := s1) (by simp [ho]) rfl (by simp [hh]) hA1,
    runFrom_succ_node SR (f + 1) (st := s2) (by simp [ho]) rfl (by simp [hh]),
    hP, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  have hA2 : (SR.comp .adv).handle ⟨PushAdvIn.netReply, y.1⟩
      ((s2.updateNode .proto y.2).node .adv) =
      pure (PushOutcome.emit PushAdvOut.advReply y.1, .idle ()) := by
    rw [SystemState.updateNode_node_ne _ (by decide : PushRole.adv ≠ .proto) _,
      show s2.node .adv = wA from SystemState.updateNode_node_self _ _ _]
    change ucAdvAction <$> UC.advance (pure (y.1, ())) = _
    rw [UC.advance_pure, map_pure]
    rfl
  rw [pure_bind, runFrom_succ_node_of_pure SR f (by simp [ho]) rfl (by simp [hh]) hA2,
    show (s2.updateNode .proto y.2).updateNode .adv (.idle ()) =
      (s1.updateNode .adv (.idle ())).updateNode .proto y.2 from
        congrArg (SystemState.mk _) (funext fun i => by cases i <;> rfl)]
  exact hnext y

private theorem eval_run_sendCommit_dummy {SubQ SubR : Type}
    (π : Protocol 2 HComInput HComOutput (DynNetQ ℕ HComNetQ SubQ) (HComNetR ⊕ SubR))
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let Z := hComSendCommitProbeEnv (SubQ := SubQ) (SubR := SubR) bZ
    let SR := ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ
    (∀ f, f < 4 * bZ + 5 → (run SR z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 5 ≤ f → (run SR z f).eval = PMF.pure (some true)) := by
  let Z := hComSendCommitProbeEnv (SubQ := SubQ) (SubR := SubR) bZ
  let SR := ucTypedPushSystem π (dummyAdversary 2 _ _) C Z κ
  let q0 : RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ) := .inr (.outer .startCommitterSetup)
  let q1 : RoutedNetQ 2 HComInput (DynNetQ ℕ HComNetQ SubQ) := .inr (.outer (.sendCommit 0))
  have hloop (done : Bool) (k : ℕ) : ∀ (ts : SchedulerState _ _) (st : SystemState SR) d,
      ts.output = none → ts.halted = ∅ → ts.token = .env d →
      SR.env.handle d st.env = ucEnvAction <$> UC.advance (repeatPushProbeEnv q1 k κ z) →
      st.node .adv = .idle () →
      (runFrom SR (4 * k + done.toNat) ts st).eval.map (fun x => x.1.output) =
        PMF.pure (if done then some true else none) := by
    induction k with
    | zero =>
      intro ts st d ho _ ht hE _
      cases done
      · simp [runFrom_zero, ho]
      · rw [Nat.mul_zero, Nat.zero_add, Bool.toNat_true, runFrom_succ_env_of_pure SR 0 ho ht hE,
          runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | succ k ih =>
      intro ts st d ho hh ht hE hAs
      rw [show 4 * (k + 1) + done.toNat = (4 * k + done.toNat) + 4 by ring]
      exact eval_run_dummy_step π C κ Z q1 (4 * k + done.toNat) ts st d _ ho hh ht hE hAs _
        fun _ => ih _ _ _ ho (by simp [hh]) rfl rfl
          ((SystemState.updateNode_node_ne _ (by decide : PushRole.adv ≠ .proto) _).trans
            (SystemState.updateNode_node_self _ _ _))
  have hat (done : Bool) : (run SR z (4 * bZ + done.toNat + 4)).eval =
      PMF.pure (if done then some true else none) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨⟨⟩, _, sP, _, rfl⟩
    exact eval_run_dummy_step π C κ Z q0 (4 * bZ + done.toNat) _ _ (.start z)
      (fun _ => repeatPushProbeEnv q1 bZ κ z) rfl rfl rfl rfl rfl (if done then some true else none)
      fun _ => hloop done bZ _ _ _ rfl (by simp [SchedulerState.initial]) rfl rfl
        ((SystemState.updateNode_node_ne _ (by decide : PushRole.adv ≠ .proto) _).trans
          (SystemState.updateNode_node_self _ _ _))
  exact ⟨fun f hf => eval_run_eq_pure_none_of_le SR z (Nat.le_of_lt_succ hf) (hat false),
    fun f hf => (eval_run_eq_of_none_eq_zero SR z (fuel₀ := 4 * bZ + 5)
      (by simp [show (run SR z (4 * bZ + 5)).eval = PMF.pure (some true) from hat true])
      hf).trans (hat true)⟩

/-- Exact `bZ`-query party-probe sharpness for `hComProtocol0Word cap` against `fHComWord 0 cap`
with `hComSim0Word cap`: the ideal threshold is `ucPullBridgeFuel bZ 0 = 2 * bZ + 1`, the real
threshold is `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`, and every `fuelR < ucPullBridgeFuel bZ 1` with
`fuelI ≥ ucPullBridgeFuel bZ 0` yields advantage `1` (pure scheduler timeout gap). -/
theorem hComWord_typedPush_party_fuel_sharpness (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (p : Fin 2 × HComInput) (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inl p) bZ
    let SR := ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 :=
  eval_run_party_sharpness (hComProtocol0Word cap) cap (hComSim0Word cap) C p bZ κ z
    fun _ => ⟨.inl none, _, rfl⟩

/-- Exact `bZ`-query party-probe sharpness for `hComBitOTWordProtocol cap` against `fHComWord 0 cap`
with `hComBitOTSimWord cap`: ideal threshold `ucPullBridgeFuel bZ 0`, real threshold
`ucPullBridgeFuel bZ 1`, and advantage `1` whenever `fuelR < ucPullBridgeFuel bZ 1` and
`fuelI ≥ ucPullBridgeFuel bZ 0`. -/
theorem hComBitOTWord_typedPush_party_fuel_sharpness (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (p : Fin 2 × HComInput) (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inl p) bZ
    let SR := ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 :=
  eval_run_party_sharpness (hComBitOTWordProtocol cap) cap (hComBitOTSimWord cap) C p bZ κ z
    fun ⟨tbl, sH⟩ => ⟨.inl none, (tbl, sH), rfl⟩

private theorem hComSim0Word_startCommitter (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) :
    ((hComSim0Word cap κ C).handle (.inr (.outer .startCommitterSetup))).run {} =
      pure (.inr (.inl .ack),
        { committerSetup := true,
          sub := SimOTTables.fillMsgs (4 * κ) (List.replicate (cap κ + κ) false) {} }) := by
  let s0 : HComSimWordState := {}
  let s1 : HComSimWordState :=
    { committerSetup := true,
      sub := SimOTTables.fillMsgs (4 * κ) (List.replicate (cap κ + κ) false) {} }
  have h : (s0.netStartCommitterSetup (cap κ) κ C) = (.ack, s1) := by
    simp [HComSimWordState.netStartCommitterSetup, h0, s0, s1]
  change (fun p => (Sum.inr (Sum.inl p.1), p.2)) <$>
    pure (s0.netStartCommitterSetup (cap κ) κ C) = pure (.inr (.inl .ack), s1)
  rw [h, map_pure]

private theorem hComSim0Word_sendCommit (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) :
    let sReady : HComSimWordState :=
      { committerSetup := true,
        sub := SimOTTables.fillMsgs (4 * κ) (List.replicate (cap κ + κ) false) {} }
    ∃ k, ((hComSim0Word cap κ C).handle (.inr (.outer (.sendCommit 0)))).run sReady =
        qIdeal (.inr (.queryCommit 0)) >>= k ∧
      k (.inr none) = pure (.inr (.inl (.commitBit none)), sReady) := by
  intro sReady
  refine ⟨fun r => (fun p => (Sum.inr (Sum.inl p.1), p.2)) <$>
      match r with
      | .inr (some (.committed _)) => do
        let d ← ProbOracleComp.sample unifBool
        pure (.commitBit (some d), { sReady with sentD := [(0, d)] })
      | _ => pure (.commitBit none, sReady), ?_, rfl⟩
  dsimp only [hComSim0Word, HComSimWordState.netHandle, HComSimWordState.netSendCommit, sReady]
  simp only [h0, ↓reduceIte]
  rfl

/-- Exact asymmetric fuel-timeout thresholds for `hComProtocol0Word cap` against `fHComWord 0 cap`
with `hComSim0Word cap` on `hComSendCommitProbeEnv bZ` whenever `0 ∉ C`: ideal threshold
`4 * bZ + 3` vs. real threshold `4 * bZ + 5 = ucPullBridgeFuel (bZ + 1) 1`, yielding advantage `1`
in both truncation directions (ideal-only completion for `4 * bZ + 3 ≤ fuelR < 4 * bZ + 5`,
`4 * bZ + 3 ≤ fuelI`; real-only completion for `fuelI < 4 * bZ + 3`, `4 * bZ + 5 ≤ fuelR`). -/
theorem hComWord_typedPush_sendCommit_fuel_sharpness (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (bZ κ : ℕ) (z : List Bool) :
    let Z := hComSendCommitProbeEnv bZ
    let SR := ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ
    (∀ f, f < 4 * bZ + 3 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 3 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < 4 * bZ + 5 → (run SR z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 5 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      (∀ fR fI, fR < 4 * bZ + 5 → 4 * bZ + 3 ≤ fI →
        Game.advantage (exec SR z fR).eval (exec SI z fI).eval = 1) ∧
      (∀ fR fI, 4 * bZ + 5 ≤ fR → fI < 4 * bZ + 3 →
        Game.advantage (exec SR z fR).eval (exec SI z fI).eval = 1) := by
  have hI := eval_run_sendCommit_loop cap (hComSim0Word cap) C κ z bZ
    ({ committerSetup := true,
       sub := SimOTTables.fillMsgs (4 * κ) (List.replicate (cap κ + κ) false) {} } :
      HComSimWordState)
    (fun sA hsA => by
      change sA ∈ (pure {} : ProbComp HComSimWordState).eval.support at hsA
      rw [ProbComp.eval_pure] at hsA
      have hs := (PMF.mem_support_pure_iff ({} : HComSimWordState) sA).mp hsA
      subst hs
      exact hComSim0Word_startCommitter cap h0 κ)
    (hComSim0Word_sendCommit cap h0 κ)
  have hR := eval_run_sendCommit_dummy (hComProtocol0Word cap) C κ z bZ
  exact ⟨hI.1, hI.2, hR.1, hR.2,
    fun fR fI hfR hfI => advantage_typedPushGame_of_eval_run_eq_pure (hR.1 fR hfR) (hI.2 fI hfI),
    fun fR fI hfR hfI => (Game.advantage_comm _ _).trans
      (advantage_typedPushGame_of_eval_run_eq_pure (hI.1 fI hfI) (hR.2 fR hfR))⟩

/-- Exact asymmetric fuel-timeout thresholds for `hComBitOTWordProtocol cap` against
`fHComWord 0 cap` with `hComBitOTSimWord cap` on `hComSendCommitProbeEnv bZ` whenever `0 ∉ C`:
ideal threshold `4 * bZ + 3` vs. real threshold `4 * bZ + 5 = ucPullBridgeFuel (bZ + 1) 1`,
yielding advantage `1` in both truncation directions. -/
theorem hComBitOTWord_typedPush_sendCommit_fuel_sharpness (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (bZ κ : ℕ) (z : List Bool) :
    let Z := hComSendCommitProbeEnv bZ
    let SR := ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C Z κ
    (∀ f, f < 4 * bZ + 3 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 3 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < 4 * bZ + 5 → (run SR z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 5 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      (∀ fR fI, fR < 4 * bZ + 5 → 4 * bZ + 3 ≤ fI →
        Game.advantage (exec SR z fR).eval (exec SI z fI).eval = 1) ∧
      (∀ fR fI, 4 * bZ + 5 ≤ fR → fI < 4 * bZ + 3 →
        Game.advantage (exec SR z fR).eval (exec SI z fI).eval = 1) := by
  obtain ⟨k, hkEq, hkNone⟩ := hComSim0Word_sendCommit cap h0 κ
  let sHReady : HComSimWordState :=
    { committerSetup := true,
      sub := SimOTTables.fillMsgs (4 * κ) (List.replicate (cap κ + κ) false) {} }
  have hI := eval_run_sendCommit_loop cap (hComBitOTSimWord cap) C κ z bZ ([], sHReady)
    (fun sA hsA => by
      change sA ∈ (pure ([], {}) : ProbComp _).eval.support at hsA
      rw [ProbComp.eval_pure] at hsA
      have hs := (PMF.mem_support_pure_iff _ sA).mp hsA
      subst hs
      exact (hComBitOTSimWord_handle_outer_eq cap κ C .startCommitterSetup [] {}).trans
        (by
          rw [hComSim0Word_startCommitter cap h0 κ, map_pure]
          rfl))
    ⟨fun r => (fun p => (outerReply p.1, ([], p.2))) <$> k r,
      (hComBitOTSimWord_handle_outer_eq cap κ C (.sendCommit 0) [] sHReady).trans
        (by
          rw [hkEq, map_bind]
          rfl),
      by
        dsimp only
        rw [hkNone]
        exact (map_pure _ _).trans rfl⟩
  have hR := eval_run_sendCommit_dummy (hComBitOTWordProtocol cap) C κ z bZ
  exact ⟨hI.1, hI.2, hR.1, hR.2,
    fun fR fI hfR hfI => advantage_typedPushGame_of_eval_run_eq_pure (hR.1 fR hfR) (hI.2 fI hfI),
    fun fR fI hfR hfI => (Game.advantage_comm _ _).trans
      (advantage_typedPushGame_of_eval_run_eq_pure (hI.1 fI hfI) (hR.2 fR hfR))⟩

/-- Refutation of any non-trivial (`ε κ r < 1`) `ucTypedPushGame` bound for `hComProtocol0Word cap`
vs. `fHComWord 0 cap` with `hComSim0Word cap` when `fuelR κ z < ucPullBridgeFuel bZ 1` and
`ucPullBridgeFuel bZ 0 ≤ fuelI κ z` on a class admitting `repeatPushProbeEnv (.inl p) bZ`. -/
theorem not_hComWord_typedPush_indistinguishableWithin_of_fuel_lt {Resource : Type*}
    (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bZ : ℕ} {r : Resource}
    {p : Fin 2 × HComInput} {z : List Bool}
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (hComProtocol0Word cap) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComSim0Word cap) fuelI) Within ε := by
  intro h
  have hh := h κ r _ hW
  have h1 := (hComWord_typedPush_party_fuel_sharpness cap C p bZ κ z).2.2 _ _ hfR hfI
  dsimp only [ucTypedPushGame, typedPushGame] at hh
  exact hε.not_ge (h1.symm.le.trans hh)

/-- Refutation of any non-trivial (`ε κ r < 1`) `ucTypedPushGame` bound for
`hComBitOTWordProtocol cap` vs. `fHComWord 0 cap` with `hComBitOTSimWord cap` when
`fuelR κ z < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI κ z` on a class admitting
`repeatPushProbeEnv (.inl p) bZ`. -/
theorem not_hComBitOTWord_typedPush_indistinguishableWithin_of_fuel_lt {Resource : Type*}
    (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bZ : ℕ} {r : Resource}
    {p : Fin 2 × HComInput} {z : List Bool}
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) fuelI) Within ε := by
  intro h
  have hh := h κ r _ hW
  have h1 := (hComBitOTWord_typedPush_party_fuel_sharpness cap C p bZ κ z).2.2 _ _ hfR hfI
  dsimp only [ucTypedPushGame, typedPushGame] at hh
  exact hε.not_ge (h1.symm.le.trans hh)

end Cslib.Crypto.Protocols.UC.TypedPush

end
