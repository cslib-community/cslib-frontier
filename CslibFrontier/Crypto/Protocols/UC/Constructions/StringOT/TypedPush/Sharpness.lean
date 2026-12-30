/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Exact Fuel-Timeout Sharpness for Typed-Push String OT

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) proving exact `bZ`-query scheduler-fuel lower bounds and
maximal advantage-`1` truncation separations for `stringOTProtocol` against `fotFixedLen` (with
both `stringOTSim` and computable `stringOTSimWord`) in `ucTypedPushSystem`, for every `bZ : ℕ`.

* **Real-side (and `C = {0, 1}` ideal-side) exactness:** repeating `.inr (.outer .deliverCipher)`
  `bZ` times takes `4` steps per query in the real run (`dummyAdversary`) and `2` steps per query
  in both ideal runs (`0` network hops from initial state), giving exact completion thresholds
  `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` (real) and `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` (ideal), and
  advantage `1` for every `fuelR < ucPullBridgeFuel bZ 1` and `fuelI ≥ ucPullBridgeFuel bZ 0`
  (including equal fuel `4 * bZ` for all `bZ ≥ 1`).
* **Ideal-side `ucPullBridgeFuel bZ 1` lower bound when `0 ∉ C ∨ 1 ∉ C`:** repeating
  `.inr (.sub 0 (.inr .query))` `bZ` times forces one `queryIdealStatus` hop per query in both
  `stringOTSim` and `stringOTSimWord`, giving exact completion threshold `ucPullBridgeFuel bZ 1`
  (matching `stringOTSimExtQueries 0 {1} = 1` when `C = {1}` and `len k = 0`) and advantage `1`
  against any real run with `fuelR ≥ ucPullBridgeFuel bZ 1` whenever
  `fuelI < ucPullBridgeFuel bZ 1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.stringOTProbeEnv`: `bZ`-query probe environment repeating one
  routed adversary query and deciding `true`.

## Main results

* `stringOTProbeEnv_isQueryBounded`: `bZ` total-call (and external-query) bound on
  `stringOTProbeEnv`.
* `stringOT_typedPush_real_fuel_sharpness`: exact `ucPullBridgeFuel bZ 1` real and
  `ucPullBridgeFuel bZ 0` ideal thresholds on the `deliverCipher` probe for all `C` and `bZ`.
* `stringOT_typedPush_ideal_fuel_sharpness`: exact `ucPullBridgeFuel bZ 1` ideal threshold on the
  `sub 0 .query` probe for all `C` with `0 ∉ C ∨ 1 ∉ C` and all `bZ`.

## Scope and model boundary

Applies strictly to embedded pull-model wrappers in `ucTypedPushSystem` (not native `PushComponent`
or `EnvComponent` participants, and not ITM UC [Canetti2020]). For `C ∈ {∅, {0}}` and
`(C = {1}, len k > 0)`, the `2`/`3`/`4`-query simulator branches require prior state setup and fire
at most once per run, so from the initial state `ucPullBridgeFuel bZ 1` is proved sharp on the
`sub 0 .query` probe while the higher `stringOTSimExtQueries` thresholds remain sufficient upper
bounds rather than tight from `{}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

private abbrev OTRoutedQ : Type := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ
private abbrev OTRoutedR : Type := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR
private abbrev ProbeEnvSig : PortSig :=
  ucEnvSig 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR
private abbrev ProbeNodeSig (NQ NR : Type) : PushRole → PortSig :=
  ucNodeSig 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR OTRoutedQ OTRoutedR
private abbrev ProbeSched (NQ NR : Type) : Type :=
  SchedulerState ProbeEnvSig (ProbeNodeSig NQ NR)
private abbrev ProbeEnvCont : Type :=
  Option (UCEnvCont 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTRoutedQ OTRoutedR)

/-- `bZ`-query probe environment issuing routed adversary query `q` exactly `bZ` times and then
deciding `true` (`0` private draws). -/
@[expose] def stringOTProbeEnv
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ) :
    ℕ → Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => do
    let _ ← ProbOracleComp.query (.inr q)
    stringOTProbeEnv q k κ z

/-- `stringOTProbeEnv q bZ` makes at most `bZ` total calls (and `bZ` external queries). -/
theorem stringOTProbeEnv_isQueryBounded
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ) (bZ κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (stringOTProbeEnv q bZ κ z) bZ := by
  induction bZ with
  | zero => exact .pure true 0
  | succ k ih => exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by omega)

private def ProbeRound {NQ NR : Type}
    (π : UC.Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR OTRoutedQ OTRoutedR)
    (C : Finset (Fin 2)) (q : OTRoutedQ) (r : OTRoutedR) (bZ κ stepC : ℕ)
    (sA : (A κ C).State) (sP : (π κ C).State) : Prop :=
  ∀ (ts : ProbeSched NQ NR) (sE : ProbeEnvCont),
    ts.output = none → ts.halted = ∅ → ts.token = .node .adv ⟨.advQuery, q⟩ →
    ∃ ts' : ProbeSched NQ NR, ts'.output = none ∧ ts'.halted = ∅ ∧
      ts'.token = .env (.deliver ⟨.advReply, r⟩) ∧
      runFrom (ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ) stepC ts
        ⟨sE, fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩ =
        pure (ts', ⟨sE, fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩)

private theorem eval_run_probe_exact {NQ NR : Type}
    (π : UC.Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR OTRoutedQ OTRoutedR)
    (C : Finset (Fin 2)) (q : OTRoutedQ) (r : OTRoutedR) (bZ κ stepC : ℕ) (z : List Bool)
    (sA : (A κ C).State) (sP : (π κ C).State)
    (hAi : (A κ C).init = pure sA) (hPi : (π κ C).init = pure sP)
    (hround : ProbeRound π A C q r bZ κ stepC sA sP) :
    let S := ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ
    (∀ fuel < bZ * (stepC + 1) + 1, (run S z fuel).eval none = 1) ∧
      (run S z (bZ * (stepC + 1) + 1)).eval = PMF.pure (some true) := by
  intro S
  let mk (sE : ProbeEnvCont) : SystemState S :=
    ⟨sE, fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩
  have hloop : ∀ (k : ℕ) (ts : ProbeSched NQ NR) (d : EnvDelivery ProbeEnvSig) (sE : ProbeEnvCont),
      ts.output = none → ts.halted = ∅ → ts.token = .env d →
      S.env.handle d sE = ucEnvAction <$> UC.advance (stringOTProbeEnv q k κ z) →
      ((fun x => x.1.output) <$> runFrom S (k * (stepC + 1)) ts (mk sE) = pure none) ∧
        ((fun x => x.1.output) <$> runFrom S (k * (stepC + 1) + 1) ts (mk sE) =
          pure (some true)) := by
    intro k
    induction k with
    | zero =>
      intro ts d sE ho _ ht hd
      refine ⟨by simp [runFrom_zero, ho], ?_⟩
      rw [Nat.zero_mul, Nat.zero_add, runFrom_succ_env_of_pure S 0 ho ht hd, runFrom_zero]
      rfl
    | succ k ih =>
      intro ts d sE ho hh ht hd
      let sE' : ProbeEnvCont := some ⟨.inr q, fun _ => stringOTProbeEnv q k κ z⟩
      have hd' : S.env.handle d sE = pure (.emit .advQuery q, sE') := hd
      let ts1 := ts.stepEnv S.wiring (.emit .advQuery q)
      obtain ⟨ts2, ho2, hh2, ht2, hr⟩ := hround ts1 sE' ho (by simp [ts1, hh]) rfl
      have hstep (m : ℕ) : runFrom S (stepC + m + 1) ts (mk sE) = runFrom S m ts2 (mk sE') := by
        rw [runFrom_succ_env_of_pure S (stepC + m) ho ht hd', runFrom_add]
        change (runFrom S stepC ts1 (mk sE') >>= fun x => runFrom S m x.1 x.2) = _
        rw [hr, pure_bind]
      obtain ⟨ih0, ih1⟩ := ih ts2 (.deliver ⟨.advReply, r⟩) sE' ho2 hh2 ht2 rfl
      exact ⟨by rwa [show (k + 1) * (stepC + 1) = stepC + k * (stepC + 1) + 1 by ring, hstep],
        by rwa [show (k + 1) * (stepC + 1) + 1 = stepC + (k * (stepC + 1) + 1) + 1 by ring, hstep]⟩
  have hinit : (initSystem S).eval = PMF.pure (mk none) := by
    rw [eval_init_ucTypedPushSystem, hAi, hPi, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
  obtain ⟨h0, h1⟩ := hloop bZ (SchedulerState.initial z) (.start z) none rfl rfl rfl rfl
  have hr0 : (run S z (bZ * (stepC + 1))).eval = PMF.pure none := by
    rw [eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map, h0, ProbComp.eval_pure]
  refine ⟨fun fuel hf => le_antisymm (PMF.coe_le_one _ _) ?_, by
    rw [eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map, h1, ProbComp.eval_pure]⟩
  simpa [hr0] using eval_run_none_antitone S z (Nat.lt_succ_iff.mp hf)

private theorem probe_round_zero_hop {NQ NR : Type}
    (π : UC.Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR OTRoutedQ OTRoutedR)
    (C : Finset (Fin 2)) (q : OTRoutedQ) (r : OTRoutedR) (bZ κ : ℕ)
    (sA : (A κ C).State) (sP : (π κ C).State)
    (hadv : ((ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ).comp .adv).handle
      ⟨.advQuery, q⟩ (.idle sA) = pure (.emit .advReply r, .idle sA)) :
    ProbeRound π A C q r bZ κ 1 sA sP := by
  intro ts sE ho hh ht
  let S := ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ
  refine ⟨ts.stepNode S.wiring .adv (.emit .advReply r), ho, by simp [hh], rfl, ?_⟩
  rw [runFrom_succ_node_of_pure S 0 ho ht (by simp [hh]) hadv, runFrom_zero]
  refine congrArg pure (Prod.ext rfl ?_)
  exact congrArg (SystemState.mk (S := S) sE) (funext fun i : PushRole => by cases i <;> rfl)

private theorem probe_round_one_hop {NQ NR : Type}
    (π : UC.Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) NQ NR OTRoutedQ OTRoutedR)
    (C : Finset (Fin 2)) (q : OTRoutedQ) (r : OTRoutedR)
    (nq : RoutedNetQ 2 (OTInput (List Bool)) NQ) (nr : RoutedNetR (OTOutput (List Bool)) NR)
    (bZ κ : ℕ) (sA : (A κ C).State) (sP : (π κ C).State)
    (cont : RoutedNetR (OTOutput (List Bool)) NR →
      ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) NQ)
        (RoutedNetR (OTOutput (List Bool)) NR)) (OTRoutedR × (A κ C).State))
    (ha1 : ((ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ).comp .adv).handle
      ⟨.advQuery, q⟩ (.idle sA) = pure (.emit .netQuery nq, .waiting cont))
    (hp : ((ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ).comp .proto).handle
      ⟨.netQuery, nq⟩ sP = pure (.emit .netReply nr, sP))
    (ha2 : ((ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ).comp .adv).handle
      ⟨.netReply, nr⟩ (.waiting cont) = pure (.emit .advReply r, .idle sA)) :
    ProbeRound π A C q r bZ κ 3 sA sP := by
  intro ts sE ho hh ht
  let S := ucTypedPushSystem π A C (stringOTProbeEnv q bZ) κ
  let mk (a : (S.comp .adv).State) (p : (S.comp .proto).State) : SystemState S :=
    ⟨sE, fun i => PushRole.casesOn i a p⟩
  have huA a a' p : (mk a p).updateNode .adv a' = mk a' p :=
    congrArg (SystemState.mk (S := S) sE) (funext fun i : PushRole => by cases i <;> rfl)
  have huP a p p' : (mk a p).updateNode .proto p' = mk a p' :=
    congrArg (SystemState.mk (S := S) sE) (funext fun i : PushRole => by cases i <;> rfl)
  let a0 : (S.comp .adv).State := .idle sA
  let a1 : (S.comp .adv).State := .waiting cont
  let p0 : (S.comp .proto).State := sP
  have ha1' : (S.comp .adv).handle ⟨.advQuery, q⟩ a0 = pure (.emit .netQuery nq, a1) := ha1
  have hp' : (S.comp .proto).handle ⟨.netQuery, nq⟩ p0 = pure (.emit .netReply nr, p0) := hp
  have ha2' : (S.comp .adv).handle ⟨.netReply, nr⟩ a1 = pure (.emit .advReply r, a0) := ha2
  let ts1 := ts.stepNode S.wiring .adv (.emit .netQuery nq)
  let ts2 := ts1.stepNode S.wiring .proto (.emit .netReply nr)
  refine ⟨ts2.stepNode S.wiring .adv (.emit .advReply r), ho, by simp [ts2, ts1, hh], rfl, ?_⟩
  change runFrom S 3 ts (mk a0 p0) = pure (_, mk a0 p0)
  rw [runFrom_succ_node_of_pure S 2 ho ht (by simp [hh]) ha1', huA,
    runFrom_succ_node_of_pure S 1 (show ts1.output = none from ho) rfl (by simp [ts1, hh]) hp', huP,
    runFrom_succ_node_of_pure S 0 (show ts2.output = none from ho) rfl (by simp [ts2, ts1, hh])
      ha2', huA, runFrom_zero]

private theorem advantage_eq_one_of_timeout {e₁ e₂ : PortSig}
    {n₁ n₂ : PushRole → PortSig} {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂}
    {z : List Bool} {f₁ f₂ f₂₀ : ℕ}
    (h1 : (run S₁ z f₁).eval none = 1) (h2 : (run S₂ z f₂₀).eval = PMF.pure (some true))
    (hf : f₂₀ ≤ f₂) :
    Game.advantage (exec S₁ z f₁).eval (exec S₂ z f₂).eval = 1 := by
  have hsupp := (PMF.apply_eq_one_iff _ none).mp h1
  have h1p : (run S₁ z f₁).eval = PMF.pure none := PMF.ext fun x => by
    cases x with
    | none => simpa using h1
    | some b =>
      rw [PMF.pure_apply, ite_eq_right (by simp)]
      exact (PMF.apply_eq_zero_iff _ _).mpr (by simp [hsupp])
  have h2p : (run S₂ z f₂).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero S₂ z (by simp [h2]) hf).trans h2
  rw [eval_exec, eval_exec, h1p, h2p, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

private theorem probe_fuel_one (bZ : ℕ) : bZ * (3 + 1) + 1 = ucPullBridgeFuel bZ 1 := by
  dsimp only [ucPullBridgeFuel]
  ring

private theorem eval_run_ideal_subQuery_exact (len : ℕ → ℕ) (C : Finset (Fin 2))
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply OTRoutedQ OTRoutedR)
    (bZ κ : ℕ) (z : List Bool) (sA : (S κ C).State) (hSi : (S κ C).init = pure sA)
    (hSh : ((S κ C).handle (.inr (.sub 0 (.inr .query)))).run sA =
      queryIdealStatus >>= fun st =>
        pure (.inr (.inr (.inr (.status
          { ({} : OTState Bool).status with
            senderReady := if (0 : Fin 2) ∉ C then st.senderReady else false
            receiverReady := if (1 : Fin 2) ∉ C then st.receiverReady else false }))), sA)) :
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol S C
      (stringOTProbeEnv (.inr (.sub 0 (.inr .query))) bZ) κ
    (∀ fuel < ucPullBridgeFuel bZ 1, (run SI z fuel).eval none = 1) ∧
      (run SI z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) := by
  let st0 : OTStatus := ⟨false, false, false, false⟩
  let r0 : OTRoutedR := .inr (.inr (.inr (.status st0)))
  let cont : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply →
      ProbOracleComp IdealNetSpec (OTRoutedR × (S κ C).State) := fun rr =>
    (match rr with | .inr (.status st) => pure st | _ => pure st0) >>= fun st =>
      pure (.inr (.inr (.inr (.status
        { ({} : OTState Bool).status with
          senderReady := if (0 : Fin 2) ∉ C then st.senderReady else false
          receiverReady := if (1 : Fin 2) ∉ C then st.receiverReady else false }))), sA)
  have h := eval_run_probe_exact (fotFixedLen len).toProtocol S C
    (.inr (.sub 0 (.inr .query))) r0 bZ κ 3 z sA { msgLen := len κ } hSi rfl
    (probe_round_one_hop (fotFixedLen len).toProtocol S C _ _ (.inr .query) (.inr (.status st0))
      bZ κ sA { msgLen := len κ } cont
      (by
        dsimp only [ucTypedPushSystem, execSystem, ucAdvComp]
        rw [hSh]
        simp only [queryIdealStatus, bind_assoc]
        rfl)
      rfl
      (by
        simp only [ucTypedPushSystem, execSystem, ucAdvComp, cont, st0, pure_bind, ite_self]
        rfl))
  rwa [probe_fuel_one] at h

/-- Exact `bZ`-query real-side (and `C = {0, 1}` ideal-side) fuel-timeout sharpness: on
`stringOTProbeEnv (.inr (.outer .deliverCipher)) bZ`, for every `len`, `C`, `bZ`, `κ`, and `z`, the
real run with `dummyAdversary` times out with probability `1` below `ucPullBridgeFuel bZ 1` and
returns `some true` at `ucPullBridgeFuel bZ 1`, while both `stringOTSim` and `stringOTSimWord`
answer with zero network hops (timing out below `ucPullBridgeFuel bZ 0` and returning `some true`
at `ucPullBridgeFuel bZ 0`). Hence every `fuelR < ucPullBridgeFuel bZ 1` and
`fuelI ≥ ucPullBridgeFuel bZ 0` (including equal fuel `4 * bZ` for all `bZ ≥ 1`) gives maximal
advantage `1`, even when `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_typedPush_real_fuel_sharpness (len : ℕ → ℕ) (C : Finset (Fin 2))
    (bZ κ : ℕ) (z : List Bool) :
    let Z := stringOTProbeEnv (.inr (.outer .deliverCipher)) bZ
    let SR := ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ
    let SIw := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ
    (∀ fuel < ucPullBridgeFuel bZ 1, (run SR z fuel).eval none = 1) ∧
      (run SR z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) ∧
      (∀ fuel < ucPullBridgeFuel bZ 0, (run SI z fuel).eval none = 1) ∧
      (run SI z (ucPullBridgeFuel bZ 0)).eval = PMF.pure (some true) ∧
      (∀ fuel < ucPullBridgeFuel bZ 0, (run SIw z fuel).eval none = 1) ∧
      (run SIw z (ucPullBridgeFuel bZ 0)).eval = PMF.pure (some true) ∧
      (∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 ∧
          Game.advantage (exec SR z fuelR).eval (exec SIw z fuelI).eval = 1) := by
  intro Z SR SI SIw
  have hf0 : bZ * (1 + 1) + 1 = ucPullBridgeFuel bZ 0 := by
    dsimp only [ucPullBridgeFuel]
    ring
  have hR := eval_run_probe_exact (stringOTProtocol len) (dummyAdversary 2 _ _) C
    (.inr (.outer .deliverCipher)) (.inr (.inl .ack)) bZ κ 3 z PUnit.unit ({}, fun _ => none)
    rfl rfl (probe_round_one_hop (stringOTProtocol len) (dummyAdversary 2 _ _) C
      (.inr (.outer .deliverCipher)) (.inr (.inl .ack))
      (.inr (.outer .deliverCipher)) (.inr (.inl .ack))
      bZ κ PUnit.unit ({}, fun _ => none) (fun rr => pure (rr, PUnit.unit)) rfl
      (by
        by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
          simp only [ucTypedPushSystem, execSystem, ucProtoComp, corruptRouter_handle_inr_inr,
            stringOTProtocol, composeDyn, Machine.comp, dynHybridWrap, hybridWrapWith,
            stringOTHybrid, StateT.run, DynNetQ.split, h0, h1, not_true_eq_false,
            not_false_eq_true, decide_true, decide_false] <;> rfl) rfl)
  have hI := eval_run_probe_exact (fotFixedLen len).toProtocol (stringOTSim len) C
    (.inr (.outer .deliverCipher)) (.inr (.inl .ack)) bZ κ 1 z {} { msgLen := len κ } rfl rfl
    (probe_round_zero_hop (fotFixedLen len).toProtocol (stringOTSim len) C
      (.inr (.outer .deliverCipher)) (.inr (.inl .ack)) bZ κ {} { msgLen := len κ } (by
      simp only [ucTypedPushSystem, execSystem, ucAdvComp, stringOTSim, simDeliverCipher,
        StateT.run]
      split_ifs <;> rfl))
  have hIw := eval_run_probe_exact (fotFixedLen len).toProtocol (stringOTSimWord len) C
    (.inr (.outer .deliverCipher)) (.inr (.inl .ack)) bZ κ 1 z {} { msgLen := len κ } rfl rfl
    (probe_round_zero_hop (fotFixedLen len).toProtocol (stringOTSimWord len) C
      (.inr (.outer .deliverCipher)) (.inr (.inl .ack)) bZ κ {} { msgLen := len κ } (by
      simp only [ucTypedPushSystem, execSystem, ucAdvComp, stringOTSimWord, simHandleWord,
        simDeliverCipherWord, StateT.run, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl))
  rw [probe_fuel_one] at hR
  rw [hf0] at hI hIw
  exact ⟨hR.1, hR.2, hI.1, hI.2, hIw.1, hIw.2, fun fR fI hfR hfI =>
    ⟨advantage_eq_one_of_timeout (hR.1 fR hfR) hI.2 hfI,
     advantage_eq_one_of_timeout (hR.1 fR hfR) hIw.2 hfI⟩⟩

/-- Exact `bZ`-query ideal-side `ucPullBridgeFuel bZ 1` lower bound whenever at least one party is
honest (`0 ∉ C ∨ 1 ∉ C`): on `stringOTProbeEnv (.inr (.sub 0 (.inr .query))) bZ`, both
`stringOTSim` and `stringOTSimWord` issue one `queryIdealStatus` hop per query, timing out with
probability `1` below `ucPullBridgeFuel bZ 1` and returning `some true` at `ucPullBridgeFuel bZ 1`
(matching `stringOTSimExtQueries 0 {1} = 1` when `C = {1}` and `len κ = 0`), yielding advantage `1`
against any real run with `fuelR ≥ ucPullBridgeFuel bZ 1`. -/
theorem stringOT_typedPush_ideal_fuel_sharpness (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C) (bZ κ : ℕ) (z : List Bool) :
    let Z := stringOTProbeEnv (.inr (.sub 0 (.inr .query))) bZ
    let SR := ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ
    let SIw := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ
    (∀ fuel < ucPullBridgeFuel bZ 1, (run SI z fuel).eval none = 1) ∧
      (run SI z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) ∧
      (∀ fuel < ucPullBridgeFuel bZ 1, (run SIw z fuel).eval none = 1) ∧
      (run SIw z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) ∧
      (∀ fuelR fuelI, ucPullBridgeFuel bZ 1 ≤ fuelR → fuelI < ucPullBridgeFuel bZ 1 →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 ∧
          Game.advantage (exec SR z fuelR).eval (exec SIw z fuelI).eval = 1) := by
  intro Z SR SI SIw
  have hcond : (decide (0 < stringOTCount len κ) &&
      (decide ((0 : Fin 2) ∉ C) || decide ((1 : Fin 2) ∉ C))) = true := by
    simp [stringOTCount_pos len κ, hC]
  have hI := eval_run_ideal_subQuery_exact len C (stringOTSim len) bZ κ z {} rfl (by
    simp only [stringOTSim, StateT.run, hcond, ↓reduceIte]
    rfl)
  have hIw := eval_run_ideal_subQuery_exact len C (stringOTSimWord len) bZ κ z {} rfl (by
    simp only [stringOTSimWord, simHandleWord, StateT.run, hcond, ↓reduceIte]
    rfl)
  have hprobe : ∀ k (s : (corruptRouter C (stringOTProtocol len κ C)).State),
      (Machine.closeEval ((corruptRouter C (stringOTProtocol len κ C)).runFrom
        (stringOTProbeEnv (.inr (.sub 0 (.inr .query))) k κ z) s)).map Prod.fst =
        PMF.pure true := by
    intro k
    induction k with
    | zero =>
      intro s
      simp [stringOTProbeEnv, Machine.closeEval_pure]
    | succ k ih =>
      intro s
      simp only [stringOTProbeEnv, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind, ih,
        PMF.bind_const]
  have hR : (run SR z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) := by
    have hZ := machineWithinCalls_imp_queries (D := fun k => Z k z)
      (stringOTProbeEnv_isQueryBounded _ bZ κ z)
    dsimp only [SR]
    rw [eval_run_ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z hZ
        (Machine.isExtQueryBounded_id _) (le_refl (ucPullBridgeFuel bZ 1)),
      exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    simp only [Z, hprobe, PMF.bind_const, PMF.pure_map]
  exact ⟨hI.1, hI.2, hIw.1, hIw.2, fun fR fI hfR hfI =>
    ⟨(Game.advantage_comm _ _).trans (advantage_eq_one_of_timeout (hI.1 fI hfI) hR hfR),
     (Game.advantage_comm _ _).trans (advantage_eq_one_of_timeout (hIw.1 fI hfI) hR hfR)⟩⟩

end Cslib.Crypto.Protocols.UC.TypedPush

end
