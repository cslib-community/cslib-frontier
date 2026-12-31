/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.Budgets
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Option.Compare

/-!
# Fuel Sharpness for `adaptiveHybridSim` and `CorruptSync` Necessity in `UC.TypedPush`

Original library results (no cited theorem) establishing two sharp boundary phenomena for
per-party write-once distributed composition in `adaptiveTypedPushSystem`
(`UC.TypedPush.Adaptive.PullBridge`):

1. **Exact fuel thresholds, timeout separation, and `+1` external-query sharpness for
   `UC.adaptiveHybridSim`:** On a 1-party write-once composed protocol (both `.erasing` and
   `.nonErasing`) with a 1-query `.corrupt 0` probe (`C₀ = ∅`) and `S_D = adaptiveDummyAdversary`,
   `UC.adaptiveHybridSim .adaptive (fun _ => ∅) S_D` fails `IsExtQueryBounded 1` (proving `tD + 1`
   is sharp at `tD = 1`), the real dummy run has exact fuel threshold
   `4 < 5 = ucPullBridgeFuel 1 1`, and the ideal `adaptiveHybridSim` run has exact threshold
   `6 < 7 = ucPullBridgeFuel 1 2`, yielding timeout-induced `Game.advantage = 1` at shared fuels
   `5` and `6` (and `0` once `5 ≤ fuel₁`, `7 ≤ fuel₂`).
2. **`CorruptSync` necessity separation:** On a 1-party write-once composed protocol (both
   `.erasing` and `.nonErasing`), a `1`-query non-`CorruptSync` simulator produces exact
   `Game.advantage = 1` between the composed `adaptiveHybridSim` run and the absorbed-hybrid
   subroutine run in `adaptiveTypedPushSystem` at all sufficient fuels (`13 ≤ fuel₁`, `9 ≤ fuel₂`).

## Model and scope

Wrapper-only pull-bridge embedding (`adaptiveTypedPushSystem`) in this library's fixed-`n`-party,
single-session, snapshot adaptive-corruption, single-token push runtime (not arbitrary native
`PushComponent` adversaries/environments and not Canetti's ITM UC model ([Canetti2020])). Scheduler
timeout separations at insufficient fuel reflect scheduler step truncation, not protocol attacks.

## Main results

* `eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_corruptProbe_threshold`: exact `4 < 5` vs.
  `6 < 7` fuel thresholds, timeout-induced `Game.advantage = 1`, and `+1` external-query sharpness
  (`¬ IsExtQueryBounded 1`) for `UC.adaptiveHybridSim`.
* `adaptiveTypedPush_compose_toWriteOnce_corruptSync_necessity`: exact `Game.advantage = 1`
  breakdown of hybrid-simulator regrouping in `adaptiveTypedPushSystem` without `CorruptSync`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 3.1.2, and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section FuelAndCorruptSync

private theorem eval_run_threshold_of_prefix {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} (S : TypedSystem eSig nSig) (z : List Bool)
    {st₀ : SystemState S} {k : ℕ} {b : Bool} (hinit : (initSystem S).eval = PMF.pure st₀)
    (hpre : ∀ f, ∃ ts st d e', ts.output = none ∧ ts.token = .env d ∧
      S.env.handle d st.env = pure (.decide b, e') ∧
      runFrom S (f + k) (SchedulerState.initial z) st₀ = runFrom S f ts st) :
    (∀ fuel ≤ k, (run S z fuel).eval = PMF.pure none) ∧
      (∀ fuel, k + 1 ≤ fuel → (run S z fuel).eval = PMF.pure (some b)) := by
  have hk : (run S z k).eval = PMF.pure none := by
    obtain ⟨ts, st, _, _, ho, _, _, hr⟩ := hpre 0
    rw [eval_run, hinit, PMF.pure_bind, ← Nat.zero_add k, hr, runFrom_zero,
      ProbComp.eval_pure, PMF.pure_map, ho]
  have hk1 : (run S z (k + 1)).eval = PMF.pure (some b) := by
    obtain ⟨ts, st, _, _, ho, ht, he, hr⟩ := hpre 1
    rw [eval_run, hinit, PMF.pure_bind, Nat.add_comm k 1, hr,
      runFrom_succ_env_of_pure S 0 ho ht he, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  exact ⟨fun fuel hf => PMF.ext_of_apply_some fun c => le_antisymm
      ((eval_run_some_mono S z hf c).trans (by simp [hk])) (by simp),
    fun fuel hf => (eval_run_eq_of_none_eq_zero S z (by simp [hk1]) hf).trans hk1⟩

private abbrev unitProto1 : UC.DistributedProtocol 1 Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (some (), s)
    onNet := fun _ _ s => pure ((), s) }

private abbrev unitHybrid1 : UC.DistributedHybridProtocol 1 Unit Unit Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (none, s)
    onNet := fun _ _ s => pure ((), s) }

private abbrev U1Q := Unit ⊕ UC.RoutedNetQ 1 Unit Unit
private abbrev U1R := Unit ⊕ UC.RoutedNetR Unit Unit
private abbrev U1View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit Unit)
  (UC.DistributedWriteOnceView Unit Unit Unit)
private abbrev U1NetQ := UC.AdaptiveNetQ 1 Unit U1Q
private abbrev U1NetR := UC.AdaptiveNetR Unit U1R U1View

private def corruptProbeEnv1 : UC.AdaptiveEnvironment 1 Unit Unit U1NetQ U1NetR := fun _ _ =>
  ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit U1NetQ U1NetR)
    (.inr (.corrupt 0)) >>= fun r =>
      pure (match r with | .corrupt (some _) => true | _ => false)

private def corruptSubPartyEnv1 : UC.AdaptiveEnvironment 1 Unit Unit U1NetQ U1NetR := fun _ _ =>
  ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit U1NetQ U1NetR)
    (.inr (.corrupt 0)) >>= fun _ =>
      ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit U1NetQ U1NetR)
        (.inr (.net (.inr (.inl (0, ()))))) >>= fun r =>
          pure (match r with | .net (.inr (.inl (some ()))) => true | _ => false)

private def badNoSyncSim1 (mem : UC.PartyMemory) :
    UC.AdaptiveAdversary 1 Unit Unit Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit)
      (UC.AdaptiveNetQ 1 Unit Unit)
      (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit)) where
  initial _ := ∅
  machine _ :=
    { State := Unit, init := pure ()
      handle := fun q _ => match q with
        | .party i x => ProbOracleComp.query (.party i x) >>= fun r => pure (r, ())
        | .net () => pure (.net (), ())
        | .corrupt _ =>
            let v : UC.DistributedWriteOnceView Unit Unit Unit :=
              ⟨(), if mem = .nonErasing then some ⟨(), []⟩ else none,
                if mem = .nonErasing then some [] else none⟩
            pure (.corrupt (some ⟨v, none⟩), ()) }

private theorem unitComp1_init_pure (mem : UC.PartyMemory) (κ : ℕ) :
    ∃ rs₀ : UC.AdaptiveRouterState
      ((UC.composeAdaptive (unitHybrid1.toWriteOnceAdaptiveHybrid mem)
        (unitProto1.toWriteOnceAdaptive mem)).machine κ).State U1View 1,
      (UC.adaptiveRouter .adaptive
        (UC.composeAdaptive (unitHybrid1.toWriteOnceAdaptiveHybrid mem)
          (unitProto1.toWriteOnceAdaptive mem)) κ ∅).init = pure rs₀ ∧
      rs₀.corrupted = ∅ ∧ rs₀.inner.sub.corrupted = ∅ := by
  let P := UC.composeAdaptive (unitHybrid1.toWriteOnceAdaptiveHybrid mem)
    (unitProto1.toWriteOnceAdaptive mem)
  let s₀ : UC.DistWriteOnceState 1 Unit Unit Unit Unit :=
    ⟨⟨fun _ => ⟨(), ⟨(), []⟩⟩, ()⟩, fun _ => []⟩
  let h₀ : (P.machine κ).State :=
    ⟨⟨s₀, ∅, fun j => [(unitHybrid1.toWriteOnceAdaptiveHybrid mem).view κ j s₀]⟩,
     ⟨s₀, ∅, fun j => [(unitProto1.toWriteOnceAdaptive mem).view κ j s₀]⟩⟩
  refine ⟨⟨h₀, ∅, fun j => [P.view κ j h₀]⟩, ?_, rfl, rfl⟩
  simp only [P, h₀, s₀, UC.adaptiveRouter, UC.composeAdaptive,
    UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
    UC.DistributedProtocol.toWriteOnceAdaptive, UC.AdaptiveHybridProtocol.withWriteOnce,
    UC.AdaptiveProtocol.withWriteOnce, UC.DistributedHybridProtocol.toMachine,
    UC.DistributedProtocol.toMachine, UC.DistributedHybridProtocol.withInitRecord,
    UC.DistributedProtocol.withInitRecord, unitHybrid1, unitProto1, UC.recordInitCoins,
    UC.recordCoins, ProbOracleComp.sample_pure, UC.recordCoinsFrom_pure,
    UC.Machine.closeProgram_pure, OracleComp.pi_pure, UC.AdaptiveProtocol.applyInitialCorruptions,
    List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil,
    Finset.notMem_empty, ↓reduceIte, map_pure, pure_bind]

private theorem unitProto1_init_pure (mem : UC.PartyMemory) (κ : ℕ) :
    ∃ rs₀ : UC.AdaptiveRouterState ((unitProto1.toWriteOnceAdaptive mem).machine κ).State
      (UC.DistributedWriteOnceView Unit Unit Unit) 1,
      (UC.adaptiveRouter .adaptive (unitProto1.toWriteOnceAdaptive mem) κ ∅).init = pure rs₀ ∧
      rs₀.corrupted = ∅ := by
  let φ := unitProto1.toWriteOnceAdaptive mem
  let s₀ : UC.DistWriteOnceState 1 Unit Unit Unit Unit :=
    ⟨⟨fun _ => ⟨(), ⟨(), []⟩⟩, ()⟩, fun _ => []⟩
  refine ⟨⟨s₀, ∅, fun j => [φ.view κ j s₀]⟩, ?_, rfl⟩
  simp only [φ, s₀, UC.adaptiveRouter, UC.DistributedProtocol.toWriteOnceAdaptive,
    UC.AdaptiveProtocol.withWriteOnce, UC.DistributedProtocol.toMachine,
    UC.DistributedProtocol.withInitRecord, unitProto1, UC.recordInitCoins, UC.recordCoins,
    ProbOracleComp.sample_pure, UC.recordCoinsFrom_pure, UC.Machine.closeProgram_pure,
    OracleComp.pi_pure, UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ,
    List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil, Finset.notMem_empty,
    ↓reduceIte, map_pure, pure_bind]

private theorem eval_run_corruptProbe1_real (mem : UC.PartyMemory) (κ : ℕ) (z : List Bool) :
    let P := UC.composeAdaptive (unitHybrid1.toWriteOnceAdaptiveHybrid mem)
      (unitProto1.toWriteOnceAdaptive mem)
    let D := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := U1View)
      (fun _ => ∅) U1Q U1R
    let sysR := adaptiveTypedPushSystem .adaptive P D corruptProbeEnv1 κ
    (∀ fuel ≤ 4, (run sysR z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 5 ≤ fuel → (run sysR z fuel).eval = PMF.pure (some true)) := by
  intro P D sysR
  obtain ⟨rs₀, hrs₀, hcor₀, _⟩ := unitComp1_init_pure mem κ
  let stR₀ : SystemState sysR :=
    SystemState.mk none fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) rs₀
  have hinitR : (initSystem sysR).eval = PMF.pure stR₀ := by
    rw [eval_init_adaptiveTypedPushSystem]
    have hP : (UC.adaptiveRouter .adaptive P κ (D.initial κ)).init = pure rs₀ := hrs₀
    rw [hP]
    simp only [D, UC.adaptiveDummyAdversary, UC.Machine.id, ProbComp.eval_pure, PMF.pure_bind]
    exact PMF.pure_map _ _
  let rs₁ : UC.AdaptiveRouterState (P.machine κ).State U1View 1 :=
    ⟨P.onCorrupt κ 0 rs₀.inner, insert 0 rs₀.corrupted, rs₀.trace⟩
  have hpR : (sysR.comp .proto).handle ⟨.netQuery, .corrupt 0⟩ rs₀ =
      pure (.emit .netReply (.corrupt (some (P.corruptionReport κ 0 rs₁))), rs₁) := by
    simp [sysR, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
      UC.adaptiveRouter, StateT.run, hcor₀, rs₁]
  refine eval_run_threshold_of_prefix sysR z (k := 4) hinitR fun f => ?_
  have hr := runFrom_succ_env_of_pure sysR (f + 3) (ts := SchedulerState.initial z)
    (st := stR₀) rfl rfl rfl
  rw [runFrom_succ_node_of_pure sysR (f + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure sysR (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) hpR,
    runFrom_succ_node_of_pure sysR f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl] at hr
  exact ⟨_, _, _, none, rfl, rfl, rfl, hr⟩

private theorem eval_run_corruptProbe1_ideal (mem : UC.PartyMemory) (κ : ℕ) (z : List Bool) :
    let P := UC.composeAdaptive (unitHybrid1.toWriteOnceAdaptiveHybrid mem)
      (unitProto1.toWriteOnceAdaptive mem)
    let S_D := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit)
      (View := UC.DistributedWriteOnceView Unit Unit Unit) (fun _ => ∅) Unit Unit
    let H := UC.adaptiveHybridSim (In := Unit) (Out := Unit) (NetQ := Unit) (NetR := Unit)
      (Viewρ := UC.DistributedWriteOnceView Unit Unit Unit) .adaptive (fun _ => ∅) S_D
    let sysI := adaptiveTypedPushSystem .adaptive P H corruptProbeEnv1 κ
    (∀ fuel ≤ 6, (run sysI z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (run sysI z fuel).eval = PMF.pure (some true)) := by
  intro P S_D H sysI
  obtain ⟨rs₀, hrs₀, hcor₀, _⟩ := unitComp1_init_pure mem κ
  let stI₀ : SystemState sysI :=
    SystemState.mk none fun i => PushRole.casesOn i (AdaptiveAdvState.idle (PUnit.unit, ∅)) rs₀
  have hinitI : (initSystem sysI).eval = PMF.pure stI₀ := by
    rw [eval_init_adaptiveTypedPushSystem]
    have hP : (UC.adaptiveRouter .adaptive P κ (H.initial κ)).init = pure rs₀ := hrs₀
    rw [hP]
    simp only [H, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_D,
      UC.adaptiveDummyAdversary, UC.Machine.id, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact PMF.pure_map _ _
  let rs₁ : UC.AdaptiveRouterState (P.machine κ).State U1View 1 :=
    ⟨P.onCorrupt κ 0 rs₀.inner, insert 0 rs₀.corrupted, rs₀.trace⟩
  let rep₁ := P.corruptionReport κ 0 rs₁
  have hpI1 : (sysI.comp .proto).handle ⟨.netQuery, .corrupt 0⟩ rs₀ =
      pure (.emit .netReply (.corrupt (some rep₁)), rs₁) := by
    simp [sysI, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
      UC.adaptiveRouter, StateT.run, hcor₀, rs₁, rep₁]
  have hpI2 : (sysI.comp .proto).handle ⟨.netQuery, .corrupt 0⟩ rs₁ =
      pure (.emit .netReply (.corrupt (some rep₁)), rs₁) := by
    simp [sysI, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
      UC.adaptiveRouter, StateT.run, rs₁, rep₁]
  refine eval_run_threshold_of_prefix sysI z (k := 6) hinitI fun f => ?_
  have ha1 : (sysI.comp .adv).handle ⟨.advQuery, .corrupt 0⟩ (.idle (PUnit.unit, ∅)) =
      pure (.emit .netQuery (.corrupt 0), .waiting fun r =>
        ProbOracleComp.query (.corrupt 0) >>= fun outerRep =>
          pure (.corrupt (UC.combineSimCorruptRep (UC.toSubCorruptReply r) outerRep),
            (PUnit.unit, {0}))) := by
    change adaptiveAdvAction <$> UC.advance _ = _
    have hh : (((H.machine κ).handle (.corrupt 0)).run (PUnit.unit, ∅)) =
        ProbOracleComp.query (.corrupt 0) >>= fun r =>
          ProbOracleComp.query (.corrupt 0) >>= fun outerRep =>
            pure (.corrupt (UC.combineSimCorruptRep (UC.toSubCorruptReply r) outerRep),
              (PUnit.unit, {0})) := by
      dsimp only [H, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_D,
        UC.adaptiveDummyAdversary, UC.Machine.id, StateT.run, StateT.lift]
      rw [UC.liftSimSubNet_bind, UC.liftSimSubNet_query_corrupt, ite_eq_left
        (Finset.mem_insert_self 0 ∅)]
      simp only [UC.liftSimSubNet_pure, bind_map_left, bind_assoc, pure_bind]
      rfl
    rw [hh]; rfl
  have hr := runFrom_succ_env_of_pure sysI (f + 5) (ts := SchedulerState.initial z)
    (st := stI₀) rfl rfl rfl
  rw [runFrom_succ_node_of_pure sysI (f + 4) (i := .adv) rfl rfl (Finset.notMem_empty _) ha1,
    runFrom_succ_node_of_pure sysI (f + 3) (i := .proto) rfl rfl (Finset.notMem_empty _) hpI1,
    runFrom_succ_node_of_pure sysI (f + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure sysI (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) hpI2,
    runFrom_succ_node_of_pure sysI f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl] at hr
  exact ⟨_, _, _, none, rfl, rfl, rfl, hr⟩

/-- **Exact fuel thresholds (`4 < 5` vs. `6 < 7`), timeout separation, and `+1` query-budget
sharpness for `UC.adaptiveHybridSim`:** there exist a 1-party write-once distributed hybrid and
subroutine (for both `.erasing` and `.nonErasing`) and a 1-query probe environment (`C₀ = ∅`) such
that, with `S_D = adaptiveDummyAdversary`:
- `UC.adaptiveHybridSim .adaptive (fun _ => ∅) S_D` fails `IsExtQueryBounded 1` (proving `tD + 1`
  is sharp at `tD = 1`);
- the real dummy run has exact threshold `4 < 5 = ucPullBridgeFuel 1 1`;
- the ideal `adaptiveHybridSim` run has exact threshold `6 < 7 = ucPullBridgeFuel 1 2`;
- shared fuels `5` and `6` (and any `fuel₁ ≤ 4, 7 ≤ fuel₂` or `5 ≤ fuel₁, fuel₂ ≤ 6`) yield
  timeout-induced `Game.advantage = 1`, while `5 ≤ fuel₁, 7 ≤ fuel₂` gives `Game.advantage = 0`. -/
theorem eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_corruptProbe_threshold
    (mem : UC.PartyMemory) :
    ∃ (ρ : UC.DistributedHybridProtocol 1 Unit Unit Unit Unit Unit Unit)
      (Q : UC.DistributedProtocol 1 Unit Unit Unit Unit)
      (Z : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit))
        (UC.AdaptiveNetR Unit (Unit ⊕ UC.RoutedNetR Unit Unit)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit ρ.PartyState)
            (UC.DistributedWriteOnceView Unit Unit Q.PartyState)))),
      let P := UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) (Q.toWriteOnceAdaptive mem)
      let D := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit)
        (View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit ρ.PartyState)
          (UC.DistributedWriteOnceView Unit Unit Q.PartyState))
        (fun _ => ∅) (Unit ⊕ UC.RoutedNetQ 1 Unit Unit) (Unit ⊕ UC.RoutedNetR Unit Unit)
      let S_D := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit)
        (View := UC.DistributedWriteOnceView Unit Unit Q.PartyState) (fun _ => ∅) Unit Unit
      let H := UC.adaptiveHybridSim (In := Unit) (Out := Unit) (NetQ := Unit) (NetR := Unit)
        (Viewρ := UC.DistributedWriteOnceView Unit Unit ρ.PartyState) .adaptive (fun _ => ∅) S_D
      ∀ κ z,
        let sysR := adaptiveTypedPushSystem .adaptive P D Z κ
        let sysI := adaptiveTypedPushSystem .adaptive P H Z κ
        ¬ (H.machine κ).IsExtQueryBounded 1 ∧
        (∀ fuel ≤ 4, (run sysR z fuel).eval = PMF.pure none) ∧
        (∀ fuel, 5 ≤ fuel → (run sysR z fuel).eval = PMF.pure (some true)) ∧
        (∀ fuel ≤ 6, (run sysI z fuel).eval = PMF.pure none) ∧
        (∀ fuel, 7 ≤ fuel → (run sysI z fuel).eval = PMF.pure (some true)) ∧
        (∀ fuel₁ fuel₂, fuel₁ ≤ 4 → 7 ≤ fuel₂ →
          Game.advantage (exec sysR z fuel₁).eval (exec sysI z fuel₂).eval = 1) ∧
        (∀ fuel₁ fuel₂, 5 ≤ fuel₁ → fuel₂ ≤ 6 →
          Game.advantage (exec sysR z fuel₁).eval (exec sysI z fuel₂).eval = 1) ∧
        (∀ fuel₁ fuel₂, 5 ≤ fuel₁ → 7 ≤ fuel₂ →
          Game.advantage (exec sysR z fuel₁).eval (exec sysI z fuel₂).eval = 0) := by
  refine ⟨unitHybrid1, unitProto1, corruptProbeEnv1, fun κ z => ?_⟩
  let S_D : UC.AdaptiveAdversary 1 Unit Unit Unit Unit
      (UC.DistributedWriteOnceView Unit Unit Unit)
      (UC.AdaptiveNetQ 1 Unit Unit)
      (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit)) :=
    UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit
  let H := UC.adaptiveHybridSim (In := Unit) (Out := Unit) (NetQ := Unit) (NetR := Unit)
    (Viewρ := UC.DistributedWriteOnceView Unit Unit Unit) .adaptive (fun _ => ∅) S_D
  have hnot1 : ¬ (H.machine κ).IsExtQueryBounded 1 := by
    intro hb
    have hq := hb (.corrupt 0) (PUnit.unit, ∅)
    dsimp only [H, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_D,
      UC.adaptiveDummyAdversary, UC.Machine.id, StateT.run, StateT.lift] at hq
    rw [UC.liftSimSubNet_bind, UC.liftSimSubNet_query_corrupt, ite_eq_left
      (Finset.mem_insert_self 0 ∅)] at hq
    simp only [UC.liftSimSubNet_pure, bind_map_left, bind_assoc, pure_bind] at hq
    obtain ⟨_, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    have h0 := hk (.corrupt none)
    simp only [Sum.elim_inr, Nat.sub_self] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)
  obtain ⟨hRlo, hRhi⟩ := eval_run_corruptProbe1_real mem κ z
  obtain ⟨hIlo, hIhi⟩ := eval_run_corruptProbe1_ideal mem κ z
  refine ⟨hnot1, hRlo, hRhi, hIlo, hIhi, fun f₁ f₂ h₁ h₂ => ?_, fun f₁ f₂ h₁ h₂ => ?_,
    fun f₁ f₂ h₁ h₂ => ?_⟩
  · rw [eval_exec, eval_exec, hRlo f₁ h₁, hIhi f₂ h₂, PMF.pure_map, PMF.pure_map]
    simp only [Option.getD_none, Option.getD_some]
    rw [Game.advantage_comm, Game.advantage_pure_true_left]
    simp [Game.failProbability]
  · rw [eval_exec, eval_exec, hRhi f₁ h₁, hIlo f₂ h₂, PMF.pure_map, PMF.pure_map]
    simp only [Option.getD_none, Option.getD_some]
    rw [Game.advantage_pure_true_left]
    simp [Game.failProbability]
  · rw [eval_exec, eval_exec, hRhi f₁ h₁, hIhi f₂ h₂, PMF.pure_map]
    exact Game.advantage_self _

private theorem eval_corruptSubParty1_real (mem : UC.PartyMemory) (κ : ℕ) (z : List Bool) :
    let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
    let φWO := unitProto1.toWriteOnceAdaptive mem
    (UC.adaptiveExec .adaptive (UC.composeAdaptive ρWO φWO)
      (UC.adaptiveHybridSim .adaptive (fun _ => ∅) (badNoSyncSim1 mem))
      corruptSubPartyEnv1 κ z).eval = PMF.pure true := by
  let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
  let φWO := unitProto1.toWriteOnceAdaptive mem
  let S_bad := badNoSyncSim1 mem
  obtain ⟨rs₀, hrs₀, hcor₀, hsub₀⟩ := unitComp1_init_pure mem κ
  let M := UC.adaptiveExecMachine .adaptive (UC.composeAdaptive ρWO φWO)
    (UC.adaptiveHybridSim .adaptive (fun _ => ∅) S_bad) κ
  have hinit : M.init = pure (((), ∅), rs₀) := by
    have hP : (UC.adaptiveRouter .adaptive (UC.composeAdaptive ρWO φWO) κ ∅).init = pure rs₀ := hrs₀
    dsimp only [M, UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
      UC.Machine.liftRight, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_bad, badNoSyncSim1]
    rw [hP]; rfl
  let rs₁ : UC.AdaptiveRouterState ((UC.composeAdaptive ρWO φWO).machine κ).State U1View 1 :=
    ⟨(UC.composeAdaptive ρWO φWO).onCorrupt κ 0 rs₀.inner, insert 0 rs₀.corrupted, rs₀.trace⟩
  have h1 : ∃ rep, (M.handle (.inr (.corrupt 0))).run (((), ∅), rs₀) =
      pure (rep, (((), {0}), rs₁)) :=
    ⟨_, by simp [M, rs₁, UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
      UC.Machine.liftRight, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_bad, badNoSyncSim1,
      UC.liftSimSubNet_pure, UC.adaptiveRouter, StateT.run, hcor₀]; rfl⟩
  obtain ⟨rep, h1⟩ := h1
  have hsub₁ : (0 : Fin 1) ∈ rs₁.inner.sub.corrupted := by
    simp [rs₁, UC.composeAdaptive, hsub₀]
  have hR : ∃ rs₂, ((UC.adaptiveRouter .adaptive (UC.composeAdaptive ρWO φWO) κ ∅).handle
      (.inr (.net (.inr (.inl (0, ())))))).run rs₁ = pure (.net (.inr (.inl (some ()))), rs₂) :=
    ⟨_, by simp [φWO, UC.adaptiveRouter, UC.composeAdaptive,
      UC.DistributedProtocol.toWriteOnceAdaptive, UC.AdaptiveProtocol.withWriteOnce,
      UC.DistributedProtocol.toMachine, UC.DistributedProtocol.withInitRecord, unitProto1,
      UC.recordCoins, UC.recordCoinsFrom_pure, ProbOracleComp.sample_pure, StateT.run, hsub₁]; rfl⟩
  obtain ⟨rs₂, hR⟩ := hR
  have h2 : (M.handle (.inr (.net (.inr (.inl (0, ())))))).run (((), {0}), rs₁) =
      pure (.net (.inr (.inl (some ()))), (((), {0}), rs₂)) := by
    uc_norm [M, UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
      UC.Machine.liftRight, UC.adaptiveHybridSim, UC.adaptiveHybridSimMachine, S_bad, badNoSyncSim1,
      UC.routedToAdaptiveNetQ, UC.liftSimSubNet_bind, UC.liftSimSubNet_query_party,
      UC.liftSimSubNet_pure, UC.toSubPartyReply, UC.AdaptiveNetR.toRoutedNetR, StateT.run,
      Equiv.prodAssoc_apply]
    exact (congrArg (· >>= _) hR).trans (pure_bind _ _)
  change (M.run (corruptSubPartyEnv1 κ z)).eval = _
  rw [UC.Machine.eval_run_eq_bind_closeEval]
  have hinitE : M.init.eval = PMF.pure (((), ∅), rs₀) :=
    (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)
  rw [hinitE]
  refine (PMF.pure_bind (((), ∅), rs₀) _).trans ?_
  have hrb1 := UC.Machine.runFrom_bind M (ProbOracleComp.query (.inr (.corrupt 0)))
    (fun _ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit U1NetQ U1NetR)
      (.inr (.net (.inr (.inl (0, ()))))) >>= fun r =>
        pure (match r with | .net (.inr (.inl (some ()))) => true | _ => false)) (((), ∅), rs₀)
  have hrq1 := UC.Machine.runFrom_query M (.inr (.corrupt 0)) (((), ∅), rs₀)
  have hrb2 := UC.Machine.runFrom_bind M (ProbOracleComp.query (.inr (.net (.inr (.inl (0, ()))))))
    (fun r => pure (match r with | .net (.inr (.inl (some ()))) => true | _ => false))
    (((), {0}), rs₁)
  have hrq2 := UC.Machine.runFrom_query M (.inr (.net (.inr (.inl (0, ()))))) (((), {0}), rs₁)
  have hrun : M.runFrom (corruptSubPartyEnv1 κ z) (((), ∅), rs₀) = pure (true, (((), {0}), rs₂)) :=
    hrb1.trans ((congrArg (· >>= _) (hrq1.trans h1)).trans ((pure_bind _ _).trans
      (hrb2.trans ((congrArg (· >>= _) (hrq2.trans h2)).trans ((pure_bind _ _).trans rfl)))))
  refine (congrArg (fun p => (UC.Machine.closeEval p).map Prod.fst) hrun).trans ?_
  exact (congrArg (PMF.map Prod.fst) (UC.Machine.closeEval_pure _)).trans (PMF.pure_map _ _)

private theorem absorb_corruptSubPartyEnv1 (mem : UC.PartyMemory) (κ : ℕ) (z : List Bool) :
    let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
    let spec := UC.adaptiveExecSpec 1 Unit Unit (UC.AdaptiveNetQ 1 Unit Unit)
      (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit))
    UC.absorbAdaptiveHybrid .adaptive (fun _ => ∅) ρWO corruptSubPartyEnv1 κ z =
      ProbOracleComp.query (spec := spec) (.inr (.corrupt 0)) >>= fun _ =>
        ProbOracleComp.query (spec := spec) (.inr (.party 0 ())) >>= fun r =>
          pure (match UC.AdaptiveNetR.toRoutedNetR r with
            | .inl (some ()) => true | _ => false) := by
  let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
  let M_abs := UC.absorbAdaptiveMachine (NQ := Unit) (NR := Unit)
    (View₁ := UC.DistributedWriteOnceView Unit Unit Unit) .adaptive ∅ ρWO κ
  let sA₀ : M_abs.State :=
    ⟨⟨⟨fun _ => ⟨(), ⟨(), []⟩⟩, ()⟩, fun _ => []⟩, ∅, fun j => [ρWO.view κ j
      ⟨⟨fun _ => ⟨(), ⟨(), []⟩⟩, ()⟩, fun _ => []⟩]⟩
  have hAinit : M_abs.init = pure sA₀ := by
    simp only [M_abs, sA₀, UC.absorbAdaptiveMachine, UC.hybridRouterInit, ρWO,
      UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      UC.AdaptiveHybridProtocol.withWriteOnce, UC.DistributedHybridProtocol.toMachine,
      UC.DistributedHybridProtocol.withInitRecord, unitHybrid1, UC.recordInitCoins,
      UC.recordCoins, ProbOracleComp.sample_pure, UC.recordCoinsFrom_pure,
      UC.Machine.closeProgram_pure, OracleComp.pi_pure,
      UC.AdaptiveHybridProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
      List.map_nil, List.foldl_cons, List.foldl_nil, Finset.notMem_empty, ↓reduceIte, map_pure,
      pure_bind]
  dsimp only [UC.absorbAdaptiveHybrid, UC.Machine.link]
  rw [show (UC.absorbAdaptiveMachine .adaptive ∅ ρWO κ).init = pure sA₀ from hAinit]
  change Prod.fst <$> M_abs.runFrom (corruptSubPartyEnv1 κ z) sA₀ = _
  have hr1 := UC.Machine.runFrom_bind M_abs (ProbOracleComp.query (.inr (.corrupt 0)))
    (fun _ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit U1NetQ U1NetR)
      (.inr (.net (.inr (.inl (0, ()))))) >>= fun r =>
        pure (match r with | .net (.inr (.inl (some ()))) => true | _ => false)) sA₀
  have hq1 := UC.Machine.runFrom_query M_abs (.inr (.corrupt 0)) sA₀
  refine (congrArg (Prod.fst <$> ·) (hr1.trans (congrArg (· >>= _) hq1))).trans ?_
  simp only [M_abs, sA₀, UC.absorbAdaptiveMachine, UC.corruptHybridState, StateT.run,
    Finset.notMem_empty, ↓reduceIte, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun _ => ?_
  let sA₁ : M_abs.State :=
    ⟨(unitHybrid1.toWriteOnceAdaptiveHybrid mem).onCorrupt κ 0 sA₀.inner, insert 0 ∅, sA₀.trace⟩
  have hr2 := UC.Machine.runFrom_bind M_abs
    (ProbOracleComp.query (.inr (.net (.inr (.inl (0, ()))))))
    (fun r => pure (match r with | .net (.inr (.inl (some ()))) => true | _ => false)) sA₁
  have hq2 := UC.Machine.runFrom_query M_abs (.inr (.net (.inr (.inl (0, ()))))) sA₁
  have hq2' : (M_abs.handle (.inr (.net (.inr (.inl (0, ())))))).run sA₁ =
      (fun r => (.net (.inr (UC.AdaptiveNetR.toRoutedNetR r)), sA₁)) <$>
        ProbOracleComp.query
          (spec := UC.adaptiveExecSpec 1 Unit Unit (UC.AdaptiveNetQ 1 Unit Unit)
            (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit)))
          (.inr (.party 0 ())) := by
    simp only [M_abs, UC.absorbAdaptiveMachine]
    rfl
  refine (congrArg (Prod.fst <$> ·) (hr2.trans (congrArg (· >>= _) (hq2.trans hq2')))).trans ?_
  rw [bind_map_left, map_bind]
  refine bind_congr fun r => ?_
  rw [UC.Machine.runFrom_pure, map_pure]
  rcases UC.AdaptiveNetR.toRoutedNetR r with (_ | ⟨⟩) | _ <;> rfl

private theorem eval_corruptSubParty1_ideal (mem : UC.PartyMemory) (κ : ℕ) (z : List Bool) :
    let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
    let φWO := unitProto1.toWriteOnceAdaptive mem
    (UC.adaptiveExec .adaptive φWO (badNoSyncSim1 mem)
      (UC.absorbAdaptiveHybrid .adaptive (fun _ => ∅) ρWO corruptSubPartyEnv1) κ z).eval =
      PMF.pure false := by
  let ρWO := unitHybrid1.toWriteOnceAdaptiveHybrid mem
  let φWO := unitProto1.toWriteOnceAdaptive mem
  let S_bad := badNoSyncSim1 mem
  obtain ⟨rs₀, hrs₀, hcor₀⟩ := unitProto1_init_pure mem κ
  let M := UC.adaptiveExecMachine .adaptive φWO S_bad κ
  have hinit : M.init = pure ((), rs₀) := by
    have hP : (UC.adaptiveRouter .adaptive φWO κ ∅).init = pure rs₀ := hrs₀
    dsimp only [M, UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
      UC.Machine.liftRight, S_bad, badNoSyncSim1]
    rw [hP]; rfl
  have h1 : (M.handle (.inr (.corrupt 0))).run ((), rs₀) =
      pure (.corrupt (some ⟨⟨(), if mem = .nonErasing then some ⟨(), []⟩ else none,
        if mem = .nonErasing then some [] else none⟩, none⟩), ((), rs₀)) := rfl
  have h2 : (M.handle (.inr (.party 0 ()))).run ((), rs₀) = pure (.party none, ((), rs₀)) := by
    simp [M, UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
      UC.Machine.liftRight, S_bad, badNoSyncSim1, UC.adaptiveRouter, StateT.run, hcor₀]
    rfl
  change (M.run (UC.absorbAdaptiveHybrid .adaptive (fun _ => ∅) ρWO corruptSubPartyEnv1 κ z)).eval =
    _
  rw [absorb_corruptSubPartyEnv1 mem κ z, UC.Machine.eval_run_eq_bind_closeEval]
  have hinitE : M.init.eval = PMF.pure ((), rs₀) :=
    (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)
  rw [hinitE]
  refine (PMF.pure_bind ((), rs₀) _).trans ?_
  have hrb1 := UC.Machine.runFrom_bind M (ProbOracleComp.query (.inr (.corrupt 0)))
    (fun _ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 1 Unit Unit
      (UC.AdaptiveNetQ 1 Unit Unit)
      (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit))) (.inr (.party 0 ()))
      >>= fun r => pure (match UC.AdaptiveNetR.toRoutedNetR r with
        | .inl (some ()) => true | _ => false)) ((), rs₀)
  have hrq1 := UC.Machine.runFrom_query M (.inr (.corrupt 0)) ((), rs₀)
  have hrb2 := UC.Machine.runFrom_bind M (ProbOracleComp.query (.inr (.party 0 ())))
    (fun r => pure (match UC.AdaptiveNetR.toRoutedNetR r with
      | .inl (some ()) => true | _ => false)) ((), rs₀)
  have hrq2 := UC.Machine.runFrom_query M (.inr (.party 0 ())) ((), rs₀)
  have hrun : M.runFrom (ProbOracleComp.query (.inr (.corrupt 0)) >>= fun _ =>
      ProbOracleComp.query (.inr (.party 0 ())) >>= fun r =>
        pure (match UC.AdaptiveNetR.toRoutedNetR r with | .inl (some ()) => true | _ => false))
      ((), rs₀) = pure (false, ((), rs₀)) :=
    hrb1.trans ((congrArg (· >>= _) (hrq1.trans h1)).trans ((pure_bind _ _).trans
      (hrb2.trans ((congrArg (· >>= _) (hrq2.trans h2)).trans ((pure_bind _ _).trans rfl)))))
  refine (congrArg (fun p => (UC.Machine.closeEval p).map Prod.fst) hrun).trans ?_
  exact (congrArg (PMF.map Prod.fst) (UC.Machine.closeEval_pure _)).trans (PMF.pure_map _ _)

/-- **`CorruptSync` necessity separation in `adaptiveTypedPushSystem`:** there exist a 1-party
write-once distributed hybrid and subroutine (for both `.erasing` and `.nonErasing`), a `1`-query
simulator `S_bad`, and a 2-query environment `Z` such that `S_bad` fails
`CorruptSync .adaptive (fun _ => ∅)` and the composed `adaptiveHybridSim` run disagrees with the
absorbed-hybrid subroutine run in `adaptiveTypedPushSystem` with exact `Game.advantage = 1` at all
sufficient fuels (`13 ≤ fuel₁`, `9 ≤ fuel₂`). -/
theorem adaptiveTypedPush_compose_toWriteOnce_corruptSync_necessity (mem : UC.PartyMemory) :
    ∃ (ρ : UC.DistributedHybridProtocol 1 Unit Unit Unit Unit Unit Unit)
      (φ : UC.DistributedProtocol 1 Unit Unit Unit Unit)
      (S_bad : UC.AdaptiveAdversary 1 Unit Unit Unit Unit
        (UC.DistributedWriteOnceView Unit Unit φ.PartyState)
        (UC.AdaptiveNetQ 1 Unit Unit)
        (UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit φ.PartyState)))
      (Z : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit))
        (UC.AdaptiveNetR Unit (Unit ⊕ UC.RoutedNetR Unit Unit)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit ρ.PartyState)
            (UC.DistributedWriteOnceView Unit Unit φ.PartyState)))),
      let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
      let φWO := φ.toWriteOnceAdaptive mem
      ¬ S_bad.CorruptSync .adaptive (fun _ => ∅) φWO ∧
      ∀ κ z fuel₁ fuel₂, 13 ≤ fuel₁ → 9 ≤ fuel₂ →
        Game.advantage
          (exec (adaptiveTypedPushSystem .adaptive (UC.composeAdaptive ρWO φWO)
            (UC.adaptiveHybridSim .adaptive (fun _ => ∅) S_bad) Z κ) z fuel₁).eval
          (exec (adaptiveTypedPushSystem .adaptive φWO S_bad
            (UC.absorbAdaptiveHybrid .adaptive (fun _ => ∅) ρWO Z) κ) z fuel₂).eval = 1 := by
  refine ⟨unitHybrid1, unitProto1, badNoSyncSim1 mem, corruptSubPartyEnv1, ?_,
    fun κ z f₁ f₂ hf₁ hf₂ => ?_⟩
  · intro ⟨_, h⟩
    let φWO := unitProto1.toWriteOnceAdaptive mem
    obtain ⟨s₀, _⟩ := (φWO.machine 0).init.eval.support_nonempty
    let rs : UC.AdaptiveRouterState (φWO.machine 0).State
        (UC.DistributedWriteOnceView Unit Unit Unit) 1 := ⟨s₀, ∅, fun _ => []⟩
    let rep₀ : UC.AdaptiveNetR Unit Unit (UC.DistributedWriteOnceView Unit Unit Unit) :=
      .corrupt (some ⟨⟨(), if mem = .nonErasing then some ⟨(), []⟩ else none,
        if mem = .nonErasing then some [] else none⟩, none⟩)
    have hmem := h 0 (.corrupt 0) () rs Finset.Subset.rfl ((rep₀, ()), rs) (by
        have hr : (UC.adaptiveRouter .adaptive φWO 0 ∅).runFrom
            (UC.liftAdaptiveNet ((((badNoSyncSim1 mem).machine 0).handle
              (.corrupt 0)).run ())) rs = pure ((rep₀, ()), rs) := rfl
        rw [hr]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
    have h0 : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) := by
      have h' : (∅ : Finset (Fin 1)) = insert 0 ∅ := by simpa [rs] using hmem
      exact h' ▸ Finset.mem_insert_self (0 : Fin 1) ∅
    exact Finset.notMem_empty 0 h0
  · have hZ : ProbOracleComp.IsQueryBounded (corruptSubPartyEnv1 κ z) 2 :=
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    have hSbad : ((badNoSyncSim1 mem).machine κ).IsExtQueryBounded 1 := fun q _ => by
      cases q with
      | party _ _ => exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
      | net _ | corrupt _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    have hH := isExtQueryBounded_adaptiveHybridSim (In := Unit) (Out := Unit) (NetQ := Unit)
      (NetR := Unit) (Viewρ := UC.DistributedWriteOnceView Unit Unit Unit) .adaptive (fun _ => ∅)
      hSbad
    have hZabs : ProbOracleComp.IsQueryBounded
        (UC.absorbAdaptiveHybrid .adaptive (fun _ => ∅)
          (unitHybrid1.toWriteOnceAdaptiveHybrid mem) corruptSubPartyEnv1 κ z) 2 := by
      have hρB : unitHybrid1.IsBoundedAt κ (fun _ => 0) 0 0 0 :=
        ⟨fun _ => .pure _ 0, .pure _ 0, fun _ _ _ _ => .pure _ 0, fun _ _ => .pure _ 0⟩
      have hZtot : OracleComp.IsQueryBounded (corruptSubPartyEnv1 κ z) 2 :=
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
      have h0 := UC.absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at .adaptive (fun _ => ∅) mem
        hρB hZtot
      exact (h0.mono (by simp [UC.DistributedHybridProtocol.distAbsorbBound])).of_le fun q => by
        cases q <;> simp
    rw [eval_exec_adaptiveTypedPushSystem .adaptive _ _ corruptSubPartyEnv1 κ z hZ hH
        (by simpa [ucPullBridgeFuel] using hf₁),
      eval_exec_adaptiveTypedPushSystem .adaptive _ (badNoSyncSim1 mem) _ κ z hZabs hSbad
        (by simpa [ucPullBridgeFuel] using hf₂),
      eval_corruptSubParty1_real mem κ z, eval_corruptSubParty1_ideal mem κ z,
      Game.advantage_pure_true_left]
    simp [Game.failProbability]

end FuelAndCorruptSync

end Cslib.Crypto.Protocols.UC.TypedPush
