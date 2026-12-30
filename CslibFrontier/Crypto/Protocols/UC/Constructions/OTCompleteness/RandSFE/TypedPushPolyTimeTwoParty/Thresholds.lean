/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeTwoParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Fuel-Timeout Separations and Two-Party Honest Threshold in `UC.TypedPush`

Proves asymmetric initial-state fuel-timeout separations between `randSFE2ProtocolOfBitOT`,
`randSFE2ProtocolOfHCom2`, `randSFE2ProtocolOfHComAnd`, and `fsfeRandPolyTime`, plus a two-party
shared-tape honest completion witness on `fsfeRandPolyTime`. Original infrastructure for `#1212`
and `#5285` (no hardness assumptions; timeout separations reflect fuel exhaustion, not attacks):

* Full corruption (`repeatPushProbeEnv`): ideal `2 * bZ + 1` vs. real `4 * bZ + 1` for all `bZ`.
* Partial corruption (`pushProbeEnv` on `randSFE2OuterQ .abort`): real `4`/`5` vs. ideal `6`/`7`.
* Honest witness (`randSFE2IdealHonestEnv`, `wIn = wRand = wOut = 1`, `Cset = ∅`): `16` vs. `17`
  (below `ucPullBridgeFuel 6 1 = 25`; end-to-end runs through `hComMulSimWord` /
  `dynStringOTWordSim` are outside this module).

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFE2IdealHonestEnv`: 6-query two-party honest environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_univ_probe_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_univ_probe_threshold`:
  full-corruption asymmetric fuel thresholds.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_abort_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_abort_threshold`:
  partial-corruption `.abort` asymmetric fuel thresholds.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_fsfeRandPolyTime_honest_threshold`:
  two-party shared-tape honest completion and exact fuel threshold `16` vs. `17`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability

/-! ### Full-corruption and partial-corruption separation helpers -/

private theorem runFrom_univ_probe_loop {NQ NR : Type}
    (φ : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
      (SFEBackdoorReply 2)) (S : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR) (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR))
    (κ : ℕ) (hS0 : (S κ Finset.univ).IsExtQueryBounded 0)
    (q : RoutedNetQ 2 (SFEInput (List Bool)) NQ) (z : List Bool) (k : ℕ) :
    let ideal := ucTypedPushSystem φ S Finset.univ Z κ
    ∀ (ts : SchedulerState _ _) (st : SystemState ideal) d sA, ts.output = none → ts.halted = ∅ →
      ts.token = .env d → ideal.env.handle d st.env = ucEnvAction <$>
        UC.advance (repeatPushProbeEnv q k κ z) → st.node .adv = .idle sA →
      (runFrom ideal (2 * k) ts st).eval.map (fun x => x.1.output) = PMF.pure none := by
  induction k with
  | zero => exact fun _ _ _ _ ho _ _ _ _ => by simp [runFrom_zero, ho]
  | succ k ih =>
    intro ideal ts st d sA ho hh ht hE hA
    let e' : ideal.env.State := some ⟨.inr q, fun _ => repeatPushProbeEnv q k κ z⟩
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      runFrom_succ_env_of_pure ideal _ (out := .emit .advQuery q) (e' := e') ho ht hE,
      runFrom_succ_node ideal (2 * k) (i := .adv) (by simpa [SchedulerState.stepEnv] using ho) rfl
        (by simp [SchedulerState.stepEnv, hh]), ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y hy => ?_
    have hstep (p : ProbOracleComp (UC.netSpec (RoutedNetQ 2 (SFEInput (List Bool))
        (SFEBackdoor 2)) (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
        (RoutedNetR (SFEOutput (List Bool)) NR × (S κ Finset.univ).State))
        (hp : ProbOracleComp.IsQueryBounded p 0) :
        ∀ y ∈ (ucAdvAction (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := SFEBackdoor 2) (NetR := SFEBackdoorReply 2)
          (AdvQ := RoutedNetQ 2 (SFEInput (List Bool)) NQ)
          (AdvR := RoutedNetR (SFEOutput (List Bool)) NR) <$> UC.advance p).eval.support,
          ∃ r sA', y = (.emit .advReply r, .idle sA') := by
      induction p using OracleComp.induction with
      | pure res => exact fun y hy' => ⟨res.1, res.2, by
          simpa [UC.advance_pure, ucAdvAction, map_pure, ProbComp.eval_pure] using hy'⟩
      | query_bind u _ ihp =>
        refine fun y hy' => match u with
        | .inl _ => by
          rw [UC.advance_sample, map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy'
          obtain ⟨a, _, ha⟩ := hy'
          exact ihp a ((OracleComp.IsCostBounded.liftBind_iff.mp hp).2 a) y ha
        | .inr _ => absurd (OracleComp.IsCostBounded.liftBind_iff.mp hp).1 (by simp)
    obtain ⟨r, sA', rfl⟩ := hstep _ (hS0 q sA) y (by rwa [hA] at hy)
    exact ih _ _ (.deliver ⟨.advReply, r⟩) sA' ho hh rfl rfl (SystemState.updateNode_node_self ..)

private theorem eval_run_univ_probe_threshold {NQ NR : Type}
    (π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR)
    (φ : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
      (SFEBackdoorReply 2)) (S : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR) (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
    (hS0 : ∀ κ, (S κ Finset.univ).IsExtQueryBounded 0)
    (q : RoutedNetQ 2 (SFEInput (List Bool)) NQ) (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem π (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem φ S Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) := by
  intro real ideal
  have hilo (fuel) (hf : fuel < ucPullBridgeFuel bZ 0) :
      (TypedPush.run ideal z fuel).eval = PMF.pure none := by
    refine eval_run_eq_pure_none_of_le ideal z
      (Nat.le_of_lt_succ (by simpa [ucPullBridgeFuel] using hf)) ?_
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    exact runFrom_univ_probe_loop φ S (repeatPushProbeEnv q bZ) κ (hS0 κ) q z bZ
      (SchedulerState.initial z) _ (.start z) sA rfl rfl rfl rfl rfl
  have hihi (fuel) (hf : ucPullBridgeFuel bZ 0 ≤ fuel) :
      (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hE : (UC.exec φ S Finset.univ (repeatPushProbeEnv q bZ) κ z).eval = PMF.pure true := by
      rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
      clear * -
      induction bZ generalizing s with
      | zero => rw [repeatPushProbeEnv, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      | succ k ih =>
        rw [repeatPushProbeEnv, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.closeEval_bind, PMF.map_bind]
        exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ih y.2
    rw [eval_run_ucTypedPushSystem φ S Finset.univ _ κ z
      ((repeatPushProbeEnv_isQueryBounded q bZ κ z).of_le fun u => by cases u <;> simp)
      (hS0 κ) hf, hE, PMF.pure_map]
  obtain ⟨hrlo, hrhi⟩ := eval_run_repeatPushProbeEnv_dummy π Finset.univ q κ z bZ
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [← typedPushGame, ← typedPushGame]
  split_ifs with hf₁
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrlo fuel₁ hf₁) (hihi fuel₂ hf₂)]
    simp
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrhi fuel₁ (by omega)) (hihi fuel₂ hf₂)]
    simp

private abbrev OuterAdv2 (SubQ SubR : Type) :=
  Adversary 2
    (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ))))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))))
    (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
    (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))

private theorem run_abort_ideal_steps {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
    (H : OuterAdv2 SubQ SubR) (Cset : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    (hH : ∀ s, ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((H κ Cset).handle (randSFE2OuterQ .abort)).run s =
        queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r))
    (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
    let φ := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
    (TypedPush.run (ucTypedPushSystem φ H Cset
      (pushProbeEnv (randSFE2OuterQ (NQ := SubQ) .abort)) κ) z (rem + 6)).eval = PMF.pure v := by
  intro φ
  let Sys := ucTypedPushSystem φ H Cset (pushProbeEnv (randSFE2OuterQ (NQ := SubQ) .abort)) κ
  rw [eval_run, eval_init_ucTypedPushSystem]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
  supp_cases hst with ⟨sA, -, sP, -, rfl⟩
  obtain ⟨k, ha⟩ := hH sA
  have hne := Finset.notMem_empty (α := PushRole)
  have hadv1 : (Sys.comp .adv).handle ⟨.advQuery, randSFE2OuterQ .abort⟩ (.idle sA) =
      pure (.emit .netQuery (.inr .query), .waiting _) :=
    (congrArg (fun p => ucAdvAction <$> UC.advance p) ha).trans rfl
  have hpr1 : (Sys.comp .proto).handle ⟨.netQuery, .inr .query⟩ sP =
      pure (.emit .netReply
        (.inr (.status (RandSFEFamilyState.backdoor .query sP).2.base.sfe.status)), sP) := by
    dsimp only [Sys, ucTypedPushSystem, execSystem]
    rw [ucProtoComp_handle_net]
    rfl
  have hpr2 : (Sys.comp .proto).handle ⟨.netQuery, .inr .abort⟩ sP =
      pure (.emit .netReply (.inr .ack), (RandSFEFamilyState.backdoor .abort sP).2) := by
    dsimp only [Sys, ucTypedPushSystem, execSystem]
    rw [ucProtoComp_handle_net]
    rfl
  rw [runFrom_succ_env_of_pure Sys (rem + 5) rfl rfl rfl,
    runFrom_succ_node_of_pure Sys (rem + 4) (i := .adv) rfl rfl (hne _) hadv1,
    runFrom_succ_node_of_pure Sys (rem + 3) (i := .proto) rfl rfl (hne _) hpr1,
    runFrom_succ_node_of_pure Sys (rem + 2) (i := .adv) rfl rfl (hne _) rfl,
    runFrom_succ_node_of_pure Sys (rem + 1) (i := .proto) rfl rfl (hne _) hpr2,
    runFrom_succ_node_of_pure Sys rem (i := .adv) rfl rfl (hne _) rfl]
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl

private theorem eval_run_abort_threshold {SubQ SubR NQ NR : Type}
    (wIn wRand wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool) (z : List Bool)
    (real : TypedSystem (ucEnvSig 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RoutedNetQ 2 (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR))
      (ucNodeSig 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR
        (RoutedNetQ 2 (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR)))
    (hreal : ∀ fuel, 5 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true))
    (Sym H : OuterAdv2 SubQ SubR) (Cset : Finset (Fin 2)) (κ : ℕ) (hSym : Sym κ Cset = H κ Cset)
    (hH : ∀ s, ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((H κ Cset).handle (randSFE2OuterQ .abort)).run s =
        queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r)) :
    let φ := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
    let qa := randSFE2OuterQ (NQ := SubQ) .abort
    let ideal := ucTypedPushSystem φ Sym Cset (pushProbeEnv qa) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro φ qa ideal
  have hmk {In Out NQ' NR' AQ AR} (A : ExecAdversary 2 In Out NQ' NR' AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  have hideal : ideal = ucTypedPushSystem φ H Cset (pushProbeEnv qa) κ :=
    congrArg (fun c => execSystem _ c _) <| (hmk _).trans <|
      (congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset) hSym).trans (hmk H).symm
  have hilo (fuel) (hf : fuel ≤ 6) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf
      (hideal ▸ run_abort_ideal_steps wIn wRand wOut F H Cset κ z hH 0 none (.inl ⟨rfl, rfl⟩))
  have hihi (fuel) (hf : 7 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have h7 : (TypedPush.run ideal z 7).eval = PMF.pure (some true) :=
      hideal ▸ run_abort_ideal_steps wIn wRand wOut F H Cset κ z hH 1 (some true) (.inr ⟨rfl, rfl⟩)
    exact (eval_run_eq_of_none_eq_zero ideal z (by simp [h7]) hf).trans h7
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  split_ifs with hf₂
  · rw [← typedPushGame, ← typedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure (hreal fuel₁ hf₁) (hilo fuel₂ hf₂)]
    simp
  · rw [← typedPushGame, ← typedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure (hreal fuel₁ hf₁) (hihi fuel₂ (by omega))]
    simp

/-! ### Endpoint-specialized fuel-timeout separations -/

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfBitOT` vs. `fsfeRandPolyTime`:
exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on `repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfBitOT wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_univ_probe_threshold _ _ _ (fun κ => by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfBitOT wIn wRand wOut C κ Finset.univ) q bZ κ z

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfHCom2` vs. `fsfeRandPolyTime`:
exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on `repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHCom2_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHCom2 wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_univ_probe_threshold _ _ _ (fun κ => by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfHCom2 wIn wRand wOut C κ Finset.univ) q bZ κ z

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfHComAnd` vs.
`fsfeRandPolyTime`: exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on
`repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHComAnd_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHComAnd wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_univ_probe_threshold _ _ _ (fun κ => by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfHComAnd wIn wRand wOut C κ Finset.univ) q bZ κ z

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfBitOT` vs. `fsfeRandPolyTime`:
ideal times out for `fuel ≤ 6` and completes from `7`, while real completes from `5`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := HComMulOfBitOTRealQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfBitOT wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_abort_threshold (SubQ := HComMulOfBitOTRealQ) (SubR := HComMulOfBitOTRealR)
    (NQ := RandSFE2OfBitOTNetQ) (NR := RandSFE2OfBitOTNetR) wIn wRand wOut F z _
    (fun _ hf => eval_run_typedPush_pushProbeEnv_five _ Cset _ κ z hf)
    (randSFE2SimOfBitOT wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ
    (by rw [randSFE2SimOfBitOT, fullCorruptionSim, ite_eq_right hneU])
    (randSFE2OfBitOT_honest_handle_abort wIn wRand wOut C hne0 hneU)

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfHCom2` vs. `fsfeRandPolyTime`
(reversing full corruption). -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHCom2_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := HComMulOfHCom2RealQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHCom2 wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_abort_threshold (SubQ := HComMulOfHCom2RealQ) (SubR := HComMulOfHCom2RealR)
    (NQ := RandSFE2OfHCom2NetQ) (NR := RandSFE2OfHCom2NetR) wIn wRand wOut F z _
    (fun _ hf => eval_run_typedPush_pushProbeEnv_five _ Cset _ κ z hf)
    (randSFE2SimOfHCom2 wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ
    (by rw [randSFE2SimOfHCom2, fullCorruptionSim, ite_eq_right hneU])
    (randSFE2OfHCom2_honest_handle_abort wIn wRand wOut C hne0 hneU)

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfHComAnd` vs.
`fsfeRandPolyTime` (reversing full corruption). -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHComAnd_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput HComMulCompNetQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHComAnd wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_abort_threshold
    (SubQ := RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (SubR := RoutedNetR HComMulOutput HComMulCompNetR)
    (NQ := RandSFE2OfHComAndNetQ) (NR := RandSFE2OfHComAndNetR) wIn wRand wOut F z _
    (fun _ hf => eval_run_typedPush_pushProbeEnv_five _ Cset _ κ z hf)
    (randSFE2SimOfHComAnd wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ
    (by rw [randSFE2SimOfHComAnd, fullCorruptionSim, ite_eq_right hneU])
    (randSFE2OfHComAnd_honest_handle_abort wIn wRand wOut C hne0 hneU)

/-! ### Two-party shared-tape honest completion witness on `fsfeRandPolyTime` -/

/-- Six-query two-party honest environment for `fsfeRandPolyTime`: submits `x₀` and `x₁`, delivers
outputs to parties `0` and `1` via the ideal backdoor, polls both parties, and checks `accept`. -/
@[expose] def randSFE2IdealHonestEnv (x₀ x₁ : List Bool)
    (accept : Option (SFEOutput (List Bool)) → Option (SFEOutput (List Bool)) → Bool) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.input x₀)
    let _ ← queryParty 1 (.input x₁)
    let _ ← queryAdv (.inr (.deliver 0))
    let _ ← queryAdv (.inr (.deliver 1))
    let y₀ ← queryParty 0 .query
    let y₁ ← queryParty 1 .query
    pure (accept y₀ y₁)

/-- **Two-party shared-tape honest completion and exact fuel threshold** on
`fsfeRandPolyTime 2`: for `wIn = wRand = wOut = 1`, `Cset = ∅`, and
`F (_, xs) := let r := xs.getD 0 false ^^ xs.getD 1 false ^^ xs.getD 2 false; [r, r]`,
`randSFE2IdealHonestEnv` checks that both parties receive the same single bit
(`some (.output [u])`, `some (.output [v])`, `u = v`), times out with probability `1` for every
`fuel ≤ 16`, and accepts with probability `1` from `fuel = 17` on (strictly below
`ucPullBridgeFuel 6 1 = 25`), exercising both parties and the uniform 1-bit shared random tape. -/
theorem eval_run_ucTypedPushSystem_fsfeRandPolyTime_honest_threshold
    (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let F : ℕ × List Bool → List Bool := fun (_, xs) =>
      let r := xs.getD 0 false ^^ xs.getD 1 false ^^ xs.getD 2 false
      [r, r]
    let Z := randSFE2IdealHonestEnv [b₀] [b₁] fun y₀ y₁ =>
      match y₀, y₁ with
      | some (.output [u]), some (.output [v]) => decide (u = v)
      | _, _ => false
    let sys := ucTypedPushSystem
      (fsfeRandPolyTime 2 (fun _ => 1) (fun _ => 1) (fun _ => 1) F).toProtocol
      (dummyAdversary 2 _ _) ∅ Z κ
    (∀ fuel, fuel ≤ 16 → (TypedPush.run sys z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 17 ≤ fuel → (TypedPush.run sys z fuel).eval = PMF.pure (some true)) ∧
      17 < ucPullBridgeFuel 6 1 := by
  intro F Z sys
  have hlo (fuel) (hf : fuel ≤ 16) : (TypedPush.run sys z fuel).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ Z κ z (k := 16)
      (fun _ _ _ _ _ _ => rfl) hf
  have hhi (fuel) (hf : 17 ≤ fuel) : (TypedPush.run sys z fuel).eval = PMF.pure (some true) := by
    let fSFE := (fsfeRandPolyTime 2 (fun _ => 1) (fun _ => 1) (fun _ => 1) F).toProtocol
    let M := execMachine fSFE (dummyAdversary 2 _ _) κ ∅
    let mkSt (inp : Fin 2 → Option (List Bool)) (del : Fin 2 → Bool) (t : List Bool) :
        RandSFEFamilyState 2 :=
      { base := { secParam := κ, sfe := { inputs := inp, delivered := del, aborted := false } }
        tape := t }
    have hpull : (UC.exec fSFE (dummyAdversary 2 _ _) ∅ Z κ z).eval = PMF.pure true := by
      rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ms hms => ?_
      let mkM (s : RandSFEFamilyState 2) : M.State := (PUnit.unit, s)
      let s0 := mkSt (fun _ => none) (fun _ => false) [false]
      let sA0 := mkSt (fun i => if i = 0 then some [b₀] else none) (fun _ => false) [false]
      let inpB : Fin 2 → Option (List Bool) :=
        fun i => if i = 0 then some [b₀] else if i = 1 then some [b₁] else none
      have hms_eq : ms = mkM s0 := by
        rcases ms with ⟨⟨⟩, sF⟩
        simp only [fSFE, IdealFunctionality.toProtocol, fsfeRandPolyTime, execMachine, Machine.comp,
          corruptRouter] at hms
        supp_cases hms with ⟨_, _, _, -⟩
        rfl
      have hstep {q} {s : M.State} {v} {k : _ → PMF (Bool × M.State)}
          (h : (M.handle q).run s = pure v) :
          (Machine.closeEval ((M.handle q).run s)).bind k = k v := by
        rw [h]
        exact (congrArg (·.bind k) (Machine.closeEval_pure v)).trans (PMF.pure_bind v k)
      have hi0 : (M.handle (.inl (0, .input [b₀]))).run (mkM s0) = pure (none, mkM sA0) := by
        refine (execMachine_handle_inl_of_notMem fSFE _ κ ∅ (Finset.notMem_empty 0) _ _).trans ?_
        have hin : Function.update (fun _ : Fin 2 => (none : Option (List Bool))) 0 (some [b₀]) =
            fun i => if i = 0 then some [b₀] else none := funext fun i => by fin_cases i <;> rfl
        have h0 : ((fSFE κ ∅).handle (.inl (0, .input [b₀]))).run s0 = pure (none, sA0) := by
          simp [fSFE, s0, sA0, mkSt, IdealFunctionality.toProtocol, fsfeRandPolyTime,
            RandSFEFamilyState.inputWith, SFEFamilyState.submit, SFEState.input,
            SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, Fin.isValue, hin]
        exact (congrArg (fun p => (fun x => (x.1, PUnit.unit, x.2)) <$> p) h0).trans rfl
      rw [hms_eq]
      dsimp only [Z, randSFE2IdealHonestEnv, queryParty, queryAdv]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      refine (congrArg (PMF.map Prod.fst) (hstep hi0)).trans ?_
      rw [execMachine_handle_inl_of_notMem fSFE _ κ ∅ (Finset.notMem_empty 1) (.input [b₁]) _]
      dsimp only [mkM]
      rw [Machine.closeEval_map, PMF.map_bind, PMF.bind_map]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun p hp => ?_
      have hp' : p ∈ (fun a : Fin 2 => (none,
          { base := { secParam := κ, sfe := {
              inputs := Function.update (fun i : Fin 2 => if i = 0 then some [b₀] else none)
                1 (some [b₁]), delivered := fun _ => false, aborted := false } }
            tape := BitString.lowBits 1 a.val })) '' (PMF.uniformOfFintype (Fin 2)).support := by
        simpa [fSFE, sA0, mkSt, IdealFunctionality.toProtocol, fsfeRandPolyTime,
          RandSFEFamilyState.inputWith, SFEFamilyState.submit, SFEState.input,
          SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, BitString.uniformBits,
          Fin.isValue] using hp
      obtain ⟨k, _, rfl⟩ := hp'
      have hupd : Function.update (fun i : Fin 2 => if i = 0 then some [b₀] else none)
          1 (some [b₁]) = inpB := funext fun i => by fin_cases i <;> rfl
      let t := BitString.lowBits 1 k.val
      let sD0 := mkSt inpB (fun _ => true) t
      let out : List Bool := polyTimeSFEEval 2 1
        (fun u => F (κ, u ++ t)) (fun i => if i = 0 then [b₀] else [b₁]) 0
      have hd (j : Fin 2) (del del' : Fin 2 → Bool) (hdu : Function.update del j true = del') :
          (M.handle (.inr (.inr (.deliver j)))).run (mkM (mkSt inpB del t)) =
          pure (.inr .ack, mkM (mkSt inpB del' t)) := by
        subst hdu
        refine (execMachine_handle_inr fSFE (dummyAdversary 2 _ _) κ ∅ _ _).trans ?_
        simp only [liftNet, dummyAdversary, Machine.id, mkM, StateT.run_lift]
        have hd_raw (s : (corruptRouter ∅ (fSFE κ ∅)).State)
            (h0 : (s.base.sfe.inputs 0).isSome = true) (h1 : (s.base.sfe.inputs 1).isSome = true)
            (ha : s.base.sfe.aborted = false) :
            (fun x => (x.1.1, x.1.2, x.2)) <$>
              (corruptRouter ∅ (fSFE κ ∅)).runFrom
                (ProbOracleComp.query (Sum.inr (Sum.inr (SFEBackdoor.deliver j))) >>= fun r =>
                  pure (r, PUnit.unit)) s =
              pure (.inr .ack, PUnit.unit, { s with base := { s.base with sfe := { s.base.sfe with
                delivered := Function.update s.base.sfe.delivered j true } } }) := by
          rw [Machine.runFrom_bind, Machine.runFrom_query]
          have hf_step : ((fSFE κ ∅).handle (.inr (.deliver j))).run s =
              pure (.ack, { s with base := { s.base with sfe := { s.base.sfe with
                delivered := Function.update s.base.sfe.delivered j true } } }) := by
            simp [fSFE, IdealFunctionality.toProtocol, fsfeRandPolyTime,
              RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor,
              SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, h0, h1, ha]
          change (fun x => (Sum.inr x.1, PUnit.unit, x.2)) <$>
            ((fSFE κ ∅).handle (.inr (.deliver j))).run s = _
          rw [hf_step]
          rfl
        exact hd_raw (mkSt inpB del t) rfl rfl rfl
      have hq (i : Fin 2) : (M.handle (.inl (i, .query))).run (mkM sD0) =
          pure (some (.output out), mkM sD0) := by
        refine (execMachine_handle_inl_of_notMem fSFE _ κ ∅ (Finset.notMem_empty i) _ _).trans ?_
        have hq_st (s : RandSFEFamilyState 2) (hinp : s.base.sfe.inputs = inpB)
            (hdel : ∀ j : Fin 2, s.base.sfe.delivered j = true) (ht : s.tape = t) :
            ((fSFE κ ∅).handle (.inl (i, .query))).run s = pure (some (.output out), s) := by
          fin_cases i <;> simp [fSFE, IdealFunctionality.toProtocol, fsfeRandPolyTime,
            RandSFEFamilyState.inputWith, SFEState.partyOutput, SFEState.eval?, hinp, hdel, ht,
            inpB, StateT.run, Fin.forall_fin_two, out, polyTimeSFEEval, F, List.ofFn_succ]
        exact (congrArg (fun p => (fun x => (x.1, PUnit.unit, x.2)) <$> p)
          (hq_st sD0 rfl (fun _ => rfl) rfl)).trans rfl
      rw [hupd]
      simp only [Function.comp_apply, Machine.runFrom_pure, Machine.closeEval_pure]
      refine (congrArg (PMF.map Prod.fst) <|
        (hstep (hd 0 (fun _ => false) (fun i => i = 0) (funext fun i => by fin_cases i <;> rfl))
          ).trans <| (hstep (hd 1 (fun i => i = 0) (fun _ => true)
            (funext fun i => by fin_cases i <;> rfl))).trans <|
        (hstep (hq 0)).trans <| hstep (hq 1)).trans ?_
      simp [out, polyTimeSFEEval, F]
    have hcost : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1)))) (Z κ z) 16 := by
      dsimp only [Z, randSFE2IdealHonestEnv]
      exact (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ Z κ z hcost
      (Machine.isExtQueryBounded_id _) hf, hpull, PMF.pure_map]
  exact ⟨hlo, hhi, by decide⟩

end Cslib.Crypto.Protocols.UC
