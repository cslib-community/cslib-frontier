/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushOfBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `reactiveSFEProtocolOfBitOT`

Transfers `reactiveSFEProtocolOfBitOT` and its realization of `fReactiveSFE` (and
`fReactiveSFECircuitFamily` via `reactiveSFECircuitFamily_eval_eq`) over local ideal bit OT
`fot Bool` into the three-role pull-to-push bridge `ucTypedPushSystem` (`ucTypedPushGame`), using
the exact external-query budgets of `ReactiveSFE.TypedPushOfBitOT.Budgets`.

## Model and scope

Original library formalization; neither
`Computational.Realizes` nor `Computational.BoundedEmulation`. All `_of_syncBarrier` results inherit
the stand-ins of `AuthGMWWordOfBitOT`, with zero computational hardness assumptions:

* **Pull-bridge embedding only:** wraps pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`) in `ucTypedPushSystem`. Native `PushComponent` adversaries, native `EnvComponent`
  environments, adaptive corruptions, and ITM UC [Canetti2020] are outside scope.
* **Inherited stand-ins:** fixed constant `n` (not `n(κ)`), single session, static corruption
  `Cset`, deterministic transitions, corruption-gated abort, local (non-global) ideal `fot Bool` in
  nested dynamic-SID sessions in both directions per unordered pair (no OT reversal), monolithic
  synchronous barriers (`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, `MultiHComNetQ.abort`),
  implicit non-equivocating broadcast via shared transcripts, and inline authenticated channels.
* **Fuel budgets (no `Machine.IsBounded`):** for `bZ`-query `Z κ z` and `tA`-query `A κ Cset`, real,
  intermediate, and ideal runs use separate `ucPullBridgeFuel` schedules at `tA`,
  `tA * reactiveSFEOfBitOTMidSimExtBound`, and `tA * reactiveSFESimOfBitOTExtBound`. Total
  sampling-call `Machine.IsBounded` bounds are omitted (`multiHComSimWord` is not `@[expose]` and
  exports none; `multiHComHybridWord`, `hComMulHybridWord`, `comAndHybridWord` export none).
* **Pointwise, hybrid-hop, and strict-PPT layers:** pointwise bounds cover all `n : ℕ` (including
  `0`), unbounded adversaries, and possibly non-uniform circuits, with coin-free query counting,
  call-independent `authGMWOfBitOTBaseErr` for downward-closed `Cset`, and exact equality for
  `n ≤ 1`. Because `reactiveSFESimOfBitOT` has no `fullCorruptionSim` wrapper and `ComAnd` exports
  only `advantage_comAnd_le`, `Cset = ∅` and `Finset.univ` for `n ≥ 2` retain
  `authGMWOfBitOTBaseErr`. The hybrid hop through `reactiveSFEProtocol` covers all `Cset` with three
  fuels and coin-free first-hop count `max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)`.
  Profile lifts (`[NeZero n]`, unary-computable `maxRounds`, `wState`, `wIn`, `C.code`) inherit
  `SteadyAdversaryAdmissible` (plus direct dummy witnesses), `HasPolyRequestCost`, uncapped
  `reactiveSFECallTarget`, uniform strict-PPT samplers, and pull-model ideal `ExecCap`.
  Steadiness-free `IsPPT encBool` output laws transfer by output-law equality
  (`isPPT_typedPush_of_eq`), not a Turing machine executing the push scheduler directly.
* **Fuel sharpness and honest latch:** using `TypedPush.repeatPushProbeEnv` (and `pushProbeEnv` /
  `not_ucTypedPushGame_indistinguishableWithin_four` in closed instances), exact arbitrary-`bZ`
  initial-state thresholds are `ucPullBridgeFuel bZ 0` ideal vs. `ucPullBridgeFuel bZ 1` real on
  `.inr (.inl ())`, and `ucPullBridgeFuel bZ 1` ideal on `.abort` (nonempty proper `Cset`, matching
  budget `1` at `maxRounds = 0`). Because `reactiveSFESim` does not poll on `.abort`, the higher
  `2`, `3`, and `Cset.card + 1` budgets at `maxRounds > 0` remain sufficient rather than tight from
  `init` on `repeatPushProbeEnv`. All timeout gaps are scheduler timeouts, not protocol attacks.
  `reactiveSFEOfBitOTLatchEnv` drives a 45-query two-round 1-bit latch (`n = 1`, `maxRounds = 2`,
  `wState = wIn = wOut = 1`, `Cset = ∅`), reading `[false]` in round `0` before submitting round `1`
  and `[b₀]` in round `1`, with exact real threshold `172` vs. `173` (`< 181`) and ideal completion
  from `255` (`< 271`). Since `pairCount 1 = 0`, pairwise bit-OT and AND-gate sacrifice are not
  exercised.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTLatchCfg`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTLatchCircuit`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTLatchEnv`: two-round 1-bit latch parameters,
  swap-wiring circuit, and 45-query honest environment.

## Main results

* `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_dummy_indist_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_concrete_bound_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_indistinguishableWithin_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_indist_of_exact_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_hybrid_hop_of_syncBarrier`: concrete,
  `Game.IndistinguishableWithin`, and modular hybrid-hop lifts.
* `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_callSource_bound_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_execCut_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_reactiveSFEOfBitOT_of_syncBarrier`: profile,
  `IsPPT encBool`, and end-to-end polynomial-time transition lifts.
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_typedPush_unit_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_typedPush_abort_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.not_reactiveSFEOfBitOT_typedPush_indist_of_fuel_lt`: exact
  arbitrary-`bZ` initial-state fuel-timeout separations and refutation.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFEOfBitOTLatchEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFEOfBitOT_latch`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_reactiveSFEOfBitOT_latch_threshold`: latch
  call budget, pull-model completeness, and exact real-side fuel threshold.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.3.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM AuthGMWSimWordState
open AuthGMWSim (pivot?)
open AuthGMWWordState (HybridState)
open scoped NNReal

/-! ### Concrete statistical, `Game.IndistinguishableWithin`, and hybrid-hop lifts -/

private abbrev RRealQ (n : ℕ) := RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n)
private abbrev RRealR (n : ℕ) := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)
private abbrev RAdv (n : ℕ) (AdvQ AdvR : Type) :=
  ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR

private theorem sim_extQB {n : ℕ} (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFESimOfBitOT n cfg C κ Cset).IsExtQueryBounded
      (reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) :=
  (isExtQueryBounded_reactiveSFESimOfBitOT_iff n cfg C κ Cset _).mpr le_rfl

private theorem compSim_extQB {n κ tA : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {AdvQ AdvR : Type} {A : RAdv n AdvQ AdvR}
    {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (reactiveSFESimOfBitOT n cfg C) A) κ Cset).IsExtQueryBounded
      (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) :=
  hA.comp (sim_extQB cfg C κ Cset)

private theorem advantage_dummy_of_extBounded {n κ q : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool}
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) (RRealQ n) (RRealR n))
    {z : List Bool} (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) Cset Z κ z ≤
      reactiveSFEOfBitOTErr n cfg C κ q := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  exact hle.trans
    (advantage_reactiveSFEOfBitOT_dummy_le n cfg C κ q hCeval Cset (fun _ _ => prog) z hprog)

private theorem eval_exec_reactiveSFEOfBitOT_eq_of_le_one {n κ : ℕ} (hn : n ≤ 1)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool}
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (A : RAdv n AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (UC.exec (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ z).eval =
      (UC.exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z).eval := by
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  have hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset := fun i j hij => absurd hij (by omega)
  have hcard : Cset.card * (n - Cset.card) = 0 :=
    (corruptSet_empty_or_univ_of_le_one hn Cset).elim (fun h => by simp [h]) (fun h => by simp [h])
  have hmh : (Finset.univ \ Cset).card ≤ 1 := (Finset.card_le_univ _).trans (by simpa using hn)
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
    (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z ≤ 0
  rw [reactiveSFEProtocolOfBitOT, reactiveSFESimOfBitOT,
    advantage_reactiveSFECompose_compSim_eq n cfg C _ _ κ hCeval]
  set cap := reactiveSFECap n cfg C
  refine (advantage_triangle _ (authGMWWordProtocolOfHCom2OT n cap) _ _
    (authGMWWordSlotSimOfBitOT n cap) _ Cset _ κ z).trans ?_
  dsimp only [authGMWWordSimOfBitOT, authGMWWordSimOfHCom2OT]
  rw [advantage_compSim]
  refine (add_le_add (advantage_authGMWWordProtocolOfBitOT_slotSim_le n cap Cset _ κ z)
    ((advantage_triangle _ (authGMWWordProtocol n cap) _ _
      (compSim (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap)) _
        Cset _ κ z).trans (add_le_add (b := 0) (d := 0) ?_ ?_))).trans_eq
    (by simp [authGMWBitOTComErr, hp])
  · refine (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _
      (authGMWWordTailSimOfHCom2OT n cap) _ Cset _ κ z).trans ?_
    rw [advantage_compSim]
    exact (add_le_add
      (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap hdown _ κ z)
      (advantage_authGMWWordOfHCom2_slot0_le n cap Cset _ κ z)).trans_eq
      (by simp [hp, multiHComErr, hmh])
  · rw [advantage_compSim]
    exact (advantage_authGMWWord_dummy_le n cap Cset _ κ z).trans_eq (by simp [hcard])

section Pointwise

variable (n : ℕ) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}

/-- Direct dummy-adversary `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` (without
`compSim`), with coin-free external-query counting and separate real/ideal fuels
(synchronous-barrier and implicit-broadcast stand-ins). -/
theorem ucTypedPush_reactiveSFEOfBitOT_dummy_indist_of_syncBarrier
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)) → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        ucPullBridgeFuel bZ 1 ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ)
          test.corrupted) ≤ fuel₂ κ test.aux ∧
        ((∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨ bZ ≤ q κ r)) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveSFEProtocolOfBitOT n cfg C) (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol (reactiveSFESimOfBitOT n cfg C) fuel₂)
      Within (fun κ r => reactiveSFEOfBitOTErr n cfg C κ (q κ r)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => let ⟨_, hZ, _, _, hq⟩ := hsuff κ r test hw
      hq.elim (fun hex => (advantage_reactiveSFEOfBitOT_dummy_le_of_exact n cfg C κ (hCeval κ) hex
          test.env test.aux).trans (add_le_add le_rfl (le_add_of_nonneg_right zero_le)))
        fun hle => advantage_dummy_of_extBounded cfg C (hCeval κ) test.corrupted test.env
          (hZ.mono hle))
    (fun κ r test hw => let ⟨bZ, hZ, hf₁, _, _⟩ := hsuff κ r test hw
      ⟨bZ, 1, hZ, Machine.isExtQueryBounded_id _, hf₁⟩)
    (fun κ r test hw => let ⟨bZ, hZ, _, hf₂, _⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, sim_extQB cfg C κ test.corrupted, hf₂⟩)

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR)

/-- **Concrete `UC.TypedPush` realization of `fReactiveSFE` over local bit OT**
(synchronous-barrier and implicit-broadcast stand-ins): for all `n : ℕ` (including `0`),
zero timeout on both sides, coin-free advantage bound `reactiveSFEOfBitOTErr` at `max tA 1 * bZ`,
call-independent `authGMWOfBitOTBaseErr` for downward-closed `Cset`, and exact equality for `n ≤ 1`,
at separate real/ideal `ucPullBridgeFuel` schedules. -/
theorem ucTypedPush_reactiveSFEOfBitOT_concrete_bound_of_syncBarrier (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ
      (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        reactiveSFEOfBitOTErr n cfg C κ (max tA 1 * bZ) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ) ∧
      (n ≤ 1 → (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := compSim_extQB cfg C hA
  have hr := eval_exec_ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ z hZ hA
    hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
    (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_, fun hex => ?_,
    fun hn => hr.trans ((eval_exec_reactiveSFEOfBitOT_eq_of_le_one hn cfg C hCeval A Cset Z z).trans
      hi.symm)⟩
  · rw [hr, hi]
    exact (advantage_compSim ..).trans_le (advantage_dummy_of_extBounded cfg C hCeval Cset _
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ))
  · rw [hr, hi]
    exact advantage_reactiveSFEOfBitOT_compSim_le_of_exact n cfg C κ hCeval A hex Z z

/-- General-adversary `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with
call-indexed error `reactiveSFEOfBitOTErr` and separate real/ideal fuels (synchronous-barrier and
implicit-broadcast stand-ins). -/
theorem ucTypedPush_reactiveSFEOfBitOT_indistinguishableWithin_of_syncBarrier
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ)
          test.corrupted) ≤ fuel₂ κ test.aux ∧
        ((∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveSFEProtocolOfBitOT n cfg C) A fuel₁)
      (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBitOT n cfg C) A) fuel₂)
      Within (fun κ r => reactiveSFEOfBitOTErr n cfg C κ (q κ r)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => let ⟨_, _, _, _, _, _, hq⟩ := hsuff κ r test hw
      hq.elim (fun hex => (advantage_reactiveSFEOfBitOT_compSim_le_of_exact n cfg C κ (hCeval κ) A
          hex test.env test.aux).trans (add_le_add le_rfl (le_add_of_nonneg_right zero_le)))
        fun hqb => (advantage_compSim ..).trans_le
          (advantage_dummy_of_extBounded cfg C (hCeval κ) test.corrupted _ hqb))
    (fun κ r test hw => let ⟨bZ, tA, hZ, hA, hf₁, _, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨bZ, _, hZ, hA, _, hf₂, _⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, compSim_extQB cfg C hA, hf₂⟩)

/-- Downward-closed `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with
call-independent error `authGMWOfBitOTBaseErr` and separate real/ideal fuels (synchronous-barrier
and implicit-broadcast stand-ins). -/
theorem ucTypedPush_reactiveSFEOfBitOT_indist_of_exact_of_syncBarrier
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ)
          test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveSFEProtocolOfBitOT n cfg C) A fuel₁)
      (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBitOT n cfg C) A) fuel₂)
      Within (fun κ _ => authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => advantage_reactiveSFEOfBitOT_compSim_le_of_exact n cfg C κ (hCeval κ) A
      (hsuff κ r test hw).left test.env test.aux)
    (fun κ r test hw => let ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, compSim_extQB cfg C hA, hf₂⟩)

/-- **Modular `fAuthGMWWord` hybrid-hop transfer** (synchronous-barrier and implicit-broadcast
stand-ins): for all `n` and `Cset` (including `Finset.univ`), factors
`reactiveSFEProtocolOfBitOT` through `reactiveSFEProtocol` with three separate fuels, coin-free
first-hop error `authGMWOfBitOTErr` at `max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)`
(via `isExtQueryBounded_absorbHybrid`), and an exact second hop to `fReactiveSFE`. -/
theorem ucTypedPush_reactiveSFEOfBitOT_hybrid_hop_of_syncBarrier (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuel₁ fuelM fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuelM : ucPullBridgeFuel bZ
      (tA * reactiveSFEOfBitOTMidSimExtBound (cfg.maxRounds κ) Cset) ≤ fuelM)
    (hfuel₂ : ucPullBridgeFuel bZ
      (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂) :
    let midSim := hybridSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C))
    let real := ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ
    let mid := ucTypedPushSystem (reactiveSFEProtocol n cfg C) (compSim midSim A) Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ
    Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec mid z fuelM).eval ≤
        authGMWOfBitOTErr n (reactiveSFECap n cfg C) κ
          (max (reactiveSFEHybridBudget n cfg C κ) 1 * (max tA 1 * bZ)) ∧
      (TypedPush.exec mid z fuelM).eval = (TypedPush.exec ideal z fuel₂).eval := by
  intro midSim real mid ideal
  have hM := hA.comp ((isExtQueryBounded_reactiveSFEOfBitOT_midSim_iff n cfg C κ Cset _).mpr le_rfl)
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim midSim A) Cset Z κ z hZ hM hfuelM,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ (compSim_extQB cfg C hA) hfuel₂]
  refine ⟨?_, by rw [exec_compSim, exec_compSim, reactiveSFESimOfBitOT,
    eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval midSim Cset _ z]⟩
  change advantage (reactiveSFEProtocolOfBitOT n cfg C) (reactiveSFEProtocol n cfg C) A
    (compSim midSim A) Cset Z κ z ≤ _
  rw [advantage_compSim, reactiveSFEProtocolOfBitOT, reactiveSFEProtocol, advantage_compose]
  have hq := isExtQueryBounded_absorbHybrid (Z := absorbAdversary Cset A Z) (z := z)
    (isBounded_reactiveSFEHybrid n cfg C κ Cset).isExtQueryBounded
    (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  refine hle.trans ?_
  have hd := advantage_authGMWWordProtocolOfBitOT_compSim_le n (reactiveSFECap n cfg C)
    (dummyAdversary n _ _) Cset (fun _ _ => prog) κ _ z (by rwa [absorbAdversary_dummy])
  rwa [advantage_compSim, absorbAdversary_dummy] at hd

end Pointwise

/-! ### Uniform strict-PPT, call-indexed, `Profile.execCut`, and existential lifts -/

section Efficient

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {F : ℕ × List Bool → List Bool}
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}

include hR hwS hwI hC

/-- Steadiness-free strict-PPT output law of the real `ucTypedPushSystem` execution at sufficient
real-side fuel, transferred via `isPPT_typedPush_of_eq` (not a TM running the push scheduler). -/
theorem isPPT_real_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost {ctl : WordPort AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hC hA hcostA Cset hZ hcostZ)
    hZq hAq hfuel

include hCeval

/-- **Concrete call-indexed profile transfer** (synchronous-barrier and implicit-broadcast
stand-ins): lifts `reactiveSFEOfBitOT_concreteWitness_of_syncBarrier` into
`ucTypedPushSampled` (uncapped `reactiveSFECallTarget`), with query/fuel bounds only on
`(draw κ).eval.support`. -/
theorem ucTypedPush_reactiveSFEOfBitOT_callSource_bound_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A) {κ q : ℕ} {Cset : Finset (Fin n)}
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hT : (reactiveSFEOfBitOTCallSource n ctl).tester κ q A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z)
      (tA * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂ κ z) :
    let S := compSim (reactiveSFESimOfBitOT n cfg C) A
    (reactiveSFECallTarget n ctl).adversary S ∧
      (reactiveSFECallTarget n ctl).tester κ q S Cset Z draw ∧
      Game.advantage
        (ucTypedPushSampled (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z fuel₁ draw κ)
        (ucTypedPushSampled (fReactiveSFE n cfg F).toProtocol S Cset Z fuel₂ draw κ) ≤
        reactiveSFEOfBitOTErr n cfg C κ q := by
  have w := reactiveSFEOfBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA
  refine ⟨w.eligible, w.carry κ q Cset Z draw hT, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw (compSim_extQB cfg C hAq)
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₂ z hz⟩)]
  exact w.bound κ q Cset Z draw hT

/-- **Direct dummy-adversary `Profile.execCut` transfer** (synchronous-barrier and
implicit-broadcast stand-ins): lifts
`reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier` with `reactiveSFESimOfBitOT` directly,
preserving eligibility, pull-model ideal `ExecCap` carry, and `Computational.Close` at separate
real/ideal fuel schedules. -/
theorem ucTypedPush_reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier :
    let port := reactiveSFEOfBitOTRealNetPort n
    let tgt := Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
      port (fReactiveSFE n cfg F).toProtocol
    let S := reactiveSFESimOfBitOT n cfg C
    tgt.Eligible port S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
          (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n))),
        (reactiveSFEOfBitOTExecCutSource n port).Tests (reactiveSFEPartyPort n) port
          (dummyAdversary n _ _) Cset Z →
        tgt.Tests (reactiveSFEPartyPort n) port S Cset Z ∧
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z)
            (reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C)
              (dummyAdversary n _ _) Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol S Cset Z κ) z (fuel₂ κ z)) := by
  have w := reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hC hCeval
  exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hf₁ hf₂ =>
    typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun κ => sim_extQB cfg C κ Cset) hf₁ hf₂⟩⟩

/-- **Asymptotic `Profile.execCut` transfer** (synchronous-barrier and implicit-broadcast stand-ins,
`SteadyAdversaryAdmissible`): `compSim (reactiveSFESimOfBitOT n cfg C) A` (fixed
before `Cset` and `Z`) is eligible for `Profile.execCut`, carries every `HasPolyRequestCost` test
(including pull-model ideal `ExecCap`), and achieves `Computational.Close` at separate fuels. -/
theorem ucTypedPush_reactiveSFEOfBitOT_execCut_witness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :
    let tgt := Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
      ctl (fReactiveSFE n cfg F).toProtocol
    let S := compSim (reactiveSFESimOfBitOT n cfg C) A
    tgt.Eligible ctl S ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR),
        (reactiveSFEOfBitOTExecCutSource n ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z →
        tgt.Tests (reactiveSFEPartyPort n) ctl S Cset Z ∧
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ *
            reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol S Cset Z κ) z (fuel₂ κ z)) := by
  have w := reactiveSFEOfBitOT_execCut_admissible_witness_of_syncBarrier n C hR hwS hwI hC hCeval
    ctl hA
  exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ =>
    typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
      (fun κ => compSim_extQB cfg C (hAq κ)) hf₁ hf₂⟩⟩

/-- Steadiness-free strict-PPT output law of the ideal `ucTypedPushSystem` execution with
`compSim (reactiveSFESimOfBitOT n cfg C) A`, transferred via `isPPT_typedPush_of_eq` (no separate
`F` computability premise; not a TM running the push scheduler). -/
theorem isPPT_ideal_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost {ctl : WordPort AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z)
      (tA κ * reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hC hCeval hA hcostA Cset hZ hcostZ)
    hZq (fun κ => compSim_extQB cfg C (hAq κ)) hfuel

end Efficient

/-- **End-to-end `UC.TypedPush` lift for deterministic polynomial-time reactive transitions**
(synchronous barriers, implicit broadcast, local `fot Bool`, fixed `n ≥ 1`, static corruption,
single session, `SteadyAdversaryAdmissible` / `HasPolyRequestCost`, embedded pull-model wrappers
only; neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]). Compiles `F` to one uniform `C` (before `ctl`, `A`, `Cset`, `Z`, and fuels) with
strict-PPT protocol, negligible error, `Profile.execCut` carry, `Computational.Close`, and
`IsPPT encBool` typed-push output laws. -/
theorem exists_ucTypedPush_reactiveSFEOfBitOT_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveSFEProtocolOfBitOT n cfg C).IsPPT (reactiveSFEPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBitOTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q → Negligible fun κ => reactiveSFEOfBitOTErr n cfg C κ (q κ)) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) A,
        (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A →
        let tgt := Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
          ctl (fReactiveSFE n cfg F).toProtocol
        let S := compSim (reactiveSFESimOfBitOT n cfg C) A
        tgt.Eligible ctl S ∧
        ∀ Cset Z, (reactiveSFEOfBitOTExecCutSource n ctl).Tests
            (reactiveSFEPartyPort n) ctl A Cset Z →
          tgt.Tests (reactiveSFEPartyPort n) ctl S Cset Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ *
              reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) ≤ fuel₂ κ z) →
            let rE κ z := TypedPush.exec
              (ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ) z (fuel₁ κ z)
            let iE κ z := TypedPush.exec
              (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol S Cset Z κ) z (fuel₂ κ z)
            Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hcode).polynomiallyBounded
  refine ⟨C, hcode, hCeval, reactiveSFEProtocolOfBitOT_isPPT n C hR hwS hwI hcode,
    fun _ hq => negligible_reactiveSFEOfBitOTErr n C hcap hq, fun ctl A hA => ?_⟩
  obtain ⟨helig, hwit⟩ := ucTypedPush_reactiveSFEOfBitOT_execCut_witness_of_syncBarrier n C
    hR hwS hwI hcode hCeval ctl hA
  refine ⟨helig, fun Cset Z hZ => let ⟨hT, hcl⟩ := hwit Cset Z hZ
    ⟨hT, fun hZq hAq hf₁ hf₂ => ⟨hcl hZq hAq hf₁ hf₂,
      isPPT_real_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hcode
        hA.left hA.right.requestCostBounded Cset hZ.left hZ.right hZq hAq hf₁,
      isPPT_ideal_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hcode hCeval
        hA.left hA.right.requestCostBounded Cset hZ.left hZ.right hZq hAq hf₂⟩⟩⟩

/-! ### Exact arbitrary-`bZ` initial-state fuel-timeout separations -/

private theorem adv_exec_of_run_pure {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {z : List Bool} {f₁ f₂ : ℕ}
    {o₁ o₂ : Option Bool} {v : ℝ≥0} (h₁ : (TypedPush.run S₁ z f₁).eval = PMF.pure o₁)
    (h₂ : (TypedPush.run S₂ z f₂).eval = PMF.pure o₂)
    (hv : (if o₁.getD false = o₂.getD false then (0 : ℝ≥0) else 1) = v) :
    Game.advantage (TypedPush.exec S₁ z f₁).eval (TypedPush.exec S₂ z f₂).eval = v := by
  have h := (advantage_typedPushGame_of_eval_run_eq_pure h₁ h₂).trans hv
  rwa [typedPushGame, typedPushGame] at h

/-- **Exact `bZ`-query real-side and zero-budget ideal-side fuel sharpness:** on
`repeatPushProbeEnv (.inr (.inl ())) bZ`, the ideal run has exact threshold `ucPullBridgeFuel bZ 0`
(matching `reactiveSFESimOfBitOTExtBound = 0` when `Cset = Finset.univ` or
`maxRounds κ = 0 ∧ Cset = ∅`) and the real run has exact threshold `ucPullBridgeFuel bZ 1`, giving
advantage `1` iff `fuel₁ < ucPullBridgeFuel bZ 1` for `fuel₂ ≥ ucPullBridgeFuel bZ 0` (scheduler
timeout only, not a protocol attack). -/
theorem reactiveSFEOfBitOT_typedPush_unit_fuel_sharpness (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (Cset : Finset (Fin n)) (bZ κ : ℕ) (z : List Bool) :
    let q : RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n) := .inr (.inl ())
    let real := ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C)
      (dummyAdversary n _ _) Cset (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (reactiveSFESimOfBitOT n cfg C) Cset (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0 := by
  intro q real ideal
  have hR := eval_run_repeatPushProbeEnv_dummy (reactiveSFEProtocolOfBitOT n cfg C) Cset q κ z bZ
  have hI := eval_run_repeatPushProbeEnv_of_reply (fReactiveSFE n cfg F).toProtocol
    (reactiveSFESimOfBitOT n cfg C) Cset q κ z bZ fun ⟨sA, sD⟩ =>
      ⟨.inr (.inl ()), (sA, sD.normalizeCap (reactiveSFECap n cfg C κ)), rfl⟩
  refine ⟨hI.left, hI.right, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact adv_exec_of_run_pure (hR.left f₁ hf₁) (hI.right f₂ hf₂) (ite_eq_right (by decide))
  · exact adv_exec_of_run_pure (hR.right f₁ (Nat.le_of_not_lt hf₁)) (hI.right f₂ hf₂)
      (ite_eq_left rfl)

/-- **Exact `bZ`-query ideal-side `.abort` fuel sharpness (partial corruption):** for every nonempty
proper `Cset` (including `maxRounds κ = 0`, matching budget `1`), each `.abort` emits one ideal
query with no status poll, giving exact ideal threshold `ucPullBridgeFuel bZ 1` (scheduler timeout
only, not a protocol attack). -/
theorem reactiveSFEOfBitOT_typedPush_abort_fuel_sharpness {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (bZ κ : ℕ) (z : List Bool) :
    let q := reactiveSFEOfBitOTOuterQ (n := n) .abort
    let real := ucTypedPushSystem (reactiveSFEProtocolOfBitOT n cfg C)
      (dummyAdversary n _ _) Cset (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (reactiveSFESimOfBitOT n cfg C) Cset (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 1 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ < ucPullBridgeFuel bZ 1 then 1 else 0 := by
  intro q real ideal
  have hpiv : (pivot? Cset).isNone = false := by
    simp [pivot?, Finset.sdiff_nonempty.mpr fun hs =>
      hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))]
  have hR := (eval_run_repeatPushProbeEnv_dummy (reactiveSFEProtocolOfBitOT n cfg C)
    Cset q κ z bZ).right
  have hI := eval_run_repeatPushProbeEnv_of_forward (fReactiveSFE n cfg F).toProtocol
    (reactiveSFESimOfBitOT n cfg C) Cset q κ z bZ (fun _ _ => True) (fun _ _ _ _ => trivial)
    fun ⟨⟨sl, ⟨tl, mh⟩, sAG⟩, sD⟩ _ _ => by
      refine ⟨.inr .abort, fun _ => pure (.inr (.inr (.inr (.inl .ack))),
        ((sl, (tl, mh), { sAG with st := sAG.st.setAbortAll Cset }),
          { sD.normalizeCap (reactiveSFECap n cfg C κ) with aborted := true })), ?_,
        fun _ _ => ⟨_, _, rfl, trivial⟩⟩
      have hsim : simNetWord κ (reactiveSFECap n cfg C κ) Cset .abort sAG =
          .liftBind (.inr (.inr .abort)) fun _ =>
            pure (.ack, { sAG with st := sAG.st.setAbortAll Cset }) := by
        dsimp only [simNetWord, simAbortWord, AuthGMWSim.qIdealBack]
        simp only [hne0, hpiv, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc]
        exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => by cases x <;> rfl)
      have hH := reactiveSFESimOfBitOT_handle_outer cfg C κ Cset .abort sl tl mh sAG sD
      rw [hsim] at hH
      refine hH.trans ?_
      change _ <$> (reactiveSFESimHandle n cfg C κ Cset (.inr (.inr (.inr .abort))) sD >>= fun p =>
        pure ((AuthGMWNetR.ack, { sAG with st := sAG.st.setAbortAll Cset }), p.2)) = _
      dsimp only [reactiveSFESimHandle, reactiveSFESimBack, reactiveSFEBackQWire?]
      rw [ite_eq_right hneU, ite_eq_left hne0]
      rfl
  refine ⟨hI.left, hI.right, fun f₁ f₂ hf₁ => ?_⟩
  split_ifs with hf₂
  · exact adv_exec_of_run_pure (hR f₁ hf₁) (hI.left f₂ hf₂) (ite_eq_right (by decide))
  · exact adv_exec_of_run_pure (hR f₁ hf₁) (hI.right f₂ (Nat.le_of_not_lt hf₂)) (ite_eq_left rfl)

/-- **Fuel-deficit refutation of `ucTypedPushGame` indistinguishability:** no `ε κ r < 1` holds
on a test class admitting `repeatPushProbeEnv (.inr (.inl ())) bZ` when
`fuel₁ κ z < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuel₂ κ z` (scheduler timeout only,
not a protocol attack). -/
theorem not_reactiveSFEOfBitOT_typedPush_indist_of_fuel_lt (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool) {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {κ bZ : ℕ} {r : Resource}
    {Cset : Finset (Fin n)} {z : List Bool}
    (hW : Within κ r ⟨Cset, repeatPushProbeEnv (.inr (.inl ())) bZ, z⟩)
    (hf₁ : fuel₁ κ z < ucPullBridgeFuel bZ 1) (hf₂ : ucPullBridgeFuel bZ 0 ≤ fuel₂ κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (reactiveSFEProtocolOfBitOT n cfg C) (dummyAdversary n _ _) fuel₁)
        (ucTypedPushGame (fReactiveSFE n cfg F).toProtocol (reactiveSFESimOfBitOT n cfg C) fuel₂)
        Within ε := by
  intro h
  have h1 := h κ r _ hW
  rw [ucTypedPushGame, ucTypedPushGame, typedPushGame, typedPushGame] at h1
  obtain ⟨_, _, hadv⟩ := reactiveSFEOfBitOT_typedPush_unit_fuel_sharpness n cfg C F Cset bZ κ z
  exact ((((hadv (fuel₁ κ z) (fuel₂ κ z) hf₂).trans (ite_eq_left hf₁)).symm.le.trans
    h1).trans_lt hε).false

/-! ### Two-round stateful single-party honest completion (1-bit latch) -/

/-- Parameters of the two-round single-party 1-bit latch (`maxRounds = 2`,
`wState = wIn = wOut = 1`). -/
@[expose] def reactiveSFEOfBitOTLatchCfg : ReactiveSFEParams :=
  ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- Swap-wiring transition circuit `(st, x) ↦ (x, st)` for `reactiveSFEOfBitOTLatchCfg`: stores the
current input bit in the hidden state and outputs the previous round's hidden state bit. -/
@[expose] def reactiveSFEOfBitOTLatchCircuit :
    ReactiveSFECircuitFamily 1 reactiveSFEOfBitOTLatchCfg :=
  fun _ => Circuit.wiring Boolean.signature (![1, 0] : Fin 2 → Fin 2)

/-- Honest 45-query two-round single-party environment (4 party queries, 41 outer network queries,
0 coins) for `reactiveSFEOfBitOTLatchCircuit`: submits `[b₀]` in round `0`, schedules round `0`
(leaving next-state wire `6` unopened), reads `o₀`, submits `[b₁]` in round `1`, schedules round `1`
(copying `6` into `8` and chaining barrier `5` into `10`), reads `o₁`, and accepts iff
`o₀ = some (.output [false])` and `o₁ = some (.output [b₀])`. -/
@[expose] def reactiveSFEOfBitOTLatchEnv (b₀ b₁ : Bool) :
    Environment 1 ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ 1 ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR 1)) := fun _ _ =>
  let runL (l : List (AuthGMWNetQ 1)) acc :=
    l.foldr (fun q k => queryAdv (reactiveSFEOfBitOTOuterQ q) >>= fun _ => k) acc
  queryParty (0 : Fin 1) (.input 0 [b₀]) >>= fun _ =>
    runL [.initZero 0,
      .startWire 0 0 (.gate (.const false)), .finalizeWire 0 (.gate (.const false)),
      .startWire 0 1 (.input 0), .finishInputShare 0 1, .finalizeWire 1 (.input 0),
      .startWire 0 2 (.gate (.const false)), .finalizeWire 2 (.gate (.const false)),
      .startWire 0 3 (.gate (.xor 2 0)), .finalizeWire 3 (.gate (.xor 2 0)),
      .startWire 0 4 (.gate (.xor 3 1)), .finalizeWire 4 (.gate (.xor 3 1)),
      .startWire 0 5 (.gate (.xor 4 4)), .finalizeWire 5 (.gate (.xor 4 4)),
      .startWire 0 6 (.gate (.xor 1 5)), .finalizeWire 6 (.gate (.xor 1 5)),
      .startWire 0 7 (.gate (.xor 0 5)), .finalizeWire 7 (.gate (.xor 0 5)),
      .startOpen 0 5 0, .finalizeOpen 5 0, .startOpen 0 7 0, .finalizeOpen 7 0] <|
    queryParty (0 : Fin 1) (.query 0) >>= fun o₀ =>
    queryParty (0 : Fin 1) (.input 1 [b₁]) >>= fun _ =>
    runL [.startWire 0 8 (.gate (.xor 6 5)), .finalizeWire 8 (.gate (.xor 6 5)),
      .startWire 0 9 (.input 0), .finishInputShare 0 9, .finalizeWire 9 (.input 0),
      .startWire 0 10 (.gate (.xor 5 5)), .finalizeWire 10 (.gate (.xor 5 5)),
      .startWire 0 11 (.gate (.xor 10 8)), .finalizeWire 11 (.gate (.xor 10 8)),
      .startWire 0 12 (.gate (.xor 11 9)), .finalizeWire 12 (.gate (.xor 11 9)),
      .startWire 0 13 (.gate (.xor 12 12)), .finalizeWire 13 (.gate (.xor 12 12)),
      .startWire 0 15 (.gate (.xor 8 13)), .finalizeWire 15 (.gate (.xor 8 13)),
      .startOpen 0 13 0, .finalizeOpen 13 0, .startOpen 0 15 0, .finalizeOpen 15 0] <|
    queryParty (0 : Fin 1) (.query 1) >>= fun o₁ =>
      pure (match o₀, o₁ with
        | some (.output [false]), some (.output [x]) => x == b₀
        | _, _ => false)

private abbrev LatchSpec :=
  execSpec 1 ReactiveSFEInput (SFEOutput (List Bool)) (RRealQ 1) (RRealR 1)
private abbrev latchFold (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp LatchSpec Bool) :=
  l.foldr (fun q acc => queryAdv (reactiveSFEOfBitOTOuterQ q) >>= fun _ => acc) k

private theorem isCostBounded_latchEnv (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) (cS cP cA : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (reactiveSFEOfBitOTLatchEnv b₀ b₁ κ z) (41 * cA + 4 * cP) := by
  let cost := Sum.elim (fun _ : ℕ => cS)
    (Sum.elim (fun _ : Fin 1 × ReactiveSFEInput => cP) (fun _ : RRealQ 1 => cA))
  have hP (x) {k : _ → ProbOracleComp LatchSpec Bool} {m}
      (hk : ∀ o, OracleComp.IsCostBounded cost (k o) m) :
      OracleComp.IsCostBounded cost (queryParty (0 : Fin 1) x >>= k) (cP + m) :=
    (OracleComp.IsCostBounded.query (cost := cost) (.inr (.inl (0, x)))).bind hk
  have hL (l) {k : ProbOracleComp LatchSpec Bool} {m} (hk : OracleComp.IsCostBounded cost k m) :
      OracleComp.IsCostBounded cost (latchFold l k) (l.length * cA + m) := by
    induction l with
    | nil => simpa using hk
    | cons q _ ih =>
      refine ((OracleComp.IsCostBounded.query (cost := cost)
        (.inr (.inr (reactiveSFEOfBitOTOuterQ q)))).bind fun _ => ih).mono ?_
      simp only [cost, Sum.elim_inr, List.length_cons, Nat.succ_mul]
      omega
  refine (hP _ fun _ => hL _ (hP _ fun _ => hP _ fun _ => hL _ (hP _ fun _ => .pure _ 0))).mono ?_
  simp only [List.length_cons, List.length_nil]
  omega

/-- `reactiveSFEOfBitOTLatchEnv b₀ b₁` makes at most `45` total calls (and no private coins). -/
theorem isQueryBounded_reactiveSFEOfBitOTLatchEnv (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (reactiveSFEOfBitOTLatchEnv b₀ b₁ κ z) 45 :=
  (isCostBounded_latchEnv b₀ b₁ κ z 1 1 1).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

private noncomputable abbrev latchP :=
  reactiveSFEProtocolOfBitOT 1 reactiveSFEOfBitOTLatchCfg reactiveSFEOfBitOTLatchCircuit
private abbrev latchF :=
  (fReactiveSFECircuitFamily 1 reactiveSFEOfBitOTLatchCfg reactiveSFEOfBitOTLatchCircuit).toProtocol
private noncomputable abbrev latchS :=
  reactiveSFESimOfBitOT 1 reactiveSFEOfBitOTLatchCfg reactiveSFEOfBitOTLatchCircuit

private def latchOkQ : AuthGMWNetQ 1 → Bool
  | .startWire _ _ (.gate (.and _ _)) | .finalizeWire _ (.gate (.and _ _)) => false
  | .initZero _ | .finishInputShare _ _ | .startOpen _ _ _ | .finalizeOpen _ _
  | .startWire _ _ _ | .finalizeWire _ _ => true | _ => false

private def latchConst {α : Type} (a : α) : ProbOracleComp (AuthGMWSubSpec 1) α → Prop
  | .pure x => x = a | .liftBind (.inl _) _ => False
  | .liftBind (.inr _) k => ∀ r, latchConst a (k r)

private abbrev latchM (κ : ℕ) := corruptRouter (∅ : Finset (Fin 1))
  (compose (reactiveSFEHybrid 1 reactiveSFEOfBitOTLatchCfg reactiveSFEOfBitOTLatchCircuit)
    (authGMWWordProtocolOfBitOT 1 (fun _ => 16)) κ ∅)

private def latchPure : ProbComp Bool → Bool | .pure b => b | _ => false

private def latchOkProg : ProbOracleComp LatchSpec Bool → Prop
  | .pure _ => True | .liftBind (.inl _) _ => False
  | .liftBind (.inr (.inl _)) k => ∀ o, latchOkProg (k o)
  | .liftBind (.inr (.inr (.inr (.inr (.inr (.outer q)))))) k =>
    latchOkQ q = true ∧ ∀ r, latchOkProg (k r) | .liftBind (.inr (.inr _)) _ => False

open AuthGMWWordState Finset List in
private theorem latch_net_const (q) (hq : latchOkQ q = true) (st : HybridState 1) :
    ∃ st', ∀ k, latchConst (.ack, st') (netHandleWord k 16 ∅ q st) := by
  rcases q with i | ⟨i, w, o | (_ | _ | _ | _)⟩ | ⟨i, w⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | ⟨w, o | (_ | _ | _ | _)⟩ | ⟨i, w, r⟩ | _ | ⟨w, r⟩ | _ <;> cases hq
  all_goals simp only [netHandleWord, netInitZero, netStartWire, netFinishInput, netFinalizeWire,
    partyCanFinalize, netStartOpen, netFinalizeOpen, wireOpAsInput, wireOpAsAnd, mpGMWGateOpen,
    authGMWForPeers, authGMWQueryPairAllPeers, notMem_empty,
    ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte, pure_bind, Option.isSome_none,
    show ∀ a b : Fin 1, (a = b) = True from fun a b => eq_true (Subsingleton.elim a b),
    finRange_succ, finRange_zero, map_nil, foldlM_cons, foldlM_nil]
  all_goals split_ifs <;> (try contradiction) <;>
    try first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ _ => rfl⟩
  rcases (st.party i).wireCmdAt 16 w with _ | (_ | _) <;>
    first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ => rfl⟩

private theorem latch_prog_kappa (p : ProbOracleComp LatchSpec Bool) (hp : latchOkProg p) h st :
    ∃ b, ∀ k s, ∃ t, (latchM k).runFrom p (h, (st, s)) = pure (b, t) := by
  let rec hrunC {k} {a : AuthGMWNetR × HybridState 1} (q) (hq : latchConst a q) (s) :
      ∃ s', (hetSessionRouter ∅ fun j => authGMWSubFamilyOfBitOT 1 (fun _ => 16) j k ∅).runFrom
        (liftHetMultiParty (q >>= fun y => pure ((Sum.inl y.1 : AuthGMWOfBitOTCompNetR 1), y.2)))
        s = pure ((Sum.inl a.1, a.2), s') := match q, hq with
    | .pure _, hq => ⟨s, hq ▸ rfl⟩ | .liftBind (.inl _) _, hq => hq.elim
    | .liftBind (.inr ⟨⟨0, _⟩, _, _⟩) c, hq => hrunC (c _) (hq _) _
  let rec hparty {α} (q : ProbOracleComp (partySpec 1 (AuthGMWInput 1) AuthGMWOutput) α)
      (hq : q.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) 0) (st : HybridState 1) :
      ∃ a st', ∀ k s, (corruptRouter ∅ (authGMWWordProtocolOfBitOT 1 (fun _ => 16) k ∅)).runFrom
        (liftParty q) (st, s) = pure (a, (st', s)) := match q, hq with
    | .pure a, _ => ⟨a, st, fun _ _ => rfl⟩ | .liftBind (.inl _) _, hq => nomatch hq
    | .liftBind (.inr (i, cmd)) c, hq => hparty (c ((st.party i).stepInput 16 i cmd).1)
        ((OracleComp.IsCostBounded.liftBind_iff.mp hq).right _)
        (st.updParty i ((st.party i).stepInput 16 i cmd).2)
  induction p generalizing h st with
  | pure b => exact ⟨b, fun _ _ => ⟨_, rfl⟩⟩
  | liftBind u c ih =>
    rcases u with _ | (⟨i, x⟩ | q) <;> try exact hp.elim
    · obtain ⟨⟨o, h'⟩, st', hs⟩ := hparty ((reactiveSFEHybridHandle 1 reactiveSFEOfBitOTLatchCfg
        reactiveSFEOfBitOTLatchCircuit 0 (.inl (i, x))).run h) (by cases x <;> dsimp only
          [reactiveSFEHybridHandle, StateT.run] <;> split_ifs <;> first | exact .pure _ 0 |
          exact ((OracleComp.IsCostBounded.mapM (n := 0) fun _ _ => .query (Sum.inr _)).bind
            fun _ => .pure _ 0).mono (by simp)) st
      obtain ⟨b, hb⟩ := ih o (hp o) h' st'
      exact ⟨b, fun k s => ⟨(hb k s).choose, (congrArg (fun m => (Equiv.prodAssoc _ _ _ <$> m) >>=
        fun y => (latchM k).runFrom (c y.1) y.2) (hs k s)).trans (hb k s).choose_spec⟩⟩
    · rcases q with _ | (_ | (_ | (q | _))) <;> try exact hp.elim
      obtain ⟨st', hnc⟩ := latch_net_const q hp.left st
      obtain ⟨b, hb⟩ := ih (.inr (.inr (.inr (.inl .ack)))) (hp.right _) h st'
      exact ⟨b, fun k s => let ⟨s', hs'⟩ := hrunC _ (hnc k) s
        let S := (corruptRouter ∅ (authGMWWordProtocolOfBitOT 1 (fun _ => 16) k ∅)).State
        ⟨(hb k s').choose, (congrArg (fun m : ProbOracleComp _ (AuthGMWOfBitOTCompNetR 1 × S) =>
          ((Equiv.prodAssoc _ _ S <$> ((m >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun p =>
            pure ((Sum.inr p.1, h), p.2))) >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun y =>
            (latchM k).runFrom (c y.1) y.2) (congrArg _ hs')).trans (hb k s').choose_spec⟩⟩

/-- Pull-model two-round stateful honest completeness of `reactiveSFEProtocolOfBitOT` on the
single-party 1-bit latch (`n = 1`, `maxRounds = 2`, `wState = wIn = wOut = 1`, `Cset = ∅`): the real
run accepts with probability `1` (`[false]` in round `0`, `[b₀]` in round `1`) for all `κ` and `z`.
-/
theorem eval_exec_reactiveSFEOfBitOT_latch (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (reactiveSFEProtocolOfBitOT 1 reactiveSFEOfBitOTLatchCfg
        reactiveSFEOfBitOTLatchCircuit) (dummyAdversary 1 _ _) ∅
        (reactiveSFEOfBitOTLatchEnv b₀ b₁) κ z).eval = PMF.pure true := by
  let rec hokS : ∀ qs k, qs.all latchOkQ = true → latchOkProg k → latchOkProg (latchFold qs k)
    | [], _, _, hk => hk | _ :: _, _, h, hk =>
      ⟨((Bool.and_eq_true _ _).mp h).left, fun _ => hokS _ _ ((Bool.and_eq_true _ _).mp h).right hk⟩
  obtain ⟨b, hb⟩ := latch_prog_kappa (reactiveSFEOfBitOTLatchEnv b₀ b₁ 0 []) (fun _ =>
    hokS _ _ (by decide) fun _ _ => hokS _ _ (by decide) fun _ => trivial) [] {}
  have hex k z' : (UC.exec latchP (dummyAdversary 1 _ _) ∅
      (reactiveSFEOfBitOTLatchEnv b₀ b₁) k z').eval = PMF.pure b := by
    rw [exec_dummyAdversary, latchP, reactiveSFEProtocolOfBitOT,
      show reactiveSFECap 1 _ _ = fun _ => 16 from funext fun _ => rfl]
    change ((latchM k).run (reactiveSFEOfBitOTLatchEnv b₀ b₁ 0 [])).eval = PMF.pure b
    obtain ⟨s, hs⟩ : ∃ s, (latchM k).init = pure (([], ({}, s)) : (latchM k).State) := ⟨_, rfl⟩
    let st0 : (latchM k).State := ([], ({}, s))
    rw [Machine.eval_run_eq_bind_closeEval, show (latchM k).init = pure st0 from hs,
      ProbComp.eval_pure, PMF.pure_bind, (hb k s).choose_spec, Machine.closeEval_pure, PMF.pure_map]
  have hv := (show ∀ x y : Bool, latchPure (UC.exec latchP (dummyAdversary 1 _ _) ∅
    (reactiveSFEOfBitOTLatchEnv x y) 0 []) = true by decide +kernel) b₀ b₁
  cases he : UC.exec latchP (dummyAdversary 1 _ _) ∅ (reactiveSFEOfBitOTLatchEnv b₀ b₁) 0 [] <;>
    simp only [he, latchPure, Bool.false_eq_true] at hv
  exact (hex κ z).trans ((hex 0 []).symm.trans (he ▸ hv ▸ ProbComp.eval_pure true))

/-- **Two-round stateful honest completion and exact real-side fuel threshold:** on the single-party
1-bit latch (`n = 1`, `Cset = ∅`), the real run times out for `fuel ≤ 172` and outputs `some true`
for `fuel ≥ 173` (`< ucPullBridgeFuel 45 1 = 181`), while the ideal run outputs `some true` from
`255` on (`< ucPullBridgeFuel 45 2 = 271`). Because `pairCount 1 = 0`, pairwise bit-OT traffic and
AND-gate sacrifice are not exercised. -/
theorem eval_run_ucTypedPushSystem_reactiveSFEOfBitOT_latch_threshold
    (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (reactiveSFEProtocolOfBitOT 1 reactiveSFEOfBitOTLatchCfg
      reactiveSFEOfBitOTLatchCircuit) (dummyAdversary 1 _ _) ∅
      (reactiveSFEOfBitOTLatchEnv b₀ b₁) κ
    let ideal := ucTypedPushSystem (fReactiveSFECircuitFamily 1 reactiveSFEOfBitOTLatchCfg
      reactiveSFEOfBitOTLatchCircuit).toProtocol
      (reactiveSFESimOfBitOT 1 reactiveSFEOfBitOTLatchCfg reactiveSFEOfBitOTLatchCircuit) ∅
      (reactiveSFEOfBitOTLatchEnv b₀ b₁) κ
    (∀ fuel, fuel ≤ 172 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 173 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 255 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 255 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 172 then 1 else 0 := by
  intro real ideal
  have hr := eval_exec_reactiveSFEOfBitOT_latch b₀ b₁ κ z
  have hi : (UC.exec latchF latchS ∅ (reactiveSFEOfBitOTLatchEnv b₀ b₁) κ z).eval =
      PMF.pure true := by
    have heq := eval_exec_reactiveSFEOfBitOT_eq_of_le_one le_rfl _ _
      (F := fun p => Cslib.Complexity.evalCircuitOutputs
        (reactiveSFEOfBitOTLatchCircuit p.1).code p.2)
      (reactiveSFECircuitFamily_eval_eq _ κ) (dummyAdversary 1 _ _) ∅
      (reactiveSFEOfBitOTLatchEnv b₀ b₁) z
    rwa [exec_compSim, absorbAdversary_dummy, hr, eq_comm] at heq
  have hminL (l) {k : ProbOracleComp LatchSpec Bool} {m} (hk : HasMinDummySteps k m) :
      HasMinDummySteps (latchFold l k) (4 * l.length + m) := by
    induction l with
    | nil => simpa using hk
    | cons _ _ ih =>
      exact HasMinDummyStepsFor.query_adv fun _ => by
        simpa only [HasMinDummySteps, List.length_cons, Nat.mul_succ,
          show ∀ a, a + 4 + m - 4 = a + m from fun _ => by omega] using ih
  have hmin : HasMinDummySteps (reactiveSFEOfBitOTLatchEnv b₀ b₁ κ z) 172 :=
    HasMinDummyStepsFor.query_party fun _ => hminL _ (m := 82)
      (HasMinDummyStepsFor.query_party fun _ => HasMinDummyStepsFor.query_party fun _ =>
        hminL _ (m := 2) (HasMinDummyStepsFor.query_party fun _ =>
          HasMinDummyStepsFor.pure_zero _))
  have hlo (f) (hf : f ≤ 172) : (TypedPush.run real z f).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ _ κ z hmin hf
  have hhi (f) (hf : 173 ≤ f) : (TypedPush.run real z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost latchP (dummyAdversary 1 _ _) ∅ _ κ z
      (isCostBounded_latchEnv b₀ b₁ κ z 0 2 4) (Machine.isExtQueryBounded_id _) hf, hr,
      PMF.pure_map]
  have hid (f) (hf : 255 ≤ f) : (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    have hS : (latchS κ ∅).IsExtQueryBounded 2 :=
      (isExtQueryBounded_reactiveSFESimOfBitOT_iff 1 _ _ κ ∅ 2).mpr
        (by decide : reactiveSFESimOfBitOTExtBound 2 1 (∅ : Finset (Fin 1)) ≤ 2)
    rw [eval_run_ucTypedPushSystem_of_cost latchF latchS ∅ _ κ z
      (isCostBounded_latchEnv b₀ b₁ κ z 0 2 6) hS hf, hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact adv_exec_of_run_pure (hlo f₁ hf₁) (hid f₂ hf₂) (ite_eq_right (by decide))
  · exact adv_exec_of_run_pure (hhi f₁ (by omega)) (hid f₂ hf₂) (ite_eq_left rfl)

/-! ### Closed non-vacuity and boundary instances -/

private abbrev swapCircuit2 : Circuit Boolean.signature (1 + 2 * 1) (1 + 2 * 1) :=
  Circuit.wiring Boolean.signature ![1, 0, 2]
private abbrev exC2 : ReactiveSFECircuitFamily 2 reactiveSFEOfBitOTLatchCfg := fun _ => swapCircuit2
private abbrev exD2 := dummyAdversary 2 (RRealQ 2) (RRealR 2)

/-- Non-vacuity of `Profile.execCut` and both `IsPPT` lifts at `n = 2`, `{1}`. -/
private example :
    let cfg := reactiveSFEOfBitOTLatchCfg
    let port := reactiveSFEOfBitOTRealNetPort 2
    let Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    let S := compSim (reactiveSFESimOfBitOT 2 cfg exC2) exD2
    let rE κ z := TypedPush.exec
      (ucTypedPushSystem (reactiveSFEProtocolOfBitOT 2 cfg exC2) exD2 {1} Z κ) z 1
    let iE κ z := TypedPush.exec
      (ucTypedPushSystem (fReactiveSFECircuitFamily 2 cfg exC2).toProtocol S {1} Z κ) z 1
    (Computational.Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) port
        (fReactiveSFECircuitFamily 2 cfg exC2).toProtocol).Tests (reactiveSFEPartyPort 2) port S {1}
        Z ∧ Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  intro cfg port Z S rE iE
  have hD := reactiveSFEOfBitOTExecCutSource_eligible_dummy 2
  have hZ : Z.IsPPT (reactiveSFEPartyPort 2) port := (ComputableInPolyTime.const true).isOraclePPTOn
  have hc : HasPolyRequestCost (reactiveSFEPartyPort 2) port Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  let exF (p : ℕ × List Bool) := Cslib.Complexity.evalCircuitOutputs (exC2 p.1).code p.2
  obtain ⟨_, hwit⟩ := ucTypedPush_reactiveSFEOfBitOT_execCut_witness_of_syncBarrier 2 exC2
    (.const 2) (.const 1) (.const 1) (.const swapCircuit2.code) (F := exF)
    (reactiveSFECircuitFamily_eval_eq exC2) port hD
  obtain ⟨hT, hcl⟩ := hwit {1} Z ⟨hZ, hc⟩
  have hZq (_ : ℕ) (_ : List Bool) : ProbOracleComp.IsQueryBounded (Z 0 []) 0 := .pure true 0
  have hDq (_ : ℕ) : (exD2 0 {1}).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  exact ⟨hT, hcl hZq hDq (fun _ _ => le_rfl) (fun _ _ => le_rfl),
    isPPT_real_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost 2 exC2 (.const 2) (.const 1)
      (.const 1) (.const swapCircuit2.code) hD.left hD.right.requestCostBounded {1} hZ hc hZq hDq
      fun _ _ => le_rfl,
    isPPT_ideal_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost 2 exC2 (.const 2) (.const 1)
      (.const 1) (.const swapCircuit2.code) (F := exF) (reactiveSFECircuitFamily_eval_eq exC2)
      hD.left hD.right.requestCostBounded {1} hZ hc hZq hDq fun _ _ => le_rfl⟩

/-- Budget table across all regimes, sharpness at `{1}`, error `< 1`, and `4`-step refutation. -/
private example (z : List Bool) :
    let cfg := reactiveSFEOfBitOTLatchCfg
    let π := reactiveSFEProtocolOfBitOT 2 cfg exC2
    let F := (fReactiveSFECircuitFamily 2 cfg exC2).toProtocol
    let S := reactiveSFESimOfBitOT 2 cfg exC2
    reactiveSFESimOfBitOTExtBound 2 1 (Finset.univ : Finset (Fin 2)) = 0 ∧
      reactiveSFESimOfBitOTExtBound 0 1 (∅ : Finset (Fin 2)) = 0 ∧
      reactiveSFESimOfBitOTExtBound 0 1 ({1} : Finset (Fin 2)) = 1 ∧
      reactiveSFESimOfBitOTExtBound 2 1 (∅ : Finset (Fin 2)) = 2 ∧
      reactiveSFESimOfBitOTExtBound 2 0 ({1} : Finset (Fin 2)) = 2 ∧
      reactiveSFESimOfBitOTExtBound 2 1 ({1} : Finset (Fin 2)) = 3 ∧
      reactiveSFESimOfBitOTExtBound 2 1 ({0, 1, 2} : Finset (Fin 4)) = 4 ∧
      reactiveSFEOfBitOTMidSimExtBound 2 (∅ : Finset (Fin 2)) = 1 ∧
      reactiveSFEOfBitOTMidSimExtBound 2 ({0, 1} : Finset (Fin 3)) = 4 ∧
      ¬ (S 0 {1}).IsExtQueryBounded 2 ∧ (∃ κ, reactiveSFEOfBitOTErr 2 cfg exC2 κ 1 < 1) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π exD2 fun _ _ => 4) (ucGame F S)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro cfg π F S
  have hneg := negligible_reactiveSFEOfBitOTErr 2 exC2
    (computableInPolyTime_reactiveSFECap_unary 2 (.const 2) (.const 1) (.const 1)
      (.const swapCircuit2.code)).polynomiallyBounded (.const 1)
  have hlt : ∃ κ, reactiveSFEOfBitOTErr 2 cfg exC2 κ 1 < 1 := by
    simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, fun h => absurd ((isExtQueryBounded_reactiveSFESimOfBitOT_iff 2 cfg exC2 0 {1} 2).mp
      h) (by decide), hlt,
    not_ucTypedPushGame_indistinguishableWithin_four π F S (κ := 0) (r := ()) (C := {1})
      (q := reactiveSFEOfBitOTOuterQ .abort) (z := z) trivial (by norm_num)⟩

/-- Multi-query (`bZ = 2`) fuel-deficit instances at `n = 2`: unit refutation at `(8, 5)` under
`ucWithinCalls`, and `.abort` at `maxRounds = 0` and `(9, 8)`. -/
private example (z : List Bool) :
    let cfg := reactiveSFEOfBitOTLatchCfg
    let cfg0 : ReactiveSFEParams := { cfg with maxRounds := fun _ => 0 }
    let C20 : ReactiveSFECircuitFamily 2 cfg0 := fun _ => swapCircuit2
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (reactiveSFEProtocolOfBitOT 2 cfg exC2) (dummyAdversary 2 _ _)
          fun _ _ => 8)
        (ucTypedPushGame (fReactiveSFE 2 cfg Prod.snd).toProtocol
          (reactiveSFESimOfBitOT 2 cfg exC2) fun _ _ => 5) ucWithinCalls (fun _ _ => 1 / 2) ∧
      Game.advantage (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBitOT 2 cfg0 C20)
          (dummyAdversary 2 _ _) {1}
          (repeatPushProbeEnv (reactiveSFEOfBitOTOuterQ (n := 2) .abort) 2) 0) z 9).eval
        (TypedPush.exec (ucTypedPushSystem (fReactiveSFE 2 cfg0 Prod.snd).toProtocol
          (reactiveSFESimOfBitOT 2 cfg0 C20) {1}
          (repeatPushProbeEnv (reactiveSFEOfBitOTOuterQ (n := 2) .abort) 2) 0) z 8).eval = 1 := by
  intro cfg cfg0 C20
  have ha := (reactiveSFEOfBitOT_typedPush_abort_fuel_sharpness cfg0 C20 Prod.snd
    (Cset := {1}) (by decide) (by decide) 2 0 z).right.right 9 8 (by decide)
  have hW : ucWithinCalls 0 2 (⟨{1}, repeatPushProbeEnv (.inr (.inl ())) 2, z⟩ :
      UCTest 2 ReactiveSFEInput (SFEOutput (List Bool)) (RRealQ 2) (RRealR 2)) :=
    repeatPushProbeEnv_isQueryBounded _ 2 0 z
  exact ⟨not_reactiveSFEOfBitOT_typedPush_indist_of_fuel_lt 2 cfg exC2 Prod.snd (κ := 0) (bZ := 2)
      (r := 2) (Cset := {1}) (z := z) hW (by decide) (by decide) (by norm_num),
    ha.trans (ite_eq_left (by decide))⟩

/-- Boundary witness: `n = 0` exact equality at `(5, 3)`, `n = 1` latch (`173 < 181`, `255 < 271`),
and `exists_ucTypedPush_reactiveSFEOfBitOT_of_syncBarrier` on `Prod.snd`. -/
private example (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let cfg0 : ReactiveSFEParams := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let C0 : ReactiveSFECircuitFamily 0 cfg0 := fun _ => Circuit.wiring Boolean.signature id
    let D0 := dummyAdversary 0 (RRealQ 0) (RRealR 0)
    let Z0 := pushProbeEnv (n := 0) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (AdvR := RRealR 0) (.inr (.inl ()))
    (TypedPush.exec (ucTypedPushSystem (reactiveSFEProtocolOfBitOT 0 cfg0 C0) D0 ∅ Z0 κ) z 5).eval =
        (TypedPush.exec (ucTypedPushSystem (fReactiveSFECircuitFamily 0 cfg0 C0).toProtocol
          (compSim (reactiveSFESimOfBitOT 0 cfg0 C0) D0) ∅ Z0 κ) z 3).eval ∧
      173 < ucPullBridgeFuel 45 1 ∧ 255 < ucPullBridgeFuel 45 2 ∧
      (TypedPush.run (ucTypedPushSystem (reactiveSFEProtocolOfBitOT 1 reactiveSFEOfBitOTLatchCfg
        reactiveSFEOfBitOTLatchCircuit) (dummyAdversary 1 _ _) ∅
        (reactiveSFEOfBitOTLatchEnv b₀ b₁) κ) z 173).eval = PMF.pure (some true) ∧
      ∃ C : ReactiveSFECircuitFamily 2 reactiveSFEOfBitOTLatchCfg,
        ComputableInPolyTime (fun k => (C k).code) encUnary Boolean.encCode := by
  intro cfg0 C0 D0 Z0
  obtain ⟨_, _, _, _, heq⟩ := ucTypedPush_reactiveSFEOfBitOT_concrete_bound_of_syncBarrier 0 cfg0 C0
    D0 κ (F := fun p => Cslib.Complexity.evalCircuitOutputs (C0 p.1).code p.2)
    (reactiveSFECircuitFamily_eval_eq C0 κ) ∅ Z0 z (bZ := 1) (tA := 1) (fuel₁ := 5)
    (fuel₂ := 3) ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) (Machine.isExtQueryBounded_id _) (by decide)
    (by decide : ucPullBridgeFuel 1 (1 * reactiveSFESimOfBitOTExtBound 0 0
      (∅ : Finset (Fin 0))) ≤ 3)
  obtain ⟨_, hhi, _⟩ := eval_run_ucTypedPushSystem_reactiveSFEOfBitOT_latch_threshold b₀ b₁ κ z
  obtain ⟨C, hcode, _⟩ := exists_ucTypedPush_reactiveSFEOfBitOT_of_syncBarrier 2
    (cfg := reactiveSFEOfBitOTLatchCfg) (F := Prod.snd) (.const 2) (.const 1) (.const 1) (.const 1)
    (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨heq (by decide), by decide, by decide, hhi 173 le_rfl, C, hcode⟩

end Cslib.Crypto.Protocols.UC

end
