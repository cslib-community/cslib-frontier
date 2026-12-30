/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFETwoParty.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.RunsTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of Two-Party Polynomial-Time SFE

Original intermediate steps toward `#1212` and `#5285`, not OT completeness and not unrestricted
`Computational.Realizes` or `Computational.BoundedEmulation`. This module transfers the two-party
malicious GMW realizations of `fsfePolyTime 2 wIn wOut F`, for every deterministic polynomial-time
`F` with unary-computable widths, from the pull model of `PolyTimeSFETwoParty` into the statically
typed three-role pull-to-push bridge `ucTypedPushSystem` (`ucTypedPushGame`), over each of
`(fHCom2Word, fMulOTWord)`, `(fHComAndWord, fMulOTWord)`, and `fot Bool` alone. It uses the shared
simulator budget and fuel thresholds of `TypedPushPolyTimeSFETwoParty.Budgets`.

## Model and scope

All results with the suffix `_of_syncBarrier` inherit the boundaries of `PolyTimeSFETwoParty`:

* **Pull-bridge embedding.** Statements concern `ucTypedPushSystem π A Cset Z κ`, which wraps
  pull-model components (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`). Native `PushComponent`
  adversaries, native `EnvComponent` environments, adaptive corruptions, and equivalence with ITM UC
  [Canetti2020] are outside scope.
* **Protocol stand-ins (`#1212`).** Two parties, one session, static corruption, deterministic `F`,
  local (simulator-emulated) ideal subroutines with inline authenticated channels, the monolithic
  synchronous `AGMWNetQ.finalizeWire` activation, and the `Finset.Nonempty`-gated `AGMWNetQ.abort`.
  No hardness assumption is used.
* **Fuel.** When `Z κ z` makes at most `bZ` external queries and each activation of `A κ Cset` at
  most `tA`, the real run completes by `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset)`. The two schedules are independent, and
  private coins are not charged.
* **Pointwise layer.** The concrete bounds hold for every circuit family `C` computing `F`, all
  (possibly unbounded) adversaries and environments, and all four corruption sets. The errors over
  `fHCom2Word` and `fHComAndWord` do not depend on the number of calls; over `fot Bool` the error is
  indexed by `max tA 1 * bZ` and is call-independent unless `Cset = {1}`.
* **Profile layer (`#5293`).** `Profile.execCut` transfers restrict adversaries to
  `SteadyAdversaryAdmissible`, environments to `HasPolyRequestCost` (over all reply sequences), and
  auxiliary-input samplers to uniform strict PPT; `Computational.ExecCap` is certified on the
  pull-model ideal execution. The sampled bounds over `fHCom2Word` and `fHComAndWord` target the
  uncapped `maliciousGMWCircuitFamilyRuntimeTarget`; the one over `fot Bool` targets
  `Profile.execCut`. The `IsPPT encBool` output laws need `AdversaryRequestCostBounded` instead of
  steadiness and transfer by equality of output distributions, not by a Turing machine executing the
  push scheduler.
* **Honest runs.** `maliciousGMW2SubmitEnv` exercises the honest submission phase at `Cset = ∅`
  only: both parties submit inputs of any length and observe that no output is released before the
  adversary schedules delivery. Completion of an honest run through wire evaluation, private
  openings, and output delivery is not proved here for any of the three protocols.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2SubmitEnv`: four-query honest submission environment.

## Main results

* `UC.exists_ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_of_syncBarrier`,
  `UC.exists_ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_of_syncBarrier`,
  `UC.exists_ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_of_syncBarrier`: for every
  polynomial-time `F`, one uniform circuit family whose protocol is strict PPT, has negligible
  error, and satisfies the `Profile.execCut` transfer below for every control port and eligible
  adversary.
* `UC.ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_execCut_witness_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_execCut_witness_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_execCut_witness_of_syncBarrier`: asymptotic
  `Profile.execCut` transfers with `compSim` simulators fixed before `Cset` and `Z`.
* `UC.ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_sampled_bound_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_sampled_bound_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_sampled_bound_of_syncBarrier`: concrete bounds
  averaged over a sampler, with query and fuel bounds only on its support.
* `UC.isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHCom2_fsfePolyTime_of_cost`,
  `UC.isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_of_cost`,
  `UC.isPPT_exec_ucTypedPushSystem_maliciousGMW2OfBitOT_fsfePolyTime_of_cost`: strict-PPT real and
  ideal output laws.
* `UC.ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_concrete_bound_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_concrete_bound_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_concrete_bound_of_syncBarrier`: zero timeout
  probability and pointwise statistical bounds, with exact equality over `fHComAndWord` when both
  parties share corruption status.
* `UC.ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_indistinguishableWithin_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_indistinguishableWithin_of_syncBarrier`,
  `UC.ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_indistinguishableWithin_of_syncBarrier`:
  `Game.IndistinguishableWithin` transfers over any resource type and admission predicate.
* `UC.eval_run_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_submit`: the honest submission
  run over `fHComAndWord`, with exact real fuel threshold `9`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: secure evaluation of polynomial-time functions by circuits, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared pull-to-push transport -/

section Transport

variable {N M Q R : Type} {π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M}
  {ideal : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
    (SFEBackdoorReply 2)}
  {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
  {D : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
    (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)}

private abbrev Budgeted (D : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) N)
    (RoutedNetR (SFEOutput (List Bool)) M) (GMWCircuitFamilyIdealQ 2)
    (GMWCircuitFamilyIdealR 2)) : Prop :=
  ∀ κ Cset, (D κ Cset).IsExtQueryBounded (maliciousGMW2SimExtBound Cset)

-- Zero timeout probability and pull-model output laws at sufficient separate fuels.
private theorem push_eq_pull (hD : Budgeted D) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem π A Cset Z κ) z fuel₁).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z fuel₂).eval none = 0 ∧
      (TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z fuel₁).eval =
        (UC.exec π A Cset Z κ z).eval ∧
      (TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z fuel₂).eval =
        (UC.exec ideal (compSim D A) Cset Z κ z).eval :=
  have hS := hA.comp (hD κ Cset)
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hS hfuel₂⟩

private theorem push_of_concreteWitness {Res₁ Res₂ : Type*}
    {src : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R
      Res₁}
    {tgt : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R Res₂}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0} (hD : Budgeted D)
    (w : Computational.ConcreteWitness src tgt π ideal A (compSim D A) Φ ε)
    {κ : ℕ} {r : Res₁} {Cset : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    {draw : Computational.Sampler} (hT : src.tester κ r A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    tgt.adversary (compSim D A) ∧ tgt.tester κ (Φ κ r) (compSim D A) Cset Z draw ∧
      Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
        (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤ ε κ r := by
  have hS : ((compSim D A) κ Cset).IsExtQueryBounded (tA * maliciousGMW2SimExtBound Cset) :=
    hA.comp (hD κ Cset)
  refine ⟨w.eligible, w.carry κ r Cset Z draw hT, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hA
      (fun z hz => ⟨bZ z, hZ z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw hS
      (fun z hz => ⟨bZ z, hZ z hz, hfuel₂ z hz⟩)]
  exact w.bound κ r Cset Z draw hT

private theorem push_of_witness {ctl : WordPort Q R}
    {src : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
    {tgt : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
      (SFEBackdoorReply 2) Q R} (hD : Budgeted D)
    (w : Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt π ideal A (compSim D A)) :
    tgt.Eligible ctl (compSim D A) ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R),
        src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
        tgt.Tests (sfeFamilyPartyPort 2) ctl (compSim D A) Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
            (fun κ z =>
              TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) :=
  ⟨w.eligible, fun Cset Z hT => ⟨w.carry Cset Z hT, fun hZ hA h₁ h₂ =>
    typedPush_of_close_two_fuel (w.close Cset Z hT) hZ hA
      (fun κ => (hA κ).comp (hD κ Cset)) h₁ h₂⟩⟩

private theorem runtimeWitness_fsfePolyTime {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)} {ctl : WordPort Q R}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {src : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R
      Computational.RuntimeBudget} {err : ℕ → ℝ≥0}
    (w : Computational.ConcreteWitness src (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) π
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A (compSim D A) (fun _ b => b)
      (fun κ _ => err κ)) :
    Computational.ConcreteWitness src (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) π
      (fsfePolyTime 2 wIn wOut F).toProtocol A (compSim D A) (fun _ b => b)
      (fun κ _ => err κ) := by
  simpa only [add_zero] using w.trans (Computational.ConcreteWitness.of_eval_eq
    (Φ := fun _ b => b) w.eligible (fun _ _ _ _ _ h => h)
    (fun Cset Z κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z))

end Transport

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-! ### Concrete pointwise and `Game.IndistinguishableWithin` transfers -/

section Pointwise

variable (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}

/-- **Concrete `UC.TypedPush` realization of `fsfePolyTime` over `(fHCom2Word, fMulOTWord)`**
(synchronous-barrier stand-in, `#1212`): for every circuit computing `F` at `κ`, adversary,
environment, and corruption set, both runs have zero timeout probability at sufficient separate
fuels and their advantage is at most `maliciousGMW2CircuitFamilyOfHCom2Err`. When both parties share
corruption status, only the committed-AND soundness term remains. -/
theorem ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_concrete_bound_of_syncBarrier {κ : ℕ}
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂) :
    let real :=
      ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ ∧
      (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C)) κ : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro real ideal
  obtain ⟨h₁, h₂, hr, hi⟩ := push_eq_pull
    (π := maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
    (ideal := (fsfePolyTime 2 wIn wOut F).toProtocol)
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) Cset Z κ z hZ hA
    hfuel₁ hfuel₂
  rw [hr, hi, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC]
  exact ⟨h₁, h₂, advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le wIn wOut C A Cset Z κ z,
    fun h => advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff wIn wOut C A h Z κ z⟩

/-- **Concrete `UC.TypedPush` realization of `fsfePolyTime` over `(fHComAndWord, fMulOTWord)`**
(synchronous-barrier stand-in, `#1212`): for every circuit computing `F` at `κ`, adversary,
environment, and corruption set, both runs have zero timeout probability at sufficient separate
fuels and their advantage is at most `maliciousGMW2CircuitFamilyOfHComAndErr`. When both parties
share corruption status, the two output distributions are equal. -/
theorem ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_concrete_bound_of_syncBarrier {κ : ℕ}
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂) :
    let real :=
      ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ ∧
      (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  obtain ⟨h₁, h₂, hr, hi⟩ := push_eq_pull
    (π := maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
    (ideal := (fsfePolyTime 2 wIn wOut F).toProtocol)
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) Cset Z κ z hZ hA
    hfuel₁ hfuel₂
  rw [hr, hi, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC]
  exact ⟨h₁, h₂, advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le wIn wOut C A Cset Z κ z,
    fun h => eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq wIn wOut C A h Z κ z⟩

/-- **Concrete `UC.TypedPush` realization of `fsfePolyTime` over `fot Bool`** (synchronous-barrier
stand-in, `#1212`): for every circuit computing `F` at `κ`, adversary, environment, and corruption
set, both runs have zero timeout probability at sufficient separate fuels and their advantage is at
most `maliciousGMW2CircuitFamilyOfBitOTErr`. The error is indexed by `max tA 1 * bZ`; it is
call-independent when `0 ∈ Cset ∨ 1 ∉ Cset`, and only the committed-AND soundness term remains when
both parties share corruption status. -/
theorem ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_concrete_bound_of_syncBarrier {κ : ℕ}
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂) :
    let real :=
      ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ (max tA 1 * bZ) ∧
      ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 wIn wOut C) κ) ∧
      (((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C)) κ : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro real ideal
  obtain ⟨h₁, h₂, hr, hi⟩ := push_eq_pull
    (π := maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
    (ideal := (fsfePolyTime 2 wIn wOut F).toProtocol)
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) Cset Z κ z hZ hA
    hfuel₁ hfuel₂
  rw [hr, hi, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC]
  exact ⟨h₁, h₂, advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le wIn wOut C A Cset Z κ _ z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ),
    fun h => advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact wIn wOut C A h Z κ z,
    fun h => advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff wIn wOut C A h Z κ z⟩

/-- `Game.IndistinguishableWithin` transfer over `(fHCom2Word, fMulOTWord)` for any resource type
and admission predicate whose tests meet the query and fuel bounds (synchronous-barrier stand-in,
`#1212`). -/
theorem ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_indistinguishableWithin_of_syncBarrier
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R)
    {Resource : Type*} {Within : ℕ → Resource →
      UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime 2 wIn wOut F).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) fuel₂)
      Within (fun κ _ => maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ test _ => by
      rw [ucGame, ucGame, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ)]
      exact advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le wIn wOut C A _ _ κ _)
    (fun κ r test hw => by
      obtain ⟨bZ, tA, hZ, hA, h₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, h₁⟩)
    (fun κ r test hw => by
      obtain ⟨bZ, _, hZ, hA, _, h₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, hA.comp
        (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C κ _), h₂⟩)

/-- `Game.IndistinguishableWithin` transfer over `(fHComAndWord, fMulOTWord)` for any resource type
and admission predicate whose tests meet the query and fuel bounds (synchronous-barrier stand-in,
`#1212`). -/
theorem ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_indistinguishableWithin_of_syncBarrier
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    {Resource : Type*} {Within : ℕ → Resource →
      UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime 2 wIn wOut F).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) fuel₂)
      Within (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ test _ => by
      rw [ucGame, ucGame, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ)]
      exact advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le wIn wOut C A _ _ κ _)
    (fun κ r test hw => by
      obtain ⟨bZ, tA, hZ, hA, h₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, h₁⟩)
    (fun κ r test hw => by
      obtain ⟨bZ, _, hZ, hA, _, h₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, hA.comp
        (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C κ _), h₂⟩)

/-- `Game.IndistinguishableWithin` transfer over `fot Bool` for any resource type and admission
predicate whose tests meet the query and fuel bounds, and, unless `0 ∈ Cset ∨ 1 ∉ Cset`, a call
bound `q` on the environment and adversary together (synchronous-barrier stand-in, `#1212`). -/
theorem ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_indistinguishableWithin_of_syncBarrier
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    {Resource : Type*} {Within : ℕ → Resource →
      UCTest 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound test.corrupted) ≤
          fuel₂ κ test.aux ∧
        ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime 2 wIn wOut F).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) fuel₂)
      Within (fun κ r => maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ (q κ r)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨_, _, _, _, _, _, hq⟩ := hsuff κ r test hw
      rw [ucGame, ucGame, ← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ)]
      exact (or_assoc.mpr hq).elim
        (fun h => (advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact wIn wOut C A h
          test.env κ test.aux).trans (le_add_of_nonneg_right zero_le))
        (advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le wIn wOut C A _ _ κ _ _))
    (fun κ r test hw => by
      obtain ⟨bZ, tA, hZ, hA, h₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, h₁⟩)
    (fun κ r test hw => by
      obtain ⟨bZ, _, hZ, hA, _, h₂, _⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, hA.comp
        (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C κ _), h₂⟩)

end Pointwise

/-! ### Honest submission run -/

/-- Honest submission environment: both parties submit `x 0` and `x 1`, poll once, and accept iff
neither poll returns a reply (no output is released before the adversary schedules delivery). -/
@[expose] def maliciousGMW2SubmitEnv {AdvQ AdvR : Type} (x : Fin 2 → List Bool) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR := fun _ _ =>
  queryParty (0 : Fin 2) (.input (x 0)) >>= fun _ =>
    queryParty (1 : Fin 2) (.input (x 1)) >>= fun _ =>
      queryParty (0 : Fin 2) .query >>= fun out₀ =>
        queryParty (1 : Fin 2) .query >>= fun out₁ => pure (out₀.isNone && out₁.isNone)

private theorem isCostBounded_submitEnv {AdvQ AdvR : Type} (x : Fin 2 → List Bool) (κ : ℕ)
    (z : List Bool) (c : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => c)))
      (maliciousGMW2SubmitEnv (AdvQ := AdvQ) (AdvR := AdvR) x κ z) 8 :=
  (OracleComp.IsCostBounded.query _).bind (m := 6) fun _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 4) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 2) fun _ =>
        (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem eval_exec_fsfePolyTime_submitEnv {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
      (SFEBackdoorReply 2) AdvQ AdvR) (x : Fin 2 → List Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (fsfePolyTime 2 wIn wOut F).toProtocol S ∅ (maliciousGMW2SubmitEnv x) κ z).eval =
      PMF.pure true := by
  let π := (fsfePolyTime 2 wIn wOut F).toProtocol
  let ev κ := polyTimeSFEEval 2 (wOut κ) fun u => F (κ, u)
  have hstep (i : Fin 2) (q : SFEInput (List Bool)) (sA : (S κ ∅).State) (s : SFEFamilyState 2) :
      Machine.closeEval (((execMachine π S κ ∅).handle (.inl (i, q))).run (sA, s)) =
        PMF.pure ((SFEFamilyState.inputWith wIn ev i q s).1,
          (sA, (SFEFamilyState.inputWith wIn ev i q s).2)) := by
    refine (closeEval_execMachine_ideal_inl (fsfePolyTime 2 wIn wOut F) S κ ∅ i q (sA, s)).trans ?_
    uc_norm [Finset.notMem_empty, ↓reduceIte, fsfePolyTime, StateT.run]
  have hin (i : Fin 2) (v : List Bool) (s : SFEFamilyState 2) :
      let s' := (SFEFamilyState.inputWith wIn ev i (.input v) s).2
      s'.sfe.delivered = s.sfe.delivered ∧ s'.sfe.aborted = s.sfe.aborted := by
    simp only [SFEFamilyState.inputWith, SFEState.input]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hout (i : Fin 2) (s : SFEFamilyState 2) (hd : s.sfe.delivered i = false)
      (ha : s.sfe.aborted = false) : SFEFamilyState.inputWith wIn ev i .query s = (none, s) := by
    simp [SFEState.partyOutput, hd, ha]
  rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ms hms => ?_
  obtain ⟨sA, sF⟩ := ms
  have hF : (sF : SFEFamilyState 2) = { secParam := κ } := (PMF.mem_support_pure_iff _ _).mp
    ((ProbComp.eval_pure _ : ((π κ ∅).init.eval = _)) ▸ (mem_support_execMachine_init hms).2)
  subst hF
  let s₁ := (SFEFamilyState.inputWith wIn ev 0 (.input (x 0)) { secParam := κ }).2
  let s₂ := (SFEFamilyState.inputWith wIn ev 1 (.input (x 1)) s₁).2
  have hd : s₂.sfe.delivered = fun _ => false := (hin 1 (x 1) s₁).1.trans (hin 0 (x 0) _).1
  have ha : s₂.sfe.aborted = false := (hin 1 (x 1) s₁).2.trans (hin 0 (x 0) _).2
  have hq (i : Fin 2) := (hstep i .query sA s₂).trans
    (congrArg (fun r => PMF.pure (r.1, (sA, r.2))) (hout i s₂ (congrFun hd i) ha))
  rw [← PMF.bind_pure_comp]
  exact Machine.RunsTo.run (Q := fun y => y.1 = true)
    (.query_bind_of_eq (hstep 0 _ sA _) (.query_bind_of_eq (hstep 1 _ sA s₁)
      (.query_bind_of_eq (r := none) (s' := (sA, s₂)) (hq 0)
        (.query_bind_of_eq (r := none) (s' := (sA, s₂)) (hq 1)
          (.pure (Q := fun y => y.1 = true) rfl)))))
    _ fun _ hy => congrArg PMF.pure hy

/-- **Honest submission run over `(fHComAndWord, fMulOTWord)`:** at `Cset = ∅`, for all inputs `x`,
the real push run of `maliciousGMW2SubmitEnv x` times out at every fuel up to `8` and accepts with
probability `1` from `9` on, and the ideal run also accepts with probability `1` from `9` on (the
four party queries take `2` steps each and never activate the simulator). No output is delivered in
this run. -/
theorem eval_run_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_submit
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {κ : ℕ}
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (x : Fin 2 → List Bool) (z : List Bool) :
    let real := ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (dummyAdversary 2 _ _) ∅ (maliciousGMW2SubmitEnv x) κ
    let ideal := ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
      (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) ∅ (maliciousGMW2SubmitEnv x) κ
    (∀ fuel, fuel ≤ 8 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 9 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel, 9 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
  intro real ideal
  have hi := eval_exec_fsfePolyTime_submitEnv (wIn := wIn) (wOut := wOut) (F := F)
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) x κ z
  have hr := (eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq wIn wOut C (Cset := ∅) (by simp)
    (maliciousGMW2SubmitEnv x) κ z).trans
      ((eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC _ ∅ _ z).trans hi)
  refine ⟨fun fuel hf => eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ _ κ z (k := 8)
      (fun _ _ _ _ => rfl) hf, fun fuel hf => ?_, fun fuel hf => ?_⟩
  · rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ _ κ z
      (isCostBounded_submitEnv x κ z _) (Machine.isExtQueryBounded_id _) hf, hr, PMF.pure_map]
  · rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z (isCostBounded_submitEnv x κ z _)
      (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C κ ∅) hf, hi,
      PMF.pure_map]

/-! ### Uniform strict-PPT, sampled concrete, and `Profile.execCut` transfers -/

section Efficient

variable (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hcode : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {Q R : Type} {ctl : WordPort Q R}

include hwIn hcode hC

/-- **Sampled concrete transfer over `(fHCom2Word, fMulOTWord)`** (synchronous-barrier stand-in,
`#1212`): every test admitted by `maliciousGMW2CircuitFamilyOfHCom2RuntimeSource` at budget `r` is
carried into the uncapped `maliciousGMWCircuitFamilyRuntimeTarget`, and the sampler-averaged
advantage is at most the pull-model error. Query and fuel bounds are needed only on
`(draw κ).eval.support`. -/
theorem ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_sampled_bound_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHCom2Source ctl).Eligible ctl A) {κ : ℕ}
    {r : Computational.RuntimeBudget} {Cset : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    {draw : Computational.Sampler}
    (hT : (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource ctl).tester κ r A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := maliciousGMWCircuitFamilyRuntimeTarget 2 ctl
    let S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
        (SFEBackdoorReply 2) Q R :=
      compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A
    tgt.adversary S ∧ tgt.tester κ r S Cset Z draw ∧
      Game.advantage
        (ucTypedPushSampled (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z fuel₁
          draw κ)
        (ucTypedPushSampled ideal S Cset Z fuel₂ draw κ) ≤
          maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ :=
  push_of_concreteWitness
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C)
    (runtimeWitness_fsfePolyTime hC
      (maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier C hwIn hcode ctl hA))
    hT hZ hAq hfuel₁ hfuel₂

/-- **Sampled concrete transfer over `(fHComAndWord, fMulOTWord)`** (synchronous-barrier stand-in,
`#1212`): every test admitted by `maliciousGMW2CircuitFamilyOfHComAndRuntimeSource` at budget `r` is
carried into the uncapped `maliciousGMWCircuitFamilyRuntimeTarget`, and the sampler-averaged
advantage is at most the pull-model error. Query and fuel bounds are needed only on
`(draw κ).eval.support`. -/
theorem ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_sampled_bound_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndSource ctl).Eligible ctl A) {κ : ℕ}
    {r : Computational.RuntimeBudget} {Cset : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    {draw : Computational.Sampler}
    (hT : (maliciousGMW2CircuitFamilyOfHComAndRuntimeSource ctl).tester κ r A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := maliciousGMWCircuitFamilyRuntimeTarget 2 ctl
    let S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
        (SFEBackdoorReply 2) Q R :=
      compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A
    tgt.adversary S ∧ tgt.tester κ r S Cset Z draw ∧
      Game.advantage
        (ucTypedPushSampled (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z fuel₁
          draw κ)
        (ucTypedPushSampled ideal S Cset Z fuel₂ draw κ) ≤
          maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ :=
  push_of_concreteWitness
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C)
    (runtimeWitness_fsfePolyTime hC
      (maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier C hwIn hcode ctl hA))
    hT hZ hAq hfuel₁ hfuel₂

/-- **Sampled concrete transfer over `fot Bool`** (synchronous-barrier stand-in, `#1212`): every
test admitted by `maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource` at call bound `r` is carried
into `Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, and the sampler-averaged advantage is at most
the pull-model error. Query and fuel bounds are needed only on `(draw κ).eval.support`. -/
theorem ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_sampled_bound_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource ctl).Eligible ctl A) {κ : ℕ}
    {r : ℕ} {Cset : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    {draw : Computational.Sampler}
    (hT : (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource ctl).tester κ r A Cset Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    let S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor 2)
        (SFEBackdoorReply 2) Q R :=
      compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A
    tgt.Eligible ctl S ∧ tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
      Game.advantage
        (ucTypedPushSampled (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z fuel₁
          draw κ)
        (ucTypedPushSampled ideal S Cset Z fuel₂ draw κ) ≤
          maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ r := by
  have h := push_of_concreteWitness
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C)
    (maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier C hwIn hcode hC
      ctl hA)
    hT hZ hAq hfuel₁ hfuel₂
  dsimp only at h ⊢
  exact h

/-- **`Profile.execCut` transfer over `(fHCom2Word, fMulOTWord)`** (synchronous-barrier stand-in,
`#1212`): for every eligible adversary `A`, the simulator
`compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 …) A`, fixed before `Cset` and `Z`, is eligible
for `Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, carries every admitted test, and gives
`Computational.Close` between the push runs at any separate fuel schedules meeting the pull-bridge
budgets. -/
theorem ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_execCut_witness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource ctl).Eligible ctl A) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A
    tgt.Eligible ctl S ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R),
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource ctl).Tests (sfeFamilyPartyPort 2) ctl A
          Cset Z →
        tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)) :=
  have w := maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier C hwIn hcode ctl hA
  push_of_witness (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C)
    (w.trans (witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1))

/-- **`Profile.execCut` transfer over `(fHComAndWord, fMulOTWord)`** (synchronous-barrier stand-in,
`#1212`): for every eligible adversary `A`, the simulator
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd …) A`, fixed before `Cset` and `Z`, is
eligible for `Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, carries every admitted test, and
gives `Computational.Close` between the push runs at any separate fuel schedules meeting the
pull-bridge budgets. -/
theorem ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_execCut_witness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndExecCutSource ctl).Eligible ctl A) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A
    tgt.Eligible ctl S ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R),
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource ctl).Tests (sfeFamilyPartyPort 2) ctl A
          Cset Z →
        tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)) :=
  have w := maliciousGMW2CircuitFamilyOfHComAnd_execCut_witness_of_syncBarrier C hwIn hcode ctl hA
  push_of_witness (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C)
    (w.trans (witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1))

/-- **`Profile.execCut` transfer over `fot Bool`** (synchronous-barrier stand-in, `#1212`): for
every eligible adversary `A`, the simulator
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT …) A`, fixed before `Cset` and `Z`, is eligible
for `Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, carries every admitted test, and gives
`Computational.Close` between the push runs at any separate fuel schedules meeting the pull-bridge
budgets. -/
theorem ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_execCut_witness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource ctl).Eligible ctl A) :
    let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
    let S := compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A
    tgt.Eligible ctl S ∧
      ∀ (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R),
        (maliciousGMW2CircuitFamilyOfBitOTExecCutSource ctl).Tests (sfeFamilyPartyPort 2) ctl A
          Cset Z →
        tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)) :=
  have w := maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier C hwIn hcode ctl hA
  push_of_witness (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C)
    (w.trans (witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1))

/-- Strict-PPT output laws of the real and ideal push runs over `(fHCom2Word, fMulOTWord)` at
sufficient separate fuels, for every strict-PPT `AdversaryRequestCostBounded` adversary (steadiness
is not needed), transferred by equality of output distributions. -/
theorem isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHCom2_fsfePolyTime_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHCom2RealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) Cset Z κ) z (fuel₂ κ z)) :=
  have hi := (isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost C hwIn hcode hA hAcost Cset
      hZ hZcost).congr fun κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z
  ⟨isPPT_typedPush_of_eq (isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost C hwIn hcode
      hA hAcost Cset hZ hZcost) hZq hAq hfuel₁,
    isPPT_typedPush_of_eq hi hZq (fun κ => (hAq κ).comp
      (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C κ Cset)) hfuel₂⟩

/-- Strict-PPT output laws of the real and ideal push runs over `(fHComAndWord, fMulOTWord)` at
sufficient separate fuels, for every strict-PPT `AdversaryRequestCostBounded` adversary (steadiness
is not needed), transferred by equality of output distributions. -/
theorem isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHComAndRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) Cset Z κ) z
        (fuel₂ κ z)) :=
  have hi := (isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut C hwIn hcode hA hAcost
      Cset hZ hZcost).congr fun κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) _ Cset Z
  ⟨isPPT_typedPush_of_eq (isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut C hwIn hcode
      hA hAcost Cset hZ hZcost) hZq hAq hfuel₁,
    isPPT_typedPush_of_eq hi hZq (fun κ => (hAq κ).comp
      (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C κ Cset)) hfuel₂⟩

/-- Strict-PPT output laws of the real and ideal push runs over `fot Bool` at sufficient separate
fuels, for every strict-PPT `AdversaryRequestCostBounded` adversary (steadiness is not needed),
transferred by equality of output distributions. -/
theorem isPPT_exec_ucTypedPushSystem_maliciousGMW2OfBitOT_fsfePolyTime_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfBitOTRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fsfePolyTime 2 wIn wOut F).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ) z (fuel₂ κ z)) :=
  have hi := isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost C hwIn hcode hC hA hAcost
      Cset hZ hZcost
  ⟨isPPT_typedPush_of_eq (isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut C hwIn hcode
      hA hAcost Cset hZ hZcost) hZq hAq hfuel₁,
    isPPT_typedPush_of_eq hi hZq (fun κ => (hAq κ).comp
      (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C κ Cset)) hfuel₂⟩

end Efficient

/-! ### Arbitrary polynomial-time two-party functions -/

theorem exists_ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C
      let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j,
        (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C) ∧
      ∀ {Q R : Type} (ctl : WordPort Q R)
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R),
        let src := maliciousGMW2CircuitFamilyOfHCom2ExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A
        src.Eligible ctl A → tgt.Eligible ctl S ∧
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
            tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤
                fuel₂ κ z) →
              let real κ z := TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)
              let sim κ z := TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)
              Computational.Close real sim ∧ IsPPT encBool real ∧ IsPPT encBool sim := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  refine ⟨C, hcode, hC, maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT C hwIn hcode,
    negligible_maliciousGMW2CircuitFamilyOfHCom2Err C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode), fun ctl A hA => ?_⟩
  obtain ⟨hS, hw⟩ :=
    ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_execCut_witness_of_syncBarrier C hwIn hcode hC hA
  exact ⟨hS, fun Cset Z hT => ⟨(hw Cset Z hT).1, fun hZq hAq h₁ h₂ =>
    ⟨(hw Cset Z hT).2 hZq hAq h₁ h₂,
      isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHCom2_fsfePolyTime_of_cost C hwIn hcode hC hA.1
        hA.2.requestCostBounded Cset hT.1 hT.2 hZq hAq h₁ h₂⟩⟩⟩

/-- **Two-party polynomial-time SFE over `(fHComAndWord, fMulOTWord)` in embedded `UC.TypedPush`**
(step toward `#1212` and `#5285` under the module's model boundary: synchronous barriers, local
ideal subroutines, static corruption, one session, pull-bridge embedding,
`SteadyAdversaryAdmissible` adversaries `#5293`, and `HasPolyRequestCost` environments). For every
deterministic polynomial-time `F` with unary-computable widths, one uniform circuit family `C`
computes `F`, its protocol is strict PPT with negligible error, and every eligible adversary has a
simulator, fixed before `Cset` and `Z`, that is eligible for `Profile.execCut` of
`fsfePolyTime 2 wIn wOut F`, carries every admitted test, and makes the real and ideal push runs
`Computational.Close` with strict-PPT output laws. -/
theorem exists_ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C
      let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j,
        (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C) ∧
      ∀ {Q R : Type} (ctl : WordPort Q R)
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R),
        let src := maliciousGMW2CircuitFamilyOfHComAndExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A
        src.Eligible ctl A → tgt.Eligible ctl S ∧
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
            tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤
                fuel₂ κ z) →
              let real κ z := TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)
              let sim κ z := TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)
              Computational.Close real sim ∧ IsPPT encBool real ∧ IsPPT encBool sim := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  refine ⟨C, hcode, hC, maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT C hwIn hcode,
    negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode), fun ctl A hA => ?_⟩
  obtain ⟨hS, hw⟩ :=
    ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_execCut_witness_of_syncBarrier C hwIn hcode hC
      hA
  exact ⟨hS, fun Cset Z hT => ⟨(hw Cset Z hT).1, fun hZq hAq h₁ h₂ =>
    ⟨(hw Cset Z hT).2 hZq hAq h₁ h₂,
      isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_of_cost C hwIn hcode hC hA.1
        hA.2.requestCostBounded Cset hT.1 hT.2 hZq hAq h₁ h₂⟩⟩⟩

/-- **Two-party polynomial-time SFE over `fot Bool` in embedded `UC.TypedPush`** (step toward
`#1212` and `#5285` under the module's model boundary: synchronous barriers, local ideal
subroutines, static corruption, one session, pull-bridge embedding, `SteadyAdversaryAdmissible`
adversaries `#5293`, and `HasPolyRequestCost` environments). For every deterministic polynomial-time
`F` with unary-computable widths, one uniform circuit family `C` computes `F`, its protocol is
strict PPT with negligible error, and every eligible adversary has a simulator, fixed before `Cset`
and `Z`, that is eligible for `Profile.execCut` of `fsfePolyTime 2 wIn wOut F`, carries every
admitted test, and makes the real and ideal push runs `Computational.Close` with strict-PPT output
laws. -/
theorem exists_ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C
      let ideal := (fsfePolyTime 2 wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j,
        (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort ∧
      (∀ {q : ℕ → ℕ}, PolynomiallyBounded q →
        Negligible fun κ => maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ (q κ)) ∧
      ∀ {Q R : Type} (ctl : WordPort Q R)
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R),
        let src := maliciousGMW2CircuitFamilyOfBitOTExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let S := compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A
        src.Eligible ctl A → tgt.Eligible ctl S ∧
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort 2) ctl A Cset Z →
            tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z ∧
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMW2SimExtBound Cset) ≤
                fuel₂ κ z) →
              let real κ z := TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)
              let sim κ z := TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z)
              Computational.Close real sim ∧ IsPPT encBool real ∧ IsPPT encBool sim := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  refine ⟨C, hcode, hC, maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT C hwIn hcode,
    negligible_maliciousGMW2CircuitFamilyOfBitOTErr C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode), fun ctl A hA => ?_⟩
  obtain ⟨hS, hw⟩ :=
    ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_execCut_witness_of_syncBarrier C hwIn hcode hC hA
  exact ⟨hS, fun Cset Z hT => ⟨(hw Cset Z hT).1, fun hZq hAq h₁ h₂ =>
    ⟨(hw Cset Z hT).2 hZq hAq h₁ h₂,
      isPPT_exec_ucTypedPushSystem_maliciousGMW2OfBitOT_fsfePolyTime_of_cost C hwIn hcode hC hA.1
        hA.2.requestCostBounded Cset hT.1 hT.2 hZq hAq h₁ h₂⟩⟩⟩

/-! ### Closed instance -/

/-- Non-vacuity of `exists_ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_of_syncBarrier` at the only
corruption set with a call-indexed error, `{1}`, for the identity function on `κ`-bit inputs (whose
widths grow with `κ`), `dummyAdversary`, and one-step fuels. -/
private example :
    let N := MaliciousGMW2CircuitFamilyOfBitOTNetQ
    let M := MaliciousGMW2CircuitFamilyOfBitOTNetR
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) N)
      (RoutedNetR (SFEOutput (List Bool)) M)
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * κ) (2 * κ),
      let S := compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => κ) (fun κ => κ) C) D
      let real κ z := TypedPush.exec (ucTypedPushSystem
        (maliciousGMW2CircuitFamilyProtocolOfBitOT (fun κ => κ) (fun κ => κ) C) D {1} Z κ) z 1
      let sim κ z := TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime 2 (fun κ => κ) (fun κ => κ) Prod.snd).toProtocol S {1} Z κ) z 1
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (List.ofFn x).getD j.val false) ∧
        Computational.Close real sim ∧ IsPPT encBool real ∧ IsPPT encBool sim := by
  intro N M D Z
  obtain ⟨C, _, hC, _, _, h⟩ :=
    exists_ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_of_syncBarrier (F := Prod.snd)
      .id' .id' (.snd _ _)
  let net := maliciousGMW2CircuitFamilyOfBitOTRealNetPort
  have hZ : Z.IsPPT (sfeFamilyPartyPort 2) net := (ComputableInPolyTime.const true).isOraclePPTOn
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) net Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨_, hD⟩ := h net D maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  exact ⟨C, hC, (hD {1} Z ⟨hZ, hcost⟩).2 (bZ := fun _ _ => 0) (tA := fun _ => 1)
    (fun _ _ => .pure _ 0) (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)⟩

end Cslib.Crypto.Protocols.UC
