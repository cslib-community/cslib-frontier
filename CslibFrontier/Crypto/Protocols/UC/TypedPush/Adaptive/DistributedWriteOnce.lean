/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Compose
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.PPTLaws
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.Separations
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.Sharpness
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Tactic.RealizePPT

/-!
# Per-Party Write-Once Distributed Adaptive UC Composition in `UC.TypedPush.Adaptive`

Umbrella module lifting `UC.DistributedWriteOnce`, `UC.DistributedWriteOnceComposition`,
`UC.PPT.DistributedWriteOncePPT`, and `UC.PPT.DistributedWriteOnceExecCut` into
`UC.TypedPush.Adaptive`:

* `DistributedWriteOnce.Budgets`: external-query budgets (`isExtQueryBounded_adaptiveHybridSim`,
  `isExtQueryBounded_compAdaptiveHybridSim`), all-fuel reachable-run sampling-call budgets,
  pull-to-push bridges with zero timeout mass, projection and `.erasing` equivalence laws, and
  native-participant write-once monotonicity on `adaptiveProtoComp`.
* `DistributedWriteOnce.RouterPPT` & `DistributedWriteOnce.PPTLaws`: closed `IsPPT encBool` output
  law for `UC.adaptiveRouter` on any `IsErasingRouterPPT` (`P.memory = .erasing`) protocol under
  `AdaptiveHasPolyRequestCost`, request-cost transport across `UC.absorbAdaptiveAdversary` and
  `UC.adaptiveHybridSim`, and closed `IsPPT encBool` output laws for standalone and composed
  write-once runs (`toWriteOnce` / `withRequestCost`, covering both `.erasing` and `.nonErasing`
  per-party write-once distributed protocols) in `adaptiveTypedPushSystem`.
* `DistributedWriteOnce.ExecCut`: execution-capped computational `execCut` / `steadyExecCut`
  composition (both `.erasing` and `.nonErasing` via `withRequestCost`), `WithinAuxLen` and
  `IndistinguishableWithin` lifts in `adaptiveTypedPushSystem`.
* `DistributedWriteOnce.Sharpness`: exact fuel thresholds (`4 < 5` vs. `6 < 7`) and `+1`
  external-query sharpness for `UC.adaptiveHybridSim`, plus `CorruptSync` necessity separation
  (`Game.advantage = 1`).
* `DistributedWriteOnce.Separations`: sharp `.erasing` vs. `.nonErasing` separation in
  `adaptiveTypedPushSystem` (exact `8 < 9` real fuel threshold on `sepRealWO` and unconditional
  `≤ 1 / 2` bound on `sepIdealWO` against ALL unbounded simulators and ALL ideal fuels).
* This file: statistical adaptive UC composition for `ρ.toWriteOnceAdaptiveHybrid mem` (both
  `.erasing` and `.nonErasing`, with no `ViewStableOnCorrupt` on `ρ`) in both
  `adaptiveTypedPushSystem` (pointwise, unconditional, and `CorruptSync` with init/step-separated
  `distAbsorbBound`) and native push emulation (`PushEmulatesWithin`, `PushEmulates`), plus closed
  non-vacuous inline witnesses for both `.erasing` and `.nonErasing` composed regimes.

## Model and scope

Original library infrastructure (no cited theorem; not Canetti's ITM UC model, Theorem 3, Theorem
22, or Section 7.1.1 write-once worktapes ([Canetti2020])):

* **Wrapper-only pull-bridge vs. native push:** Every `adaptiveTypedPushSystem` theorem quantifies
  strictly over embedded pull-model wrappers (`adaptiveProtoComp`, `adaptiveAdvComp`,
  `adaptiveEnvComp`) in this library's fixed-`n`-party, single-session, snapshot
  adaptive-corruption, single-token push runtime, with `UC.composeAdaptive` embedded as one
  monolithic `.proto` node (not a multi-node push-level subroutine split). By contrast,
  `PushEmulatesWithin.*` and `PushEmulates.*` quantify over arbitrary call-bounded native
  `PushAdversary` and `PushEnvironment` components in the statistical unbounded-local-computation
  push runtime.
* **Computational vs. statistical layers:** Statistical theorems count oracle calls and private
  `ProbComp.unifFin` draws (`IsBounded`, `PolyBounded`, `IsExtQueryBounded`); computational
  `execCut` theorems in `DistributedWriteOnce.ExecCut` certify uniform strict-PPT participants and
  closed `IsPPT encBool` output laws (output laws only, not `TypedPush` scheduler running time),
  with explicit external-query and `ucPullBridgeFuel` hypotheses.

## Main results

* `adaptiveTypedPush_compose_toWriteOnce_advantage_le_of_corruptSync`: pointwise zero-timeout
  completion and exact advantage transfer in `adaptiveTypedPushSystem` under `S_D.CorruptSync` (no
  call bound or `ViewStableOnCorrupt` on `ρ`).
* `adaptiveTypedPush_compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync`,
  `adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin_of_corruptSync`,
  `adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` adaptive composition in `adaptiveTypedPushSystem` (both
  `CorruptSync` with init/step-separated `distAbsorbBound` and unconditional).
* `PushEmulates.of_distributedWriteOnce`, `PushEmulates.toWriteOnceAdaptive_erasing_iff`: native
  push emulation transfer and `.erasing` equivalence for `DistributedProtocol.toWriteOnceAdaptive`.
* `PushEmulatesWithin.compose_toWriteOnceAdaptiveHybrid`,
  `PushEmulates.compose_toWriteOnceAdaptiveHybrid`,
  `PushEmulates.compose_toWriteOnceAdaptiveHybrid_trans`: concrete, asymptotic, and transitive
  native push adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` (both modes, no
  `ViewStableOnCorrupt` on `ρ`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 3.1.2, 6.1, and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Statistical adaptive composition in `adaptiveTypedPushSystem` -/

section StatisticalTypedPush

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR : Type}
  {mode : UC.CorruptionMode} {C₀ : ℕ → Finset (Fin n)}
  {ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
  {π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
  {φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
  {S_D : UC.AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (UC.AdaptiveNetQ n SubIn NQ₁) (UC.AdaptiveNetR SubOut NR₁ View₁)}
  {bInitP : ℕ → Fin n → ℕ} {bInitN bIn bNet qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}

/-- Pointwise zero-timeout completion and exact advantage transfer for
`UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem)` in `adaptiveTypedPushSystem` under
`S_D.CorruptSync mode A.initial φ` (both `.erasing` and `.nonErasing`, requiring neither a call
bound nor `ViewStableOnCorrupt` on `ρ`). -/
theorem adaptiveTypedPush_compose_toWriteOnce_advantage_le_of_corruptSync (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ UC.RoutedNetR SubOut NR₁)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ) (κ : ℕ) (z : List Bool)
    {bZ tA tD fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A.machine κ).IsExtQueryBounded tA) (hSD : (S_D.machine κ).IsExtQueryBounded tD)
    (hf₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hf₂ : ucPullBridgeFuel bZ ((tD + 1) * tA) ≤ fuel₂) :
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A
    (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z κ) z fuel₁).eval none = 0 ∧
    (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z κ) z fuel₂).eval
      none = 0 ∧
    Game.advantage
      (exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z κ) z fuel₂).eval =
    UC.adaptiveAdvantage mode π φ (UC.adaptiveDummyAdversary A.initial NQ₁ NR₁) S_D
      (UC.absorbAdaptiveHybrid mode A.initial ρWO (UC.absorbAdaptiveAdversary A Z)) κ z := by
  intro ρWO S_out
  have hS := isExtQueryBounded_compAdaptiveHybridSim mode hSD hA
  refine ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ A Z κ z hZ hA hf₁,
    eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ S_out Z κ z hZ hS hf₂, ?_⟩
  rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hf₁,
    eval_exec_adaptiveTypedPushSystem mode _ S_out Z κ z hZ hS hf₂,
    UC.adaptiveExec_eq_adaptiveExec_dummy, UC.adaptiveExec_compAdaptiveSim]
  exact UC.adaptiveAdvantage_compose_of_corruptSync mode A.initial ρWO π φ
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view S_D hSync _ κ z

/-- Concrete `Game.IndistinguishableWithin` dummy-adversary composition for
`ρ.toWriteOnceAdaptiveHybrid mem` (both modes) in `adaptiveTypedPushSystem` under
`S_D.CorruptSync mode C₀ φ`, using the init/step-separated `distAbsorbBound`. -/
theorem adaptiveTypedPush_compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync
    (mem : UC.PartyMemory) (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode C₀ φ)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {fuel₁ fuel₂ : ℕ → ℕ → ℕ}
    (hf₁ : ∀ κ qZ, ucPullBridgeFuel qZ 1 ≤ fuel₁ κ qZ)
    (hf₂ : ∀ κ qZ, ucPullBridgeFuel qZ (tD κ + 1) ≤ fuel₂ κ qZ)
    (hReal : Game.IndistinguishableWithin
      (UC.adaptiveWorld mode π (UC.adaptiveDummyAdversary C₀ NQ₁ NR₁))
      (UC.adaptiveWorld mode φ S_D) UC.AdaptiveEnvWithin ε) :
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let D := UC.adaptiveDummyAdversary (In := In) (Out := Out)
      (View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) View₁)
      C₀ (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁) (NetR ⊕ UC.RoutedNetR SubOut NR₁)
    let S_out := UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := UC.DistributedWriteOnceView In Out ρ.PartyState) mode C₀ S_D
    (∀ κ, (S_out.machine κ).IsBounded (qD κ + 1)) ∧
    ∀ qZ, Game.IndistinguishableWithin
      (fun t κ => typedPushGame (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) D t.env κ)
        t.aux (fuel₁ κ qZ))
      (fun t κ => typedPushGame
        (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out t.env κ)
        t.aux (fuel₂ κ qZ))
      (fun κ q t => q = qZ ∧ UC.AdaptiveEnvWithin κ q t)
      (fun κ q => ε κ (UC.DistributedHybridProtocol.distAbsorbBound q
        (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro ρWO D S_out
  obtain ⟨hSB, hInd⟩ := UC.compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync mem
    hπ_view hφ_view hSync hρ hSD hReal
  refine ⟨hSB, fun qZ κ q t ⟨hq, hW⟩ => ?_⟩
  subst hq
  have hZext : ProbOracleComp.IsQueryBounded (t.env κ t.aux) q :=
    hW.of_le fun u => by cases u <;> simp
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem mode _ D t.env κ t.aux hZext
      (UC.Machine.isExtQueryBounded_id _) (hf₁ κ q),
    eval_exec_adaptiveTypedPushSystem mode _ S_out t.env κ t.aux hZext
      (isExtQueryBounded_adaptiveHybridSim mode C₀ (htD κ)) (hf₂ κ q)]
  exact hInd κ q t hW

/-- Concrete `Game.IndistinguishableWithin` composition for `ρ.toWriteOnceAdaptiveHybrid mem`
against an arbitrary outer adversary `A` (both modes) in `adaptiveTypedPushSystem` under
`S_D.CorruptSync mode A.initial φ`, using the init/step-separated `distAbsorbBound`. -/
theorem adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin_of_corruptSync
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ UC.RoutedNetR SubOut NR₁)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ)) (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {fuel₁ fuel₂ : ℕ → ℕ → ℕ}
    (hf₁ : ∀ κ qZ, ucPullBridgeFuel qZ (qA κ) ≤ fuel₁ κ qZ)
    (hf₂ : ∀ κ qZ, ucPullBridgeFuel qZ ((tD κ + 1) * qA κ) ≤ fuel₂ κ qZ)
    (hReal : Game.IndistinguishableWithin
      (UC.adaptiveWorld mode π (UC.adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (UC.adaptiveWorld mode φ S_D) UC.AdaptiveEnvWithin ε) :
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (UC.adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
    ∀ qZ, Game.IndistinguishableWithin
      (fun t κ => typedPushGame (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A t.env κ)
        t.aux (fuel₁ κ qZ))
      (fun t κ => typedPushGame
        (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out t.env κ)
        t.aux (fuel₂ κ qZ))
      (fun κ q t => q = qZ ∧ UC.AdaptiveEnvWithin κ q t)
      (fun κ q => ε κ (UC.DistributedHybridProtocol.distAbsorbBound
        (UC.adaptiveAbsorbBound q (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro ρWO S_out
  obtain ⟨hSB, hInd⟩ := UC.compose_toWriteOnce_indistinguishableWithin_of_corruptSync mem A
    hπ_view hφ_view hSync hρ hSD hA hReal
  refine ⟨hSB, fun qZ κ q t ⟨hq, hW⟩ => ?_⟩
  subst hq
  have hZext : ProbOracleComp.IsQueryBounded (t.env κ t.aux) q :=
    hW.of_le fun u => by cases u <;> simp
  have hAext : (A.machine κ).IsExtQueryBounded (qA κ) :=
    fun u s => ((hA κ).2 u s).of_le fun v => by cases v <;> simp
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem mode _ A t.env κ t.aux hZext hAext (hf₁ κ q),
    eval_exec_adaptiveTypedPushSystem mode _ S_out t.env κ t.aux hZext
      (isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) hAext) (hf₂ κ q)]
  exact hInd κ q t hW

/-- Unconditional (no `CorruptSync`) concrete `Game.IndistinguishableWithin` composition for
`ρ.toWriteOnceAdaptiveHybrid mem` (both modes) in `adaptiveTypedPushSystem` against an arbitrary
outer adversary `A`. -/
theorem adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ UC.RoutedNetR SubOut NR₁)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ)) (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {fuel₁ fuel₂ : ℕ → ℕ → ℕ}
    (hf₁ : ∀ κ qZ, ucPullBridgeFuel qZ (qA κ) ≤ fuel₁ κ qZ)
    (hf₂ : ∀ κ qZ, ucPullBridgeFuel qZ ((tD κ + 1) * qA κ) ≤ fuel₂ κ qZ)
    (hReal : Game.IndistinguishableWithin
      (UC.adaptiveWorld mode π (UC.adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (UC.adaptiveWorld mode φ S_D) UC.AdaptiveEnvWithin ε) :
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (UC.adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
    ∀ qZ, Game.IndistinguishableWithin
      (fun t κ => typedPushGame (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A t.env κ)
        t.aux (fuel₁ κ qZ))
      (fun t κ => typedPushGame
        (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out t.env κ)
        t.aux (fuel₂ κ qZ))
      (fun κ q t => q = qZ ∧ UC.AdaptiveEnvWithin κ q t)
      (fun κ q => ε κ (UC.absorbAdaptiveCheckBound (UC.adaptiveAbsorbBound q (qA κ))
        (UC.DistributedProtocol.distMachineBound (bInitP κ) (bInitN κ) (bIn κ) (bNet κ)))) := by
  intro ρWO S_out
  obtain ⟨hSB, hInd⟩ := UC.compose_toWriteOnce_indistinguishableWithin mem A
    hπ_view hφ_view hρ hSD hA hReal
  refine ⟨hSB, fun qZ κ q t ⟨hq, hW⟩ => ?_⟩
  subst hq
  have hZext : ProbOracleComp.IsQueryBounded (t.env κ t.aux) q :=
    hW.of_le fun u => by cases u <;> simp
  have hAext : (A.machine κ).IsExtQueryBounded (qA κ) :=
    fun u s => ((hA κ).2 u s).of_le fun v => by cases v <;> simp
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem mode _ A t.env κ t.aux hZext hAext (hf₁ κ q),
    eval_exec_adaptiveTypedPushSystem mode _ S_out t.env κ t.aux hZext
      (isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) hAext) (hf₂ κ q)]
  exact hInd κ q t hW

end StatisticalTypedPush

/-! ### 2. Native push emulation (`PushEmulatesWithin` / `PushEmulates`) for write-once protocols -/

section NativePush

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {mode : UC.CorruptionMode}

/-- Native push emulation of `P.toWriteOnceAdaptive .nonErasing` across all initial corruption
schedules implies native push emulation of `P.toAdaptive .erasing`. -/
theorem PushEmulates.of_distributedWriteOnce
    {P : UC.DistributedProtocol n In Out NetQ NetR}
    {Q : UC.AdaptiveProtocol n In Out NQ₂ NR₂ View₂}
    (h : ∀ C₀, PushEmulates (adaptivePushProtocol mode (P.toWriteOnceAdaptive .nonErasing) C₀)
      (adaptivePushProtocol mode Q C₀)) :
    ∀ C₀, PushEmulates (adaptivePushProtocol mode (P.toAdaptive .erasing) C₀)
      (adaptivePushProtocol mode Q C₀) :=
  (adaptiveEmulates_iff_pushEmulates mode _ _).mp
    (UC.AdaptiveEmulates.of_distributedWriteOnce
      ((adaptiveEmulates_iff_pushEmulates mode _ _).mpr h))

/-- Native push emulation of `P.toWriteOnceAdaptive .erasing` across all initial corruption
schedules is equivalent to native push emulation of `P.toAdaptive .erasing`. -/
theorem PushEmulates.toWriteOnceAdaptive_erasing_iff
    {P : UC.DistributedProtocol n In Out NetQ NetR}
    {Q : UC.AdaptiveProtocol n In Out NQ₂ NR₂ View₂} :
    (∀ C₀, PushEmulates (adaptivePushProtocol mode (P.toWriteOnceAdaptive .erasing) C₀)
        (adaptivePushProtocol mode Q C₀)) ↔
      (∀ C₀, PushEmulates (adaptivePushProtocol mode (P.toAdaptive .erasing) C₀)
        (adaptivePushProtocol mode Q C₀)) := by
  rw [← adaptiveEmulates_iff_pushEmulates, ← adaptiveEmulates_iff_pushEmulates]
  exact UC.AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff

/-- Concrete native push adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` (both `.erasing`
and `.nonErasing`, with no `ViewStableOnCorrupt` assumption on `ρ`). -/
theorem PushEmulatesWithin.compose_toWriteOnceAdaptiveHybrid (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pInitP pInitN pIn pNet g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {C₀ : ℕ → Finset (Fin n)}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet)
    (h : PushEmulatesWithin (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀)
      g ε) :
    PushEmulatesWithin
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) C₀)
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) C₀)
      ((UC.compSimPoly (pushPullAdvPoly g + 1)).comp
        (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε 0 (UC.absorbAdaptiveCheckPoly
        (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA))
        (Polynomial.C n * pInitP + pInitN + pIn + pNet))) :=
  PushEmulatesWithin.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem)
    hπ_view hφ_view (UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded hρ mem) h

/-- Asymptotic native push adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` (both
`.erasing` and `.nonErasing`, with no `ViewStableOnCorrupt` assumption on `ρ`). -/
theorem PushEmulates.compose_toWriteOnceAdaptiveHybrid (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pInitP pInitN pIn pNet : Polynomial ℕ} {C₀ : ℕ → Finset (Fin n)}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet)
    (h : PushEmulates (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀)) :
    PushEmulates
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) C₀)
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) C₀) :=
  PushEmulates.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem)
    hπ_view hφ_view (UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded hρ mem) h

/-- Transitive native push realization through a per-party write-once distributed hybrid
`ρ.toWriteOnceAdaptiveHybrid mem` (both `.erasing` and `.nonErasing`). -/
theorem PushEmulates.compose_toWriteOnceAdaptiveHybrid_trans (mem : UC.PartyMemory)
    {NetQ' NetR' View' : Type}
    {ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {ψ : UC.AdaptiveProtocol n In Out NetQ' NetR' View'}
    {pInitP pInitN pIn pNet : Polynomial ℕ} {C₀ : ℕ → Finset (Fin n)}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet)
    (h : PushEmulates (adaptivePushProtocol mode π C₀) (adaptivePushProtocol mode φ C₀))
    (hψ : PushEmulates
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) C₀)
      (adaptivePushProtocol mode ψ C₀)) :
    PushEmulates
      (adaptivePushProtocol mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) C₀)
      (adaptivePushProtocol mode ψ C₀) :=
  (PushEmulates.compose_toWriteOnceAdaptiveHybrid mem hπ_view hφ_view hρ h).trans hψ

end NativePush

/-! ### 3. Closed non-vacuity witnesses for `.erasing` and `.nonErasing` composed regimes -/

section Witnesses

open UC.Computational UC.Computational.AdaptiveProfile

private def witHybrid : UC.DistributedHybridProtocol 2 Bool Bool Unit Unit Bool Bool where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := (fun k => decide (k.val = 0)) <$> ProbComp.unifFin 1
  initNet _ := pure ()
  onInput _ _ x s := do
    let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
    let r ← ProbOracleComp.query (spec := UC.ownPartySpec Bool Bool) x
    return (r.map (xor (decide (k.val = 0))), (xor s.1 x, s.2))
  onNet _ _ s := pure ((), s)
  onCorrupt _ _ ps := !ps

private def witSub : UC.DistributedProtocol 2 Bool Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ x s := do
    let k ← ProbComp.unifFin 1
    return (some (xor x (decide (k.val = 0))), (!s.1, s.2))
  onNet _ _ s := pure ((), s)
  onCorrupt _ _ ps := !ps

private theorem witHybrid_isBoundedAt (κ : ℕ) : witHybrid.IsBoundedAt κ (fun _ => 1) 0 2 0 where
  initParty _ := (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query 1)
  initNet := .pure _ 0
  onInput _ _ _ _ :=
    (UC.Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 1)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  onNet _ _ := .pure _ 0

/-- Statistical non-vacuity witness for BOTH `mem = .erasing` and `mem = .nonErasing`: randomized
`witHybrid` with state-mutating `onCorrupt` instantiates both native `PushEmulates` composition and
concrete `adaptiveTypedPushSystem` `CorruptSync` composition at explicit fuel `ucPullBridgeFuel`. -/
private example (mem : UC.PartyMemory) (C₀ : ℕ → Finset (Fin 2)) (qZ : ℕ) :
    PushEmulates
      (adaptivePushProtocol .adaptive
        (UC.composeAdaptive (witHybrid.toWriteOnceAdaptiveHybrid mem)
          (witSub.toWriteOnceAdaptive .erasing)) C₀)
      (adaptivePushProtocol .adaptive
        (UC.composeAdaptive (witHybrid.toWriteOnceAdaptiveHybrid mem)
          (witSub.toAdaptive .erasing)) C₀) ∧
    Game.IndistinguishableWithin
      (fun t κ => typedPushGame
        (adaptiveTypedPushSystem .adaptive
          (UC.composeAdaptive (witHybrid.toWriteOnceAdaptiveHybrid mem)
            (witSub.toWriteOnceAdaptive mem))
          (UC.adaptiveDummyAdversary C₀ _ _) t.env κ) t.aux (ucPullBridgeFuel qZ 1))
      (fun t κ => typedPushGame
        (adaptiveTypedPushSystem .adaptive
          (UC.composeAdaptive (witHybrid.toWriteOnceAdaptiveHybrid mem)
            (witSub.toWriteOnceAdaptive mem))
          (UC.adaptiveHybridSim .adaptive C₀ (UC.adaptiveDummyAdversary C₀ _ _)) t.env κ)
        t.aux (ucPullBridgeFuel qZ 2))
      (fun κ q t => q = qZ ∧ UC.AdaptiveEnvWithin κ q t) (fun _ _ => 0) := by
  have hpoly : witHybrid.PolyBounded 1 0 2 0 :=
    ⟨fun κ i => by simpa using (witHybrid_isBoundedAt κ).initParty i,
     fun κ => by simpa using (witHybrid_isBoundedAt κ).initNet,
     fun κ i x ps ns => by simpa using (witHybrid_isBoundedAt κ).onInput i x ps ns,
     fun κ q ns => by simpa using (witHybrid_isBoundedAt κ).onNet q ns⟩
  have hsub : PushEmulates (adaptivePushProtocol .adaptive (witSub.toWriteOnceAdaptive .erasing) C₀)
      (adaptivePushProtocol .adaptive (witSub.toAdaptive .erasing) C₀) :=
    (PushEmulates.toWriteOnceAdaptive_erasing_iff.mpr (fun _ => PushEmulates.refl _)) C₀
  refine ⟨PushEmulates.compose_toWriteOnceAdaptiveHybrid mem
      (witSub.toWriteOnceAdaptive_viewStableOnCorrupt .erasing) (.of_erasing rfl) hpoly hsub, ?_⟩
  exact (adaptiveTypedPush_compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync
    (mode := .adaptive) (C₀ := C₀) (ε := fun _ _ => 0) mem
    (witSub.toWriteOnceAdaptive_viewStableOnCorrupt mem)
    (witSub.toWriteOnceAdaptive_viewStableOnCorrupt mem)
    (UC.corruptSync_adaptiveDummyAdversary .adaptive C₀ _) witHybrid_isBoundedAt
    (fun κ => UC.adaptiveDummyAdversary_polyBounded _ _ _ κ)
    (fun _ => UC.Machine.isExtQueryBounded_id _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ _ => by simp)).2 qZ

private abbrev uPortW : UC.WordPort Unit Unit := UC.WordPort.ofDecoder .unit .unit

private abbrev compWitHybrid : UC.DistributedHybridProtocol 1 Unit Unit Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (none, s)
    onNet := fun _ _ s => pure ((), s) }

private abbrev compWitSub : UC.DistributedProtocol 1 Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (none, s)
    onNet := fun _ _ s => pure ((), s) }

private theorem compWitHybrid_isWriteOncePPT :
    compWitHybrid.IsWriteOncePPT uPortW uPortW uPortW .unit := ⟨{
  encNS := Turing.MultiTapeTM.encUnit, netDecoder := .unit
  initParty_ppt := fun _ => (by realize_ppt : Turing.MultiTapeTM.ComputableInPolyTime
    (fun _ : ℕ => ((), ([] : List (Σ n, Fin (n + 1))))) Turing.MultiTapeTM.encUnary _).isPPTOn
  initNet_ppt := (by realize_ppt : Turing.MultiTapeTM.ComputableInPolyTime
    (fun _ : ℕ => ()) Turing.MultiTapeTM.encUnary _).isPPTOn
  onInput_ppt :=
    (by realize_ppt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ => UC.DistInputOut.mk (none : Option Unit) () () []) _ _).isOraclePPTOn
  onNet_ppt :=
    (by realize_ppt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ => ((), ())) _ _).isPPTOn
  onCorrupt_poly := by realize_ppt
  inBound := fun _ _ => 0, inBound_poly := by growth_poly
  onInput_le := fun _ _ _ _ _ _ hr =>
    OracleComp.eq_of_mem_supportWith_pure hr ▸ ⟨le_rfl, le_rfl⟩
  netGrowth := fun _ _ => 0, netGrowth_poly := by growth_poly
  onNet_le := fun _ _ _ _ _ => le_rfl
  corruptGrowth := fun _ => 0, corruptGrowth_poly := by growth_poly
  onCorrupt_le := fun _ _ _ => le_rfl }⟩

attribute [local irreducible] UC.composeAdaptive UC.adaptiveExec UC.adaptiveRouter
  UC.distributedWriteOnceViewDecoder UC.adaptiveHybridViewDecoder UC.WordPort.adaptiveNet in
/-- Computational `steadyExecCut.withRequestCost → execCut.withRequestCost` + closed `IsPPT encBool`
non-vacuity witness for BOTH `mem = .erasing` and `mem = .nonErasing` in `adaptiveTypedPushSystem`,
instantiating `adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_requestCost`. -/
private example (mem : UC.PartyMemory) :
    let P := UC.composeAdaptive (compWitHybrid.toWriteOnceAdaptiveHybrid mem)
      (compWitSub.toWriteOnceAdaptive mem)
    let D := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit)
      (View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit Unit)
        (UC.DistributedWriteOnceView Unit Unit Unit))
      (fun _ => ∅) (Unit ⊕ UC.RoutedNetQ 1 Unit Unit) (Unit ⊕ UC.RoutedNetR Unit Unit)
    let Z : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit))
        (UC.AdaptiveNetR Unit (Unit ⊕ UC.RoutedNetR Unit Unit)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit Unit)
            (UC.DistributedWriteOnceView Unit Unit Unit))) :=
      fun _ _ => pure true
    ∃ S_out : UC.AdaptiveAdversary 1 Unit Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit)
        (Unit ⊕ UC.RoutedNetR Unit Unit)
        (UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit Unit)
          (UC.DistributedWriteOnceView Unit Unit Unit))
        (UC.AdaptiveNetQ 1 Unit (Unit ⊕ UC.RoutedNetQ 1 Unit Unit))
        (UC.AdaptiveNetR Unit (Unit ⊕ UC.RoutedNetR Unit Unit)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView Unit Unit Unit)
            (UC.DistributedWriteOnceView Unit Unit Unit))),
      (∀ κ z,
        (run (adaptiveTypedPushSystem .adaptive P D Z κ) z 1).eval none = 0 ∧
        (run (adaptiveTypedPushSystem .adaptive P S_out Z κ) z 1).eval none = 0) ∧
      Close
        (fun κ z => exec (adaptiveTypedPushSystem .adaptive P D Z κ) z 1)
        (fun κ z => exec (adaptiveTypedPushSystem .adaptive P S_out Z κ) z 1) ∧
      IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
        exec (adaptiveTypedPushSystem .adaptive P D Z κ) z 1) ∧
      IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
        exec (adaptiveTypedPushSystem .adaptive P S_out Z κ) z 1) := by
  intro P D Z
  let dV := UC.distributedWriteOnceViewDecoder Turing.MultiTapeTM.Decoder.unit
    Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit
  let oNet := UC.adaptiveOuterNetPort (uPortW.party (n := 1)) uPortW uPortW.party uPortW dV dV
  have hsubRC : compWitHybrid.SubRequestCostBounded uPortW uPortW :=
    ⟨fun _ _ => 0, .const 0, fun _ _ _ _ _ => .pure _ 0⟩
  have hSubPPT : compWitSub.IsWriteOncePPT uPortW uPortW .unit := compWitHybrid_isWriteOncePPT
  have hSubER := hSubPPT.toWriteOnceAdaptive mem
  have hcomp := adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_requestCost .adaptive mem
    oNet compWitHybrid_isWriteOncePPT hsubRC hSubER hSubER
    (tSub := all (uPortW.party.adaptiveNet uPortW dV)) rfl fun C₀ _ =>
      ⟨UC.adaptiveDummyAdversary C₀ Unit Unit, fun _ => 1,
        fun _ => UC.Machine.isExtQueryBounded_id _,
        UC.adversaryRequestCostBounded_dummyAdversary 0 _,
        UC.corruptSync_adaptiveDummyAdversary .adaptive C₀ _,
        ⟨UC.Machine.isPPTFamily_id _, trivial⟩,
        fun _ hz => ⟨hz.1, trivial⟩,
        fun _ _ _ _ => by simp [negligible_zero]⟩
  obtain ⟨S_out, _, _, _, hres⟩ := hcomp D
    ⟨UC.Machine.isPPTFamily_id _, .const ∅, UC.steadyAdversaryAdmissible_dummy 0 oNet⟩
  have hZppt : Z.IsPPT uPortW.party oNet :=
    (Turing.MultiTapeTM.ComputableInPolyTime.const true).isOraclePPTOn
  have hZrc : AdaptiveHasPolyRequestCost uPortW.party oNet Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hZtest : ((steadyExecCut .adaptive uPortW.party (uPortW.sum (uPortW.party.sum uPortW))
      (UC.adaptiveHybridViewDecoder dV dV) oNet P).withRequestCost uPortW.party oNet).Tests
      uPortW.party oNet D Z :=
    ⟨hZppt, adaptiveExecCap_compose_toWriteOnce_of_requestCost .adaptive mem dV
      compWitHybrid_isWriteOncePPT hsubRC hSubER (UC.Machine.isPPTFamily_id _) (.const ∅)
      (UC.adversaryRequestCostBounded_dummyAdversary 0 _) hZrc, hZrc⟩
  exact ⟨S_out, hres Z hZtest (bZ := fun _ _ => 0) (tA := fun _ => 1)
    (fun _ _ => .pure _ 0) (fun _ => UC.Machine.isExtQueryBounded_id _)
    (fun _ _ => by simp [ucPullBridgeFuel]) (fun _ _ => by simp [ucPullBridgeFuel])⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
