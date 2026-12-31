/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Query Budgets, Pull-to-Push Bridges, and Projection Laws for Write-Once Distributed Protocols

Original library infrastructure (no cited theorem) connecting per-party write-once distributed
protocols and composed hybrids (`UC.DistributedWriteOnce`, `UC.DistributedWriteOnceComposition`) to
the statically typed three-role snapshot-adaptive push runtime `adaptiveTypedPushSystem`
(`UC.TypedPush.Adaptive.PullBridge`, `UC.TypedPush.Adaptive.PullBridgeConcrete`).

## Model and scope

* **Wrapper-only pull-bridge embedding (plus native protocol-node monotonicity):** Every
  `adaptiveTypedPushSystem` output-law and budget theorem applies strictly to embedded pull-model
  wrappers (`adaptiveProtoComp`, `adaptiveAdvComp`, `adaptiveEnvComp`) in this library's
  fixed-`n`-party, single-session, snapshot adaptive-corruption, single-token push runtime, with
  `composeAdaptive` embedded as one monolithic `.proto` node (not a multi-node push-level subroutine
  split, not arbitrary native `PushComponent` adversaries or `EnvComponent` environments, and not
  Canetti's ITM UC model or Section 7.1.1 write-once worktapes ([Canetti2020])). Only
  `support_runFrom_adaptiveProtoComp_toWriteOnce_mono` quantifies over arbitrary native
  `PushComponent` adversaries and `EnvComponent` environments.
* **Two explicit call-budget notions:** `Machine.IsExtQueryBounded` and
  `ProbOracleComp.IsQueryBounded` charge `1` per external query and `0` per private coin draw,
  governing the scheduler step bound `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1`.
  `Machine.IsBounded` and `OracleComp.IsQueryBounded` charge `1` per external query and `1` per
  private `ProbComp.unifFin` draw, governing all-fuel reachable-run sampling-call budgets. Neither
  bounds Turing-machine or Word-RAM running time.
* **Zero overhead from write-once logging and internal subroutine calls:** Coin-tape logging adds
  zero sampling or query overhead (`distMachineBound`), and `ρ`'s internal subroutine queries inside
  `composeAdaptive` run within one `.proto` activation without inflating `ucPullBridgeFuel`.

## Main results

* `isExtQueryBounded_mapNetRAdversary`, `isExtQueryBounded_adaptiveHybridSim`,
  `isExtQueryBounded_compAdaptiveHybridSim`: external-query budgets for reply-mapped, hybrid, and
  composed adaptive simulators.
* `isQueryBounded_run_adaptiveTypedPushSystem_toWriteOnce`,
  `isQueryBounded_run_adaptiveTypedPushSystem_compose_toWriteOnce`: all-fuel reachable-run
  sampling-call budgets for standalone and composed write-once runs.
* `eval_run_adaptiveTypedPushSystem_toWriteOnce`,
  `eval_exec_adaptiveTypedPushSystem_toWriteOnce`,
  `eval_run_adaptiveTypedPushSystem_toWriteOnce_none_eq_zero`: pull-to-push bridges and zero
  timeout probability for `P.toWriteOnceAdaptive mem`.
* `eval_exec_adaptiveTypedPushSystem_toWriteOnce_project`,
  `eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing`,
  `eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing_eq`: exact projection and `.erasing`
  equivalence laws for `P.toWriteOnceAdaptive`.
* `eval_run_adaptiveTypedPushSystem_compose_toWriteOnce`,
  `eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce`,
  `eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_none_eq_zero`: pull-to-push bridges and
  zero timeout probability for `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ`.
* `eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_outer_project`,
  `eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_sub_project`,
  `eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_project`,
  `eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_erasing_eq`: exact projection and
  `.erasing` equivalence laws commuting with `UC.composeAdaptive`.
* `support_runFrom_adaptiveProtoComp_toWriteOnce_mono`: multi-step write-once `TapePrefix`
  monotonicity, `initRecord` immutability, corruption monotonicity, and `.static`-mode freeze for
  arbitrary native adversaries and environments.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 3.1.2, and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

/-! ### 1. External-query and all-fuel reachable-run sampling budgets -/

section Budgets

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ Viewρ AdvQ AdvR : Type}

/-- Mapping network replies via `UC.mapNetRAdversary` preserves external-query budgets with zero
overhead. -/
theorem isExtQueryBounded_mapNetRAdversary {View₁' View₂' : Type}
    (f : UC.AdaptiveNetR Out NetR View₁' → UC.AdaptiveNetR Out NetR View₂')
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View₂' AdvQ AdvR} {κ tA : ℕ}
    (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((UC.mapNetRAdversary f A).machine κ).IsExtQueryBounded tA := fun q s => by
  refine OracleComp.IsCostBounded.interpret (fun u => ?_) (hA q s)
  rcases u with k | nq
  · exact OracleComp.IsCostBounded.query (Sum.inl k)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query nq)

private theorem isExtQueryBounded_liftSimSubNet {α : Type}
    (expectedC : Finset (Fin n))
    {program : ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n SubIn NQ₂) (UC.AdaptiveNetR SubOut NR₂ View₂)) α} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded program m) :
    ProbOracleComp.IsQueryBounded
      (UC.liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
        expectedC program) m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | (⟨_, _⟩ | _ | _)
  · exact OracleComp.IsCostBounded.query (Sum.inl k)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · dsimp only [OracleComp.sumHandler]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Generic all-states per-activation external-query budget `tD + 1` for
`UC.adaptiveHybridSim mode C₀ S_D` from `(S_D.machine κ).IsExtQueryBounded tD`: `.corrupt i` runs
`liftSimSubNet` (`≤ tD`) followed by one outer `.corrupt i` query (`+1`). -/
theorem isExtQueryBounded_adaptiveHybridSim (mode : UC.CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : UC.AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (UC.AdaptiveNetQ n SubIn NQ₁) (UC.AdaptiveNetR SubOut NR₁ View₁)} {κ tD : ℕ}
    (hSD : (S_D.machine κ).IsExtQueryBounded tD) :
    ((UC.adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S_D).machine κ).IsExtQueryBounded (tD + 1) := by
  rintro q ⟨sS, expectedC⟩
  rcases q with ⟨_, _⟩ | i | (_ | q)
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (Nat.le_add_left 1 tD)
  · change ProbOracleComp.IsQueryBounded
      (((UC.adaptiveHybridSimMachine mode (C₀ κ) (S_D.machine κ)).handle (.corrupt i)).run
        (sS, expectedC)) (tD + 1)
    rw [UC.adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · exact (isExtQueryBounded_liftSimSubNet _ (hSD (.corrupt i) sS)).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (Nat.le_add_left 1 tD)
  · exact ((isExtQueryBounded_liftSimSubNet expectedC
      (hSD (UC.routedToAdaptiveNetQ q) sS)).bind_pure).mono (Nat.le_succ tD)

/-- Composed per-activation external-query budget `(tD + 1) * tA` for
`UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A`. -/
theorem isExtQueryBounded_compAdaptiveHybridSim (mode : UC.CorruptionMode)
    {S_D : UC.AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (UC.AdaptiveNetQ n SubIn NQ₁) (UC.AdaptiveNetR SubOut NR₁ View₁)}
    {A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ UC.RoutedNetR SubOut NR₁) (UC.AdaptiveHybridView Viewρ View₁) AdvQ AdvR}
    {κ tD tA : ℕ} (hSD : (S_D.machine κ).IsExtQueryBounded tD)
    (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A).machine κ).IsExtQueryBounded
      ((tD + 1) * tA) :=
  Nat.mul_comm tA (tD + 1) ▸ hA.comp (isExtQueryBounded_adaptiveHybridSim mode A.initial hSD)

/-- All-fuel reachable-run sampling-call budget for `P.toWriteOnceAdaptive mem` in
`adaptiveTypedPushSystem`, with zero coin-logging overhead (`distMachineBound`). -/
theorem isQueryBounded_run_adaptiveTypedPushSystem_toWriteOnce
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    {κ bInitN bIn bNet qA qZ : ℕ} {bInitP : Fin n → ℕ} {z : List Bool}
    (hInitP : ∀ i, (P.initParty κ i).IsQueryBounded (bInitP i))
    (hInitN : (P.initNet κ).IsQueryBounded bInitN)
    (hIn : ∀ i x ps ns, ((P.onInput κ i x).run (ps, ns)).IsQueryBounded bIn)
    (hNet : ∀ q ns, ((P.onNet κ q).run ns).IsQueryBounded bNet)
    (hA : (A.machine κ).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel : ℕ) :
    let qP := UC.DistributedProtocol.distMachineBound bInitP bInitN bIn bNet
    (run (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z fuel).IsQueryBounded
      (qA + qP + fuel * max qZ (max qA qP)) :=
  isQueryBounded_run_adaptiveTypedPushSystem mode
    (P.toWriteOnceAdaptive_isBounded mem hInitP hInitN hIn hNet) hA hZ fuel

/-- All-fuel reachable-run sampling-call budgets for both the real and simulated ideal composed
`adaptiveTypedPushSystem` runs of `ρ.toWriteOnceAdaptiveHybrid mem` in every `CorruptionMode` and
`PartyMemory`. -/
theorem isQueryBounded_run_adaptiveTypedPushSystem_compose_toWriteOnce
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : UC.AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁)
    (φ : UC.AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : UC.AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (UC.AdaptiveNetQ n SubIn NQ₁) (UC.AdaptiveNetR SubOut NR₁ View₁))
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ UC.RoutedNetR SubOut NR₁)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    {κ bInitN bIn bNet qπ qφ qD qA qZ : ℕ} {bInitP : Fin n → ℕ} {z : List Bool}
    (hρ : ρ.IsBoundedAt κ bInitP bInitN bIn bNet)
    (hπ : (π.machine κ).IsBounded qπ) (hφ : (φ.machine κ).IsBounded qφ)
    (hSD : (S_D.machine κ).IsBounded qD) (hA : (A.machine κ).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel₁ fuel₂ : ℕ) :
    let qρ := UC.DistributedProtocol.distMachineBound bInitP bInitN bIn bNet
    let qR := UC.adaptiveCompSimBound qπ qρ
    let qI := UC.adaptiveCompSimBound qφ qρ
    let qS := UC.adaptiveCompSimBound (qD + 1) qA
    (run (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) A Z κ) z fuel₁).IsQueryBounded
      (qA + qR + fuel₁ * max qZ (max qA qR)) ∧
    (run (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
        (UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A) Z κ)
      z fuel₂).IsQueryBounded
      (qS + qI + fuel₂ * max qZ (max qS qI)) :=
  have hρB := UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_isBounded mem hρ
  have hHS := UC.adaptiveHybridSim_isBounded_at (In := In) (Out := Out) (NetQ := NetQ)
    (NetR := NetR) (Viewρ := UC.DistributedWriteOnceView In Out ρ.PartyState) mode A.initial hSD
  ⟨isQueryBounded_run_adaptiveTypedPushSystem mode
      (UC.composeAdaptive_isBounded hρB hπ) hA hZ fuel₁,
   isQueryBounded_run_adaptiveTypedPushSystem mode (UC.composeAdaptive_isBounded hρB hφ)
     (UC.compAdaptiveSim_isBounded hHS hA) hZ fuel₂⟩

end Budgets

/-! ### 2. Pull-to-push bridges, zero-timeout completion, and projection / `.erasing` laws -/

section Bridges

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR Viewρ Viewσ AdvQ AdvR : Type}

/-- Pull-to-push `run` bridge for `P.toWriteOnceAdaptive mem` (`.erasing` and `.nonErasing`). -/
theorem eval_run_adaptiveTypedPushSystem_toWriteOnce
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z fuel).eval =
      (UC.adaptiveExec mode (P.toWriteOnceAdaptive mem) A Z κ z).eval.map some :=
  eval_run_adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ z hZ hA hfuel

/-- Pull-to-push `exec` bridge for `P.toWriteOnceAdaptive mem` (`.erasing` and `.nonErasing`). -/
theorem eval_exec_adaptiveTypedPushSystem_toWriteOnce
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z fuel).eval =
      (UC.adaptiveExec mode (P.toWriteOnceAdaptive mem) A Z κ z).eval :=
  eval_exec_adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ z hZ hA hfuel

/-- Zero timeout mass for `P.toWriteOnceAdaptive mem` once `ucPullBridgeFuel bZ tA ≤ fuel`. -/
theorem eval_run_adaptiveTypedPushSystem_toWriteOnce_none_eq_zero
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z fuel).eval none = 0 :=
  eval_run_adaptiveTypedPushSystem_none_eq_zero mode (P.toWriteOnceAdaptive mem) A Z κ z hZ hA hfuel

/-- Exact projection law in `adaptiveTypedPushSystem`: projecting `DistributedWriteOnceView` down
to `P.PartyState` recovers `P.toAdaptive .erasing` with identical output distribution. -/
theorem eval_exec_adaptiveTypedPushSystem_toWriteOnce_project
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR P.PartyState AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem)
        (UC.mapNetRAdversary UC.projectDistributedWriteOnceNetR A) Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode (P.toAdaptive .erasing) A Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₂,
    UC.adaptiveExec_toWriteOnceAdaptive_project]

/-- Exact erasure law in `adaptiveTypedPushSystem`: dropping `initRecord` and `tape` from
`P.toWriteOnceAdaptive .nonErasing` recovers `P.toWriteOnceAdaptive .erasing`. -/
theorem eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive .nonErasing)
        (UC.mapNetRAdversary UC.dropDistributedWriteOnceNetR A) Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive .erasing) A Z κ)
        z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₂,
    UC.adaptiveExec_toWriteOnceAdaptive_erasing]

/-- Exact `.erasing` equivalence in `adaptiveTypedPushSystem` between
`P.toWriteOnceAdaptive .erasing` and `P.toAdaptive .erasing`. -/
theorem eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing_eq
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.DistributedWriteOnceView In Out P.PartyState)
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive .erasing) A Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode (P.toAdaptive .erasing)
        (UC.mapNetRAdversary UC.liftDistributedWriteOnceErasingNetR A) Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₂,
    UC.adaptiveExec_toWriteOnceAdaptive_erasing_eq]

/-- Pull-to-push `run` bridge for `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` (both
`.erasing` and `.nonErasing`): internal subroutine calls run inside one `.proto` activation and do
not inflate `ucPullBridgeFuel bZ tA`. -/
theorem eval_run_adaptiveTypedPushSystem_compose_toWriteOnce
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : UC.AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) Viewσ) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ) z fuel).eval =
      (UC.adaptiveExec mode (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ)
        A Z κ z).eval.map some :=
  eval_run_adaptiveTypedPushSystem mode
    (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ z hZ hA hfuel

/-- Pull-to-push `exec` bridge for `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` (both
`.erasing` and `.nonErasing`). -/
theorem eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : UC.AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) Viewσ) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ) z fuel).eval =
      (UC.adaptiveExec mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ z).eval :=
  eval_exec_adaptiveTypedPushSystem mode
    (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ z hZ hA hfuel

/-- Zero timeout probability for `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` once
`ucPullBridgeFuel bZ tA ≤ fuel`. -/
theorem eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_none_eq_zero
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : UC.AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState) Viewσ) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ) z fuel).eval none = 0 :=
  eval_run_adaptiveTypedPushSystem_none_eq_zero mode
    (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) A Z κ z hZ hA hfuel

/-- Exact outer projection law commuting with `UC.composeAdaptive` in `adaptiveTypedPushSystem`. -/
theorem eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_outer_project
    (mode : UC.CorruptionMode)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (mem : UC.PartyMemory)
    (σ : UC.AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView ρ.PartyState Viewσ) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ)
        (UC.mapNetRAdversary (UC.mapAdaptiveNetR
          (UC.AdaptiveHybridView.bimap UC.DistributedWriteOnceView.current id)) A)
        Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) A Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₂,
    UC.adaptiveExec_compose_toWriteOnce_outer_project]

/-- Exact subroutine projection law commuting with `UC.composeAdaptive` in
`adaptiveTypedPushSystem`. -/
theorem eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_sub_project
    (mode : UC.CorruptionMode)
    (ρ : UC.AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (P : UC.DistributedProtocol n SubIn SubOut NQ NR) (memσ : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView Viewρ P.PartyState) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive ρ (P.toWriteOnceAdaptive memσ))
        (UC.mapNetRAdversary (UC.mapAdaptiveNetR
          (UC.AdaptiveHybridView.bimap id UC.DistributedWriteOnceView.current)) A)
        Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive ρ (P.toAdaptive .erasing)) A Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₂,
    UC.adaptiveExec_compose_toWriteOnce_sub_project]

/-- Exact joint projection law commuting with `UC.composeAdaptive` in `adaptiveTypedPushSystem`. -/
theorem eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_project
    (mode : UC.CorruptionMode)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (P : UC.DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView ρ.PartyState P.PartyState) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ))
        (UC.mapNetRAdversary (UC.mapAdaptiveNetR
          (UC.AdaptiveHybridView.bimap UC.DistributedWriteOnceView.current
            UC.DistributedWriteOnceView.current)) A)
        Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toAdaptiveHybrid .erasing) (P.toAdaptive .erasing))
        A Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₂,
    UC.adaptiveExec_compose_toWriteOnce_joint_project]

/-- Exact joint `.erasing` equivalence commuting with `UC.composeAdaptive` in
`adaptiveTypedPushSystem`. -/
theorem eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_erasing_eq
    (mode : UC.CorruptionMode)
    (ρ : UC.DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (P : UC.DistributedProtocol n SubIn SubOut NQ NR)
    (A : UC.AdaptiveAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n SubIn NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView In Out ρ.PartyState)
        (UC.DistributedWriteOnceView SubIn SubOut P.PartyState)) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) (P.toWriteOnceAdaptive .erasing))
        A Z κ) z fuel₁).eval =
      (exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toAdaptiveHybrid .erasing) (P.toAdaptive .erasing))
        (UC.mapNetRAdversary (UC.mapAdaptiveNetR
          (UC.AdaptiveHybridView.bimap UC.DistributedWriteOnceView.ofErasing
            UC.DistributedWriteOnceView.ofErasing)) A)
        Z κ) z fuel₂).eval := by
  rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z hZ hA hfuel₁,
    eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z hZ
      (isExtQueryBounded_mapNetRAdversary _ hA) hfuel₂,
    UC.adaptiveExec_compose_toWriteOnce_joint_erasing_eq]

end Bridges

/-! ### 3. Native-participant write-once monotonicity on `adaptiveProtoComp` -/

section NativeMonotonicity

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

private theorem support_adaptiveProtoComp_toWriteOnce_step
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (inp : PortInput (adaptiveProtoSig n In Out NetQ NetR
      (UC.DistributedWriteOnceView In Out P.PartyState)))
    (rs : UC.AdaptiveRouterState ((P.toWriteOnceAdaptive mem).machine κ).State
      (UC.DistributedWriteOnceView In Out P.PartyState) n)
    {out : PushOutcome (adaptiveProtoSig n In Out NetQ NetR
      (UC.DistributedWriteOnceView In Out P.PartyState))}
    {rs' : UC.AdaptiveRouterState ((P.toWriteOnceAdaptive mem).machine κ).State
      (UC.DistributedWriteOnceView In Out P.PartyState) n}
    (hmem : (out, rs') ∈
      ((adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀).handle inp rs).eval.support) :
    rs.inner.TapePrefix rs'.inner ∧
      (∀ j, (rs'.inner.inner.parties j).initRecord = (rs.inner.inner.parties j).initRecord) := by
  have hrun (q : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ)
      {a : UC.adaptiveProtocolSpec n In Out NetQ NetR
        (UC.DistributedWriteOnceView In Out P.PartyState) q}
      (hx : (a, rs') ∈ (UC.Machine.closeProgram
        (((UC.adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).handle q).run rs)).eval.support)
      : rs.inner.TapePrefix rs'.inner ∧
        (∀ j, (rs'.inner.inner.parties j).initRecord = (rs.inner.inner.parties j).initRecord) := by
    have hq := P.adaptiveRouter_toWriteOnceAdaptive_monotone mode mem κ C₀
      (ProbOracleComp.query (spec := UC.adaptiveProtocolSpec n In Out NetQ NetR
        (UC.DistributedWriteOnceView In Out P.PartyState)) q) rs (a := a) (rs' := rs')
    have hstep : (UC.adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).runFrom
        (ProbOracleComp.query (spec := UC.adaptiveProtocolSpec n In Out NetQ NetR
          (UC.DistributedWriteOnceView In Out P.PartyState)) q) rs =
        ((UC.adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).handle q).run rs :=
      OracleComp.run_interpret_query _ _ _
    rw [hstep] at hq
    exact ⟨(hq hx).1, (hq hx).2.1⟩
  rcases inp with ⟨p, q⟩
  cases p <;> dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp] at hmem
  · supp_cases hmem with ⟨⟨a, s'⟩, hs, rfl, rfl⟩
    exact hrun (.inl q) hs
  · supp_cases hmem with ⟨⟨a, s'⟩, hs, rfl, rfl⟩
    exact hrun (.inr q) hs

/-- **Multi-step write-once monotonicity for arbitrary native push participants:** across any
`runFrom` of `execSystem (adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀) A Z` with
*arbitrary* native `A` and `Z`, every party's write-once activation tape grows only by suffix
(`TapePrefix`), every party's `initRecord` stays immutable, `corrupted` grows monotonically (frozen
in `.static` mode), and global router `CorruptionReport.history` is always `none`. -/
theorem support_runFrom_adaptiveProtoComp_toWriteOnce_mono
    (mode : UC.CorruptionMode) (P : UC.DistributedProtocol n In Out NetQ NetR)
    (mem : UC.PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR
      (UC.DistributedWriteOnceView In Out P.PartyState) AdvQ AdvR))
    (Z : EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR)) (fuel : ℕ)
    {ts ts' : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR
        (UC.DistributedWriteOnceView In Out P.PartyState) AdvQ AdvR)}
    {st st' : SystemState
      (execSystem (adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀) A Z)}
    (hmem : (ts', st') ∈
      (runFrom (execSystem (adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀) A Z)
        fuel ts st).eval.support) :
    (st.node .proto).inner.TapePrefix (st'.node .proto).inner ∧
      (∀ j, ((st'.node .proto).inner.inner.parties j).initRecord =
        ((st.node .proto).inner.inner.parties j).initRecord) ∧
      (st.node .proto).corrupted ⊆ (st'.node .proto).corrupted ∧
      (mode = .static → (st'.node .proto).corrupted = (st.node .proto).corrupted) ∧
      (∀ j, ((P.toWriteOnceAdaptive mem).corruptionReport κ j (st'.node .proto)).history =
        none) := by
  have hwo : ∀ (f : ℕ) {ts₀ : SchedulerState _ _}
      {st₀ : SystemState
        (execSystem (adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀) A Z)},
      (ts', st') ∈
        (runFrom (execSystem (adaptiveProtoComp mode (P.toWriteOnceAdaptive mem) κ C₀) A Z)
          f ts₀ st₀).eval.support →
      (st₀.node .proto).inner.TapePrefix (st'.node .proto).inner ∧
        ∀ j, ((st'.node .proto).inner.inner.parties j).initRecord =
          ((st₀.node .proto).inner.inner.parties j).initRecord := by
    intro f
    induction f with
    | zero =>
      intro ts₀ st₀ hm
      supp_cases hm [runFrom_zero]
      exact ⟨.refl _, fun _ => rfl⟩
    | succ f ih =>
      intro ts₀ st₀ hm
      rw [runFrom_succ] at hm
      supp_cases hm with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
      obtain ⟨htp₂, hir₂⟩ := ih h₂
      suffices hstep : (st₀.node .proto).inner.TapePrefix (st₁.node .proto).inner ∧
          ∀ j, ((st₁.node .proto).inner.inner.parties j).initRecord =
            ((st₀.node .proto).inner.inner.parties j).initRecord from
        ⟨hstep.1.trans htp₂, fun j => (hir₂ j).trans (hstep.2 j)⟩
      cases ho : ts₀.output with
      | some _ =>
        supp_cases h₁ [step, ho]
        exact ⟨.refl _, fun _ => rfl⟩
      | none =>
        cases ht : ts₀.token with
        | env _ =>
          supp_cases h₁ [step, ho, ht] with ⟨⟨_, _⟩, _, rfl, rfl⟩
          exact ⟨.refl _, fun _ => rfl⟩
        | node r inp =>
          by_cases hh : r ∈ ts₀.halted
          · supp_cases h₁ [step, ho, ht, hh, ↓reduceIte]
            exact ⟨.refl _, fun _ => rfl⟩
          · supp_cases h₁ [step, ho, ht, hh, ↓reduceIte] with ⟨⟨_, s'⟩, hs, rfl, rfl⟩
            cases r with
            | adv =>
              rw [SystemState.updateNode_node_ne st₀ (by decide : PushRole.proto ≠ .adv)]
              exact ⟨UC.WriteOnceState.TapePrefix.refl (st₀.node .proto).inner, fun _ => rfl⟩
            | proto =>
              simpa only [SystemState.updateNode_node_self] using
                support_adaptiveProtoComp_toWriteOnce_step mode P mem κ C₀ inp _ hs
  obtain ⟨htp, hir⟩ := hwo fuel hmem
  obtain ⟨hcor, _, hstat⟩ := support_runFrom_adaptiveProtoComp_mono mode
    (P.toWriteOnceAdaptive mem) κ C₀ A Z fuel hmem
  exact ⟨htp, hir, hcor, hstat, fun _ => rfl⟩

end NativeMonotonicity

end Cslib.Crypto.Protocols.UC.TypedPush
