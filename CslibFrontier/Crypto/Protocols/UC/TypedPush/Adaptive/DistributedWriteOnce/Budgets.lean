/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete
import CslibFrontier.Tactic.SuppCases

/-!
# Sampling Budgets and Write-Once Monotonicity for Distributed Protocols in `UC.TypedPush`

Original library infrastructure (no cited theorem) connecting per-party write-once distributed
protocols and composed hybrids (`UC.DistributedWriteOnce`, `UC.DistributedWriteOnceComposition`) to
the statically typed three-role snapshot-adaptive push runtime `adaptiveTypedPushSystem`
(`UC.TypedPush.Adaptive.PullBridge`, `UC.TypedPush.Adaptive.PullBridgeConcrete`). The pull-to-push
bridges `eval_run_adaptiveTypedPushSystem`, `eval_exec_adaptiveTypedPushSystem`, and
`eval_run_adaptiveTypedPushSystem_none_eq_zero` apply verbatim at `P.toWriteOnceAdaptive mem` and
`UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ`.

## Model and scope

* **Embedded pull-model wrappers vs. native participants:** The budget theorems apply strictly to
  embedded pull-model wrappers (`adaptiveProtoComp`, `adaptiveAdvComp`, `adaptiveEnvComp`) in this
  library's fixed-`n`-party, single-session, snapshot adaptive-corruption, single-token push
  runtime, with `composeAdaptive` embedded as one monolithic `.proto` node (not a multi-node
  push-level subroutine split, and not Canetti's ITM UC model or Section 7.1.1 write-once worktapes
  ([Canetti2020])). Only `support_runFrom_adaptiveProtoComp_toWriteOnce_mono` quantifies over
  arbitrary native `PushComponent` adversaries and `EnvComponent` environments.
* **Total-call budgets:** `Machine.IsBounded` and `OracleComp.IsQueryBounded` charge `1` per
  external query and `1` per private `ProbComp.unifFin` draw, governing all-fuel reachable-run
  sampling-call budgets. They do not bound Turing-machine or Word-RAM running time.
* **Zero overhead from write-once logging:** Coin-tape logging adds zero sampling or query overhead
  (`distMachineBound`).

## Main results

* `isQueryBounded_run_adaptiveTypedPushSystem_toWriteOnce`,
  `isQueryBounded_run_adaptiveTypedPushSystem_compose_toWriteOnce`: all-fuel reachable-run
  sampling-call budgets for standalone and composed write-once runs.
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

/-! ### 1. All-fuel reachable-run sampling budgets -/

section Budgets

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR : Type}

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

/-! ### 2. Native-participant write-once monotonicity on `adaptiveProtoComp` -/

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
      (ProbOracleComp.query q) rs (a := a) (rs' := rs')
    rw [show (UC.adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).runFrom
        (ProbOracleComp.query q) rs =
        ((UC.adaptiveRouter mode (P.toWriteOnceAdaptive mem) κ C₀).handle q).run rs from
      OracleComp.run_interpret_query _ _ _] at hq
    exact ⟨(hq hx).1, (hq hx).2.1⟩
  rcases inp with ⟨p, q⟩
  cases p <;>
    supp_cases hmem [adaptiveProtoComp, adaptiveClosedProtoComp] with ⟨⟨_, _⟩, hs, rfl, rfl⟩
  · exact hrun (.inl q) hs
  · exact hrun (.inr q) hs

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
