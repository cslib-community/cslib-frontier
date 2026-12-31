/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOnceExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete

/-!
# Closed `IsPPT encBool` Output Laws for Write-Once Distributed Protocols in `UC.TypedPush`

Original library results (no cited theorem) establishing closed uniform strict-PPT Boolean output
laws (`IsPPT encBool`) for `adaptiveTypedPushSystem` on standalone `P.toWriteOnceAdaptive mem` and
composed `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem)` runs (covering both `.erasing` and
`.nonErasing` modes), from `UC.Computational.isPPT_run_adaptiveRouter_of_erasingRouter_requestCost`
and the request-cost transport of `UC.PPT.DistributedWriteOnceExecCut`.

## Model and scope

* **Output laws only, not scheduler runtime:** `IsPPT encBool` certifies the Boolean output
  distribution of `TypedPush.exec (adaptiveTypedPushSystem ..)` at sufficient `ucPullBridgeFuel`,
  not a running-time bound on the `TypedPush` scheduler.
* **Wrapper-only pull-bridge embedding:** Applies strictly to embedded pull-model wrappers in
  `adaptiveTypedPushSystem` (not arbitrary native `PushComponent` adversaries or `EnvComponent`
  environments, and not Canetti's ITM UC model ([Canetti2020])). External-query budgets (`bZ`,
  `tA`, `tD`) are explicit hypotheses.

## Main results

* `isPPT_adaptiveTypedPush_toWriteOnce`: closed `IsPPT encBool` output law for
  `P.toWriteOnceAdaptive mem` in `adaptiveTypedPushSystem` (both `PartyMemory` modes).
* `isPPT_adaptiveTypedPush_compose_toWriteOnce`: closed `IsPPT encBool` output law for
  `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π` in `adaptiveTypedPushSystem` (both
  `PartyMemory` modes).
* `isPPT_adaptiveTypedPush_compose_toWriteOnce_sim`: closed `IsPPT encBool` output law for the
  simulated composed `adaptiveTypedPushSystem` under `S_D.CorruptSync` (both `PartyMemory` modes,
  no steadiness required on `A`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3 and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational

/-- Closed `IsPPT encBool` output law for `P.toWriteOnceAdaptive mem` in `adaptiveTypedPushSystem`
(both `.erasing` and `.nonErasing` modes), under `AdaptiveHasPolyRequestCost` and
`AdversaryRequestCostBounded` (output law only, not a scheduler runtime bound). -/
theorem isPPT_adaptiveTypedPush_toWriteOnce
    {n : ℕ} [NeZero n] {I O NQ NR Q R : Type} (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {P : UC.DistributedProtocol n I O NQ NR}
    {io : UC.WordPort I O} {net : UC.WordPort NQ NR} {ctrl : UC.WordPort Q R}
    {eP : P.PartyState ↪ List Bool} (dP : Decoder eP)
    (hP : P.IsWriteOncePPT io net dP)
    {A : UC.AdaptiveAdversary n I O NQ NR (UC.DistributedWriteOnceView I O P.PartyState) Q R}
    (hA : A.IsPPT (io.party.adaptiveNet net
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP)) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (io.party.adaptiveNet net
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP)) ctrl
      (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R} (hZ : Z.IsPPT io.party ctrl)
    (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z (fuel κ z)) := by
  let dV := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := hZrc.absorbAdaptiveAdversary hArc
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode dV hAinit
    (UC.WordPort.computable_partyIndex io) (hP.toWriteOnceAdaptive mem) hZA hZArc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z (hbZ κ z) (htA κ) (hfuel κ z),
      UC.adaptiveExec_eq_adaptiveExec_dummy, UC.adaptiveExec_dummyAdversary]

/-- Closed `IsPPT encBool` output law for the real composed `adaptiveTypedPushSystem` run of
`UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π` (both `.erasing` and `.nonErasing` modes),
under `AdaptiveHasPolyRequestCost` and `AdversaryRequestCostBounded` (output law only). -/
theorem isPPT_adaptiveTypedPush_compose_toWriteOnce
    {n : ℕ} [NeZero n] {I O N B J K XQ XR V₁ Q R : Type}
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n I O N B J K}
    {π : UC.AdaptiveProtocol n J K XQ XR V₁}
    {io : UC.WordPort I O} {raw : UC.WordPort N B} {subIo : UC.WordPort J K}
    {nq₁ : UC.WordPort XQ XR} {ctrl : UC.WordPort Q R}
    {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP} {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    {A : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
    (hA : A.IsPPT (UC.adaptiveOuterNetPort io.party raw subIo.party nq₁
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (UC.adaptiveOuterNetPort io.party raw
      subIo.party nq₁ (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁)
      ctrl (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R}
    (hZ : Z.IsPPT io.party ctrl) (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) A Z κ) z (fuel κ z)) := by
  let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := hZrc.absorbAdaptiveAdversary hArc
  have hcapρ := adaptiveParentCap_of_requestCost mode hAinit dVρ dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hZArc
  have hIn := hZA.absorbAdaptiveHybrid_of_erasingRouter mode hAinit dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hcapρ
  have hInrc := hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode dV₁ hAinit
    (UC.WordPort.computable_partyIndex subIo) hπ hIn hInrc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z (hbZ κ z) (htA κ) (hfuel κ z),
      UC.adaptiveExec_eq_adaptiveExec_dummy,
      UC.adaptiveExec_compose_dummy mode A.initial _ π
        (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hπ.1),
      UC.adaptiveExec_dummyAdversary]

/-- Closed `IsPPT encBool` output law for the simulated ideal composed `adaptiveTypedPushSystem`
run of `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ` against
`UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A` under `S_D.CorruptSync` (both
`.erasing` and `.nonErasing` modes, no `A.IsSteady` required; output law only). -/
theorem isPPT_adaptiveTypedPush_compose_toWriteOnce_sim
    {n : ℕ} [NeZero n] {I O N B J K XQ XR FQ FR V₁ V₂ Q R : Type}
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n I O N B J K}
    {φ : UC.AdaptiveProtocol n J K FQ FR V₂}
    {io : UC.WordPort I O} {raw : UC.WordPort N B} {subIo : UC.WordPort J K}
    {nq₁ : UC.WordPort XQ XR} {nq₂ : UC.WordPort FQ FR} {ctrl : UC.WordPort Q R}
    {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP}
    {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁} {eV₂ : V₂ ↪ List Bool} {dV₂ : Decoder eV₂}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    {S_D : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁)}
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : UC.AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ))
    {A : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hA : A.IsPPT (UC.adaptiveOuterNetPort io.party raw subIo.party nq₁
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (UC.adaptiveOuterNetPort io.party raw
      subIo.party nq₁ (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁)
      ctrl (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R}
    (hZ : Z.IsPPT io.party ctrl) (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tD tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) ((tD κ + 1) * tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
        (UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A) Z κ) z (fuel κ z)) := by
  let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := hZrc.absorbAdaptiveAdversary hArc
  have hcapρ := adaptiveParentCap_of_requestCost mode hAinit dVρ dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hZArc
  have hIn := hZA.absorbAdaptiveHybrid_of_erasingRouter mode hAinit dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hcapρ
  have hInrc := hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub
  have hcapS := adaptiveAdversaryCap_of_requestCost hS hInrc
  have hInS := hIn.absorbAdaptiveAdversary_of_reachable hS hcapS
  have hInSrc := hInrc.absorbAdaptiveAdversary hSrc
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode dV₂
    (hSync.1.symm ▸ hAinit) (UC.WordPort.computable_partyIndex subIo) hφ hInS hInSrc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z (hbZ κ z)
        (isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) (htA κ)) (hfuel κ z),
      UC.adaptiveExec_compAdaptiveSim,
      UC.eval_adaptiveExec_compose_sim_of_corruptSync mode A.initial _ φ
        (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hφ.1) S_D hSync,
      UC.adaptiveExec_eq_adaptiveExec_dummy, UC.adaptiveExec_dummyAdversary]

end Cslib.Crypto.Protocols.UC.TypedPush
