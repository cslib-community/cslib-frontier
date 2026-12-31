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
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.PPTLaws
import CslibFrontier.Probability.PMF.Bind

/-!
# Execution-Capped Computational Adaptive Composition in `UC.TypedPush`

Original library results (no cited theorem; not [Canetti2020] Theorem 3, Theorem 22, or Section
7.1.1), lifting all six execution-capped computational composition theorems of
`UC.PPT.DistributedWriteOnceExecCut` (`AdaptiveProfile.execCut` / `steadyExecCut`, `WithinAuxLen`,
`IndistinguishableWithin`) into the statically typed three-role pull-bridge runtime
`adaptiveTypedPushSystem`, and bundling the request-cost theorem with the closed `IsPPT encBool`
output laws of `DistributedWriteOnce.PPTLaws`.

## Model and scope

* **Wrapper-only pull-bridge embedding:** Every theorem quantifies strictly over embedded
  pull-model wrappers inside `adaptiveTypedPushSystem` (monolithic `.proto` node for
  `UC.composeAdaptive`; not arbitrary native `PushComponent` adversaries or `EnvComponent`
  environments, not a multi-node push-level subroutine split, and not Canetti's ITM UC model).
* **Explicit external-query and scheduler-fuel budgets:** External-query budgets (`bZ`, `tA`, `tD`;
  private coins free) are explicit hypotheses governing `ucPullBridgeFuel bZ tA` (real) and
  `ucPullBridgeFuel bZ ((tD + 1) * tA)` (ideal composed simulator) or `ucPullBridgeFuel bZ (tD + 1)`
  (dummy-adversary composed simulator). They are not derived from strict PPT.
* **Tracked restrictions inherited from `DistributedWriteOnceExecCut`:** Composition uses
  `S_D.CorruptSync` on the subroutine dummy simulator and `steadyExecCut` for arbitrary outer
  adversaries; no `ViewStableOnCorrupt` is required on `ρ` (`memory := .erasing`).
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers, not non-uniform
  advice. `IsPPT encBool` certifies closed output distributions only, not scheduler runtime.

## Main results

* `adaptiveTypedPush_distWriteOnceComposeDummy_execCut_of_cuts`: dummy-adversary `execCut`
  composition lifted into `adaptiveTypedPushSystem` (both modes).
* `adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_erasing`: `.erasing`
  `steadyExecCut → execCut` composition lifted into `adaptiveTypedPushSystem`.
* `adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_requestCost`:
  `steadyExecCut.withRequestCost → execCut.withRequestCost` composition lifted into
  `adaptiveTypedPushSystem` (both modes, bundled with closed `IsPPT encBool` output laws).
* `adaptiveTypedPush_distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts`: concrete factor-1
  `WithinAuxLen` dummy-adversary composition on sampled `adaptiveTypedPushSystem` runs (budgets on
  `(draw κ).eval.support` only).
* `adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing`:
  concrete `.erasing` `steadyExecCut` + `AdaptiveEnvWithin` `Game.IndistinguishableWithin` on
  `typedPushGame (adaptiveTypedPushSystem ..)` with `distAbsorbBound`.
* `adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost`:
  concrete `steadyExecCut.withRequestCost` + `AdaptiveEnvWithin` `Game.IndistinguishableWithin`
  (both modes) on `typedPushGame (adaptiveTypedPushSystem ..)` with `distAbsorbBound`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 3.1.2, and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational
open UC.Computational.AdaptiveProfile
open scoped NNReal

section ExecCutLift

variable {n : ℕ} [NeZero n] {I O N B J K XQ XR FQ FR V₁ V₂ Q R : Type}
  {ρ : UC.DistributedHybridProtocol n I O N B J K}
  {π : UC.AdaptiveProtocol n J K XQ XR V₁} {φ : UC.AdaptiveProtocol n J K FQ FR V₂}
  {io : UC.WordPort I O} {raw : UC.WordPort N B} {subIo : UC.WordPort J K}
  {nq₁ : UC.WordPort XQ XR} {nq₂ : UC.WordPort FQ FR}
  {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP}
  {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁} {eV₂ : V₂ ↪ List Bool} {dV₂ : Decoder eV₂}
  {C₀ : ℕ → Finset (Fin n)}
  {S_D : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁)}
  {A : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
    (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
  {tSub : AdaptiveProfile n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁)}
  {bInitP : ℕ → Fin n → ℕ} {bInitN bIn bNet qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}

omit [NeZero n] in
private theorem close_typedPush_of_pull {View₁' View₂' NQ₁' NR₁' NQ₂' NR₂' AQ AR : Type}
    {mode : UC.CorruptionMode}
    {P₁ : UC.AdaptiveProtocol n I O NQ₁' NR₁' View₁'}
    {P₂ : UC.AdaptiveProtocol n I O NQ₂' NR₂' View₂'}
    {A₁ : UC.AdaptiveAdversary n I O NQ₁' NR₁' View₁' AQ AR}
    {A₂ : UC.AdaptiveAdversary n I O NQ₂' NR₂' View₂' AQ AR}
    {Z₀ : UC.AdaptiveEnvironment n I O AQ AR}
    (hcl : Close (UC.adaptiveExec mode P₁ A₁ Z₀) (UC.adaptiveExec mode P₂ A₂ Z₀))
    {bZ : ℕ → List Bool → ℕ} {t₁ t₂ : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z₀ κ z) (bZ κ z))
    (ht₁ : ∀ κ, (A₁.machine κ).IsExtQueryBounded (t₁ κ))
    (ht₂ : ∀ κ, (A₂.machine κ).IsExtQueryBounded (t₂ κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (t₁ κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (t₂ κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => exec (adaptiveTypedPushSystem mode P₁ A₁ Z₀ κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem mode P₂ A₂ Z₀ κ) z (fuel₂ κ z)) :=
  (Close.of_eval_eq fun κ z =>
    eval_exec_adaptiveTypedPushSystem mode P₁ A₁ Z₀ κ z (hbZ κ z) (ht₁ κ) (hf₁ κ z)).trans
    (hcl.trans (Close.of_eval_eq fun κ z =>
      (eval_exec_adaptiveTypedPushSystem mode P₂ A₂ Z₀ κ z (hbZ κ z) (ht₂ κ) (hf₂ κ z)).symm))

/-- Dummy-adversary execution-capped `execCut` composition for `ρ.toWriteOnceAdaptiveHybrid mem`
(both modes) lifted into `adaptiveTypedPushSystem`, at fuels `ucPullBridgeFuel (bZ κ z) 1` (real)
and `ucPullBridgeFuel (bZ κ z) (tD κ + 1)` (ideal). -/
theorem adaptiveTypedPush_distWriteOnceComposeDummy_execCut_of_cuts
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hSync : S_D.CorruptSync mode C₀ φ)
    (child : AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
      (execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π) tSub
      π φ (UC.adaptiveDummyAdversary C₀ XQ XR) S_D)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂)
    {Z₀ : UC.AdaptiveEnvironment n I O (UC.AdaptiveNetQ n I (N ⊕ UC.RoutedNetQ n J XQ))
      (UC.AdaptiveNetR O (B ⊕ UC.RoutedNetR K XR)
        (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁))} :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let oNet₁ := UC.adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := execCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) oNet₁ (UC.composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) oNet₁ (UC.composeAdaptive ρWO φ)
    let D := UC.adaptiveDummyAdversary (In := I) (Out := O)
      (View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁)
      C₀ (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
    let S_out := UC.adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B)
      (Viewρ := UC.DistributedWriteOnceView I O ρ.PartyState) mode C₀ S_D
    (∀ Z', pOut.Tests io.party oNet₁ D Z' →
      DistWriteOnceComposeCuts mode mem C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z') →
    pOut.Tests io.party oNet₁ D Z₀ →
    ∀ {bZ : ℕ → List Bool → ℕ} {tD : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z₀ κ z) (bZ κ z)) →
      (∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tD κ + 1) ≤ fuel₂ κ z) →
      tOut.Eligible oNet₁ S_out ∧ tOut.Tests io.party oNet₁ S_out Z₀ ∧
        (∀ κ z,
          (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) D Z₀ κ) z
            (fuel₁ κ z)).eval none = 0 ∧
          (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
            (fuel₂ κ z)).eval none = 0) ∧
        Close
          (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) D Z₀ κ) z
            (fuel₁ κ z))
          (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
            (fuel₂ κ z)) := by
  intro dVρ oNet₁ ρWO pOut tOut D S_out hcuts hZ₀ bZ tD fuel₁ fuel₂ hbZ htD hf₁ hf₂
  have hw := distWriteOnceComposeDummy_execCut_of_cuts mode mem hC₀ hπ_view hφ_view hρ hSync
    child htnet hcuts
  have hD (κ : ℕ) : (D.machine κ).IsExtQueryBounded 1 := UC.Machine.isExtQueryBounded_id _
  have hS (κ : ℕ) : (S_out.machine κ).IsExtQueryBounded (tD κ + 1) :=
    isExtQueryBounded_adaptiveHybridSim mode C₀ (htD κ)
  exact ⟨hw.eligible, hw.carry Z₀ hZ₀,
    fun κ z => ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ D Z₀ κ z
        (hbZ κ z) (hD κ) (hf₁ κ z),
      eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ S_out Z₀ κ z
        (hbZ κ z) (hS κ) (hf₂ κ z)⟩,
    close_typedPush_of_pull (hw.close Z₀ hZ₀) hbZ hD hS hf₁ hf₂⟩

/-- `.erasing` `steadyExecCut → execCut` composition for `ρ.toWriteOnceAdaptiveHybrid .erasing`
lifted into `adaptiveTypedPushSystem` over any control port, with tight ideal fuel
`ucPullBridgeFuel (bZ κ z) ((tD κ + 1) * tA κ)`. -/
theorem adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_erasing
    (mode : UC.CorruptionMode) (ctrl : UC.WordPort Q R)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : (ρ.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded io.party raw subIo.party
      (UC.encDistributedWriteOnceView I O ρ.PartyState io.query io.reply eP))
    (hπR : π.IsReachableReplyBounded subIo.party nq₁ eV₁)
    (hφR : φ.IsReachableReplyBounded subIo.party nq₂ eV₂)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S₀ : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ)
          (UC.AdaptiveNetR K XR V₁)) (tD : ℕ → ℕ),
        (∀ κ, (S₀.machine κ).IsExtQueryBounded (tD κ)) ∧
        S₀.IsReachableReplyBounded (subIo.party.adaptiveNet nq₂ dV₂)
          (subIo.party.adaptiveNet nq₁ dV₁) ∧ S₀.CorruptSync mode C₀ φ ∧
        AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
          (execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π) tSub
          π φ (UC.adaptiveDummyAdversary C₀ XQ XR) S₀) :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let ρWO := ρ.toWriteOnceAdaptiveHybrid .erasing
    let pOut := steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) ctrl (UC.composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) ctrl (UC.composeAdaptive ρWO φ)
    ∀ A, pOut.Eligible ctrl A →
      ∃ (S_out : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J FQ)
          (B ⊕ UC.RoutedNetR K FR)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₂) Q R)
        (tD : ℕ → ℕ),
        tOut.Eligible ctrl S_out ∧
        (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
        (∀ {tA : ℕ → ℕ}, (∀ κ, (A.machine κ).IsExtQueryBounded (tA κ)) →
          ∀ κ, (S_out.machine κ).IsExtQueryBounded ((tD κ + 1) * tA κ)) ∧
        (∀ Z₀, pOut.Tests io.party ctrl A Z₀ →
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z₀ κ z) (bZ κ z)) →
            (∀ κ, (A.machine κ).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) ((tD κ + 1) * tA κ) ≤ fuel₂ κ z) →
            (∀ κ z,
              (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z₀ κ) z
                (fuel₁ κ z)).eval none = 0 ∧
              (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
                (fuel₂ κ z)).eval none = 0) ∧
            Close
              (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z₀ κ) z
                (fuel₁ κ z))
              (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ)
                z (fuel₂ κ z))) := by
  intro dVρ ρWO pOut tOut A ⟨hA, hAi, hAst⟩
  obtain ⟨S₀, tD, htD, hSR, hSync, w₀⟩ := hdum A.initial hAi
  let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S₀) A
  have hwD := distWriteOnceComposeDummy_execCut_of_cuts mode .erasing hAi (.of_erasing hπE)
    (.of_erasing hφE) hρ hSync w₀ htnet fun Z₀ _ =>
      ⟨hρR.replyCapOn_absorb dVρ nq₁ dV₁ rfl mode A.initial Z₀,
       hπR.replyCapOn_router dV₁ hπE mode A.initial _,
       ((hSR.adaptiveHybridSim mode A.initial io.party raw dVρ).liftRight _).replyCapOn Z₀ ∅,
       hρR.replyCapOn_absorb dVρ nq₂ dV₂ rfl mode A.initial _,
       hφR.replyCapOn_router dV₂ hφE mode A.initial _⟩
  have hw := hwD.of_dummy_execCut hA
    (UC.SteadyAdversaryAdmissible.isPPT_compSim hAst hwD.eligible.1)
  have hSext {tA : ℕ → ℕ} (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ)) (κ : ℕ) :
      (S_out.machine κ).IsExtQueryBounded ((tD κ + 1) * tA κ) :=
    isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) (htA κ)
  refine ⟨S_out, tD, hw.eligible, fun Z₀ hZ₀ => hw.carry Z₀ ⟨hZ₀.1, hZ₀.2⟩, hSext,
    fun Z₀ hZ₀ {_ _ _ _} hbZ htA hf₁ hf₂ => ⟨fun κ z =>
      ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ A Z₀ κ z (hbZ κ z) (htA κ) (hf₁ κ z),
       eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ S_out Z₀ κ z
         (hbZ κ z) (hSext htA κ) (hf₂ κ z)⟩,
      close_typedPush_of_pull (hw.close Z₀ ⟨hZ₀.1, hZ₀.2⟩) hbZ htA (hSext htA) hf₁ hf₂⟩⟩

private theorem carry_steady_requestCost (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {ctrl : UC.WordPort Q R}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : UC.AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ))
    (hAi : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hAst : A.IsSteady (UC.adaptiveOuterNetPort io.party raw subIo.party nq₁
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl)
    {Z₀ : UC.AdaptiveEnvironment n I O Q R}
    (hZ₀ : ((steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder
        (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl
      (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)).withRequestCost io.party ctrl).Tests
      io.party ctrl A Z₀) :
    ((execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder
        (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₂) ctrl
      (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)).withRequestCost io.party ctrl).Tests
      io.party ctrl (UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A) Z₀ := by
  let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  obtain ⟨hZ, ⟨capA, _⟩, hrc⟩ := hZ₀
  have hZArc := hrc.absorbAdaptiveAdversary hAst.requestCostBounded
  have hHS := hS.adaptiveHybridSim mode hAi io.party raw dVρ
  have hcapHS := adaptiveAdversaryCap_of_requestCost hHS hZArc
  have hZHSrc := hZArc.absorbAdaptiveAdversary
    (adversaryRequestCostBounded_adaptiveHybridSim mode A.initial dVρ dV₁ dV₂ hSrc)
  refine ⟨hZ, ⟨adaptiveAdversaryCap_compAdaptiveSim capA hcapHS, ?_⟩, hrc⟩
  dsimp only [AdaptiveProtocolCap]
  rw [UC.absorbAdaptiveAdversary_compAdaptiveSim]
  exact adaptiveProtocolCap_composeAdaptive mode
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hφ.1)
    (A := UC.adaptiveHybridSim mode A.initial S_D)
    (adaptiveParentCap_of_requestCost mode hAi dVρ dV₂ (UC.WordPort.computable_partyIndex io)
      (hρ.toWriteOnceAdaptiveHybrid mem) hZHSrc)
    (adaptiveProtocolCap_of_requestCost mode dV₂ hAi (UC.WordPort.computable_partyIndex subIo) hφ
      (by
        rw [UC.absorbAdaptiveAdversary_dummy]
        exact hZHSrc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub))

/-- `steadyExecCut.withRequestCost → execCut.withRequestCost` composition for
`ρ.toWriteOnceAdaptiveHybrid mem` (both `.erasing` and `.nonErasing` modes) lifted into
`adaptiveTypedPushSystem`, bundled with zero-timeout completion, `Computational.Close`, and closed
`IsPPT encBool` output laws for both composed runs. -/
theorem adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_requestCost
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory) (ctrl : UC.WordPort Q R)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (htnet : tSub.network = subIo.party.adaptiveNet nq₂ dV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S₀ : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ)
          (UC.AdaptiveNetR K XR V₁)) (tD : ℕ → ℕ),
        (∀ κ, (S₀.machine κ).IsExtQueryBounded (tD κ)) ∧
        UC.AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
          (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S₀.machine κ) ∧
        S₀.CorruptSync mode C₀ φ ∧
        AdaptiveWitness mode subIo.party (subIo.party.adaptiveNet nq₁ dV₁)
          ((execCut mode subIo.party nq₁ dV₁ (subIo.party.adaptiveNet nq₁ dV₁) π).withRequestCost
            subIo.party (subIo.party.adaptiveNet nq₁ dV₁)) tSub
          π φ (UC.adaptiveDummyAdversary C₀ XQ XR) S₀) :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := (steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) ctrl (UC.composeAdaptive ρWO π)).withRequestCost
      io.party ctrl
    let tOut := (execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) ctrl (UC.composeAdaptive ρWO φ)).withRequestCost
      io.party ctrl
    ∀ A, pOut.Eligible ctrl A →
      ∃ (S_out : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J FQ)
          (B ⊕ UC.RoutedNetR K FR)
          (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₂) Q R)
        (tD : ℕ → ℕ),
        tOut.Eligible ctrl S_out ∧
        (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
        (∀ Z₀, pOut.Tests io.party ctrl A Z₀ →
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z₀ κ z) (bZ κ z)) →
            (∀ κ, (A.machine κ).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) ((tD κ + 1) * tA κ) ≤ fuel₂ κ z) →
            (∀ κ z,
              (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z₀ κ) z
                (fuel₁ κ z)).eval none = 0 ∧
              (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
                (fuel₂ κ z)).eval none = 0) ∧
            Close
              (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z₀ κ) z
                (fuel₁ κ z))
              (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ)
                z (fuel₂ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A Z₀ κ) z
                (fuel₁ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
                (fuel₂ κ z))) := by
  intro dVρ ρWO pOut tOut A ⟨hA, hAi, hAst⟩
  obtain ⟨S₀, tD, htD, hSrc, hSync, w₀⟩ := hdum A.initial hAi
  have hS : S₀.IsPPT _ _ := htnet ▸ w₀.eligible.1
  let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S₀) A
  have hSext {tA : ℕ → ℕ} (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ)) (κ : ℕ) :
      (S_out.machine κ).IsExtQueryBounded ((tD κ + 1) * tA κ) :=
    isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) (htA κ)
  have hCarry (Z₀) (hZ₀ : pOut.Tests io.party ctrl A Z₀) :=
    carry_steady_requestCost mode mem hρ hsub hφ hS hSrc hAi hAst hZ₀
  have hw : AdaptiveWitness mode io.party ctrl pOut tOut (UC.composeAdaptive ρWO π)
      (UC.composeAdaptive ρWO φ) A S_out :=
    adaptiveOneChildWitness_of_corruptSync mode
      (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hπ.1) (.of_erasing hφ.1)
      hSync w₀ ⟨UC.SteadyAdversaryAdmissible.isPPT_compSim hAst
        (hS.adaptiveHybridSim mode hAi io.party raw dVρ), hAi⟩
      (fun Z₀ ⟨hZ, ⟨capA, _⟩, hrc⟩ =>
        let hZArc := hrc.absorbAdaptiveAdversary hAst.requestCostBounded
        ⟨(hZ.absorbAdaptiveAdversary_of_reachable hA capA).absorbAdaptiveHybrid_of_erasingRouter
            mode hAi dV₁ (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem)
            (adaptiveParentCap_of_requestCost mode hAi dVρ dV₁
              (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hZArc),
          ⟨adaptiveAdversaryCap_dummy _ _ A.initial _,
           adaptiveProtocolCap_of_requestCost mode dV₁ hAi
            (UC.WordPort.computable_partyIndex subIo) hπ
            (by
              rw [UC.absorbAdaptiveAdversary_dummy]
              exact hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub)⟩,
          hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub⟩)
      (fun Z₀ hZ₀ _ => hCarry Z₀ hZ₀)
  refine ⟨S_out, tD, hw.eligible, hCarry, fun Z₀ hZ₀ {_ _ _ _} hbZ htA hf₁ hf₂ =>
    ⟨fun κ z => ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ A Z₀ κ z
        (hbZ κ z) (htA κ) (hf₁ κ z),
      eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ S_out Z₀ κ z
        (hbZ κ z) (hSext htA κ) (hf₂ κ z)⟩,
     close_typedPush_of_pull (hw.close Z₀ hZ₀) hbZ htA (hSext htA) hf₁ hf₂,
     isPPT_adaptiveTypedPush_compose_toWriteOnce mode mem hρ hsub hπ hA hAi
       hAst.requestCostBounded hZ₀.1 hZ₀.2.2 hbZ htA hf₁,
     isPPT_adaptiveTypedPush_compose_toWriteOnce_sim mode mem hρ hsub hφ hS hSrc hSync hA hAi
       hAst.requestCostBounded hZ₀.1 hZ₀.2.2 hbZ htD htA hf₂⟩⟩

/-- Concrete factor-1 `WithinAuxLen` dummy-adversary composition on sampled
`adaptiveTypedPushSystem` runs (both modes), requiring query and fuel budgets only on
`(draw κ).eval.support` and certifying zero timeout mass. -/
theorem adaptiveTypedPush_distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {δ : UC.AdaptiveEnvironment n J K (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁) →
      ℕ → ℕ → ℝ≥0} :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let oNet₁ := UC.adaptiveOuterNetPort io.party raw subIo.party nq₁ dVρ dV₁
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := execCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) oNet₁ (UC.composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) oNet₁ (UC.composeAdaptive ρWO φ)
    let pSub := execCut mode subIo.party nq₁ dV₁ sNet₁ π
    let D := UC.adaptiveDummyAdversary (In := I) (Out := O)
      (View := UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁)
      C₀ (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
    let S_out := UC.adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B)
      (Viewρ := UC.DistributedWriteOnceView I O ρ.PartyState) mode C₀ S_D
    (∀ Z₀, pOut.Tests io.party oNet₁ D Z₀ →
      DistWriteOnceComposeCuts mode mem C₀ ρ π φ io raw subIo nq₁ nq₂ dP dV₁ dV₂ S_D Z₀) →
    (∀ Z', pSub.Tests subIo.party sNet₁ (UC.adaptiveDummyAdversary C₀ XQ XR) Z' →
      Game.IndistinguishableWithin
        (sampled (UC.adaptiveExec mode π (UC.adaptiveDummyAdversary C₀ XQ XR) Z'))
        (sampled (UC.adaptiveExec mode φ S_D Z')) WithinAuxLen (δ Z')) →
    tOut.Eligible oNet₁ S_out ∧ ∀ Z₀, pOut.Tests io.party oNet₁ D Z₀ →
      tOut.Tests io.party oNet₁ S_out Z₀ ∧
      pSub.Tests subIo.party sNet₁ (UC.adaptiveDummyAdversary C₀ XQ XR)
        (UC.absorbAdaptiveHybrid mode C₀ ρWO Z₀) ∧
      ∀ (κ len : ℕ) (draw : Sampler), WithinAuxLen κ len draw →
        ∀ {bZ fuel₁ fuel₂ : List Bool → ℕ},
          (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z₀ κ z) (bZ z)) →
          (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuel₁ z) →
          (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (tD κ + 1) ≤ fuel₂ z) →
          (∀ z ∈ (draw κ).eval.support,
            (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) D Z₀ κ) z
              (fuel₁ z)).eval none = 0 ∧
            (run (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out Z₀ κ) z
              (fuel₂ z)).eval none = 0) ∧
          Game.advantage
              (sampled (fun κ' z => exec (adaptiveTypedPushSystem mode
                (UC.composeAdaptive ρWO π) D Z₀ κ') z (fuel₁ z)) draw κ)
              (sampled (fun κ' z => exec (adaptiveTypedPushSystem mode
                (UC.composeAdaptive ρWO φ) S_out Z₀ κ') z (fuel₂ z)) draw κ) ≤
            δ (UC.absorbAdaptiveHybrid mode C₀ ρWO Z₀) κ len := by
  intro dVρ oNet₁ sNet₁ ρWO pOut tOut pSub D S_out hcuts hchild
  obtain ⟨hElig, hRest⟩ := distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts mode mem hC₀
    hπ_view hφ_view hρ hS hSync hcuts hchild
  refine ⟨hElig, fun Z₀ hZ₀ => ?_⟩
  obtain ⟨hT, hSub, hInd⟩ := hRest Z₀ hZ₀
  refine ⟨hT, hSub, fun κ len draw hdraw bZ fuel₁ fuel₂ hbZ hf₁ hf₂ => ?_⟩
  have hD : (D.machine κ).IsExtQueryBounded 1 := UC.Machine.isExtQueryBounded_id _
  have hSout : (S_out.machine κ).IsExtQueryBounded (tD κ + 1) :=
    isExtQueryBounded_adaptiveHybridSim mode C₀ (htD κ)
  refine ⟨fun z hz =>
    ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ D Z₀ κ z (hbZ z hz) hD (hf₁ z hz),
     eval_run_adaptiveTypedPushSystem_none_eq_zero mode _ S_out Z₀ κ z
       (hbZ z hz) hSout (hf₂ z hz)⟩, ?_⟩
  have hR : sampled (fun κ' z => exec (adaptiveTypedPushSystem mode
      (UC.composeAdaptive ρWO π) D Z₀ κ') z (fuel₁ z)) draw κ =
      sampled (UC.adaptiveExec mode (UC.composeAdaptive ρWO π) D Z₀) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_exec_adaptiveTypedPushSystem mode _ D Z₀ κ z (hbZ z hz) hD (hf₁ z hz)
  have hI : sampled (fun κ' z => exec (adaptiveTypedPushSystem mode
      (UC.composeAdaptive ρWO φ) S_out Z₀ κ') z (fuel₂ z)) draw κ =
      sampled (UC.adaptiveExec mode (UC.composeAdaptive ρWO φ) S_out Z₀) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_exec_adaptiveTypedPushSystem mode _ S_out Z₀ κ z (hbZ z hz) hSout (hf₂ z hz)
  rw [hR, hI]
  exact hInd κ len draw hdraw

/-- Concrete `.erasing` `steadyExecCut` + `AdaptiveEnvWithin` composition lifted onto
`typedPushGame (adaptiveTypedPushSystem ..)` with exact
`distAbsorbBound (adaptiveAbsorbBound qZ (qA κ))`. -/
theorem adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing
    (mode : UC.CorruptionMode) {ctrl : UC.WordPort Q R} (hρ : ρ.IsWriteOncePPT io raw subIo dP)
    (hρB : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : (ρ.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded io.party raw subIo.party
      (UC.encDistributedWriteOnceView I O ρ.PartyState io.query io.reply eP))
    (hπR : π.IsReachableReplyBounded subIo.party nq₁ eV₁)
    (hφR : φ.IsReachableReplyBounded subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSR : S_D.IsReachableReplyBounded (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁))
    (hSync : S_D.CorruptSync mode A.initial φ) (hAB : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {fuel₁ fuel₂ : ℕ → ℕ → ℕ}
    (hf₁ : ∀ κ qZ, ucPullBridgeFuel qZ (qA κ) ≤ fuel₁ κ qZ)
    (hf₂ : ∀ κ qZ, ucPullBridgeFuel qZ ((tD κ + 1) * qA κ) ≤ fuel₂ κ qZ) :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid .erasing
    let pOut := steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) ctrl (UC.composeAdaptive ρWO π)
    let tOut := execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) ctrl (UC.composeAdaptive ρWO φ)
    let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A
    pOut.Eligible ctrl A →
    Game.IndistinguishableWithin
      (UC.adaptiveWorld mode π (UC.adaptiveDummyAdversary A.initial XQ XR))
      (UC.adaptiveWorld mode φ S_D)
      (fun κ q t => (execCut mode subIo.party nq₁ dV₁ sNet₁ π).Tests subIo.party sNet₁
        (UC.adaptiveDummyAdversary A.initial XQ XR) t.env ∧ UC.AdaptiveEnvWithin κ q t) ε →
    tOut.Eligible ctrl S_out ∧
      (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
      ∀ (qZ : ℕ),
        Game.IndistinguishableWithin
          (fun t κ => typedPushGame
            (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A t.env κ)
            t.aux (fuel₁ κ qZ))
          (fun t κ => typedPushGame
            (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out t.env κ)
            t.aux (fuel₂ κ qZ))
          (fun κ q t => q ≤ qZ ∧ pOut.Tests io.party ctrl A t.env ∧ UC.AdaptiveEnvWithin κ q t)
          (fun κ q => ε κ (UC.DistributedHybridProtocol.distAbsorbBound
            (UC.adaptiveAbsorbBound q (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro dVρ sNet₁ ρWO pOut tOut S_out hAel hReal
  obtain ⟨hElig, hCarry, hInd⟩ :=
    distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing mode hρ hρB hπE hφE hρR
      hπR hφR hS hSR hSync hAB hAel hReal
  refine ⟨hElig, hCarry, fun qZ κ q t ⟨hq, hTest, hW⟩ => ?_⟩
  have hZext : ProbOracleComp.IsQueryBounded (t.env κ t.aux) qZ :=
    (hW.of_le fun u => by cases u <;> simp).mono hq
  have hAext : (A.machine κ).IsExtQueryBounded (qA κ) :=
    fun u s => ((hAB κ).2 u s).of_le fun v => by cases v <;> simp
  have hSext := isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) hAext
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem mode _ A t.env κ t.aux hZext hAext (hf₁ κ qZ),
    eval_exec_adaptiveTypedPushSystem mode _ S_out t.env κ t.aux hZext hSext (hf₂ κ qZ)]
  exact hInd κ q t ⟨hTest, hW⟩

/-- Concrete `steadyExecCut.withRequestCost` + `AdaptiveEnvWithin` composition (both `.erasing` and
`.nonErasing` modes) lifted onto `typedPushGame (adaptiveTypedPushSystem ..)` with exact
`distAbsorbBound (adaptiveAbsorbBound qZ (qA κ))`. -/
theorem adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory) {ctrl : UC.WordPort Q R}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hρB : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : UC.AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ))
    (hSync : S_D.CorruptSync mode A.initial φ) (hAB : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {tD : ℕ → ℕ} (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    {fuel₁ fuel₂ : ℕ → ℕ → ℕ}
    (hf₁ : ∀ κ qZ, ucPullBridgeFuel qZ (qA κ) ≤ fuel₁ κ qZ)
    (hf₂ : ∀ κ qZ, ucPullBridgeFuel qZ ((tD κ + 1) * qA κ) ≤ fuel₂ κ qZ) :
    let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
    let sNet₁ := subIo.party.adaptiveNet nq₁ dV₁
    let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
    let pOut := (steadyExecCut mode io.party (raw.sum (subIo.party.sum nq₁))
      (UC.adaptiveHybridViewDecoder dVρ dV₁) ctrl (UC.composeAdaptive ρWO π)).withRequestCost
      io.party ctrl
    let tOut := (execCut mode io.party (raw.sum (subIo.party.sum nq₂))
      (UC.adaptiveHybridViewDecoder dVρ dV₂) ctrl (UC.composeAdaptive ρWO φ)).withRequestCost
      io.party ctrl
    let S_out := UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A
    pOut.Eligible ctrl A →
    Game.IndistinguishableWithin
      (UC.adaptiveWorld mode π (UC.adaptiveDummyAdversary A.initial XQ XR))
      (UC.adaptiveWorld mode φ S_D)
      (fun κ q t => ((execCut mode subIo.party nq₁ dV₁ sNet₁ π).withRequestCost
        subIo.party sNet₁).Tests subIo.party sNet₁
          (UC.adaptiveDummyAdversary A.initial XQ XR) t.env ∧
        UC.AdaptiveEnvWithin κ q t) ε →
    tOut.Eligible ctrl S_out ∧
      (∀ Z₀, pOut.Tests io.party ctrl A Z₀ → tOut.Tests io.party ctrl S_out Z₀) ∧
      ∀ (qZ : ℕ),
        Game.IndistinguishableWithin
          (fun t κ => typedPushGame
            (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO π) A t.env κ)
            t.aux (fuel₁ κ qZ))
          (fun t κ => typedPushGame
            (adaptiveTypedPushSystem mode (UC.composeAdaptive ρWO φ) S_out t.env κ)
            t.aux (fuel₂ κ qZ))
          (fun κ q t => q ≤ qZ ∧ pOut.Tests io.party ctrl A t.env ∧ UC.AdaptiveEnvWithin κ q t)
          (fun κ q => ε κ (UC.DistributedHybridProtocol.distAbsorbBound
            (UC.adaptiveAbsorbBound q (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) := by
  intro dVρ sNet₁ ρWO pOut tOut S_out hAel hReal
  obtain ⟨hElig, hCarry, hInd⟩ :=
    distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost mode mem hρ hsub hρB
      hπ hφ hS hSrc hSync hAB hAel hReal
  refine ⟨hElig, hCarry, fun qZ κ q t ⟨hq, hTest, hW⟩ => ?_⟩
  have hZext : ProbOracleComp.IsQueryBounded (t.env κ t.aux) qZ :=
    (hW.of_le fun u => by cases u <;> simp).mono hq
  have hAext : (A.machine κ).IsExtQueryBounded (qA κ) :=
    fun u s => ((hAB κ).2 u s).of_le fun v => by cases v <;> simp
  have hSext := isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) hAext
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem mode _ A t.env κ t.aux hZext hAext (hf₁ κ qZ),
    eval_exec_adaptiveTypedPushSystem mode _ S_out t.env κ t.aux hZext hSext (hf₂ κ qZ)]
  exact hInd κ q t ⟨hTest, hW⟩

end ExecCutLift

end Cslib.Crypto.Protocols.UC.TypedPush
