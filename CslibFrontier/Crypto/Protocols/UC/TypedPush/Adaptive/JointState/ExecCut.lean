/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStatePPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveMultiSessionPPT
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational Adaptive Joint-State UC for Embedded Pull Participants

This module runs the concrete and execution-capped adaptive joint-state theorems of
`CslibFrontier/Crypto/Protocols/UC/AdaptiveJointState.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveJointStateExecCut.lean` in the push runtime. The
participants are pull-model adversaries and environments embedded by
`UC.TypedPush.adaptiveTypedPushSystem`. Native push participants are covered, without strict-PPT
claims, by `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/JointState.lean`.

If a simulator `S_D` for the dummy adversary on `ρHat` makes at most `tS` network calls per
activation and the outer adversary makes at most `tA`, then the joint-state simulator makes at most
`tA * (tS + 1)`. This gives the ideal run its fuel. Private samples are not counted.

## Model and scope

All results are original library infrastructure (no cited theorem) in the snapshot
adaptive-corruption model of `UC.Adaptive`, with fixed numbers of parties and sessions.

* Fuel and network-call bounds are explicit hypotheses, since strict polynomial time does not supply
  them. The fuel bounds are sufficient and not claimed minimal.
* All theorems on composition with `ρHat` assume that `S_D` tracks corruptions
  (`UC.AdaptiveAdversary.CorruptSync`). The `AdaptiveProfile.execCut` theorems also assume that `ρ`
  and `ρHat` are `.erasing`, and the closeness theorem assumes a steady outer adversary.
* `Close` quantifies over uniform strict-PPT auxiliary-input samplers, not non-uniform advice. The
  `IsPPT` statements concern output laws only and do not bound the running time of the scheduler.
* This is not the PPT ITM theorem of [CanettiRabin2003], and [Canetti2020] §7.1.1 write-once storage
  is not modelled.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_of_close`, `isPPT_adaptiveTypedPush`:
  closeness and strict-PPT output laws of pull executions carry over to embedded push executions.
* `Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_jointStateSim`: network-call budget of the
  joint-state simulator.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_toJoint_multiSession`:
  sessions started on first use and in advance give the same output law.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_toJoint_advantage_le_of_corruptSync`:
  concrete statistical bound at arbitrary call budgets, with no factor `m`.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_toJoint_execCut_of_corruptSync`,
  `isPPT_adaptiveTypedPush_toJoint`: computational composition and strict-PPT output laws.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3 and
  Theorem 1, as background only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §7.1 (adaptive corruption), as
  background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational
open scoped NNReal

/-! ### Computational lifts through the adaptive pull-to-push bridge -/

section Lift

variable {n : ℕ} {In Out NQ₁ NR₁ V₁ NQ₂ NR₂ V₂ AdvQ AdvR : Type} {mode : UC.CorruptionMode}
  {P : UC.AdaptiveProtocol n In Out NQ₁ NR₁ V₁}
  {A : UC.AdaptiveAdversary n In Out NQ₁ NR₁ V₁ AdvQ AdvR}
  {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}

/-- Computational closeness of two pull executions carries over to the embedded push executions,
once each side has the fuel for its own network-call budget. -/
theorem adaptiveTypedPush_of_close {Q : UC.AdaptiveProtocol n In Out NQ₂ NR₂ V₂}
    {S : UC.AdaptiveAdversary n In Out NQ₂ NR₂ V₂ AdvQ AdvR}
    (h : Close (UC.adaptiveExec mode P A Z) (UC.adaptiveExec mode Q S Z))
    {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hS : ∀ κ, (S.machine κ).IsExtQueryBounded (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    Close (fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem mode Q S Z κ) z (fuel₂ κ z)) :=
  (Close.of_eval_eq fun κ z => eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ κ z) (hA κ)
      (hf₁ κ z)).trans
    (h.trans (Close.of_eval_eq fun κ z => (eval_exec_adaptiveTypedPushSystem mode Q S Z κ z
      (hZ κ z) (hS κ) (hf₂ κ z)).symm))

/-- A strict-PPT output law of a pull execution carries over to the embedded push execution. It does
not bound the running time of the scheduler. -/
theorem isPPT_adaptiveTypedPush (h : IsPPT encBool (UC.adaptiveExec mode P A Z))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel κ z) :=
  h.congr fun κ z =>
    (eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ κ z) (hA κ) (hf κ z)).symm

end Lift

/-! ### Network-call budget of the joint-state simulator -/

section Budget

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat : Type}
  {AdvQ AdvR : Type}

private theorem isQueryBounded_liftSimSubNet {NQ₂ NR₂ View₂ α : Type} (C : Finset (Fin n))
    {program : ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n SubIn NQ₂) (UC.AdaptiveNetR SubOut NR₂ View₂)) α} {t : ℕ}
    (h : ProbOracleComp.IsQueryBounded program t) :
    ProbOracleComp.IsQueryBounded (UC.liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (Viewρ := Viewρ) C program) t := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | (⟨j, x⟩ | j | q)
  · exact .query _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  · dsimp only [OracleComp.sumHandler]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)

/-- Demultiplexing sessions keeps the external-query budget of a pull adversary. -/
theorem isExtQueryBounded_adaptiveJointDemux
    {A : UC.AdaptiveAdversary n In Out
      (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn)
        (UC.SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ UC.RoutedNetR SubOut BackR) (UC.AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR} {κ tA : ℕ} (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((UC.adaptiveJointDemux A).machine κ).IsExtQueryBounded tA := fun q s =>
  OracleComp.IsCostBounded.interpret (by rintro (_ | _) <;> exact .query _) (hA q s)

/-- **Network-call budget of the joint-state simulator.** If the dummy-adversary simulator `S_D`
makes at most `tS` network calls per activation and the outer adversary `A` at most `tA`, the
simulator for `ρ` calling `m` independent sessions makes at most `tA * (tS + 1)`. The extra call
corrupts a party in `ρ` itself. Private samples are not counted. -/
theorem isExtQueryBounded_jointStateSim (mode : UC.CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : UC.AdaptiveAdversary n (UC.SubSessionInput (Fin m) SubIn) SubOut
      (UC.SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (UC.AdaptiveNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ) (UC.AdaptiveNetR SubOut NR ViewHat)}
    {A : UC.AdaptiveAdversary n In Out
      (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR}
    {κ tS tA : ℕ} (hS : (S_D.machine κ).IsExtQueryBounded tS)
    (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((UC.compAdaptiveSim (UC.adaptiveJointDemux (UC.adaptiveHybridSim mode C₀ S_D)) A).machine
      κ).IsExtQueryBounded (tA * (tS + 1)) := by
  refine hA.comp (isExtQueryBounded_adaptiveJointDemux fun q ⟨sS, C⟩ => ?_)
  rcases q with ⟨i, x⟩ | i | (q | q)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by simp)
  · refine (congrArg (ProbOracleComp.IsQueryBounded · _)
      (UC.adaptiveHybridSimMachine_handle_corrupt mode _ _ i (sS, C))).mpr ?_
    split_ifs
    · exact .pure _ _
    · exact ((isQueryBounded_liftSimSubNet _ (hS (.corrupt i) sS)).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono le_rfl
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by simp)
  · exact ((isQueryBounded_liftSimSubNet _ (hS (UC.routedToAdaptiveNetQ q) sS)).bind
      fun _ => .pure _ 0).mono (Nat.le_succ _)

end Budget

/-! ### Exact and statistical joint-state composition -/

section Exact

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat : Type}
  {AdvQ AdvR : Type}

/-- **Sessions started on first use run like sessions started in advance**, for embedded pull
participants. Only network calls of `A` and calls of `Z` are bounded, not private samples. -/
theorem eval_run_adaptiveTypedPushSystem_toJoint_multiSession (mode : UC.CorruptionMode)
    (ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)
    (A : UC.AdaptiveAdversary n In Out
      (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn)
        (UC.SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ UC.RoutedNetR SubOut BackR) (UC.AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A.machine κ).IsExtQueryBounded tA) (hf₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hf₂ : ucPullBridgeFuel bZ tA ≤ fuel₂) :
    (run (adaptiveTypedPushSystem mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) A Z κ) z fuel₁).eval =
      (run (adaptiveTypedPushSystem mode (UC.composeMultiAdaptive ρ F) (UC.adaptiveJointDemux A) Z
        κ) z fuel₂).eval := by
  rw [eval_run_adaptiveTypedPushSystem _ _ _ _ _ _ hZ hA hf₁,
    eval_run_adaptiveTypedPushSystem _ _ _ _ _ _ hZ (isExtQueryBounded_adaptiveJointDemux hA) hf₂,
    UC.eval_adaptiveExec_compose_toJoint_multiSession]

/-- **Concrete statistical joint-state composition for embedded pull participants.** Let `S_D`
simulate the dummy adversary on `ρHat` against the multi-session extension of `F` with error `ε`,
and let it track corruptions (`CorruptSync`). Then `ρ` calling `ρHat` and `ρ` calling `m`
independent copies of `F` differ by at most `ε` at the call budget of the environment that absorbs
`A` and `ρ`, with no factor `m`. The budgets `qρ`, `qD`, `qA` are arbitrary functions of `κ`. -/
theorem adaptiveTypedPush_toJoint_advantage_le_of_corruptSync {mode : UC.CorruptionMode}
    {ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    {ρHat : UC.AdaptiveProtocol n (UC.SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
    {S_D : UC.AdaptiveAdversary n (UC.SubSessionInput (Fin m) SubIn) SubOut
      (UC.SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (UC.AdaptiveNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ) (UC.AdaptiveNetR SubOut NR ViewHat)}
    (A : UC.AdaptiveAdversary n In Out
      (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial (F.multiSession (Fin m)).toProtocol)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ)) (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (UC.adaptiveWorld mode ρHat (UC.adaptiveDummyAdversary A.initial NQ NR))
      (UC.adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) UC.AdaptiveEnvWithin ε)
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ qZ : ℕ} {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) {fuel₁ fuel₂ : ℕ}
    (hf₁ : ucPullBridgeFuel qZ (qA κ) ≤ fuel₁)
    (hf₂ : ucPullBridgeFuel qZ (qA κ * (qD κ + 1)) ≤ fuel₂) :
    let S := UC.compAdaptiveSim (UC.adaptiveJointDemux (UC.adaptiveHybridSim mode A.initial S_D)) A
    Game.advantage
        (exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρ.toJoint ρHat) A Z κ) z
          fuel₁).eval
        (exec (adaptiveTypedPushSystem mode (UC.composeMultiAdaptive ρ F) S Z κ) z fuel₂).eval ≤
      ε κ (UC.adaptiveAbsorbBound (UC.adaptiveAbsorbBound qZ (qA κ)) (qρ κ)) := by
  intro S
  have hZ' : ProbOracleComp.IsQueryBounded (Z κ z) qZ := hZ.of_le fun q => by cases q <;> simp
  rw [eval_exec_adaptiveTypedPushSystem _ _ _ _ _ _ hZ' (hA κ).isExtQueryBounded hf₁,
    eval_exec_adaptiveTypedPushSystem _ _ _ _ _ _ hZ' (isExtQueryBounded_jointStateSim mode _
      (hSD κ).isExtQueryBounded (hA κ).isExtQueryBounded) hf₂]
  exact (UC.composeAdaptive_toJoint_indistinguishableWithin_of_corruptSync A hρ_view hρHat_view
    hSync hρ hSD hA hReal).2 κ qZ ⟨Z, z⟩ hZ

end Exact

/-! ### Execution-capped computational composition -/

section ExecCut

variable {m n : ℕ} [NeZero m] [NeZero n]
  {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR} {subNet : WordPort NQ NR}
  {control : WordPort AdvQ AdvR}
  {encVρ : Viewρ ↪ List Bool} {dVρ : Decoder encVρ}
  {encV : View ↪ List Bool} {dV : Decoder encV}
  {encVHat : ViewHat ↪ List Bool} {dVHat : Decoder encVHat}
  {ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
  {F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
  {ρHat : UC.AdaptiveProtocol n (UC.SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
  {S_D : UC.AdaptiveAdversary n (UC.SubSessionInput (Fin m) SubIn) SubOut
    (UC.SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
    (UC.AdaptiveNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ) (UC.AdaptiveNetR SubOut NR ViewHat)}
  {A : UC.AdaptiveAdversary n In Out
    (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn) NQ)
    (NetR ⊕ UC.RoutedNetR SubOut NR) (UC.AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR}
  {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}
  (mode : UC.CorruptionMode) (hρE : ρ.memory = .erasing)
  (hρR : ρ.IsReachableReplyBounded party raw (WordPort.party (n := n) subIn) encVρ)
  (hFR : F.toProtocol.IsReachableReplyBounded (WordPort.party (n := n) subIn) back encV)
  (hSD : S_D.IsPPT (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
    (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
  (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
    (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
  (hρHatE : ρHat.memory = .erasing)
  (hρHatR : ρHat.IsReachableReplyBounded (jointSubPartyPort m n subIn) subNet encVHat)
  (hSync : S_D.CorruptSync mode A.initial (F.multiSession (Fin m)).toProtocol)
  (hZ : (AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
    (adaptiveHybridViewDecoder dVρ dVHat) control (UC.composeAdaptive ρ.toJoint ρHat)).Tests party
      control A Z)
  {bZ : ℕ → List Bool → ℕ} {tS tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
  (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (htS : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tS κ))
  (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
  (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
  (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * (tS κ + 1)) ≤ fuel₂ κ z)
include hρE hρR hFR hSD hSR hparty hρ hρHatE hρHatR hSync hZ hbZ htS htA hf₁ hf₂

/-- **Computational joint-state composition for embedded pull participants.** If the
dummy-adversary simulator `S_D` makes `ρHat` computationally close to the multi-session extension of
`F` for every admitted test, then the push runs of `ρ` calling `ρHat` and of `ρ` calling `m`
independent copies of `F` are computationally close. The simulator is admitted at the ideal endpoint
and keeps `Z` admitted. The outer adversary has to be steady. -/
theorem adaptiveTypedPush_toJoint_execCut_of_corruptSync
    (hA : (AdaptiveProfile.steadyExecCut mode party (jointRealNetPort m n raw subIn subNet)
      (adaptiveHybridViewDecoder dVρ dVHat) control (UC.composeAdaptive ρ.toJoint ρHat)).Eligible
      control A)
    (hchild : ∀ Z₀, (AdaptiveProfile.execCut mode (jointSubPartyPort m n subIn) subNet dVHat
        (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat) ρHat).Tests
        (jointSubPartyPort m n subIn)
        (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat)
        (UC.adaptiveDummyAdversary A.initial NQ NR) Z₀ →
      Close (UC.adaptiveExec mode ρHat (UC.adaptiveDummyAdversary A.initial NQ NR) Z₀)
        (UC.adaptiveExec mode (F.multiSession (Fin m)).toProtocol S_D Z₀)) :
    let S := UC.compAdaptiveSim (UC.adaptiveJointDemux (UC.adaptiveHybridSim mode A.initial S_D)) A
    let t := AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
      (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) control
      (UC.composeMultiAdaptive ρ F)
    t.Eligible control S ∧ t.Tests party control S Z ∧
      Close (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeAdaptive ρ.toJoint ρHat) A Z
          κ) z (fuel₁ κ z))
        (fun κ z => exec (adaptiveTypedPushSystem mode (UC.composeMultiAdaptive ρ F) S Z κ) z
          (fuel₂ κ z)) := by
  intro S t
  obtain ⟨helig, h⟩ := adaptiveCompose_toJoint_execCut_sampled_of_corruptSync mode hρE hρR hFR hSD
    hSR hA hparty hρ hρHatE hρHatR hSync
  obtain ⟨ht, hin, hadv⟩ := h Z hZ
  refine ⟨helig, ht, adaptiveTypedPush_of_close (fun draw hdraw => ?_) hbZ htA
    (fun κ => isExtQueryBounded_jointStateSim mode _ (htS κ) (htA κ)) hf₁ hf₂⟩
  exact (congrArg Negligible (funext fun κ => hadv draw κ)).mpr (hchild _ hin draw hdraw)

/-- Strict-PPT output laws of the two push runs in
`adaptiveTypedPush_toJoint_execCut_of_corruptSync`, for every strict-PPT outer adversary
with a polynomial-time initial corruption schedule. No steadiness is needed. -/
theorem isPPT_adaptiveTypedPush_toJoint
    (hF : F.toProtocol.IsPPT (WordPort.party (n := n) subIn) back dV)
    (hρHat : ρHat.IsPPT (jointSubPartyPort m n subIn) subNet dVHat)
    (hA : A.IsPPT (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat)
      control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))) :
    let S := UC.compAdaptiveSim (UC.adaptiveJointDemux (UC.adaptiveHybridSim mode A.initial S_D)) A
    IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive ρ.toJoint ρHat) A Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem mode
        (UC.composeMultiAdaptive ρ F) S Z κ) z (fuel₂ κ z)) := by
  intro S
  obtain ⟨hZppt, capA, _⟩ := hZ
  have capρ := hρR.toJoint.replyCapOn_absorb dVρ subNet dVHat hρE mode A.initial
    (UC.absorbAdaptiveAdversary A Z)
  refine ⟨isPPT_adaptiveTypedPush (isPPT_adaptiveExec_composeAdaptive_of_cuts mode
      (.of_erasing hρE) (.of_erasing hρHatE) hparty
      (WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder m) subIn))
      hρ.toJoint hρHat hA hAinit hZppt capA capρ (hρHatR.replyCapOn_router dVHat hρHatE mode _ _))
      hbZ htA hf₁,
    isPPT_adaptiveTypedPush (isPPT_adaptiveExec_composeMultiAdaptive_sim_of_cuts mode
      (.of_erasing hρE) hSync hparty hρ hF hSD hA hAinit hZppt capA capρ
      (.of_erasing_reachable mode _
        (UC.AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded hFR) rfl hSR _))
      hbZ (fun κ => isExtQueryBounded_jointStateSim mode _ (htS κ) (htA κ)) hf₂⟩

end ExecCut

/-! ### Inline witness -/

section Witness

private abbrev unitPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

/-- Never answers a party, and answers every backdoor query with `()`. -/
private def silentFunc : UC.AdaptiveIdealFunctionality 2 Unit Unit Unit Unit Unit :=
  ⟨PUnit, fun _ => pure PUnit.unit, fun _ _ _ s => pure (none, s), fun _ _ s => pure ((), s),
    fun _ _ _ => (), fun _ _ s => s⟩

private theorem silentFunc_isPPT : silentFunc.toProtocol.IsPPT
    (WordPort.party (n := 2) unitPort) unitPort Decoder.unit := by
  obtain ⟨cert⟩ := UC.Machine.isPPTFamily_punit_pure (n := 0) WordInterface.empty
    (WordInterface.protocol (WordPort.party (n := 2) unitPort) unitPort)
    (fun | .inl _ => none | .inr _ => ())
    (fun
      | .inl () => fun _ => (WordPort.party (n := 2) unitPort).reply none
      | .inr () => fun _ => [])
    (fun | .inl () => .const _ | .inr () => .const []) (fun | .inl (), _ | .inr (), _ => rfl)
  have hm : (fun _ (_ : Finset (Fin 0)) => (⟨PUnit, pure PUnit.unit,
      fun q => pure (match q with | .inl _ => none | .inr _ => ())⟩ :
        UC.Machine OracleSpec.empty (UC.protocolSpec 2 Unit Unit Unit Unit))) =
      fun κ _ => silentFunc.toProtocol.machine κ :=
    funext fun _ => funext fun _ => congrArg (UC.Machine.mk PUnit (pure PUnit.unit))
      (funext fun | .inl (_, _) => rfl | .inr _ => rfl)
  let c := hm ▸ cert
  have hn : ComputableInPolyTime
      (fun x : AdaptiveStateArg 2 => ((⟨x.secParam, 0, ∅⟩ : PPTParam 0), x.stateWord))
      (encAdaptiveStateArg 2) (encProd (encPPTParam 0) encBits) := by realize_ppt
  exact ⟨⟨c, .const (), fun _ => 0, by growth_poly, fun _ _ _ => le_rfl,
    c.normalize.comp hn, fun _ => 0, by growth_poly, fun _ _ _ => le_rfl⟩⟩

private theorem silentFunc_reachable : silentFunc.toProtocol.IsReachableReplyBounded
    (WordPort.party (n := 2) unitPort) unitPort encUnit :=
  .of_isReplyBounded _ ⟨fun _ => ((WordPort.party (n := 2) unitPort).reply none).length,
    by growth_poly, fun _ q _ x hx => by
      rcases q with _ | _
      · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
        exact Nat.le_refl _
      · exact Nat.zero_le _⟩ (by growth_poly) (fun _ _ _ => le_rfl)

/-- `F̂` itself realizes `F̂` with the dummy simulator, so both theorems apply to two sessions, two
parties, and an environment that corrupts a party during the run. -/
private example (mode : UC.CorruptionMode) :
    ∃ ρ : UC.AdaptiveMultiHybridProtocol 2 2 Unit Unit Unit Unit Unit Unit Unit,
      let P := UC.composeAdaptive ρ.toJoint (silentFunc.multiSession (Fin 2)).toProtocol
      let A := UC.adaptiveDummyAdversary (In := Unit) (Out := Unit)
        (View := UC.AdaptiveHybridView Unit (Fin 2 → Option Unit)) (fun _ => (∅ : Finset (Fin 2)))
        (Unit ⊕ UC.RoutedNetQ 2 (UC.SubSessionInput (Fin 2) Unit)
          (UC.SubSessionBackdoor (Fin 2) Unit)) (Unit ⊕ UC.RoutedNetR Unit Unit)
      let S := UC.compAdaptiveSim (UC.adaptiveJointDemux (UC.adaptiveHybridSim mode A.initial
        (UC.adaptiveDummyAdversary A.initial (UC.SubSessionBackdoor (Fin 2) Unit) Unit))) A
      let Z : UC.AdaptiveEnvironment 2 Unit Unit _ _ := fun _ _ =>
        ProbOracleComp.query (.inr (.corrupt 0)) >>= fun _ => pure true
      let real := fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (ucPullBridgeFuel 1 1)
      let ideal := fun κ z => exec (adaptiveTypedPushSystem mode
        (UC.composeMultiAdaptive ρ silentFunc) S Z κ) z (ucPullBridgeFuel 1 2)
      Close real ideal ∧ IsPPT encBool real ∧ IsPPT encBool ideal := by
  obtain ⟨-, ρ, -, -, -, hρ, hρE, hρR, -⟩ := UC.adaptiveJUC_backdoor_echoDoubling_separation
    (m := 2) (n := 2) mode (C₀ := fun _ => ∅) (.const ∅)
  refine ⟨ρ, ?_⟩
  intro P A S Z real ideal
  have hFR := silentFunc_reachable
  have hFhat := UC.AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded (m := 2) hFR
  have hdummy {In Out NQ NR V : Type} (κ : ℕ) : ((UC.adaptiveDummyAdversary (In := In) (Out := Out)
      (View := V) (fun _ => (∅ : Finset (Fin 2))) NQ NR).machine κ).IsExtQueryBounded 1 :=
    fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hZ : Z.IsPPT (WordPort.party (n := 2) unitPort) (WordPort.adaptiveNet
      (WordPort.party (n := 2) unitPort) (jointHybridNetPort 2 2 unitPort unitPort unitPort)
      (adaptiveHybridViewDecoder Decoder.unit (adaptiveMultiViewDecoder 2 Decoder.unit))) := by
    let iE := WordInterface.adaptiveExec (WordPort.party (n := 2) unitPort) (WordPort.adaptiveNet
      (WordPort.party (n := 2) unitPort) (jointHybridNetPort 2 2 unitPort unitPort unitPort)
      (adaptiveHybridViewDecoder Decoder.unit (adaptiveMultiViewDecoder 2 Decoder.unit)))
    exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.corrupt 0)) (.const _) (.const _)
      (by fun_prop) (iE.isOraclePPTOn_lowerWith_pure (.const true))
  have hT : (AdaptiveProfile.execCut mode (WordPort.party (n := 2) unitPort)
      (jointRealNetPort 2 2 unitPort unitPort (jointSubBackPort 2 unitPort))
      (adaptiveHybridViewDecoder Decoder.unit (adaptiveMultiViewDecoder 2 Decoder.unit)) _ P).Tests
        (WordPort.party (n := 2) unitPort) _ A Z :=
    ⟨hZ, adaptiveAdversaryCap_dummy _ _ _ Z, adaptiveProtocolCap_composeAdaptive mode
      (.of_erasing hρE) (silentFunc.multiSession (Fin 2)).toProtocol_viewStable
      (hρR.toJoint.replyCapOn_absorb .unit _ _ hρE mode _ _)
      (hFhat.replyCapOn_router _ rfl mode _ _)⟩
  have hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  let D := UC.adaptiveDummyAdversary (In := UC.SubSessionInput (Fin 2) Unit) (Out := Unit)
    (View := Fin 2 → Option Unit) A.initial (UC.SubSessionBackdoor (Fin 2) Unit) Unit
  let dNet := WordPort.adaptiveNet (jointSubPartyPort 2 2 unitPort) (jointSubBackPort 2 unitPort)
    (adaptiveMultiViewDecoder 2 Decoder.unit)
  have hSD : D.IsPPT dNet dNet := UC.Machine.isPPTFamily_id _
  have hSR : D.IsReachableReplyBounded dNet dNet :=
    (UC.Machine.isReplyBounded_id (n := 0) (WordInterface.net dNet)).isReachableReplyBounded
  have hSync := UC.corruptSync_adaptiveDummyAdversary mode A.initial
    (silentFunc.multiSession (Fin 2)).toProtocol
  exact ⟨(adaptiveTypedPush_toJoint_execCut_of_corruptSync mode hρE hρR hFR hSD hSR
      (WordPort.computable_partyIndex unitPort) hρ rfl hFhat hSync hT hbZ hdummy hdummy
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      ⟨UC.Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
      fun _ _ => .of_eval_eq fun _ _ => rfl).2.2,
    isPPT_adaptiveTypedPush_toJoint mode hρE hρR hFR hSD hSR
      (WordPort.computable_partyIndex unitPort) hρ rfl hFhat hSync hT hbZ hdummy hdummy
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) silentFunc_isPPT
      (UC.AdaptiveIdealFunctionality.multiSession_isPPT silentFunc_isPPT)
      (UC.Machine.isPPTFamily_id _) (.const ∅)⟩

end Witness

end Cslib.Crypto.Protocols.UC.TypedPush
