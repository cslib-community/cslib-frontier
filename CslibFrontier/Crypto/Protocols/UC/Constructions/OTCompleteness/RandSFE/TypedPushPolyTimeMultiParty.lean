/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeMultiParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeMultiParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeMultiParty.Thresholds
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Tactic.RealizePPT

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of Multi-Party Randomized Polytime SFE

Lifts the three endpoints of `RandSFE.PolyTimeMultiParty` (`randSFEProtocolOfBC`,
`randSFEProtocolOfHCom2`, and `randSFEProtocolOfHCom2OT`, realizing `fsfeRandPolyTime` for every
fixed `n ≥ 1`) into the pull-to-push bridge `ucTypedPushSystem` (`ucTypedPushGame`), using the
external-query budgets of `.Budgets` and the boundary realizations and fuel thresholds of
`.Thresholds`.

## Model and scope

Every result is an original intermediate step toward `#1212` (supporting `#5285` and `#5293`),
neither `Computational.Realizes` nor `Computational.BoundedEmulation`. The suffix `_of_syncBarrier`
marks the stand-ins inherited from `RandSFE.OfMultiParty`.

* **Pull-bridge embedding, not native push or ITM UC:** statements concern
  `ucTypedPushSystem π A Cset Z κ`, which wraps pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and equivalence with the interactive Turing machine model of [Canetti2020] are
  outside scope.
* **Inherited protocol stand-ins:** constant party count `n`, one session, static `Cset`, monolithic
  synchronous barriers and abort activations, and inline authenticated point-to-point channels,
  over local (non-global) ideal subroutines: `fMultiBCWord`, `fMultiHComWord`, and `fHComMulWord`
  for `OfBC`; `fHCom2Word` and `fHComMulWord` for `OfHCom2`; `fHCom2Word` and `fot Bool` for
  `OfHCom2OT`. The last two assume implicit authenticated broadcast. No computational hardness
  assumption is used.
* **Fuel:** when `Z κ z` makes at most `bZ` external queries and each activation of `A κ Cset` at
  most `tA`, the real run completes by `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * B Cset)`, with `B := randSFESimOfBCExtBound` for `OfBC` and
  `B := randSFESimOfBitOTExtBound` otherwise. Total sampling-call `Machine.IsBounded` bounds are not
  stated.
* **Quantifier order:** the circuit family `C` depends only on `F` and the widths, and the simulator
  `compSim D A` is fixed before the corruption set, environment, sampler, and fuels.
* **Efficiency layers:** pointwise bounds hold for unbounded adversaries and environments, and
  private coins are uncharged. The `Profile.execCut` transfers inherit `SteadyAdversaryAdmissible`
  adversaries (`#5293`), `HasPolyRequestCost` environments, and uniform strict-PPT samplers.
  `Computational.ExecCap` is certified on the pull-model ideal execution, and the `IsPPT encBool`
  laws transfer through equality of output distributions, not a Turing machine running the push
  scheduler.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfHCom2_fsfeRandPolyTime_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfHCom2OT_fsfeRandPolyTime_of_syncBarrier`:
  `UC.TypedPush` lifts of all three multi-party randomized polynomial-time SFE endpoints.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1: randomized functionalities, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open Computational (ConcreteProfile ConcreteWitness Profile RuntimeBudget Witness)
open scoped NNReal

/-! ### Shared transfer helpers -/

section Transfer

private abbrev SFEEnv (n : ℕ) (AdvQ AdvR : Type) :=
  Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR

variable {n : ℕ} {NQ NR AdvQ AdvR : Type}
  {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
  {φ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
    (SFEBackdoorReply n)}
  {D : Adversary n (RoutedNetQ n (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR)
    (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
    (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
  {B : Finset (Fin n) → ℕ}

private theorem advantage_of_extBounded {Cset : Finset (Fin n)} {Z : SFEEnv n AdvQ AdvR} {κ q : ℕ}
    {z : List Bool} {ε : ℝ≥0}
    (h : ∀ Z' : SFEEnv n _ _,
      OracleComp.IsQueryBounded (absorbAdversary Cset (dummyAdversary n _ _) Z' κ z) q →
      advantage π φ (dummyAdversary n _ _) (compSim D (dummyAdversary n _ _)) Cset Z' κ z ≤ ε)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage π φ A (compSim D A) Cset Z κ z ≤ ε := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  have h' := h (fun _ _ => prog) (by rwa [absorbAdversary_dummy])
  rw [advantage_compSim, absorbAdversary_dummy] at h'
  exact hle.trans h'

private theorem typedPush_pointwise (hD : ∀ κ Cset, (D κ Cset).IsExtQueryBounded (B Cset))
    {Cset : Finset (Fin n)} {Z : SFEEnv n AdvQ AdvR} {κ : ℕ} {z : List Bool}
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : (Z κ z).IsQueryBounded bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hf₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hf₂ : ucPullBridgeFuel bZ (tA * B Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem π A Cset Z κ
    let idl := ucTypedPushSystem φ (compSim D A) Cset Z κ
    ((TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0) ∧
      (TypedPush.exec real z fuel₁).eval = (UC.exec π A Cset Z κ z).eval ∧
      (TypedPush.exec idl z fuel₂).eval = (UC.exec φ (compSim D A) Cset Z κ z).eval :=
  have hS := hA.comp (hD κ Cset)
  ⟨⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hf₁,
      eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hf₂⟩,
    eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hf₁,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hS hf₂⟩

private theorem typedPush_indist {Resource : Type*}
    (hD : ∀ κ Cset, (D κ Cset).IsExtQueryBounded (B Cset))
    {Within : ℕ → Resource → UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR →
      Prop} {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
      (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
      ucPullBridgeFuel bZ (tA * B test.corrupted) ≤ fuel₂ κ test.aux)
    (hadv : ∀ κ r test, Within κ r test →
      advantage π φ A (compSim D A) test.corrupted test.env κ test.aux ≤ ε κ r) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
      (ucTypedPushGame φ (compSim D A) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin hadv
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    fun κ r test hw =>
      let ⟨bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, hA.comp (hD κ _), hf₂⟩

private theorem typedPush_profiles [NeZero n] {Res : Type*} {ctl : WordPort AdvQ AdvR}
    {net : WordPort (RoutedNetQ n (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)}
    {src : Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {tgt : Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) AdvQ AdvR}
    {srcC : ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR Res}
    {tgtC : ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) AdvQ AdvR Res} {ε : ℕ → Res → ℝ≥0}
    (hD : ∀ κ Cset, (D κ Cset).IsExtQueryBounded (B Cset))
    (hwit : ∀ A, src.Eligible ctl A →
      Witness (sfeFamilyPartyPort n) ctl src tgt π φ A (compSim D A) ∧
        ConcreteWitness srcC tgtC π φ A (compSim D A) (fun _ r => r) ε)
    (hppt : ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
      ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
        HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
        IsPPT encBool (UC.exec π A Cset Z) ∧ IsPPT encBool (UC.exec φ (compSim D A) Cset Z)) :
    (∀ A, src.Eligible ctl A → ∀ {κ r} {Cset : Finset (Fin n)} {Z}
      {draw : Computational.Sampler}, srcC.tester κ r A Cset Z draw →
      ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
        (A κ Cset).IsExtQueryBounded tA →
        (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
        (∀ z ∈ (draw κ).eval.support,
          ucPullBridgeFuel (bZ z) (tA * B Cset) ≤ fuel₂ κ z) →
        tgtC.adversary (compSim D A) ∧ tgtC.tester κ r (compSim D A) Cset Z draw ∧
          Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
            (ucTypedPushSampled φ (compSim D A) Cset Z fuel₂ draw κ) ≤ ε κ r) ∧
    (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
      src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      tgt.Tests (sfeFamilyPartyPort n) ctl (compSim D A) Cset Z ∧
      ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * B Cset) ≤ fuel₂ κ z) →
        Computational.Close
          (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
          fun κ z => TypedPush.exec
            (ucTypedPushSystem φ (compSim D A) Cset Z κ) z (fuel₂ κ z)) ∧
    ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
      ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
        HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z,
            ucPullBridgeFuel (bZ κ z) (tA κ * B Cset) ≤ fuel₂ κ z) →
          IsPPT encBool
              (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
            IsPPT encBool fun κ z => TypedPush.exec
              (ucTypedPushSystem φ (compSim D A) Cset Z κ) z (fuel₂ κ z) := by
  refine ⟨fun A hA κ r Cset Z draw hT bZ tA fuel₁ fuel₂ hZq hAq hf₁ hf₂ => ?_, fun A hA => ?_,
    fun A hA hcostA Cset Z hZ hcostZ bZ fuel₁ fuel₂ tA hZq hAq hf₁ hf₂ => ?_⟩
  · obtain ⟨_, cw⟩ := hwit A hA
    refine ⟨cw.eligible, cw.carry κ r Cset Z draw hT, ?_⟩
    rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
        (fun z hz => ⟨bZ z, hZq z hz, hf₁ z hz⟩),
      ucTypedPushSampled_eq_sampled _ (compSim D A) Cset Z fuel₂ draw (hAq.comp (hD κ Cset))
        (fun z hz => ⟨bZ z, hZq z hz, hf₂ z hz⟩)]
    exact cw.bound κ r Cset Z draw hT
  · obtain ⟨w, _⟩ := hwit A hA
    exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ =>
      typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
        (fun κ => (hAq κ).comp (hD κ Cset)) hf₁ hf₂⟩⟩
  · obtain ⟨hpr, hpi⟩ := hppt A hA hcostA Cset Z hZ hcostZ
    exact ⟨isPPT_typedPush_of_eq hpr hZq hAq hf₁,
      isPPT_typedPush_of_eq hpi hZq (fun κ => (hAq κ).comp (hD κ Cset)) hf₂⟩

end Transfer

/-! ### Endpoints -/

/-- **Intermediate `UC.TypedPush` lift toward `#1212` and `#5285` over ideal explicit broadcast
`fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord`** (`_of_syncBarrier` stand-ins and
pull-bridge embedding; see the module docstring).

For every polynomial-time `F` with unary-computable widths there is a uniform circuit family `C`
computing the padded bits of `F` such that `randSFEProtocolOfBC` is uniform strict PPT with
negligible error `authGMWWordErr`, and for all adversaries, static corruption sets, and
environments:

1. once `fuel₁` and `fuel₂` meet the pull-bridge budgets, both `ucTypedPushSystem` runs have zero
   timeout probability and their advantage satisfies the `Cset`-dependent bound, with equal output
   distributions at `∅` and `Finset.univ`;
2. `Game.IndistinguishableWithin` transfers to `ucTypedPushGame` for every resource type;
3. `randSFESimOfBC` is a direct `Profile.execCut` witness against `dummyAdversary`; and
4. over every control port, `RuntimeBudget`-indexed `ConcreteWitness` bounds, `Computational.Close`
   under `Profile.execCut`, and the untruncated `IsPPT encBool` output laws transfer. -/
theorem exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfBC n wIn wRand wOut C
      let D := randSFESimOfBC n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfBCRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      let err := authGMWWordErr n cap
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfBCNetPort n) ∧
      Negligible err ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFESimOfBCExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        ((TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0) ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
          (Cset = ∅ ∨ Cset = Finset.univ →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR)
        {Within : ℕ → Resource →
          UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
        {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
          (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
          ucPullBridgeFuel bZ (tA * randSFESimOfBCExtBound test.corrupted) ≤ fuel₂ κ test.aux) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂) Within fun κ _ => err κ) ∧
      Witness (sfeFamilyPartyPort n) net (randSFEOfBCExecCutSource n net)
        (Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal) π ideal
        (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfBCExecCutSource n ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        let srcC := ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src fun _ => 0
        let tgtC := ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt fun _ => 0
        (∀ A, src.Eligible ctl A → ∀ {κ r} {Cset : Finset (Fin n)} {Z}
          {draw : Computational.Sampler}, srcC.tester κ r A Cset Z draw →
          ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
            (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * randSFESimOfBCExtBound Cset) ≤ fuel₂ κ z) →
            tgtC.adversary (compSim D A) ∧ tgtC.tester κ r (compSim D A) Cset Z draw ∧
              Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
                (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤ err κ) ∧
        (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort n) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBCExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
              fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
              (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z,
                ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBCExtBound Cset) ≤ fuel₂ κ z) →
              IsPPT encBool
                  (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
                IsPPT encBool fun κ z => TypedPush.exec
                  (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hpt, hdummy, hctl⟩ :=
    exists_randSFEOfBC_emulatesOn_fsfeRandPolyTime_of_syncBarrier n hwIn hwRand hwOut hF
  have hD := isExtQueryBounded_randSFESimOfBC n wIn wRand wOut C
  refine ⟨C, hcode, hC, hπ, hneg, fun A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂ => ?_,
    fun A _ _ _ hsuff => typedPush_indist hD hsuff fun κ _ test _ =>
      (hpt A test.corrupted test.env κ test.aux).trans (corruptErr_le_authGMWWordErr _ _ κ),
    hdummy, fun ctl => ?_⟩
  · obtain ⟨hnone, hr, hi⟩ := typedPush_pointwise hD hZ hA hf₁ hf₂
    dsimp only
    rw [hr, hi]
    refine ⟨hnone, hpt A Cset Z κ z, fun hex => ?_⟩
    rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
    exact (hpt A Cset Z κ z).trans_eq (by rcases hex with rfl | rfl <;> simp)
  · obtain ⟨_, _, hwit, hppt⟩ := hctl ctl
    exact typedPush_profiles hD (fun A hA =>
      let ⟨w, _, cw⟩ := hwit A hA
      ⟨w, cw⟩) hppt

/-- **Intermediate `UC.TypedPush` lift toward `#1212` and `#5285` over ideal pairwise `fHCom2Word`
and `fHComMulWord`** with implicit authenticated broadcast (`_of_syncBarrier` stand-ins and
pull-bridge embedding; see the module docstring).

Same guarantees as `exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier` for
`randSFEProtocolOfHCom2`, with error `maliciousGMWCircuitFamilyOfHCom2Err` and ideal budget
`randSFESimOfBitOTExtBound`. The pointwise bound gains the `Cset`-independent opening term
`n * authGMWMultiCap n cap κ / 2 ^ (κ + 1)`; equality at `∅` holds by
`eval_exec_randSFEOfHCom2_eq_of_empty_or_univ`. -/
theorem exists_ucTypedPush_randSFEOfHCom2_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfHCom2 n wIn wRand wOut C
      let D := randSFESimOfHCom2 n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfHCom2RealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      let err := maliciousGMWCircuitFamilyOfHCom2Err n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfHCom2NetPort n) ∧
      Negligible err ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        ((TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0) ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) + (cap κ : ℝ≥0) *
              ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
          (Cset = ∅ ∨ Cset = Finset.univ →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR)
        {Within : ℕ → Resource →
          UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
        {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
          (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
          ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound test.corrupted) ≤ fuel₂ κ test.aux) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂) Within fun κ _ => err κ) ∧
      Witness (sfeFamilyPartyPort n) net (randSFEOfHCom2ExecCutSource n net)
        (Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal) π ideal
        (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfHCom2ExecCutSource n ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        let srcC := ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src fun _ => 0
        let tgtC := ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt fun _ => 0
        (∀ A, src.Eligible ctl A → ∀ {κ r} {Cset : Finset (Fin n)} {Z}
          {draw : Computational.Sampler}, srcC.tester κ r A Cset Z draw →
          ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
            (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
            tgtC.adversary (compSim D A) ∧ tgtC.tester κ r (compSim D A) Cset Z draw ∧
              Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
                (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤ err κ) ∧
        (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort n) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
              fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
              (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z,
                ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
              IsPPT encBool
                  (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
                IsPPT encBool fun κ z => TypedPush.exec
                  (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hpt, hdummy, hctl⟩ :=
    exists_randSFEOfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier n hwIn hwRand hwOut hF
  have hD := isExtQueryBounded_randSFESimOfHCom2 n wIn wRand wOut C
  refine ⟨C, hcode, hC, hπ, hneg, fun A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂ => ?_,
    fun A _ _ _ hsuff => typedPush_indist hD hsuff fun κ _ test _ =>
      (hpt A test.corrupted test.env κ test.aux).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ _ κ)),
    hdummy, fun ctl => ?_⟩
  · obtain ⟨hnone, hr, hi⟩ := typedPush_pointwise hD hZ hA hf₁ hf₂
    dsimp only
    rw [hr, hi]
    exact ⟨hnone, hpt A Cset Z κ z, fun hex =>
      (eval_exec_randSFEOfHCom2_eq_of_empty_or_univ wIn wRand wOut C A hex Z κ z).trans
        (eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ) _ Cset Z z)⟩
  · obtain ⟨_, _, hwit, hppt⟩ := hctl ctl
    exact typedPush_profiles hD (fun A hA =>
      let ⟨w, _, cw⟩ := hwit A hA
      ⟨w, cw⟩) hppt

/-- **Intermediate `UC.TypedPush` lift toward `#1212` and `#5285` over ideal pairwise `fHCom2Word`
and local bit OT `fot Bool`** with implicit authenticated broadcast (`_of_syncBarrier` stand-ins and
pull-bridge embedding; see the module docstring).

Same structure as `exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier` for
`randSFEProtocolOfHCom2OT`, with the call-indexed error `randSFEOfHCom2OTErr` at
`max tA 1 * bZ` external queries (private coins uncharged), the call-free bound
`authGMWOfHCom2OTBaseErr` when `Cset` is downward closed, equal output distributions when
`Cset = Finset.univ` or `n ≤ 1`, and call-indexed `ConcreteWitness` bounds into the
`Profile.execCut` target. -/
theorem exists_ucTypedPush_randSFEOfHCom2OT_fsfeRandPolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfHCom2OT n wIn wRand wOut C
      let D := randSFESimOfHCom2OT n wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfHCom2OTRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      let err := randSFEOfHCom2OTErr n wIn wRand wOut C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfHCom2OTNetPort n) ∧
      (∀ q, PolynomiallyBounded q → Negligible fun κ => err κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
        (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}, (Z κ z).IsQueryBounded bZ →
        (A κ Cset).IsExtQueryBounded tA → ucPullBridgeFuel bZ tA ≤ fuel₁ →
        ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ →
        let real := ucTypedPushSystem π A Cset Z κ
        let idl := ucTypedPushSystem ideal (compSim D A) Cset Z κ
        ((TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run idl z fuel₂).eval none = 0) ∧
          Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
            err κ (max tA 1 * bZ) ∧
          ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
            Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idl z fuel₂).eval ≤
              authGMWOfHCom2OTBaseErr n cap κ) ∧
          (Cset = Finset.univ ∨ n ≤ 1 →
            (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idl z fuel₂).eval)) ∧
      (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR)
        {Within : ℕ → Resource →
          UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
        {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {q : ℕ → Resource → ℕ},
        (∀ κ r test, Within κ r test → ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
          (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
          ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound test.corrupted) ≤ fuel₂ κ test.aux) →
        (∀ κ r test, Within κ r test →
          (∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨
            (absorbAdversary test.corrupted A test.env κ test.aux).IsQueryBounded (q κ r)) →
        Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
          (ucTypedPushGame ideal (compSim D A) fuel₂) Within fun κ r => err κ (q κ r)) ∧
      Witness (sfeFamilyPartyPort n) net (randSFEOfHCom2OTExecCutSource n net)
        (Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal) π ideal
        (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfHCom2OTExecCutSource n ctl
        let tgt := Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        let srcC : ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
            (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR ℕ :=
          { adversary := src.Eligible ctl
            tester := fun κ q A Cset Z draw => src.Tests (sfeFamilyPartyPort n) ctl A Cset Z ∧
              (randSFEOfHCom2OTCallSource n ctl).tester κ q A Cset Z draw }
        let tgtC : ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
            (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ :=
          { adversary := tgt.Eligible ctl
            tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z }
        (∀ A, src.Eligible ctl A → ∀ {κ r} {Cset : Finset (Fin n)} {Z}
          {draw : Computational.Sampler}, srcC.tester κ r A Cset Z draw →
          ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z)) →
            (A κ Cset).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
            (∀ z ∈ (draw κ).eval.support,
              ucPullBridgeFuel (bZ z) (tA * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
            tgtC.adversary (compSim D A) ∧ tgtC.tester κ r (compSim D A) Cset Z draw ∧
              Game.advantage (ucTypedPushSampled π A Cset Z fuel₁ draw κ)
                (ucTypedPushSampled ideal (compSim D A) Cset Z fuel₂ draw κ) ≤ err κ r) ∧
        (∀ A, src.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧ ∀ Cset Z,
          src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          tgt.Tests (sfeFamilyPartyPort n) ctl (compSim D A) Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) → (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
              fun κ z => TypedPush.exec
                (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
              (∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z,
                ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfBitOTExtBound Cset) ≤ fuel₂ κ z) →
              IsPPT encBool
                  (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
                IsPPT encBool fun κ z => TypedPush.exec
                  (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hpt, hdummy, hctl⟩ :=
    exists_randSFEOfHCom2OT_emulatesOn_fsfeRandPolyTime_of_syncBarrier n hwIn hwRand hwOut hF
  have hD := isExtQueryBounded_randSFESimOfHCom2OT n wIn wRand wOut C
  have hadv {AdvQ AdvR : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR) {Cset : Finset (Fin n)}
      {Z : SFEEnv n AdvQ AdvR} {κ q : ℕ} {z : List Bool} :=
    advantage_of_extBounded (A := A) (Z := Z) fun Z' =>
      (hpt (dummyAdversary n _ _) Cset Z' κ z).1 q
  refine ⟨C, hcode, hC, hπ, hneg, fun A Cset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂ => ?_,
    fun A _ _ _ _ hsuff hq => typedPush_indist hD hsuff fun κ r test hw =>
      (hq κ r test hw).elim (fun hex => ((hpt A test.corrupted test.env κ test.aux).2 hex).trans
        (le_add_of_nonneg_right zero_le)) (hadv A),
    hdummy, fun ctl => ?_⟩
  · obtain ⟨hnone, hr, hi⟩ := typedPush_pointwise hD hZ hA hf₁ hf₂
    dsimp only
    rw [hr, hi]
    exact ⟨hnone, hadv A (Machine.isExtQueryBounded_link
        (Machine.isExtQueryBounded_liftRight _ hA) hZ), (hpt A Cset Z κ z).2, fun hex =>
      (eval_exec_randSFEOfHCom2OT_eq_of_univ_or_le_one wIn wRand wOut C A hex Z κ z).trans
        (eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ) _ Cset Z z)⟩
  · obtain ⟨_, _, hwit, hppt⟩ := hctl ctl
    exact typedPush_profiles hD (fun A hA =>
      let ⟨w, _, cw⟩ := hwit A hA
      ⟨w, cw⟩) hppt

/-! ### Closed non-vacuity and separation instances -/

private def coinShare3 : ℕ × List Bool → List Bool := fun (_, xs) =>
  let y := xs.getD 0 false ^^ xs.getD 3 false
  [y, y, y]

private theorem computableInPolyTime_coinShare3 :
    ComputableInPolyTime coinShare3 (encProd encUnary encBits) encBits := by
  unfold coinShare3
  realize_ppt

private abbrev w1 : ℕ → ℕ := fun _ => 1

/-- Budget values at `n = 1` and `n = 3`, with exactness at the corrupted majority `{0, 1}`. -/
private example (C : (κ : ℕ) → Circuit Boolean.signature (3 * w1 κ + w1 κ) (3 * w1 κ)) (κ : ℕ) :
    randSFESimOfBCExtBound (∅ : Finset (Fin 1)) = 3 ∧
      randSFESimOfBCExtBound (∅ : Finset (Fin 3)) = 2 ∧
      randSFESimOfBCExtBound ({0, 1} : Finset (Fin 3)) = 8 ∧
      randSFESimOfBCExtBound (Finset.univ : Finset (Fin 3)) = 0 ∧
      IsLeast {b | (randSFESimOfBC 3 w1 w1 w1 C κ {0, 1}).IsExtQueryBounded b} 8 ∧
      IsLeast {b | (randSFESimOfHCom2 3 w1 w1 w1 C κ {0, 1}).IsExtQueryBounded b} 8 ∧
      IsLeast {b | (randSFESimOfHCom2OT 3 w1 w1 w1 C κ {0, 1}).IsExtQueryBounded b} 8 :=
  ⟨by decide, by decide, by decide, by decide,
    isLeast_extQueryBound_randSFESimOfBC _ _ _ _ C Nat.one_pos (by decide) (by decide),
    isLeast_extQueryBound_randSFESimOfHCom2 _ _ _ _ C Nat.one_pos (by decide) (by decide),
    isLeast_extQueryBound_randSFESimOfHCom2OT _ _ _ _ C Nat.one_pos (by decide) (by decide)⟩

/-- Non-vacuity of the bit-OT endpoint at the shared-coin function `coinShare3` and corruption set
`{1}` (not downward closed): some error is below `1`, the `Profile.execCut` test is carried, and
`Computational.Close` and both `IsPPT` laws hold at fuel `1`. -/
private example : ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w1 κ + w1 κ) (3 * w1 κ),
    let port := randSFEOfHCom2OTRealNetPort 3
    let ideal := (fsfeRandPolyTime 3 w1 w1 w1 coinShare3).toProtocol
    let S := compSim (randSFESimOfHCom2OT 3 w1 w1 w1 C) (dummyAdversary 3 _ _)
    let Z : SFEEnv 3 _ _ := fun _ _ => pure true
    let rE κ z := TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfHCom2OT 3 w1 w1 w1 C)
      (dummyAdversary 3 _ _) {1} Z κ) z 1
    let iE κ z := TypedPush.exec (ucTypedPushSystem ideal S {1} Z κ) z 1
    (∃ κ, randSFEOfHCom2OTErr 3 w1 w1 w1 C κ 1 < 1) ∧
      (Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) port ideal).Tests
        (sfeFamilyPartyPort 3) port S {1} Z ∧
      Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  have hw : ComputableInPolyTime w1 encUnary encUnary := .const 1
  obtain ⟨C, -, -, -, hneg, -, -, -, hctl⟩ :=
    exists_ucTypedPush_randSFEOfHCom2OT_fsfeRandPolyTime_of_syncBarrier.{0} 3 hw hw hw
      computableInPolyTime_coinShare3
  obtain ⟨-, hwit, hppt⟩ := hctl (randSFEOfHCom2OTRealNetPort 3)
  have hA := And.intro (Adversary.isPPT_dummyAdversary 3 (randSFEOfHCom2OTRealNetPort 3))
    (steadyAdversaryAdmissible_dummy 3 (randSFEOfHCom2OTRealNetPort 3))
  let Z : SFEEnv 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR 3)) := fun _ _ => pure true
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) (randSFEOfHCom2OTRealNetPort 3) :=
    (ComputableInPolyTime.const true).isOraclePPTOn
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 3) (randSFEOfHCom2OTRealNetPort 3) Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hZq (κ : ℕ) (z : List Bool) : (Z κ z).IsQueryBounded 0 := .pure true 0
  have hAq (κ : ℕ) : (dummyAdversary 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR 3)) κ {1}).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  have hf (t : ℕ) : ucPullBridgeFuel 0 t ≤ 1 := by simp [ucPullBridgeFuel]
  obtain ⟨hT, hcl⟩ := (hwit _ hA).2 {1} Z ⟨hZ, hcost⟩
  obtain ⟨hr, hi⟩ := hppt _ hA.1 hA.2.requestCostBounded {1} Z hZ hcost (fuel₁ := fun _ _ => 1)
    (fuel₂ := fun _ _ => 1) hZq hAq (fun _ _ => hf _) fun _ _ => hf _
  refine ⟨C, ?_, hT, hcl hZq hAq (fun _ _ => hf _) (fun _ _ => hf _), hr, hi⟩
  simpa only [pow_zero, one_mul] using
    ((hneg _ (.const 1) 0).eventually (gt_mem_nhds zero_lt_one)).exists

/-- Exactness and asymmetric timeouts at `n = 3` for the explicit-broadcast and commitment
endpoints: equal output distributions at `∅` once the fuels meet `5` and `7`, and, at `Finset.univ`,
advantage `1` at equal fuel `4` but `0` at fuel `5`. -/
private example (z : List Bool) :
    let ideal := (fsfeRandPolyTime 3 w1 w1 w1 coinShare3).toProtocol
    (∃ C, let Z := pushProbeEnv (.inr (.inl ()))
      (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBC 3 w1 w1 w1 C)
          (dummyAdversary 3 _ _) ∅ Z 0) z 5).eval =
        (TypedPush.exec (ucTypedPushSystem ideal
          (compSim (randSFESimOfBC 3 w1 w1 w1 C) (dummyAdversary 3 _ _)) ∅ Z 0) z 7).eval) ∧
      ∃ C,
        let Z := repeatPushProbeEnv (.inr (.inl ())) 1
        let real := ucTypedPushSystem (randSFEProtocolOfHCom2 3 w1 w1 w1 C) (dummyAdversary 3 _ _)
          Finset.univ Z 0
        let idl := ucTypedPushSystem ideal (randSFESimOfHCom2 3 w1 w1 w1 C) Finset.univ Z 0
        let adv f := Game.advantage (typedPushGame real z f) (typedPushGame idl z f)
        adv 4 = 1 ∧ adv 5 = 0 := by
  intro ideal
  have hw : ComputableInPolyTime w1 encUnary encUnary := .const 1
  obtain ⟨C, -, -, -, -, hpt, -⟩ :=
    exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier.{0} 3 hw hw hw
      computableInPolyTime_coinShare3
  obtain ⟨-, -, hex⟩ := hpt (dummyAdversary 3 _ _) ∅ (pushProbeEnv (.inr (.inl ()))) 0 z (bZ := 1)
    (tA := 1) (fuel₁ := 5) (fuel₂ := 7) ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) (Machine.isExtQueryBounded_id _) (by decide)
    (by decide)
  refine ⟨⟨C, hex (.inl rfl)⟩,
    fun _ => Circuit.wiring Boolean.signature fun _ => ⟨3, Nat.lt_succ_self 3⟩, ?_⟩
  obtain ⟨-, -, h⟩ :=
    eval_run_ucTypedPushSystem_randSFECompose_univ_probe_threshold w1 _ ideal _ 0 1 z
  exact ⟨(h 4 4 (by decide)).trans (ite_eq_left (by decide)),
    (h 5 5 (by decide)).trans (ite_eq_right (by decide))⟩

end Cslib.Crypto.Protocols.UC
