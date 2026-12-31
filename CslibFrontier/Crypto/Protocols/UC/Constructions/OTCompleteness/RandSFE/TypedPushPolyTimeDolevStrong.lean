/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Sharpness

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `PolyTimeDolevStrong`

Transfers both broadcast-free randomized polynomial-time SFE constructions of
`RandSFE.PolyTimeDolevStrong` (`randSFEProtocolOfDolevStrong` and
`randSFEProtocolOfDolevStrongBitOT`, targeting `fsfeRandPolyTime` and zero-tape deterministic
`fsfePolyTime`) into the statically typed three-role pull-to-push bridge `ucTypedPushSystem`
(`ucTypedPushGame`), using the external-query budgets of
`RandSFE.TypedPushPolyTimeDolevStrong.Budgets` and the `.abort` reductions and sharpness bounds of
`RandSFE.TypedPushPolyTimeDolevStrong.Sharpness`.

## Model boundary

Every result is an original intermediate step (neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`):

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A Cset Z κ`, wrapping pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and equivalence with interactive Turing machine UC [Canetti2020] are outside scope.
* **Inherited protocol stand-ins:** fixed constant `(n, t)`, single session, static corruption
  `Cset : Finset (Fin n)` with `Cset.card ≤ t ∨ Cset = Finset.univ` for emulation (at `t = n - 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers all subsets), and zero computational hardness
  assumptions. Implicit strict-PPT constants can be exponential in `n * (t + 2)` via
  `DolevStrong.dsGrowthConst`. Neither `fMultiBCWord` nor any shared broadcast transcript remains,
  but synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` remain
  (plus slot-`1` `MultiHComNetQ.abort` in the bit-OT variant); remaining ideal subroutines are local
  (`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` in the first
  variant; two local `DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`
  with inline authenticated point-to-point channels in the second).
* **Fuel budgets (sampling-call bounds omitted):** when `Z κ z` makes at most `bZ` external queries
  and each activation of `A κ Cset` makes at most `tA`, the real run completes by
  `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound Cset)` (`0` at `Cset = Finset.univ`,
  `3` at `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and `2 * Cset.card + 4` under partial
  corruption). Total sampling-call `Machine.IsBounded` bounds are omitted because `multiHComSimWord`
  is not `@[expose]` and exports no public `IsBounded` lemma.
* **Timeout separations:** reusing `TypedPush.pushProbeEnv` and `TypedPush.repeatPushProbeEnv`, both
  protocols exhibit the reversed real/ideal fuel ordering between full corruption (ideal `2` vs.
  `3`, real `4` vs. `5`) and partial corruption on `.abort` (real `5`, ideal `6` vs. `7`). All
  timeout gaps are scheduler timeouts, not protocol attacks.

## Main results

* `ucTypedPush_randSFEOfDolevStrong_concrete_bound_of_syncBarrier_of_card_le`,
  `ucTypedPush_randSFEOfDolevStrong_indistinguishableWithin_of_syncBarrier_of_card_le`,
  `exists_ucTypedPush_randSFEOfDolevStrong_fsfeRandPolyTime_of_syncBarrier_of_card_le`,
  `exists_ucTypedPush_randSFEOfDolevStrong_fsfePolyTime_of_syncBarrier_of_card_le`
* `ucTypedPush_randSFEOfDolevStrongBitOT_concrete_bound_of_syncBarrier_of_card_le`,
  `ucTypedPush_randSFEOfDolevStrongBitOT_indistinguishableWithin_of_syncBarrier_of_card_le`,
  `ucTypedPush_randSFEOfDolevStrongBitOT_indist_of_exact_of_syncBarrier_of_card_le`,
  `exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfeRandPolyTime_of_syncBarrier_of_card_le`,
  `exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfePolyTime_of_syncBarrier_of_card_le`
* `eval_run_ucTypedPushSystem_randSFEOfDolevStrong_univ_probe_threshold`,
  `eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_univ_probe_threshold`,
  `eval_run_ucTypedPushSystem_randSFEOfDolevStrong_abort_threshold`,
  `eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_abort_threshold`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared simulator-bound and zero-tape helpers -/

private theorem dsExtComp {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    {κ tA : ℕ} {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) κ Cset).IsExtQueryBounded
      (tA * randSFESimOfDolevStrongExtBound Cset) :=
  hA.comp (isExtQueryBounded_randSFESimOfDolevStrong n t wIn wRand wOut C κ Cset)

private theorem dsBitOTExtComp {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    {κ tA : ℕ} {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) κ Cset).IsExtQueryBounded
      (tA * randSFESimOfDolevStrongExtBound Cset) :=
  hA.comp (isExtQueryBounded_randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Cset)

private theorem dsClose_typedPush_zero {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} (hwRand : ∀ κ, wRand κ = 0)
    {NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {Cset : Finset (Fin n)} {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      AdvQ AdvR}
    (hcl : Computational.Close (exec π A Cset Z)
      (exec (fsfeRandPolyTime n wIn wRand wOut F).toProtocol S Cset Z))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hSq : ∀ κ, (S κ Cset).IsExtQueryBounded (tA κ * randSFESimOfDolevStrongExtBound Cset))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z)
      (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec
        (ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol S Cset Z κ) z (fuel₂ κ z)) :=
  typedPush_of_close_two_fuel
    (hcl.trans (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) S Cset Z z))
    hZq hAq hSq hf₁ hf₂

private theorem dsLift_zero_emulates {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} (hwRand : ∀ κ, wRand κ = 0)
    {NetQ NetR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {src₀ src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    (h0 : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
    (hcut : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π (fsfePolyTime n wIn wOut F).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol) π (fsfePolyTime n wIn wOut F).toProtocol :=
  ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) fun S Cset Z κ z =>
      eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) S Cset Z z).mp h0,
    hcut.trans fun _ hS => ⟨_, witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero hwRand
      hS.1⟩⟩

/-! ### Part 1: Threshold Dolev–Strong `UC.TypedPush` transfers -/

section DolevStrongPointwise

variable (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)

/-- **Concrete `UC.TypedPush` realization of `fsfeRandCircuitFamily` over threshold Dolev–Strong**
(retained synchronous barriers): zero timeout probability at separate fuels, threshold
error bound, and exact equality when `Cset = ∅ ∨ Cset = Finset.univ ∨ n ≤ 1`. -/
theorem ucTypedPush_randSFEOfDolevStrong_concrete_bound_of_syncBarrier_of_card_le
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
      (Cset = ∅ ∨ Cset = Finset.univ ∨ n ≤ 1 →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := dsExtComp t wIn wRand wOut C hA
  have hr := eval_exec_ucTypedPushSystem
    (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem
    (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol _ Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol _ Cset Z κ z hZ hS hfuel₂,
    ?_, fun h0 => ?_⟩
  · rw [hr, hi]
    exact advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A hCset Z κ z
  · rw [hr, hi]
    rcases h0 with hE | hU | h1
    · exact eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ n t wIn wRand wOut C A
        (.inl hE) Z κ z
    · exact eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ n t wIn wRand wOut C A
        (.inr hU) Z κ z
    · exact eval_exec_randSFEOfDolevStrong_eq_of_le_one h1 t wIn wRand wOut C A Cset Z κ z

/-- `Game.IndistinguishableWithin` transfer of `randSFEProtocolOfDolevStrong` into `ucTypedPushGame`
with call-independent error `authGMWWordErr` (retained synchronous barriers). -/
theorem ucTypedPush_randSFEOfDolevStrong_indistinguishableWithin_of_syncBarrier_of_card_le
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) fuel₂)
      Within (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw =>
      (advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A
        (hsuff κ r test hw).1 test.env κ test.aux).trans
        (corruptErr_le_authGMWWordErr _ test.corrupted κ))
    (fun κ r test hw => by
      obtain ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, dsExtComp t wIn wRand wOut C hA, hf₂⟩)

end DolevStrongPointwise

section DolevStrongPolyTime

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Full `UC.TypedPush` pull-bridge lift of
`exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`**
(pull-bridge embedding, not native push or ITM UC [Canetti2020]). -/
theorem exists_ucTypedPush_randSFEOfDolevStrong_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let D := randSFESimOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongNetPort n) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary n _ _ _ _ AdvQ AdvR) {Cset : Finset (Fin n)},
        Cset.card ≤ t ∨ Cset = Finset.univ → ∀ (Z : Environment n _ _ AdvQ AdvR) κ z
          {bZ tA fuel₁ fuel₂ : ℕ},
          ProbOracleComp.IsQueryBounded (Z κ z) bZ → (A κ Cset).IsExtQueryBounded tA →
          ucPullBridgeFuel bZ tA ≤ fuel₁ →
          ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ →
          (TypedPush.run (ucTypedPushSystem π A Cset Z κ) z fuel₁).eval none = 0 ∧
            (TypedPush.run (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z fuel₂).eval none =
              0 ∧
            Game.advantage (TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z fuel₁).eval
              (TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z fuel₂).eval ≤
              (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
                (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongThresholdSource n t ctl
        let src := randSFEOfDolevStrongExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          let S := compSim D A
          tgt.Eligible ctl S ∧
            ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
              tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
              ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
                (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
                (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z)
                  (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
                Computational.Close
                  (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                  (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z))) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z)
                (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
              IsPPT encBool (fun κ z =>
                TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
              IsPPT encBool (fun κ z =>
                TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hπ, -, hdw, hall⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwRand hwOut hF
  refine ⟨C, hcode, hC, hπ, ?_, hdw, fun ctl => ?_⟩
  · intro AdvQ AdvR A Cset hCset Z κ z bZ tA fuel₁ fuel₂ hZ hA hf₁ hf₂
    have hS := dsExtComp t wIn wRand wOut C hA
    have hr := eval_exec_ucTypedPushSystem
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A _ Z κ z hZ hA hf₁
    have hi := eval_exec_ucTypedPushSystem
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol _ _ Z κ z hZ hS hf₂
    refine ⟨eval_run_ucTypedPushSystem_none_eq_zero
        (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A _ Z κ z hZ hA hf₁,
      eval_run_ucTypedPushSystem_none_eq_zero
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol _ _ Z κ z hZ hS hf₂, ?_⟩
    rw [hr, hi, ← eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ
      (fun x j => hC κ x j) (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z z]
    exact advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A hCset Z κ z
  · obtain ⟨hE0, hEcut, -, hcwCut, hppt⟩ := hall ctl
    refine ⟨hE0, hEcut, fun A hA => ?_,
      fun A hAp hcostA Cset Z hZp hcostZ {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ =>
        ⟨isPPT_typedPush_of_eq (hppt A hAp hcostA Cset Z hZp hcostZ).1 hZq hAq hf₁,
          isPPT_typedPush_of_eq (hppt A hAp hcostA Cset Z hZp hcostZ).2 hZq
            (fun κ => dsExtComp t wIn wRand wOut C (hAq κ)) hf₂⟩⟩
    have w := (hcwCut A hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hcode)
    exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ,
      fun {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ =>
        typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
          (fun κ => dsExtComp t wIn wRand wOut C (hAq κ)) hf₁ hf₂⟩⟩

/-- Zero-tape deterministic `UC.TypedPush` specialization into `fsfePolyTime` whenever
`∀ κ, wRand κ = 0` (same model boundary as above). -/
theorem exists_ucTypedPush_randSFEOfDolevStrong_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let D := randSFESimOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongThresholdSource n t ctl
        let src := randSFEOfDolevStrongExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        ∀ A, src.Eligible ctl A →
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z)
                (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
              Computational.Close
                (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                (fun κ z => TypedPush.exec
                  (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  refine ⟨C, hcode, hC, fun ctl => ?_⟩
  obtain ⟨h0, hcut, -, hcwCut, -⟩ := hall ctl
  obtain ⟨h0', hcut'⟩ := dsLift_zero_emulates hwRand h0 hcut
  refine ⟨h0', hcut', fun A hA Cset Z hZ {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ => ?_⟩
  have w := (hcwCut A hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwR hcode)
  exact dsClose_typedPush_zero hwRand (w.close Cset Z hZ) hZq hAq
    (fun κ => dsExtComp t wIn wRand wOut C (hAq κ)) hf₁ hf₂

end DolevStrongPolyTime

/-! ### Part 2: Commitment-free Dolev–Strong and bit-OT `UC.TypedPush` transfers -/

section BitOTPointwise

variable (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)

/-- **Concrete `UC.TypedPush` realization of `fsfeRandCircuitFamily` over Dolev–Strong and bit OT**
(retained synchronous barriers). -/
theorem ucTypedPush_randSFEOfDolevStrongBitOT_concrete_bound_of_syncBarrier_of_card_le
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A
      Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (max tA 1 * bZ) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C)) κ) ∧
      (Cset = Finset.univ ∨ n ≤ 1 →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := dsBitOTExtComp t wIn wRand wOut C hA
  have hr := eval_exec_ucTypedPushSystem
    (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem
    (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol _ Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol _ Cset Z κ z hZ hS hfuel₂,
    ?_, fun hex => ?_, fun h0 => ?_⟩
  · rw [hr, hi]
    exact advantage_randSFEOfDolevStrongBitOT_compSim_le n t wIn wRand wOut C A hCset Z κ _ z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [hr, hi]
    exact advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact n t wIn wRand wOut C A hCset
      hex Z κ z
  · rw [hr, hi]
    exact h0.elim
      (fun hu => hu ▸ eval_exec_randSFEOfDolevStrongBitOT_eq_of_univ n t wIn wRand wOut C A Z κ z)
      (fun hn => eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one hn t wIn wRand wOut C A Cset Z
        κ z)

private theorem dsGameAdv_eq {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    (π : Protocol n In Out NQ₁ NR₁) (φ : Protocol n In Out NQ₂ NR₂)
    (A : ExecAdversary n In Out NQ₁ NR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NQ₂ NR₂ AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) :
    Game.advantage (ucGame π A test κ) (ucGame φ S test κ) =
      advantage π φ A S test.corrupted test.env κ test.aux := rfl

/-- `Game.IndistinguishableWithin` transfer of `randSFEProtocolOfDolevStrongBitOT` into
`ucTypedPushGame` with external-call-indexed error `randSFEOfDolevStrongBitOTErr` (retained
synchronous barriers; pull-bridge embedding, not native push or ITM UC [Canetti2020]). -/
theorem ucTypedPush_randSFEOfDolevStrongBitOT_indistinguishableWithin_of_syncBarrier_of_card_le
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound test.corrupted) ≤
          fuel₂ κ test.aux ∧
        ((∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) fuel₂)
      Within (fun κ r => randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (q κ r)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨hCset, _, _, _, _, _, _, hq⟩ := hsuff κ r test hw
      rw [dsGameAdv_eq]
      rcases hq with hex | hqb
      · exact (advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact n t wIn wRand wOut C
          A hCset hex test.env κ test.aux).trans (by
          dsimp only [randSFEOfDolevStrongBitOTErr, maliciousGMWCircuitFamilyOfDolevStrongBitOTErr,
            authGMWOfBCBitOTErr]
          exact le_self_add)
      · exact advantage_randSFEOfDolevStrongBitOT_compSim_le n t wIn wRand wOut C A hCset
          test.env κ (q κ r) test.aux hqb)
    (fun κ r test hw => by
      obtain ⟨_, bZ, tA, hZ, hA, hf₁, _, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨_, bZ, _, hZ, hA, _, hf₂, _⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, dsBitOTExtComp t wIn wRand wOut C hA, hf₂⟩)

/-- Downward-closed `Game.IndistinguishableWithin` transfer of `randSFEProtocolOfDolevStrongBitOT`
into `ucTypedPushGame` with call-independent error `authGMWOfBitOTBaseErr` (retained synchronous
barriers). -/
theorem ucTypedPush_randSFEOfDolevStrongBitOT_indist_of_exact_of_syncBarrier_of_card_le
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
      (∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) fuel₂)
      Within (fun κ _ => authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨hCset, hex, _⟩ := hsuff κ r test hw
      rw [dsGameAdv_eq]
      exact advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact n t wIn wRand wOut
        C A hCset hex test.env κ test.aux)
    (fun κ r test hw => by
      obtain ⟨_, _, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨_, _, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, dsBitOTExtComp t wIn wRand wOut C hA, hf₂⟩)

end BitOTPointwise

section BitOTPolyTimeLift

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Full `UC.TypedPush` pull-bridge lift of
`exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`**
(pull-bridge embedding, not native push or ITM UC [Canetti2020]). -/
theorem exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let D := randSFESimOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongBitOTExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongBitOTThresholdSource n t ctl
        let src := randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          let S := compSim D A
          tgt.Eligible ctl S ∧
            ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
              tgt.Tests (sfeFamilyPartyPort n) ctl S Cset Z ∧
              ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
                (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
                (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z)
                  (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
                Computational.Close
                  (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                  (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S Cset Z κ) z (fuel₂ κ z))) ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (randSFEOfDolevStrongBitOTThresholdCallSource n t ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q)
            (randSFEOfDolevStrongBitOTErr n wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z)
                (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
              IsPPT encBool (fun κ z =>
                TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
              IsPPT encBool (fun κ z =>
                TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hπ, hneg, hdw, hall⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwRand hwOut hF
  refine ⟨C, hcode, hC, hπ, hneg, hdw, fun ctl => ?_⟩
  obtain ⟨hE0, hEcut, hcw, hwit, hppt⟩ := hall ctl
  refine ⟨hE0, hEcut, fun A hA => ?_, hcw,
    fun A hAp hcostA Cset Z hZp hcostZ {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ =>
      ⟨isPPT_typedPush_of_eq (hppt A hAp hcostA Cset Z hZp hcostZ).1 hZq hAq hf₁,
        isPPT_typedPush_of_eq (hppt A hAp hcostA Cset Z hZp hcostZ).2 hZq
          (fun κ => dsBitOTExtComp t wIn wRand wOut C (hAq κ)) hf₂⟩⟩
  have w := hwit A hA
  exact ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ,
    fun {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ =>
      typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
        (fun κ => dsBitOTExtComp t wIn wRand wOut C (hAq κ)) hf₁ hf₂⟩⟩

/-- Zero-tape deterministic `UC.TypedPush` specialization into `fsfePolyTime` whenever
`∀ κ, wRand κ = 0` (same model boundary as above). -/
theorem exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let D := randSFESimOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongBitOTThresholdSource n t ctl
        let src := randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src₀
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        ∀ A, src.Eligible ctl A →
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z)
                (tA κ * randSFESimOfDolevStrongExtBound Cset) ≤ fuel₂ κ z) →
              Computational.Close
                (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                (fun κ z => TypedPush.exec
                  (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z)) := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  refine ⟨C, hcode, hC, fun ctl => ?_⟩
  obtain ⟨h0, hcut, -, hwit, -⟩ := hall ctl
  obtain ⟨h0', hcut'⟩ := dsLift_zero_emulates hwRand h0 hcut
  exact ⟨h0', hcut', fun A hA Cset Z hZ {bZ tA fuel₁ fuel₂} hZq hAq hf₁ hf₂ =>
    dsClose_typedPush_zero hwRand ((hwit A hA).close Cset Z hZ) hZq hAq
      (fun κ => dsBitOTExtComp t wIn wRand wOut C (hAq κ)) hf₁ hf₂⟩

end BitOTPolyTimeLift

/-! ### Part 3: Asymmetric initial-state fuel-timeout separations -/

private theorem dsUniv_probe_threshold {n : ℕ} {NetQ NetR : Type}
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR)
    (F : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n))
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR))
    (q : RoutedNetQ n (SFEInput (List Bool)) NetQ) (κ : ℕ) (z : List Bool)
    (hS : (S κ Finset.univ).IsExtQueryBounded 0) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem F S Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_eq_pure_of_init fun sA _ sP _ => by
      rw [runFrom_env_ucSysState rfl rfl rfl,
        runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
        map_bind, ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
      cases out <;> simp [runFrom_zero, SchedulerState.stepNode, SchedulerState.stepEnv,
        SchedulerState.initial]
  have hilo (fuel) (hf : fuel ≤ 2) := eval_run_eq_pure_none_of_le ideal z hf hi2
  have hihi (fuel) (hf : 3 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      hS hf, eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact (advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_eq_pure_none_of_le real z hf₁ (eval_run_typedPush_pushProbeEnv_four _ _ q κ z))
      (hihi fuel₂ hf₂)).trans (by simp)
  · exact (advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Finset.univ q κ z (by omega))
      (hihi fuel₂ hf₂)).trans (by simp)

/-- **Full-corruption asymmetric fuel threshold** for `randSFEProtocolOfDolevStrong` (all `n`, `t`):
ideal `2` vs. `3` against real `4` vs. `5` (scheduler timeout, not an attack). -/
theorem eval_run_ucTypedPushSystem_randSFEOfDolevStrong_univ_probe_threshold
    (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (q : RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ n)) (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfDolevStrong n t wIn wRand wOut C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) :=
  dsUniv_probe_threshold _ _ _ q κ z (by
    simpa [randSFESimOfDolevStrongExtBound] using
      isExtQueryBounded_randSFESimOfDolevStrong n t wIn wRand wOut C κ Finset.univ)

/-- **Full-corruption asymmetric fuel threshold** for `randSFEProtocolOfDolevStrongBitOT` (all `n`,
`t`): ideal `2` vs. `3` against real `4` vs. `5` (scheduler timeout, not an attack). -/
theorem eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_univ_probe_threshold
    (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (q : RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ n))
    (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) :=
  dsUniv_probe_threshold _ _ _ q κ z (by
    simpa [randSFESimOfDolevStrongExtBound] using
      isExtQueryBounded_randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Finset.univ)

private theorem dsAbort_threshold {n : ℕ} {NetQ NetR : Type}
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR)
    (F : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n))
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR))
    (Cset : Finset (Fin n)) (q : RoutedNetQ n (SFEInput (List Bool)) NetQ)
    (κ : ℕ) (z : List Bool)
    (hadv : ∀ sA ∈ (S κ Cset).init.eval.support,
      ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) NetR)
        (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) → (S κ Cset).State),
        ((S κ Cset).handle q).run sA =
          queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ =>
            pure (r₀, k r₁))
    (hproto : ∀ sP ∈ (F κ Cset).init.eval.support,
      ∃ r₁ r₂, ∃ (sP₁ : (F κ Cset).State) (sP₂ : (F κ Cset).State),
        ((ucProtoComp F κ Cset).handle ⟨.netQuery, .inr .query⟩ sP) =
          pure (.emit .netReply r₁, sP₁) ∧
        ((ucProtoComp F κ Cset).handle ⟨.netQuery, .inr .abort⟩ sP₁) =
          pure (.emit .netReply r₂, sP₂)) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem F S Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro real ideal
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v :=
    eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP hsP => by
      obtain ⟨r₀, k, hS⟩ := hadv sA hsA
      obtain ⟨r₁, r₂, sP₁, sP₂, hP₁, hP₂⟩ := hproto sP hsP
      have hne := Finset.notMem_empty (α := PushRole)
      have hA₁ : (ucAdvComp S κ Cset).handle ⟨.advQuery, q⟩ (.idle sA) =
          pure (.emit .netQuery (.inr .query),
            .waiting (fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (r₀, k r₁))) :=
        congrArg (fun p => ucAdvAction <$> UC.advance p) hS
      have hA₂ : (ucAdvComp S κ Cset).handle ⟨.netReply, r₁⟩
          (.waiting (fun r => queryNet (.inr .abort) >>= fun _ => pure (r₀, k r))) =
          pure (.emit .netQuery (.inr .abort), .waiting (fun _ => pure (r₀, k r₁))) := rfl
      have hA₃ : (ucAdvComp S κ Cset).handle ⟨.netReply, r₂⟩
          (.waiting (fun _ => pure (r₀, k r₁))) = pure (.emit .advReply r₀, .idle (k r₁)) := rfl
      rw [runFrom_env_ucSysState rfl rfl rfl,
        runFrom_adv_ucSysState rfl rfl (hne _) hA₁,
        runFrom_proto_ucSysState rfl rfl (hne _) hP₁,
        runFrom_adv_ucSysState rfl rfl (hne _) hA₂,
        runFrom_proto_ucSysState rfl rfl (hne _) hP₂,
        runFrom_adv_ucSysState rfl rfl (hne _) hA₃]
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [runFrom_zero, map_pure, ProbComp.eval_pure]
        rfl
      · rw [runFrom_env_ucSysState rfl rfl rfl, runFrom_zero, map_pure, ProbComp.eval_pure]
        rfl
  have hilo (fuel) (hf : fuel ≤ 6) :=
    eval_run_eq_pure_none_of_le ideal z hf (hi 0 none (.inl ⟨rfl, rfl⟩))
  have hihi (fuel) (hf : 7 ≤ fuel) :=
    (eval_run_eq_of_none_eq_zero ideal z (by simp [hi 1 (some true) (.inr ⟨rfl, rfl⟩)]) hf).trans
      (hi 1 (some true) (.inr ⟨rfl, rfl⟩))
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  split_ifs with hf₂
  · exact (advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Cset q κ z hf₁) (hilo fuel₂ hf₂)).trans (by simp)
  · exact (advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Cset q κ z hf₁)
      (hihi fuel₂ (by omega))).trans (by simp)

private theorem dsAbort_handle_congr {n : ℕ} {NetQ NetR : Type}
    {M₁ M₂ : Machine (netSpec (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))
      (netSpec (RoutedNetQ n (SFEInput (List Bool)) NetQ)
        (RoutedNetR (SFEOutput (List Bool)) NetR))}
    (h : M₁ = M₂) (q : RoutedNetQ n (SFEInput (List Bool)) NetQ)
    (hA : ∀ sA : M₂.State, ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) NetR)
      (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) → M₂.State),
      (M₂.handle q).run sA =
        queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ =>
          pure (r₀, k r₁))
    (sA : M₁.State) :
    ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) NetR)
      (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) → M₁.State),
      (M₁.handle q).run sA =
        queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ =>
          pure (r₀, k r₁) := by
  subst h
  exact hA sA

/-- **Partial-corruption asymmetric fuel threshold** for `randSFEProtocolOfDolevStrong`: for every
nonempty proper `Cset`, ideal `6` vs. `7` against real `5` (scheduler timeout, not an attack). -/
theorem eval_run_ucTypedPushSystem_randSFEOfDolevStrong_abort_threshold
    {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFEOfDolevStrongOuterQ (n := n) .abort
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfDolevStrong n t wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  dsAbort_threshold _ _ _ Cset _ κ z
    (fun sA _ => dsAbort_handle_congr
      (by
        dsimp only [randSFESimOfDolevStrong, fullCorruptionSim]
        exact ite_eq_right hneU)
      _ (randSFEOfDolevStrong_honest_handle_abort hne0 hneU) sA)
    (fun _ _ => ⟨_, _, _, _, rfl, rfl⟩)

/-- **Partial-corruption asymmetric fuel threshold** for `randSFEProtocolOfDolevStrongBitOT`: ideal
`6` vs. `7` against real `5` (scheduler timeout, not an attack). -/
theorem eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_abort_threshold
    {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFEOfDolevStrongBitOTOuterQ (n := n) .abort
    let real := ucTypedPushSystem (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  dsAbort_threshold _ _ _ Cset _ κ z
    (fun sA _ => dsAbort_handle_congr
      (by
        dsimp only [randSFESimOfDolevStrongBitOT, fullCorruptionSim]
        exact ite_eq_right hneU)
      _ (randSFEOfDolevStrongBitOT_honest_handle_abort hne0 hneU) sA)
    (fun _ _ => ⟨_, _, _, _, rfl, rfl⟩)

/-! ### Part 4: Closed instances -/

private abbrev dsCoinCircuit2 : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) :=
  Circuit.wiring Boolean.signature fun _ => ⟨2, by decide⟩

/-- Two-party budget values, sharpness at `{1}` and `∅`, `repeatPushProbeEnv` `bZ = 2` dummy
threshold (`8` vs. `9`), and `n = 0` exact equality at `(5, 3)`. -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let w0 : ℕ → ℕ := fun _ => 0
    let C0 : ℕ → Circuit Boolean.signature (0 * 1 + 0) (0 * 1) :=
      fun _ => Circuit.wiring Boolean.signature fun i => Fin.elim0 i
    let C1 : ℕ → Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature id
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => dsCoinCircuit2
    let π := randSFEProtocolOfDolevStrong 2 1 w w w C2
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 2))
    let qA := randSFEOfDolevStrongOuterQ (n := 2) .abort
    let q0 := randSFEOfDolevStrongOuterQ (n := 0) .abort
    randSFESimOfDolevStrongExtBound (∅ : Finset (Fin 2)) = 2 ∧
      randSFESimOfDolevStrongExtBound (∅ : Finset (Fin 1)) = 3 ∧
      randSFESimOfDolevStrongExtBound ({1} : Finset (Fin 2)) = 6 ∧
      randSFESimOfDolevStrongExtBound (Finset.univ : Finset (Fin 2)) = 0 ∧
      ¬ (randSFESimOfDolevStrong 2 1 w w w C2 0 {1}).IsExtQueryBounded 5 ∧
      ¬ (randSFESimOfDolevStrongBitOT 2 1 w w w C2 0 {1}).IsExtQueryBounded 5 ∧
      ¬ (randSFESimOfDolevStrong 1 0 w w0 w C1 0 ∅).IsExtQueryBounded 2 ∧
      ¬ (randSFESimOfDolevStrongBitOT 1 0 w w0 w C1 0 ∅).IsExtQueryBounded 2 ∧
      OracleComp.IsQueryBounded (repeatPushProbeEnv (n := 2) (In := SFEInput (List Bool))
        (Out := SFEOutput (List Bool))
        (AdvR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 2)) qA 2 0 z) 2 ∧
      (TypedPush.run (ucTypedPushSystem π D {1} (repeatPushProbeEnv qA 2) 0) z 8).eval =
        PMF.pure none ∧
      (TypedPush.run (ucTypedPushSystem π D {1} (repeatPushProbeEnv qA 2) 0) z 9).eval =
        PMF.pure (some true) ∧
      (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfDolevStrong 0 0 w w0 w C0)
        (dummyAdversary 0 _ _) Finset.univ (pushProbeEnv q0) 0) z 5).eval =
      (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily 0 w w0 w C0).toProtocol
        (compSim (randSFESimOfDolevStrong 0 0 w w0 w C0) (dummyAdversary 0 _ _))
        Finset.univ (pushProbeEnv q0) 0) z 3).eval := by
  intro w w0 C0 C1 C2 π D qA q0
  have hrep := eval_run_repeatPushProbeEnv_dummy π {1} qA 0 z 2
  have h0 := (ucTypedPush_randSFEOfDolevStrong_concrete_bound_of_syncBarrier_of_card_le
    0 0 w w0 w C0 (dummyAdversary 0 _ _) (Cset := Finset.univ) (.inr rfl)
    (pushProbeEnv q0) 0 z (bZ := 1) (tA := 1) (fuel₁ := 5) (fuel₂ := 3)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) (by decide) (by decide)).2.2.2 (.inr (.inl rfl))
  exact ⟨by decide, by decide, by decide, by decide,
    not_isExtQueryBounded_randSFESimOfDolevStrong_pred 1 w w w C2 (by decide) (by decide)
      (by decide),
    not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_pred 1 w w w C2 (by decide) (by decide)
      (by decide),
    not_isExtQueryBounded_randSFESimOfDolevStrong_empty_one 0 w w0 w C1 0,
    not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_empty_one 0 w w0 w C1 0,
    repeatPushProbeEnv_isQueryBounded qA 2 0 z,
    hrep.1 8 (by decide), hrep.2 9 (by decide), h0⟩

/-- Reversed equal-fuel timeout separations at `n = 2, t = 1` for both protocols. -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := fun _ => dsCoinCircuit2
    let F := (fsfeRandCircuitFamily 2 w w w C2).toProtocol
    let q1 := randSFEOfDolevStrongOuterQ (n := 2) .abort
    let q2 := randSFEOfDolevStrongBitOTOuterQ (n := 2) .abort
    let adv1 Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfDolevStrong 2 1 w w w C2)
        (dummyAdversary 2 _ _) Cset (pushProbeEnv q1) 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem F (randSFESimOfDolevStrong 2 1 w w w C2)
        Cset (pushProbeEnv q1) 0) z f).eval
    let adv2 Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfDolevStrongBitOT 2 1 w w w C2)
        (dummyAdversary 2 _ _) Cset (pushProbeEnv q2) 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem F (randSFESimOfDolevStrongBitOT 2 1 w w w C2)
        Cset (pushProbeEnv q2) 0) z f).eval
    (adv1 Finset.univ 4 = 1 ∧ adv1 {1} 6 = 1 ∧ adv1 {1} 7 = 0) ∧
      (adv2 Finset.univ 4 = 1 ∧ adv2 {1} 6 = 1 ∧ adv2 {1} 7 = 0) := by
  intro w C2 F q1 q2 adv1 adv2
  obtain ⟨_, _, hu1⟩ :=
    eval_run_ucTypedPushSystem_randSFEOfDolevStrong_univ_probe_threshold 2 1 w w w C2 q1 0 z
  obtain ⟨_, _, ha1⟩ := eval_run_ucTypedPushSystem_randSFEOfDolevStrong_abort_threshold 1 w w w C2
    (Cset := {1}) (by decide) (by decide) 0 z
  obtain ⟨_, _, hu2⟩ :=
    eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_univ_probe_threshold 2 1 w w w C2 q2 0 z
  obtain ⟨_, _, ha2⟩ :=
    eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_abort_threshold 1 w w w C2
      (Cset := {1}) (by decide) (by decide) 0 z
  dsimp only [adv1, adv2, F, q1, q2]
  rw [hu1 4 4 (by decide), ha1 6 6 (by decide), ha1 7 7 (by decide),
    hu2 4 4 (by decide), ha2 6 6 (by decide), ha2 7 7 (by decide)]
  exact ⟨⟨ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩,
    ⟨ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩⟩

end Cslib.Crypto.Protocols.UC
