/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetupBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PartyOnly
import CslibFrontier.Tactic.SuppCases

/-!
# Typed-Push (`UC.TypedPush`) Lift of `GlobalRO` and `ExecCut`

Original library infrastructure (no cited theorem, no hardness assumption) lifting `gRO`,
`gROReaderProto`, `flipROProto`, `indepROFunc`, `localROProto`, and `localUncachedROProto` from
`UCGlobalSetup.{GlobalRO,GlobalROConcrete,ExecCut}` into `ucTypedPushSystem`/`ucGTypedPushSystem`.
Quantifies strictly over embedded pull-model wrappers, not arbitrary native push components;
the uncached-RO and `gRO` separations (`advantage_localRO_uncachedRO_typedPush_eq`,
`not_close_execCut_localRO_uncachedRO_typedPush`, `gRO_typedPush_reader_indepRO_advantage_eq`,
`not_gRO_typedPush_indistinguishableWithin_reader_indepRO`,
`gRO_typedPush_reader_flipRO_advantage_eq_one`,
`not_gRO_typedPush_indistinguishableWithin_reader_flipRO`) fix `UC.dummyAdversary` /
`UC.gDummyAdversary` on the left and hold for every embedded `S` with no query bound, while
`localRO_typedPush_fuel_sharpness`, `not_localRO_typedPush_indistinguishableWithin_of_fuel_lt`, and
`gRO_typedPush_mismatch_fuel_sharpness` hold for all embedded `A`, `S` with no query bound. No
equivalence with ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.

## Main results

* `gROReaderProto_isExtQueryBounded_iff`, `flipROProto_isExtQueryBounded_iff`: exact `1`-query
  characterizations.
* `localROProto_typedPush_indistinguishableWithin`, `localROProto_typedPush_execCut_pptBudget`,
  `localROProto_typedPush_execCut_runtime`, `localROProto_typedPush_execCut`,
  `isPPT_real_exec_localROProto_typedPush_execCut`,
  `isPPT_ideal_exec_indepROFunc_typedPush_execCut`: plain-UC `localROProto` realization and
  strict-PPT laws.
* `advantage_localRO_uncachedRO_typedPush_eq`, `not_close_execCut_localRO_uncachedRO_typedPush`,
  `gRO_typedPush_reader_indepRO_within_one_eq_zero`, `gRO_typedPush_reader_indepRO_advantage_eq`,
  `not_gRO_typedPush_indistinguishableWithin_reader_indepRO`,
  `gRO_typedPush_reader_flipRO_within_one_eq_zero`, `gRO_typedPush_reader_flipRO_advantage_eq_one`,
  `not_gRO_typedPush_indistinguishableWithin_reader_flipRO`: uncached-RO and `1`-vs-`2` `gRO`
  separations.
* `localRO_typedPush_fuel_sharpness`, `not_localRO_typedPush_indistinguishableWithin_of_fuel_lt`,
  `gRO_typedPush_probe_fuel_sharpness`, `gRO_typedPush_mismatch_fuel_sharpness`: exact
  fuel-timeout sharpness witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

local notation "Bits" => List Bool
local notation "RNQ" => UC.RoutedNetQ 1 Bits Unit
local notation "RNR" => UC.RoutedNetR Bits Unit
local notation "GROSpec" => UC.netSpec Bits Bits
local notation "LAdv1" => UC.ExecAdversary 1 Bits Bits Unit Unit
local notation "LEnv1" => UC.Environment 1 Bits Bits
local notation "GDummy" => UC.gDummyAdversary 1 RNQ RNR GROSpec
local notation "GAdvD" => UC.GlobalExecAdversary 1 Bits Bits Unit Unit RNQ RNR GROSpec
local notation "GEnvD" => UC.GlobalEnvironment 1 Bits Bits RNQ RNR GROSpec

/-! ### Per-activation call budgets -/

section Budgets

private theorem gROReaderProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (UC.gROReaderProto κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun
    | .inl _, _ => (OracleComp.IsCostBounded.bind
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) fun _ => .pure _ 0)
    | .inr _, _ => .pure _ 1⟩

private theorem flipROProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (UC.flipROProto κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun
    | .inl _, _ => (OracleComp.IsCostBounded.bind
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) fun _ => .pure _ 0)
    | .inr _, _ => .pure _ 1⟩

/-- Exact external-query characterization of `UC.gROReaderProto`. -/
theorem gROReaderProto_isExtQueryBounded_iff (κ : ℕ) (C : Finset (Fin 1)) (q : ℕ) :
    (UC.gROReaderProto κ C).IsExtQueryBounded q ↔ 1 ≤ q :=
  ⟨fun h => (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inl (0, [])) ())).1,
    (gROReaderProto_isBounded κ C).isExtQueryBounded.mono⟩

/-- Exact external-query characterization of `UC.flipROProto`. -/
theorem flipROProto_isExtQueryBounded_iff (κ : ℕ) (C : Finset (Fin 1)) (q : ℕ) :
    (UC.flipROProto κ C).IsExtQueryBounded q ↔ 1 ≤ q :=
  ⟨fun h => (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inl (0, [])) ())).1,
    (flipROProto_isBounded κ C).isExtQueryBounded.mono⟩

end Budgets

/-! ### Plain-UC `localROProto` vs. `indepROFunc` lifts -/

section LocalRO

/-- Zero-error embedded typed-push realization of `indepROFunc outLen` by `localROProto outLen`. -/
theorem localROProto_typedPush_indistinguishableWithin (outLen : ℕ → ℕ) {Q R : Type}
    (A : LAdv1 Q R) {Resource : Type*} (Within : ℕ → Resource → UCTest 1 Bits Bits Q R → Prop)
    {fuel₁ fuel₂ : ℕ → Bits → ℕ}
    (hsuff : ∀ κ r test, Within κ r test → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧ ucPullBridgeFuel bZ tA ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (UC.localROProto outLen) A fuel₁)
      (ucTypedPushGame (UC.indepROFunc outLen).toProtocol A fuel₂) Within 0 :=
  ucTypedPushGame_indistinguishableWithin
    (UC.localROProto_indistinguishableWithin_indepROFunc outLen A Within)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, hf₁, _⟩ => ⟨b, a, hZ, hA, hf₁⟩)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, _, hf₂⟩ => ⟨b, a, hZ, hA, hf₂⟩)

/-- Zero-error `PPTEnvBudget` `Profile.execCut` lift of `localROProto_execCut_pptBudget_witness`. -/
theorem localROProto_typedPush_execCut_pptBudget (outLen : ℕ → ℕ) {Q R : Type}
    (control : UC.WordPort Q R) (minCap : ℕ → ℕ) {A : LAdv1 Q R}
    (hA : (UC.localROExecCutSource outLen control).Eligible control A) (κ : ℕ)
    (b : UC.Computational.PPTEnvBudget) (C : Finset (Fin 1)) (Z : LEnv1 Q R)
    (draw : UC.Computational.Sampler)
    (htest : (UC.localROExecCutPPTBudgetSource outLen control minCap).tester κ b A C Z draw)
    {tA : ℕ} {bZ : Bits → ℕ} {fuel₁ fuel₂ : ℕ → Bits → ℕ}
    (hAb : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hf₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hf₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₂ κ z) :
    (UC.indepROExecCutPPTBudgetTarget outLen control minCap).adversary A ∧
      (UC.indepROExecCutPPTBudgetTarget outLen control minCap).tester κ b A C Z draw ∧
      Game.advantage
        (UC.Computational.sampled (fun κ' z =>
          exec (ucTypedPushSystem (UC.localROProto outLen) A C Z κ') z (fuel₁ κ' z)) draw κ)
        (UC.Computational.sampled (fun κ' z =>
          exec (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol A C Z κ') z (fuel₂ κ' z))
          draw κ) = 0 := by
  have hw := UC.localROProto_execCut_pptBudget_witness outLen control minCap hA
  exact ⟨hw.eligible, hw.carry κ b C Z draw htest, le_antisymm
    ((congrArg₂ Game.advantage
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₁ z hz⟩)
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₂ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₂ z hz⟩))
      |>.trans_le (hw.bound κ b C Z draw htest)) zero_le⟩

/-- Zero-error `RuntimeBudget` `Profile.execCut` lift of `localROProto_execCut_runtime_witness`. -/
theorem localROProto_typedPush_execCut_runtime (outLen : ℕ → ℕ) {Q R : Type}
    (control : UC.WordPort Q R) (minCap : ℕ → ℕ) {A : LAdv1 Q R}
    (hA : (UC.localROExecCutSource outLen control).Eligible control A) (κ : ℕ)
    (b : UC.Computational.RuntimeBudget) (C : Finset (Fin 1)) (Z : LEnv1 Q R)
    (draw : UC.Computational.Sampler)
    (htest : (UC.localROExecCutRuntimeSource outLen control minCap).tester κ b A C Z draw)
    {tA : ℕ} {bZ : Bits → ℕ} {fuel₁ fuel₂ : ℕ → Bits → ℕ}
    (hAb : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hf₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hf₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₂ κ z) :
    (UC.indepROExecCutRuntimeTarget outLen control minCap).adversary A ∧
      (UC.indepROExecCutRuntimeTarget outLen control minCap).tester κ b A C Z draw ∧
      Game.advantage
        (UC.Computational.sampled (fun κ' z =>
          exec (ucTypedPushSystem (UC.localROProto outLen) A C Z κ') z (fuel₁ κ' z)) draw κ)
        (UC.Computational.sampled (fun κ' z =>
          exec (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol A C Z κ') z (fuel₂ κ' z))
          draw κ) = 0 := by
  have hw := UC.localROProto_execCut_runtime_witness outLen control minCap hA
  exact ⟨hw.eligible, hw.carry κ b C Z draw htest, le_antisymm
    ((congrArg₂ Game.advantage
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₁ z hz⟩)
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₂ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₂ z hz⟩))
      |>.trans_le (hw.bound κ b C Z draw htest)) zero_le⟩

/-- Asymptotic `Profile.execCut` lift of `localROProto_execCut_witness_indepROFunc`. -/
theorem localROProto_typedPush_execCut (outLen : ℕ → ℕ) {Q R : Type} (control : UC.WordPort Q R)
    {A : LAdv1 Q R} (hA : (UC.localROExecCutSource outLen control).Eligible control A) :
    (UC.indepROExecCutTarget outLen control).Eligible control A ∧
      ∀ C Z, (UC.localROExecCutSource outLen control).Tests UC.localROPartyPort control A C Z →
        (UC.indepROExecCutTarget outLen control).Tests UC.localROPartyPort control A C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → Bits → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₂ κ z) →
            UC.Computational.Close
              (fun κ z => exec (ucTypedPushSystem (UC.localROProto outLen) A C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol A C Z κ)
                z (fuel₂ κ z)) := by
  have hw := UC.localROProto_execCut_witness_indepROFunc outLen control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf₁ hf₂ =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb hAb hAb hf₁ hf₂⟩⟩

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled real `localROProto` typed-push run. -/
theorem isPPT_real_exec_localROProto_typedPush_execCut {outLen : ℕ → ℕ}
    (hout : Turing.MultiTapeTM.ComputableInPolyTime outLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary) {Q R : Type} (control : UC.WordPort Q R) {A : LAdv1 Q R}
    (hA : (UC.localROExecCutSource outLen control).Eligible control A) (C : Finset (Fin 1))
    {Z : LEnv1 Q R}
    (hZ : (UC.localROExecCutSource outLen control).Tests UC.localROPartyPort control A C Z)
    {bZ fuel : ℕ → Bits → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (UC.localROProto outLen) A C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq (UC.isPPT_real_exec_localROProto_execCut hout control hA C hZ) hZb hAb hfuel

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled ideal `indepROFunc` typed-push run. -/
theorem isPPT_ideal_exec_indepROFunc_typedPush_execCut {outLen : ℕ → ℕ}
    (hout : Turing.MultiTapeTM.ComputableInPolyTime outLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary) {Q R : Type} (control : UC.WordPort Q R) {S : LAdv1 Q R}
    (hS : (UC.indepROExecCutTarget outLen control).Eligible control S) (C : Finset (Fin 1))
    {Z : LEnv1 Q R}
    (hZ : (UC.indepROExecCutTarget outLen control).Tests UC.localROPartyPort control S C Z)
    {bZ fuel : ℕ → Bits → ℕ} {tS : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol S C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq (UC.isPPT_ideal_exec_indepROFunc_execCut hout control hS C hZ) hZb hSb hfuel

private theorem roSameKeyEnv_partyOnly (κ : ℕ) (z : Bits) :
    ProbOracleComp.QueriesSatisfy (fun q => q.isLeft) (UC.roSameKeyEnv κ z) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ =>
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _

private theorem roSameKeyEnv_isQueryBounded (κ : ℕ) (z : Bits) :
    OracleComp.IsQueryBounded (UC.roSameKeyEnv κ z) 2 :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)

/-- Exact plain-UC uncached-RO separation at exact minimal fuel `5`, for every (unbounded) `S`. -/
theorem advantage_localRO_uncachedRO_typedPush_eq (outLen : ℕ → ℕ) (S : LAdv1 RNQ RNR)
    (κ : ℕ) (z : Bits) {fuel₁ fuel₂ : ℕ} (hf₁ : 5 ≤ fuel₁) (hf₂ : 5 ≤ fuel₂) :
    Game.advantage
      (exec (ucTypedPushSystem (UC.localROProto outLen) (UC.dummyAdversary 1 _ _) ∅
        UC.roSameKeyEnv κ) z fuel₁).eval
      (exec (ucTypedPushSystem (UC.localUncachedROProto outLen) S ∅
        UC.roSameKeyEnv κ) z fuel₂).eval = 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  have hp := ext_of_total (roSameKeyEnv_isQueryBounded κ z)
  have hpo := roSameKeyEnv_partyOnly κ z
  rw [ucTypedPushSystem, ucTypedPushSystem,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z (UC.dummyAdversary 1 _ _) hpo hp hf₁,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z S hpo hp hf₂]
  exact UC.advantage_localRO_uncachedRO_roSameKeyEnv_eq outLen S κ z

/-- Non-vacuity `Profile.execCut` separation between `localROProto` and `localUncachedROProto`. -/
theorem not_close_execCut_localRO_uncachedRO_typedPush {outLen : ℕ → ℕ}
    (hout : PolynomiallyBounded outLen) (hpos : ∃ᶠ κ in Filter.atTop, 1 ≤ outLen κ)
    (S : LAdv1 RNQ RNR) {fuel₁ fuel₂ : ℕ → Bits → ℕ}
    (hf₁ : ∀ κ, 5 ≤ fuel₁ κ []) (hf₂ : ∀ κ, 5 ≤ fuel₂ κ []) :
    let ctl := UC.WordPort.sum UC.localROPartyPort UC.roUnitNetPort
    (UC.localROExecCutSource outLen ctl).Tests UC.localROPartyPort ctl (UC.dummyAdversary 1 _ _) ∅
        UC.roSameKeyEnv ∧
      ¬ UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (UC.localROProto outLen) (UC.dummyAdversary 1 _ _) ∅
          UC.roSameKeyEnv κ) z (fuel₁ κ z))
        (fun κ z => exec (ucTypedPushSystem (UC.localUncachedROProto outLen) S ∅
          UC.roSameKeyEnv κ) z (fuel₂ κ z)) := by
  intro ctl
  refine ⟨UC.localROExecCutSource_tests_of_cost hout ctl (UC.Adversary.isPPT_dummyAdversary 1 ctl)
    ∅ UC.roSameKeyEnv_isPPT UC.roSameKeyEnv_hasPolyRequestCost, fun hclose => ?_⟩
  have hneg := hclose (fun _ => pure []) (Turing.MultiTapeTM.ComputableInPolyTime.const []).isPPTOn
  obtain ⟨κ₀, hκ₀⟩ := (negligible_iff _).mp hneg 0 (1 / 2 : ℝ≥0) (by norm_num)
  obtain ⟨κ, hκge, hκpos⟩ := Filter.frequently_atTop.mp hpos κ₀
  have hlt := hκ₀ κ hκge
  simp only [pow_zero, one_mul, UC.Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    advantage_localRO_uncachedRO_typedPush_eq outLen S κ [] (hf₁ κ) (hf₂ κ)] at hlt
  have hpow : (2⁻¹ : ℝ≥0) ^ outLen κ ≤ 1 / 2 := by
    simpa only [pow_one, one_div] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num) hκpos
  exact not_lt_of_ge ((eq_tsub_of_add_eq (by norm_num) : (1 / 2 : ℝ≥0) = 1 - 1 / 2).trans_le
    (tsub_le_tsub_left hpow 1)) hlt

end LocalRO

/-! ### Shared `gRO` four-role `1`-vs-`2` separations -/

section GlobalROSep

private theorem roMismatchEnv_noAdv {Q R : Type} (q₀ : Bits) (κ : ℕ) (z : Bits) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun q => q.isLeft) (fun _ => True))
      (UC.roMismatchEnv (AdvQ := Q) (AdvR := R) q₀ κ z) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ =>
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ => .pure _

private theorem roMismatchEnv_cost {Q R : Type} (q₀ : Bits) (κ : ℕ) (z : Bits) (tP : ℕ) :
    OracleComp.IsCostBounded (ucGNoAdvCost tP)
      (UC.roMismatchEnv (AdvQ := Q) (AdvR := R) q₀ κ z) (2 * tP + 4) :=
  ((OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ =>
      .pure _ 0).mono (by
    simp only [ucGNoAdvCost, Sum.elim_inr, Sum.elim_inl]
    omega)

/-- Query minimality (`q = 1`): `gROReaderProto` (`≥ 7`) vs. `indepROFunc` (`≥ 5`). -/
theorem gRO_typedPush_reader_indepRO_within_one_eq_zero (outLen : ℕ → ℕ) (C : Finset (Fin 1))
    (Z : GEnvD) (κ : ℕ) (z : Bits) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1)
    {fuel₁ fuel₂ : ℕ} (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 0 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto GDummy C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol
        GDummy C Z κ) z fuel₂).eval = 0 := by
  have hD := gDummyAdversary_isExtQueryBounded 1 RNQ RNR GROSpec κ C
  rw [eval_exec_ucGTypedPushSystem (UC.gRO outLen) _ _ C Z κ z hZ hD
        (gROReaderProto_isBounded κ C).isExtQueryBounded hf₁,
      eval_exec_ucGTypedPushSystem (UC.gRO outLen) _ _ C Z κ z hZ hD
        (toGlobalProtocol_isExtQueryBounded_zero (UC.indepROFunc outLen) κ C) hf₂]
  exact UC.gRO_advantage_reader_indepRO_within_one_eq_zero outLen C Z κ z hZ

/-- Exact `2`-query non-programmability separation at minimal fuels `7` and `5`. -/
theorem gRO_typedPush_reader_indepRO_advantage_eq (outLen : ℕ → ℕ) (q₀ : Bits) (S : GAdvD)
    (κ : ℕ) (z : Bits) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 5 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto GDummy ∅
        (UC.roMismatchEnv q₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol S ∅
        (UC.roMismatchEnv q₀) κ) z fuel₂).eval = 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (UC.gRO outLen) _ _ ∅ _ κ z
        (roMismatchEnv_noAdv q₀ κ z) (roMismatchEnv_cost q₀ κ z 1)
        (gROReaderProto_isBounded κ ∅).isExtQueryBounded hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (UC.gRO outLen) _ _ ∅ _ κ z
        (roMismatchEnv_noAdv q₀ κ z) (roMismatchEnv_cost q₀ κ z 0)
        (toGlobalProtocol_isExtQueryBounded_zero (UC.indepROFunc outLen) κ ∅) hf₂]
  exact UC.gRO_advantage_reader_indepRO_eq outLen q₀ S κ z

/-- Refutes `ucGTypedPushGame` indistinguishability of `gROReaderProto` vs. `indepROFunc`. -/
theorem not_gRO_typedPush_indistinguishableWithin_reader_indepRO {Resource : Type*}
    {Within : ℕ → Resource → UC.GlobalTest 1 Bits Bits RNQ RNR GROSpec → Prop}
    (outLen : ℕ → ℕ) (q₀ : Bits) (S : GAdvD) {fuel₁ fuel₂ : ℕ → Bits → ℕ}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (z : Bits)
    (hW : Within κ r ⟨∅, UC.roMismatchEnv q₀, z⟩) (hf₁ : 7 ≤ fuel₁ κ z) (hf₂ : 5 ≤ fuel₂ κ z)
    (hε : ε κ r < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ Game.IndistinguishableWithin
      (ucGTypedPushGame (UC.gRO outLen) UC.gROReaderProto GDummy fuel₁)
      (ucGTypedPushGame (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol S fuel₂)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, UC.roMismatchEnv q₀, z⟩ hW ?_
  simpa only [ucGTypedPushGame, typedPushGame,
    gRO_typedPush_reader_indepRO_advantage_eq outLen q₀ S κ z hf₁ hf₂] using hε

/-- Query minimality (`q = 1`): `gROReaderProto` vs. `flipROProto` at `fuel₁, fuel₂ ≥ 7`. -/
theorem gRO_typedPush_reader_flipRO_within_one_eq_zero (outLen : ℕ → ℕ) (C : Finset (Fin 1))
    (Z : GEnvD) (κ : ℕ) (z : Bits) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1)
    {fuel₁ fuel₂ : ℕ} (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 1 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto GDummy C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.flipROProto GDummy C Z κ) z fuel₂).eval = 0 := by
  have hD := gDummyAdversary_isExtQueryBounded 1 RNQ RNR GROSpec κ C
  rw [eval_exec_ucGTypedPushSystem (UC.gRO outLen) _ _ C Z κ z hZ hD
        (gROReaderProto_isBounded κ C).isExtQueryBounded hf₁,
      eval_exec_ucGTypedPushSystem (UC.gRO outLen) _ _ C Z κ z hZ hD
        (flipROProto_isBounded κ C).isExtQueryBounded hf₂]
  exact UC.gRO_advantage_reader_flipRO_within_one_eq_zero outLen C Z κ z hZ

/-- Exact-`1` four-role deviating-protocol separation at minimal fuel `7` (`1 ≤ outLen κ`). -/
theorem gRO_typedPush_reader_flipRO_advantage_eq_one {outLen : ℕ → ℕ} {κ : ℕ}
    (hlen : 1 ≤ outLen κ) (q₀ : Bits) (S : GAdvD) (z : Bits) {fuel₁ fuel₂ : ℕ}
    (hf₁ : 7 ≤ fuel₁) (hf₂ : 7 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto GDummy ∅
        (UC.roMismatchEnv q₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (UC.gRO outLen) UC.flipROProto S ∅
        (UC.roMismatchEnv q₀) κ) z fuel₂).eval = 1 := by
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (UC.gRO outLen) _ _ ∅ _ κ z
        (roMismatchEnv_noAdv q₀ κ z) (roMismatchEnv_cost q₀ κ z 1)
        (gROReaderProto_isBounded κ ∅).isExtQueryBounded hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (UC.gRO outLen) _ _ ∅ _ κ z
        (roMismatchEnv_noAdv q₀ κ z) (roMismatchEnv_cost q₀ κ z 1)
        (flipROProto_isBounded κ ∅).isExtQueryBounded hf₂]
  exact UC.gRO_advantage_reader_flipRO_eq_one hlen q₀ S z

/-- Refutes `ucGTypedPushGame` indistinguishability of `gROReaderProto` vs. `flipROProto`. -/
theorem not_gRO_typedPush_indistinguishableWithin_reader_flipRO {Resource : Type*}
    {Within : ℕ → Resource → UC.GlobalTest 1 Bits Bits RNQ RNR GROSpec → Prop}
    {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ) (q₀ : Bits) (S : GAdvD)
    {fuel₁ fuel₂ : ℕ → Bits → ℕ} {ε : ℕ → Resource → ℝ≥0} (r : Resource) (z : Bits)
    (hW : Within κ r ⟨∅, UC.roMismatchEnv q₀, z⟩) (hf₁ : 7 ≤ fuel₁ κ z) (hf₂ : 7 ≤ fuel₂ κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucGTypedPushGame (UC.gRO outLen) UC.gROReaderProto GDummy fuel₁)
      (ucGTypedPushGame (UC.gRO outLen) UC.flipROProto S fuel₂) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, UC.roMismatchEnv q₀, z⟩ hW ?_
  simpa only [ucGTypedPushGame, typedPushGame,
    gRO_typedPush_reader_flipRO_advantage_eq_one hlen q₀ S z hf₁ hf₂] using hε

end GlobalROSep

/-! ### Exact fuel-timeout sharpness witnesses -/

section Sharpness

private theorem eval_run_indepRO_roSameKey_pure_true (outLen : ℕ → ℕ) (A : LAdv1 RNQ RNR)
    (κ : ℕ) (z : Bits) :
    (run (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol A ∅ UC.roSameKeyEnv κ) z 5).eval =
      PMF.pure (some true) := by
  let S := ucTypedPushSystem (UC.indepROFunc outLen).toProtocol A ∅ UC.roSameKeyEnv κ
  refine eval_run_ucTypedPushSystem_eq_pure_of_init (π := (UC.indepROFunc outLen).toProtocol)
    (A := A) (C := ∅) (Z := UC.roSameKeyEnv) (κ := κ) fun _ _ sP hsP => ?_
  rw [ProbComp.eval_map, runFrom_succ_env_of_pure S 4 rfl rfl rfl]
  dsimp only [UC.IdealFunctionality.toProtocol, UC.indepROFunc] at hsP
  supp_cases hsP
  refine eval_runFrom_node_support_pure S 3 rfl rfl (Finset.notMem_empty _) fun _ hx => ?_
  simp only [S, ucTypedPushSystem, execSystem, ucProtoComp, UC.corruptRouter, Finset.notMem_empty,
    ↓reduceIte, UC.IdealFunctionality.toProtocol, UC.indepROFunc, StateT.run, memoize_nil,
    bind_assoc, pure_bind, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_pure] at hx
  supp_cases hx with ⟨v, _, rfl⟩
  rw [runFrom_succ_env_of_pure S 2 (d := .deliver ⟨.partyReply, some v⟩) rfl rfl rfl,
    runFrom_succ_node_of_pure S 1 (i := .proto) rfl rfl (Finset.notMem_empty _)
      (out := .emit .partyReply (some v)) (s' := (κ, [([], v)]))
      (by simp [S, ucTypedPushSystem, execSystem, ucProtoComp, UC.corruptRouter,
        UC.IdealFunctionality.toProtocol, UC.indepROFunc, StateT.run, memoize_of_some _ _ _ v
          (by simp [List.lookup] : ([( ([] : Bits), v)].lookup []) = some v)]),
    runFrom_succ_env_of_pure S 0 (d := .deliver ⟨.partyReply, some v⟩) rfl rfl
      (out := .decide true) (e' := none) (by simp [S, ucTypedPushSystem, execSystem, ucEnvComp,
        SystemState.updateNode, ucEnvAction]),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- **Exact plain-UC fuel sharpness (`5` vs. `4`)** on `roSameKeyEnv`. -/
theorem localRO_typedPush_fuel_sharpness (outLen : ℕ → ℕ) (A S : LAdv1 RNQ RNR)
    (κ : ℕ) (z : Bits) {fuel₁ fuel₂ : ℕ} (hf₁ : fuel₁ < 5) (hf₂ : 5 ≤ fuel₂) :
    let SR := ucTypedPushSystem (UC.localROProto outLen) A ∅ UC.roSameKeyEnv κ
    let SI := ucTypedPushSystem (UC.indepROFunc outLen).toProtocol S ∅ UC.roSameKeyEnv κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z 5).eval none = 0 ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  dsimp only
  have hR : (run (ucTypedPushSystem (UC.localROProto outLen) A ∅ UC.roSameKeyEnv κ) z fuel₁).eval =
      PMF.pure none :=
    eval_run_execSystem_party_party_eq_none _ _ ∅ κ rfl hf₁
  have h5R : (run (ucTypedPushSystem (UC.localROProto outLen) A ∅ UC.roSameKeyEnv κ) z 5).eval
      none = 0 := by
    rw [ucTypedPushSystem, eval_run_execSystem_of_partyOnly _ _ ∅ _ κ z A (fuel := 5)
      (roSameKeyEnv_partyOnly κ z) (ext_of_total (roSameKeyEnv_isQueryBounded κ z)) le_rfl,
      PMF.map_apply]
    simp
  have hI5 := eval_run_indepRO_roSameKey_pure_true outLen S κ z
  have hI : (run (ucTypedPushSystem (UC.indepROFunc outLen).toProtocol S ∅ UC.roSameKeyEnv κ)
      z fuel₂).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero _ z (by simp [hI5]) hf₂).trans hI5
  exact ⟨by simp [hR], h5R,
    by simpa [typedPushGame] using advantage_typedPushGame_of_eval_run_eq_pure hR hI⟩

/-- Refutes `ucTypedPushGame` `ucWithinCalls` below `1` when `fuel₁ κ z < 5 ≤ fuel₂ κ z`. -/
theorem not_localRO_typedPush_indistinguishableWithin_of_fuel_lt (outLen : ℕ → ℕ)
    (A S : LAdv1 RNQ RNR) {fuel₁ fuel₂ : ℕ → Bits → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} {z : Bits}
    (hf₁ : fuel₁ κ z < 5) (hf₂ : 5 ≤ fuel₂ κ z) (hε : ε κ 2 < 1) :
    ¬ Game.IndistinguishableWithin (ucTypedPushGame (UC.localROProto outLen) A fuel₁)
      (ucTypedPushGame (UC.indepROFunc outLen).toProtocol S fuel₂) ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ 2 ⟨∅, UC.roSameKeyEnv, z⟩
    (roSameKeyEnv_isQueryBounded κ z) ?_
  obtain ⟨_, _, hsep⟩ := localRO_typedPush_fuel_sharpness outLen A S κ z hf₁ hf₂
  simpa only [ucTypedPushGame, typedPushGame, hsep] using hε

/-- **Exact `(1, 1, 1)` vs. `(1, 1, 0)` probe fuel sharpness (`7` vs. `6` and `5` vs. `4`).** -/
theorem gRO_typedPush_probe_fuel_sharpness (outLen : ℕ → ℕ) (q₀ : Bits) (κ : ℕ) (z : Bits)
    {fuel₁ fuel₂ : ℕ} (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 1)
    (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 0) :
    let SR := ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto GDummy {0}
      (gAdvPartyProbeEnv 0 q₀) κ
    let SI := ucGTypedPushSystem (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol GDummy
      {0} (gAdvPartyProbeEnv 0 q₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 1)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 0)).eval none = 0 ∧
      Game.advantage (exec SR z 6).eval (exec SI z 6).eval = 1 ∧
      Game.advantage (exec SR z 7).eval (exec SI z 4).eval = 1 := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    probe_fuel_sharpness_of_minExtQueries (UC.gRO outLen) UC.gROReaderProto
      (UC.indepROFunc outLen).toGlobalProtocol q₀ κ z 1 0 Nat.zero_lt_one
      (gROReaderProto_isBounded κ {0}).isExtQueryBounded
      (toGlobalProtocol_isExtQueryBounded_zero (UC.indepROFunc outLen) κ {0})
      (fun _ _ _ => trivial) (fun _ _ => by simp [HasMinExtQueries]) hf₁ hf₂

/-- **Exact `roMismatchEnv` fuel sharpness (`7` vs. `6` and `5` vs. `4`)** for every `A`, `S`. -/
theorem gRO_typedPush_mismatch_fuel_sharpness (outLen : ℕ → ℕ) (q₀ : Bits) (A S : GAdvD)
    (κ : ℕ) (z : Bits) {fuel₁ fuel₂ : ℕ} (hf₁ : fuel₁ < 7) (hf₂ : fuel₂ < 5) :
    let SR := ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto A ∅ (UC.roMismatchEnv q₀) κ
    let SI := ucGTypedPushSystem (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol S ∅
      (UC.roMismatchEnv q₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z 7).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z 5).eval none = 0 := by
  dsimp only
  let SR := ucGTypedPushSystem (UC.gRO outLen) UC.gROReaderProto A ∅ (UC.roMismatchEnv q₀) κ
  let SI := ucGTypedPushSystem (UC.gRO outLen) (UC.indepROFunc outLen).toGlobalProtocol S ∅
    (UC.roMismatchEnv q₀) κ
  have hR6 : (run SR z 6).eval = PMF.pure none := by
    refine eval_run_ucGTypedPush_of_start _ _ _ ∅ _ κ 5 z rfl fun _ _ _ _ _ _ => ?_
    rw [runFrom_succ_node_of_pure SR 4 (i := .proto) rfl rfl (Finset.notMem_empty _) rfl]
    refine eval_runFrom_node_support_pure SR 3 rfl rfl (Finset.notMem_empty _) fun _ hx => ?_
    simp only [SR, ucGTypedPushSystem, gExecSystem, ucGSetupComp, bind_pure_comp,
      ProbComp.eval_map] at hx
    supp_cases hx with ⟨⟨v, _⟩, _, rfl⟩
    rw [runFrom_succ_node_of_pure SR 2 (i := .proto) rfl rfl (Finset.notMem_empty _)
        (out := .emit .partyReply (some v)) (by
          dsimp only [SR, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
            Function.update]
          simp only [reduceCtorEq, ↓reduceDIte]
          rfl),
      runFrom_succ_env_of_pure SR 1 (d := .deliver ⟨.partyReply, some v⟩) rfl rfl
        (out := .emit .globalQuery q₀) rfl]
    exact eval_runFrom_node_one_none SR _ rfl rfl
  have hI4 : (run SI z 4).eval = PMF.pure none := by
    refine eval_run_ucGTypedPush_of_start _ _ _ ∅ _ κ 3 z rfl fun _ _ _ _ _ _ =>
      eval_runFrom_node_support_pure SI 2 rfl rfl (Finset.notMem_empty _) fun _ hx => ?_
    simp only [SI, ucGTypedPushSystem, gExecSystem, ucGProtoComp, UC.routeCorrupt,
      Finset.notMem_empty, ↓reduceIte, UC.IdealFunctionality.toGlobalProtocol, UC.indepROFunc,
      StateT.run, ProbComp.eval_map] at hx
    supp_cases hx with ⟨cs, hcs, rfl⟩
    cases cs with
    | done _ =>
      rw [runFrom_succ_env_of_pure SI 1 rfl rfl rfl]
      exact eval_runFrom_node_one_none SI _ rfl rfl
    | wait _ _ =>
      have := (UC.mem_support_advance_wait_isCostBounded
        (ProbOracleComp.IsQueryBounded.sample _) hcs).1
      simp at this
  exact ⟨by rw [eval_run_eq_pure_none_of_le SR z (Nat.le_of_lt_succ hf₁) hR6, PMF.pure_apply_self],
    by
      rw [eval_run_ucGTypedPushSystem_of_noAdv _ _ _ ∅ _ κ z (roMismatchEnv_noAdv q₀ κ z)
        (roMismatchEnv_cost q₀ κ z 1) (gROReaderProto_isBounded κ ∅).isExtQueryBounded le_rfl,
        PMF.map_apply]
      simp,
    by rw [eval_run_eq_pure_none_of_le SI z (Nat.le_of_lt_succ hf₂) hI4, PMF.pure_apply_self],
    by
      rw [eval_run_ucGTypedPushSystem_of_noAdv _ _ _ ∅ _ κ z (roMismatchEnv_noAdv q₀ κ z)
        (roMismatchEnv_cost q₀ κ z 0)
        (toGlobalProtocol_isExtQueryBounded_zero (UC.indepROFunc outLen) κ ∅) le_rfl,
        PMF.map_apply]
      simp⟩

end Sharpness

/-! ### Closed non-vacuity witnesses -/

-- Witness: closed `localROProto` vs. `indepROFunc` zero-error and strict-PPT witness at `id`.
private example :
    let D := UC.dummyAdversary 1 RNQ RNR
    let R κ z := exec (ucTypedPushSystem (UC.localROProto id) D ∅ UC.roSameKeyEnv κ) z 9
    let I κ z := exec (ucTypedPushSystem (UC.indepROFunc id).toProtocol D ∅ UC.roSameKeyEnv κ) z 9
    UC.Computational.Close R I ∧
      IsPPT Turing.MultiTapeTM.encBool R ∧ IsPPT Turing.MultiTapeTM.encBool I := by
  let ctl := UC.WordPort.sum UC.localROPartyPort UC.roUnitNetPort
  have hA : (UC.localROExecCutSource id ctl).Eligible ctl (UC.dummyAdversary 1 _ _) :=
    ⟨UC.Adversary.isPPT_dummyAdversary 1 ctl, trivial⟩
  have hT := UC.localROExecCutSource_tests_of_cost
    Turing.MultiTapeTM.ComputableInPolyTime.id'.polynomiallyBounded ctl hA.1 ∅
    UC.roSameKeyEnv_isPPT UC.roSameKeyEnv_hasPolyRequestCost
  have hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (UC.roSameKeyEnv κ z) 2 := fun κ z =>
    ext_of_total (roSameKeyEnv_isQueryBounded κ z)
  have hAb := fun _ : ℕ => Machine.isExtQueryBounded_id (UC.netSpec RNQ RNR)
  have he := localROProto_typedPush_execCut id ctl hA
  exact ⟨(he.2 ∅ _ hT).2 hZb hAb (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_localROProto_typedPush_execCut .id' ctl hA ∅ hT hZb hAb (fun _ _ => by decide),
    isPPT_ideal_exec_indepROFunc_typedPush_execCut .id' ctl he.1 ∅ (he.2 ∅ _ hT).1 hZb hAb
      (fun _ _ => by decide)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
