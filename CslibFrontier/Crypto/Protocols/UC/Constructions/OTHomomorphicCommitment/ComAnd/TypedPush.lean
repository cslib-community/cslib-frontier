/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.TypedPush.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Embedded `UC.TypedPush` Lift of Word-State Committed-AND

Original library infrastructure (no cited theorem, no computational hardness assumption) lifting
the two-party, single-session, static-corruption word-state committed-AND protocol
`comAndWordProtocol cap` and its execution-capped realization of `(fHComAndWord cap).toProtocol`
(`ComAnd.WordRealize`, `ComAnd.WordExecCut`) into the statically typed three-role pull-bridge
embedding `ucTypedPushSystem` (`UC.TypedPush.{PullBridge,PullBridgeConcrete,Concrete}`).
Per-activation budgets, reachable-run sampling budgets, ideal zero-timeout completion, and
`comAndWordHonestEnv` live in `ComAnd.TypedPush.Budgets`.

## Main results

* `comAndWord_typedPush_indistinguishableWithin`,
  `comAndWord_typedPush_dummy_indistinguishableWithin`,
  `comAndWord_typedPush_execCut_runtime`: concrete `Game.IndistinguishableWithin` and
  `Computational.RuntimeBudget` lifts with statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`.
* `comAndWord_typedPush_dummy_close`, `comAndWord_typedPush_admissible_close`,
  `comAndWord_typedPush_dummy_execCut`, `comAndWord_typedPush_admissible_execCut`,
  `comAndWord_typedPush_fHComAnd_execCut`,
  `isPPT_real_exec_comAndWord_typedPush_of_cost`,
  `isPPT_ideal_exec_comAndWord_typedPush_of_cost`,
  `isPPT_ideal_exec_comAndSimWord_typedPush_execCut`: asymptotic, `Profile.execCut`, and
  steadiness-free closed strict-PPT (`IsPPT encBool`) output-law lifts.
* `eval_run_comAndWordHonestEnv_typedPush`: honest-run completeness in `ucTypedPushSystem`
  (`5 * κ + 12` queries, real `PMF.pure (some true)` and ideal success probability at least
  `1 - (cap κ : ℝ≥0) * 2⁻¹ ^ κ`).
* `comAndWord_typedPush_real_fuel_sharpness`, `comAndWord_typedPush_ideal_fuel_sharpness`,
  `not_comAndWord_typedPush_indistinguishableWithin_of_fuel_lt`: exact one-query fuel-timeout
  sharpness for every `C : Finset (Fin 2)` (reusing `pushProbeEnv`).

## Scope and model boundary

Wrapper-only: quantifies strictly over embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`,
`ucEnvComp`) in `ucTypedPushSystem`, not arbitrary native `PushComponent` or `EnvComponent`
participants; no equivalence with interactive Turing machine UC [Canetti2020] is claimed. Inherits
the two-party, single-session, static-corruption (`C : Finset (Fin 2)`), ideal `fHCom2Word
(extCap cap)` hybrid model, authenticated proof-announcement check (`authOk`) in `sendChallenge`,
and unauthenticated `deliverChallenge` from `ComAnd.WordRealize` and `ComAnd.WordExecCut`.
Admissible lifts retain `SteadyAdversaryAdmissible`; `comAndWordExecCutSource` adds a uniform
polynomial-time unary `WordInterface.requestCost` bound on `Z`; concrete `IndistinguishableWithin`,
zero-timeout, and closed `IsPPT` lifts drop `SteadyAdversaryAdmissible` and take explicit
`ProbOracleComp.IsQueryBounded` / `Machine.IsExtQueryBounded` and `ucPullBridgeFuel` bounds
(real-only `IsPPT` uses only real fuel).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComAndWordInternal
open scoped NNReal

/-! ### Concrete statistical and `RuntimeBudget`-indexed lifts -/

/-- Concrete embedded `ucTypedPushGame` realization of `(fHComAndWord cap).toProtocol` by
`comAndWordProtocol cap` with error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`, for arbitrary `cap`,
`{Resource : Type*}`, `Within`, and `A` (no `SteadyAdversaryAdmissible` or coin bounds). -/
theorem comAndWord_typedPush_indistinguishableWithin (cap : ℕ → ℕ)
    {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R)
    {Within : ℕ → Resource → UCTest 2 HComAndInput HComAndOutput Q R → Prop}
    {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * comAndSimWordExtQueries test.corrupted) ≤
        fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (comAndWordProtocol cap) A fuel₁)
      (ucTypedPushGame (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) fuel₂)
      Within (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ test _ => advantage_comAndWordProtocol_compSim_le cap A test.corrupted test.env κ
      test.aux)
    (fun κ r test hw => ⟨bZ κ r, tA κ, hZ κ r test hw, hA κ r test hw, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, tA κ * comAndSimWordExtQueries test.corrupted, hZ κ r test hw,
      isExtQueryBounded_compSim_comAndSimWord cap (hA κ r test hw), hfuel₂ κ r test hw⟩)

/-- Dummy-adversary concrete embedded `ucTypedPushGame` realization of
`(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` with error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`,
real fuel `ucPullBridgeFuel (bZ κ r) 1`, and ideal fuel
`ucPullBridgeFuel (bZ κ r) (comAndSimWordExtQueries test.corrupted)`. -/
theorem comAndWord_typedPush_dummy_indistinguishableWithin (cap : ℕ → ℕ)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (comAndSimWordExtQueries test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (comAndWordProtocol cap) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fHComAndWord cap).toProtocol (comAndSimWord cap) fuel₂)
      Within (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ test _ => by
      have h := advantage_comAndWordProtocol_compSim_le cap (dummyAdversary 2 _ _) test.corrupted
        test.env κ test.aux
      dsimp only [advantage, ucGame] at h ⊢
      rwa [exec_compSim, absorbAdversary_dummy] at h)
    (fun κ r test hw => ⟨bZ κ r, 1, hZ κ r test hw, Machine.isExtQueryBounded_id _,
      hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, comAndSimWordExtQueries test.corrupted, hZ κ r test hw,
      comAndSimWord_isExtQueryBounded cap κ test.corrupted, hfuel₂ κ r test hw⟩)

/-- Concrete `Computational.RuntimeBudget` lift of `comAndWord_execCut_concreteWitness` (no
`PolynomiallyBounded cap`; retains `SteadyAdversaryAdmissible` and unary-polytime
`WordInterface.requestCost` from `comAndWordExecCutSource`), requiring query and fuel bounds only
on `(draw κ).eval.support`. -/
theorem comAndWord_typedPush_execCut_runtime {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndWordExecCutSource control).Eligible control A)
    (κ : ℕ) (b : Computational.RuntimeBudget) (C : Finset (Fin 2))
    (Z : Environment 2 HComAndInput HComAndOutput Q R) (draw : Computational.Sampler)
    (htest : (comAndWordExecCutRuntimeSource control).tester κ b A C Z draw)
    {tA : ℕ} {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hAb : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * comAndSimWordExtQueries C) ≤ fuel₂ κ z) :
    (comAndWordExecCutRuntimeTarget cap control).adversary (compSim (comAndSimWord cap) A) ∧
      (comAndWordExecCutRuntimeTarget cap control).tester κ b
        (compSim (comAndSimWord cap) A) C Z draw ∧
      Game.advantage
        (Computational.sampled (fun κ' z => exec (ucTypedPushSystem
          (comAndWordProtocol cap) A C Z κ') z (fuel₁ κ' z)) draw κ)
        (Computational.sampled (fun κ' z => exec (ucTypedPushSystem
          (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ') z
            (fuel₂ κ' z)) draw κ) ≤
        (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hw := comAndWord_execCut_concreteWitness hcap control hA
  refine ⟨hw.eligible, hw.carry κ b C Z draw htest, ?_⟩
  have hbd := hw.bound κ b C Z draw htest
  dsimp only [Computational.sampled] at hbd ⊢
  rwa [PMF.bind_congr_on_support _ _ _ fun z hz => eval_exec_ucTypedPushSystem
      (comAndWordProtocol cap) A C Z κ z (hZb z hz) hAb (hfuel₁ z hz),
    PMF.bind_congr_on_support _ _ _ fun z hz => eval_exec_ucTypedPushSystem
      (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ z (hZb z hz)
      (isExtQueryBounded_compSim_comAndSimWord cap hAb) (hfuel₂ z hz)]

/-! ### Asymptotic, `Profile.execCut`, and closed strict-PPT output-law lifts -/

section Asymptotic

variable {cap : ℕ → ℕ} {Q R : Type}
  {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
  {C : Finset (Fin 2)} {Z : Environment 2 HComAndInput HComAndOutput Q R}
  {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}

private theorem typedPush_close_two_fuel
    {F : Protocol 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)}
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R}
    (hclose : Computational.Close (UC.exec (comAndWordProtocol cap) A C Z) (UC.exec F S C Z))
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hAb κ) (hfuel₁ κ z)).trans <|
    hclose.trans <| Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hSb κ) (hfuel₂ κ z)).symm

section AsymptoticLifts

variable (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
include hcap hcapPoly

/-- Asymptotic strict-PPT dummy-adversary lift of `comAndWordDummyWitness` (no
`SteadyAdversaryAdmissible` or `WordInterface.requestCost` premise; wrappers only). -/
theorem comAndWord_typedPush_dummy_close (C : Finset (Fin 2))
    {ZD : Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    (hZ : ZD.IsPPT hcomAndPartyPort comAndRealNetPort)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (comAndSimWordExtQueries C) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _) C ZD κ)
        z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C ZD κ)
        z (fuel₂ κ z)) :=
  typedPush_close_two_fuel
    ((comAndWordDummyWitness hcap hcapPoly).close C ZD ⟨hZ, trivial⟩)
    hZb (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => comAndSimWord_isExtQueryBounded cap κ C) hfuel₁ hfuel₂

/-- Asymptotic strict-PPT admissible-adversary lift of `comAndWordWitness` (`comAndSource`:
`SteadyAdversaryAdmissible`, uncapped target). -/
theorem comAndWord_typedPush_admissible_close (control : WordPort Q R)
    (hA : (comAndSource control).Eligible control A) (C : Finset (Fin 2))
    (hZ : (comAndSource control).Tests hcomAndPartyPort control A C Z)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * comAndSimWordExtQueries C) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem (fHComAndWord cap).toProtocol
        (compSim (comAndSimWord cap) A) C Z κ) z (fuel₂ κ z)) :=
  typedPush_close_two_fuel ((comAndWordWitness hcap hcapPoly control hA).close C Z hZ)
    hZb hAb (fun κ => isExtQueryBounded_compSim_comAndSimWord cap (hAb κ)) hfuel₁ hfuel₂

/-- `Profile.execCut`-hardened dummy-adversary lift into `ucTypedPushSystem`, carrying
`comAndWordExecCutSource` tests to `comAndWordExecCutTarget` with separate tight fuel schedules
(no `SteadyAdversaryAdmissible`). -/
theorem comAndWord_typedPush_dummy_execCut :
    (comAndWordExecCutTarget cap comAndRealNetPort).Eligible comAndRealNetPort
        (comAndSimWord cap) ∧
      ∀ C Z, (comAndWordExecCutSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
          (dummyAdversary 2 _ _) C Z →
        (comAndWordExecCutTarget cap comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
            (comAndSimWord cap) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (comAndSimWordExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap)
                (dummyAdversary 2 _ _) C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fHComAndWord cap).toProtocol
                (comAndSimWord cap) C Z κ) z (fuel₂ κ z)) := by
  have hw := comAndWord_execCut_dummy_witness hcap hcapPoly
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hf1 hf2 =>
    typedPush_close_two_fuel (hw.close C Z hZ) hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => comAndSimWord_isExtQueryBounded cap κ C) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened admissible-adversary lift into `ucTypedPushSystem`, carrying
`comAndWordExecCutSource` tests to `comAndWordExecCutTarget` with tight fuels. -/
theorem comAndWord_typedPush_admissible_execCut (control : WordPort Q R)
    (hA : (comAndWordExecCutSource control).Eligible control A) :
    (comAndWordExecCutTarget cap control).Eligible control (compSim (comAndSimWord cap) A) ∧
      ∀ C Z, (comAndWordExecCutSource control).Tests hcomAndPartyPort control A C Z →
        (comAndWordExecCutTarget cap control).Tests hcomAndPartyPort control
            (compSim (comAndSimWord cap) A) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * comAndSimWordExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ)
                z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fHComAndWord cap).toProtocol
                (compSim (comAndSimWord cap) A) C Z κ) z (fuel₂ κ z)) := by
  have hw := comAndWord_execCut_admissible_witness hcap hcapPoly control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf1 hf2 =>
    typedPush_close_two_fuel (hw.close C Z hZ) hZb hAb
      (fun κ => isExtQueryBounded_compSim_comAndSimWord cap (hAb κ)) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened admissible lift targeting the abstract `(fHComAnd cap).toProtocol`
in `ucTypedPushSystem` (transferring `comAndWord_typedPush_admissible_execCut` along
`eval_exec_fHComAndWord_eq`). -/
theorem comAndWord_typedPush_fHComAnd_execCut (control : WordPort Q R)
    (hA : (comAndWordExecCutSource control).Eligible control A) :
    let target := Computational.Profile.execCut hcomAndPartyPort hcomAndBackPort control
      (fHComAnd cap).toProtocol
    target.Eligible control (compSim (comAndSimWord cap) A) ∧
      ∀ C Z, (comAndWordExecCutSource control).Tests hcomAndPartyPort control A C Z →
        target.Tests hcomAndPartyPort control (compSim (comAndSimWord cap) A) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * comAndSimWordExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ)
                z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fHComAnd cap).toProtocol
                (compSim (comAndSimWord cap) A) C Z κ) z (fuel₂ κ z)) := by
  have hw := comAndWord_execCut_admissible_witness hcap hcapPoly control hA
  refine ⟨hw.eligible, fun C Z hZ => ?_⟩
  obtain ⟨_, hcarry2, _⟩ := hw.carry C Z hZ
  refine ⟨⟨hZ.1, hcarry2,
    protocolCap_fHComAnd_of_cost cap C Z
      (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndIdealNetPort control
        ((steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded.compSim
          hA.2.requestCostBounded) C Z hZ.2)⟩,
    fun hZb hAb hf1 hf2 => typedPush_close_two_fuel
      ((hw.close C Z hZ).trans
        (Computational.Close.of_eval_eq (eval_exec_fHComAndWord_eq cap _ C Z)))
      hZb hAb (fun κ => isExtQueryBounded_compSim_comAndSimWord cap (hAb κ)) hf1 hf2⟩

end AsymptoticLifts

section OutputPPT

variable (hcap : ComputableInPolyTime cap encUnary encNat) {fuel : ℕ → List Bool → ℕ}
include hcap

section OfCost
variable {control : WordPort Q R} (hA : A.IsPPT comAndRealNetPort control)
  (hAcost : AdversaryRequestCostBounded comAndRealNetPort control A) (C : Finset (Fin 2))
  (hZ : Z.IsPPT hcomAndPartyPort control)
  (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
    ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z)))
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hA hAcost hZ hcost hZb hAb

/-- Steadiness-free closed strict-PPT law for the fueled real run of `comAndWordProtocol cap`
(no `PolynomiallyBounded cap`, real-only fuel). -/
theorem isPPT_real_exec_comAndWord_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_comAndWord_execCut hcap control hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

/-- Steadiness-free closed strict-PPT law for the fueled ideal `compSim (comAndSimWord cap) A` run
against `(fHComAndWord cap).toProtocol` (no `PolynomiallyBounded cap`). -/
theorem isPPT_ideal_exec_comAndWord_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * comAndSimWordExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ)
        z (fuel κ z) :=
  (isPPT_ideal_exec_comAndWord_execCut hcap control hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z)
      (isExtQueryBounded_compSim_comAndSimWord cap (hAb κ)) (hfuel κ z)).symm
end OfCost

/-- Closed strict-PPT law for direct `comAndSimWord cap` under `comAndWordExecCutSource` (no
`SteadyAdversaryAdmissible`, no `PolynomiallyBounded cap`). -/
theorem isPPT_ideal_exec_comAndSimWord_typedPush_execCut (C : Finset (Fin 2))
    {ZD : Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    (hZ : (comAndWordExecCutSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
      (dummyAdversary 2 _ _) C ZD)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (comAndSimWordExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C ZD κ)
        z (fuel κ z) :=
  (isPPT_ideal_exec_comAndWord_execCut hcap comAndRealNetPort
    comAndWordExecCutSource_eligible_dummy.1
    comAndWordExecCutSource_eligible_dummy.2.requestCostBounded C hZ.1 hZ.2).congr fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy, eval_exec_ucTypedPushSystem _ _ C ZD κ z (hZb κ z)
        (comAndSimWord_isExtQueryBounded cap κ C) (hfuel κ z)]

end OutputPPT
end Asymptotic

/-! ### Honest-run completeness in `ucTypedPushSystem` -/

/-- Honest-run completeness of `comAndWordProtocol cap` inside `ucTypedPushSystem`: for valid
distinct slots `idA, idB, idD < cap κ`, the real dummy run outputs `PMF.pure (some true)` for all
`fuel₁ ≥ ucPullBridgeFuel (5 * κ + 12) 1`, and the ideal `fHComAndWord` + `comAndSimWord` run has
zero timeout and success probability at least `1 - (cap κ : ℝ≥0) * 2⁻¹ ^ κ` for all
`fuel₂ ≥ ucPullBridgeFuel (5 * κ + 12) 2`. -/
theorem eval_run_comAndWordHonestEnv_typedPush (cap : ℕ → ℕ) (sender : Fin 2) {idA idB idD : ℕ}
    (a b : Bool) (κ : ℕ) (z : List Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD)
    {fuel₁ fuel₂ : ℕ} (hfuel₁ : ucPullBridgeFuel (5 * κ + 12) 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel (5 * κ + 12) 2 ≤ fuel₂) :
    let Z := comAndWordHonestEnv cap sender idA idB idD a b
    let SR := ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _) ∅ Z κ
    let SI := ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) ∅ Z κ
    (run SR z fuel₁).eval = PMF.pure (some true) ∧
      (run SI z fuel₂).eval none = 0 ∧
      (1 : ℝ≥0) ≤ Game.succProbability (exec SI z fuel₂).eval +
        (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  dsimp only
  let Z := comAndWordHonestEnv cap sender idA idB idD a b
  have hZb : ProbOracleComp.IsQueryBounded (Z κ z) (5 * κ + 12) :=
    (comAndWordHonestEnv_isQueryBounded cap sender idA idB idD a b κ z).of_le fun u => by
      cases u <;> simp
  have hR : (run (ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _) ∅ Z κ)
      z fuel₁).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _)
        ∅ Z κ z hZb (Machine.isExtQueryBounded_id _) hfuel₁,
      eval_exec_comAndWordProtocol_eq,
      eval_exec_comAndWordHonestEnv cap sender a b κ z hA hB hD hAB hAD hBD, PMF.pure_map]
  have hI0 : (run (ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) ∅ Z κ)
      z fuel₂).eval none = 0 :=
    eval_run_fHComAndWord_comAndSimWord_typedPush_none_eq_zero cap hZb
      (by simpa [comAndSimWordExtQueries] using hfuel₂)
  refine ⟨hR, hI0, ?_⟩
  have hadv := comAndWord_typedPush_dummy_indistinguishableWithin cap
    (Within := fun κ' (_ : Unit) test => κ' = κ ∧ test = ⟨∅, Z, z⟩)
    (bZ := fun _ _ => 5 * κ + 12) (fuel₁ := fun _ _ => fuel₁) (fuel₂ := fun _ _ => fuel₂)
    (fun | _, _, _, ⟨rfl, rfl⟩ => hZb) (fun | _, _, _, ⟨rfl, _⟩ => hfuel₁)
    (fun | _, _, _, ⟨rfl, rfl⟩ => by simpa [comAndSimWordExtQueries] using hfuel₂)
    κ () ⟨∅, Z, z⟩ ⟨rfl, rfl⟩
  have hRe : (exec (ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _) ∅ Z κ)
      z fuel₁).eval = PMF.pure true := by
    rw [eval_exec, hR, PMF.pure_map]
    rfl
  rw [ucTypedPushGame, typedPushGame, ucTypedPushGame, typedPushGame, hRe,
    Game.advantage_comm, Game.advantage_pure_true, Game.failProbability_eq,
    tsub_le_iff_left] at hadv
  exact hadv

/-! ### Exact one-query fuel-timeout sharpness (reusing `pushProbeEnv`) -/

private theorem eval_run_eq_pure_none_of_le {envSig : PortSig} {nodeSig : PushRole → PortSig}
    (S : TypedSystem envSig nodeSig) (z : List Bool) {f f₀ : ℕ} (hle : f ≤ f₀)
    (h0 : (run S z f₀).eval = PMF.pure none) : (run S z f).eval = PMF.pure none := by
  ext (_ | b)
  · rw [PMF.pure_apply, ite_eq_left rfl]
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa [h0] using eval_run_none_antitone S z hle)
  · rw [PMF.pure_apply, ite_eq_right (by simp)]
    exact le_antisymm ((eval_run_some_mono S z hle b).trans (by simp [h0])) zero_le

private theorem eval_runFrom_node_one_none {envSig : PortSig} {nodeSig : PushRole → PortSig}
    (S : TypedSystem envSig nodeSig) {ts : SchedulerState envSig nodeSig}
    {i : PushRole} {inp : PortInput (nodeSig i)} (st : SystemState S)
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted) :
    (runFrom S 1 ts st).eval.map (fun x => x.1.output) = PMF.pure none := by
  rw [runFrom_succ_node S 0 ho ht hh]
  simp only [runFrom_zero, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  drop_uniform with o
  cases o.1 <;> exact congrArg PMF.pure ho

section ProbeHelpers

variable {NetQ NetR : Type} (π : Protocol 2 HComAndInput HComAndOutput NetQ NetR)
  (A : ExecAdversary 2 HComAndInput HComAndOutput NetQ NetR
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
  (C : Finset (Fin 2)) (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (κ : ℕ)

private abbrev probeSys := ucTypedPushSystem π A C (pushProbeEnv q) κ

variable {π A C q κ}

private theorem eval_runFrom_adv_net_round (f : ℕ) {ts inp}
    {st : SystemState (probeSys π A C q κ)} {rq : RoutedNetQ 2 HComAndInput NetQ} {sA'}
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅)
    (hadv : ((probeSys π A C q κ).comp .adv).handle inp (st.node .adv) =
      pure (.emit .netQuery rq, sA'))
    (hcont : ∀ (rr : RoutedNetR HComAndOutput NetR) (sP' : (π κ C).State),
      (runFrom (probeSys π A C q κ) f
        ((ts.stepNode (probeSys π A C q κ).wiring .adv (.emit .netQuery rq)).stepNode
          (probeSys π A C q κ).wiring .proto (.emit .netReply rr))
        ((st.updateNode .adv sA').updateNode .proto sP')).eval.map (fun x => x.1.output) =
          PMF.pure none) :
    (runFrom (probeSys π A C q κ) (f + 2) ts st).eval.map (fun x => x.1.output) =
      PMF.pure none := by
  let S := probeSys π A C q κ
  rw [runFrom_succ_node_of_pure S (f + 1) ho ht (by simp [hh]) hadv,
    runFrom_succ_node S f (ts := ts.stepNode S.wiring .adv (.emit .netQuery rq))
      (i := .proto) (input := ⟨.netQuery, rq⟩) ho rfl (by simp [hh])]
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (RoutedNetR HComAndOutput NetR × (S.comp .proto).State),
      (S.comp .proto).handle ⟨.netQuery, rq⟩ ((st.updateNode .adv sA').node .proto) =
        p >>= fun y => pure (.emit .netReply y.1, y.2) := ⟨_, rfl⟩
  rw [hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  drop_uniform with y
  rw [pure_bind]
  exact hcont y.1 y.2

private theorem eval_run_probe_of_adv (f : ℕ) (z : List Bool) {out : Option Bool}
    (hbody : ∀ (sA : (A κ C).State), sA ∈ (A κ C).init.eval.support → ∀ (sP : (π κ C).State),
      (runFrom (probeSys π A C q κ) f
        ((SchedulerState.initial z).stepEnv (probeSys π A C q κ).wiring (.emit .advQuery q))
        ⟨some ⟨.inr q, fun _ => pure true⟩,
          fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩).eval.map (fun x => x.1.output) =
          PMF.pure out) :
    (run (probeSys π A C q κ) z (f + 1)).eval = PMF.pure out := by
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans (PMF.bind_const _ (PMF.pure out))
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, hsA, sP, _, rfl⟩
  rw [runFrom_succ_env_of_pure (probeSys π A C q κ) f (d := .start z) rfl rfl
    (out := .emit .advQuery q) rfl]
  exact hbody sA hsA sP

private theorem pushProbeEnv_isExtQueryBounded (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (pushProbeEnv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
        (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) q κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

end ProbeHelpers

private abbrev idealProbeQ (C : Finset (Fin 2)) : RoutedNetQ 2 HComAndInput ComAndFullNetQ :=
  if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then .inr (.inr (.inr ⟨0, .abort⟩))
  else .inr (.inr (.inr ⟨if (0 : Fin 2) ∉ C then 0 else 1, .deliverOpen []⟩))

private theorem eval_run_ideal_probe_none (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (z : List Bool) {fuel₂ : ℕ}
    (hfuel₂ : fuel₂ < ucPullBridgeFuel 1 (comAndSimWordExtQueries C)) :
    (run (probeSys (fHComAndWord cap).toProtocol (comAndSimWord cap) C (idealProbeQ C) κ)
      z fuel₂).eval = PMF.pure none := by
  by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
  · refine eval_run_eq_pure_none_of_le _ z (f₀ := 4)
      (Nat.le_of_lt_succ (by
        simpa [ucPullBridgeFuel, comAndSimWordExtQueries, hboth] using hfuel₂))
      (eval_run_probe_of_adv 3 z fun sA hsA _ => ?_)
    obtain rfl : sA = ComAndSimWordState.init (extCap cap κ) :=
      (PMF.mem_support_pure_iff _ _).mp hsA
    refine eval_runFrom_adv_net_round 1 rfl rfl rfl (rq := .inr (.hcom ⟨0, .abort⟩)) (by
        simp only [idealProbeQ, hboth, and_self, ↓reduceIte, probeSys, ucTypedPushSystem,
          execSystem, ucAdvComp, comAndSimWord, comAndSimWordHandle, simBackdoorStepWord,
          maybeQueryNetWord, StateT.run, bind_assoc, pure_bind]
        rfl) fun _ _ =>
      eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _)
  · refine eval_run_eq_pure_none_of_le _ z (f₀ := 6)
      (Nat.le_of_lt_succ (by
        simpa [ucPullBridgeFuel, comAndSimWordExtQueries, hboth] using hfuel₂))
      (eval_run_probe_of_adv 5 z fun sA hsA _ => ?_)
    obtain rfl : sA = ComAndSimWordState.init (extCap cap κ) :=
      (PMF.mem_support_pure_iff _ _).mp hsA
    let sender : Fin 2 := if (0 : Fin 2) ∉ C then 0 else 1
    have hns : sender ∉ C := by
      dsimp only [sender]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, not_true_eq_false, ↓reduceIte]
        exact fun h1 => hboth ⟨h0, h1⟩
      · simp only [h0, not_false_eq_true, ↓reduceIte]
    let s0 := ComAndSimWordState.init (extCap cap κ)
    let k1 : RoutedNetR HComAndOutput (Option HComAndOutput) →
        ProbOracleComp FComAndRoutedSpecW
          (RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState) := fun r => do
      let s1 := match r with
        | .inr o => match o with
          | some (.openedLin _ v) =>
            { s0 with simHCom := s0.simHCom.setBankOpened sender [] v }
          | _ => s0
        | .inl _ => s0
      let res := s1.stepBackdoorWord C (cap κ) κ sender (.deliverOpen [])
      let _ ← queryNet (Sum.inr (HComAndBackdoor.hcom ⟨sender, .deliverOpen []⟩))
      pure (Sum.inr (Sum.inr (Sum.inr res.1)), res.2)
    refine eval_runFrom_adv_net_round 3 rfl rfl rfl
      (rq := .inr (.hcom ⟨sender, .queryOpen []⟩)) (sA' := .waiting k1) (by
        simp only [idealProbeQ, hboth, ↓reduceIte, probeSys, ucTypedPushSystem, execSystem,
          ucAdvComp, comAndSimWord, comAndSimWordHandle, simSyncUserOpenWord, syncIfWord,
          simBackdoorStepWord, maybeQueryNetWord, StateT.run, hns, sender, List.all_nil,
          Bool.not_true, Bool.false_or, decide_false, ComAndSimWordState.init,
          HCom2WordState.init, HCom2WordState.bank, HComWordState.init, ite_self,
          List.lookup_nil, Option.isSome_none, Bool.false_eq_true, bind_assoc, pure_bind]
        rfl) fun rr _ =>
      eval_runFrom_adv_net_round 1 rfl rfl rfl
        (rq := .inr (.hcom ⟨sender, .deliverOpen []⟩)) (by
          change ucAdvAction <$> advance (k1 rr) = _
          rfl) fun _ _ =>
        eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _)

/-- **Exact real-side one-query fuel sharpness (`ucPullBridgeFuel 1 1 = 5`).** On
`pushProbeEnv (.inl (0, .queryCommit 0))`, the real dummy run times out with probability `1` for
`fuel₁ < 5` and `0` at `5`, while `comAndSimWord cap` answers `.inl _` purely and decides `true`
by `ucPullBridgeFuel 1 0 = 3`, giving advantage `1` for all `fuel₂ ≥ 3` (including equal fuel
`4`). -/
theorem comAndWord_typedPush_real_fuel_sharpness (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : fuel₁ < ucPullBridgeFuel 1 1) (hfuel₂ : ucPullBridgeFuel 1 0 ≤ fuel₂) :
    let q : RoutedNetQ 2 HComAndInput ComAndFullNetQ := .inl (0, .queryCommit 0)
    let SR := ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _) C
      (pushProbeEnv q) κ
    let SI := ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C
      (pushProbeEnv q) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  dsimp only
  let q : RoutedNetQ 2 HComAndInput ComAndFullNetQ := .inl (0, .queryCommit 0)
  let SI := probeSys (fHComAndWord cap).toProtocol (comAndSimWord cap) C q κ
  have hR := eval_run_eq_pure_none_of_le
    (probeSys (comAndWordProtocol cap) (dummyAdversary 2 _ _) C q κ) z (f₀ := 4)
    (Nat.le_of_lt_succ hfuel₁) (eval_run_probe_of_adv 3 z fun _ _ _ =>
      eval_runFrom_adv_net_round 1 rfl rfl rfl rfl fun _ _ =>
        eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _))
  have h3 : (run SI z 3).eval = PMF.pure (some true) :=
    eval_run_probe_of_adv 2 z fun sA _ _ => by
      rw [runFrom_succ_node_of_pure SI 1 (i := .adv) (input := ⟨.advQuery, q⟩) rfl rfl
          (Finset.notMem_empty _) (out := .emit .advReply (.inl none)) (s' := .idle sA) rfl,
        runFrom_succ_env_of_pure SI 0 (d := .deliver ⟨.advReply, .inl none⟩) rfl rfl
          (out := .decide true) (e' := none) rfl,
        runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
  dsimp only [probeSys, q] at hR
  refine ⟨by simp [hR], eval_run_ucTypedPushSystem_none_eq_zero _ _ C _ κ z
    (pushProbeEnv_isExtQueryBounded z) (Machine.isExtQueryBounded_id _) le_rfl, ?_⟩
  rw [show (exec (ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C
        (pushProbeEnv q) κ) z fuel₂).eval = (exec SI z 3).eval from
      eval_exec_eq_of_none_eq_zero SI z (by simp [h3]) hfuel₂,
    eval_exec, hR, eval_exec, h3, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- **Exact ideal-side one-query fuel sharpness for every `C : Finset (Fin 2)`** (`{0, 1}` at `5`,
all other `C` at `7`): probing `comAndSimWord cap` with `abort` (`C = {0, 1}`) or `deliverOpen []`
on an honest sender (`C ≠ {0, 1}`) times out for
`fuel₂ < ucPullBridgeFuel 1 (comAndSimWordExtQueries C)`, completes at the threshold, and gives
advantage `1` for all `fuel₁ ≥ 5` (including equal fuel `6` whenever `C ≠ {0, 1}`). -/
theorem comAndWord_typedPush_ideal_fuel_sharpness (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : ucPullBridgeFuel 1 1 ≤ fuel₁)
    (hfuel₂ : fuel₂ < ucPullBridgeFuel 1 (comAndSimWordExtQueries C)) :
    let q : RoutedNetQ 2 HComAndInput ComAndFullNetQ :=
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then .inr (.inr (.inr ⟨0, .abort⟩))
      else .inr (.inr (.inr ⟨if (0 : Fin 2) ∉ C then 0 else 1, .deliverOpen []⟩))
    let SI := ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C
      (pushProbeEnv q) κ
    (run SI z fuel₂).eval none = 1 ∧
      (run SI z (ucPullBridgeFuel 1 (comAndSimWordExtQueries C))).eval none = 0 ∧
      Game.advantage (exec (ucTypedPushSystem (comAndWordProtocol cap)
        (dummyAdversary 2 _ _) C (pushProbeEnv q) κ) z fuel₁).eval
        (exec SI z fuel₂).eval = 1 := by
  dsimp only
  have hI : (run (probeSys (fHComAndWord cap).toProtocol (comAndSimWord cap) C
      (idealProbeQ C) κ) z fuel₂).eval = PMF.pure none :=
    eval_run_ideal_probe_none cap C κ z hfuel₂
  dsimp only [probeSys, idealProbeQ] at hI
  have hZ : ProbOracleComp.IsQueryBounded (pushProbeEnv (n := 2) (In := HComAndInput)
      (Out := HComAndOutput) (idealProbeQ C) κ z) 1 := pushProbeEnv_isExtQueryBounded z
  refine ⟨by
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, true_and, not_true_eq_false, ↓reduceIte] at hI ⊢
      simp [hI]
    · simp only [h0, false_and, not_false_eq_true, ↓reduceIte] at hI ⊢
      simp [hI],
    eval_run_fHComAndWord_comAndSimWord_typedPush_none_eq_zero cap hZ le_rfl, ?_⟩
  rw [eval_exec_ucTypedPushSystem (comAndWordProtocol cap) (dummyAdversary 2 _ _)
      C _ κ z hZ (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_pushProbeEnv, eval_exec, hI, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- Single-point under-fueling separation: at `(C, κ, z)`, under-fueling either side below its
exact one-query `ucPullBridgeFuel` threshold refutes every one-call `ucWithinCalls` bound
`ε κ 1 < 1`. -/
theorem not_comAndWord_typedPush_indistinguishableWithin_of_fuel_lt (cap : ℕ → ℕ)
    (C : Finset (Fin 2)) {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    {κ : ℕ} {z : List Bool}
    (hfuel : (fuel₁ κ z < ucPullBridgeFuel 1 1 ∧ ucPullBridgeFuel 1 0 ≤ fuel₂ κ z) ∨
      (ucPullBridgeFuel 1 1 ≤ fuel₁ κ z ∧
        fuel₂ κ z < ucPullBridgeFuel 1 (comAndSimWordExtQueries C)))
    (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (comAndWordProtocol cap) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fHComAndWord cap).toProtocol (comAndSimWord cap) fuel₂)
      ucWithinCalls ε := by
  intro hInd
  rcases hfuel with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · have hle := hInd κ 1 ⟨C, pushProbeEnv (.inl (0, .queryCommit 0)), z⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
    obtain ⟨_, _, hsep⟩ := comAndWord_typedPush_real_fuel_sharpness cap C κ z hf1 hf2
    exact hε.not_ge (by simpa only [ucTypedPushGame, typedPushGame, hsep] using hle)
  · have hle := hInd κ 1 ⟨C, pushProbeEnv (idealProbeQ C), z⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
    obtain ⟨_, _, hsep⟩ := comAndWord_typedPush_ideal_fuel_sharpness cap C κ z hf1 hf2
    exact hε.not_ge (by simpa only [ucTypedPushGame, typedPushGame, idealProbeQ, hsep] using hle)

/-! ### Closed non-vacuity and sharpness witnesses -/

-- Exact simulator external-query characterization and closed concrete bounds at `cap := 4`.
private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    (∀ κ, (comAndSimWord (fun _ => 4) κ {0, 1}).IsExtQueryBounded 1 ∧
      ¬ (comAndSimWord (fun _ => 4) κ {0, 1}).IsExtQueryBounded 0 ∧
      (comAndSimWord (fun _ => 4) κ ∅).IsExtQueryBounded 2 ∧
      ¬ (comAndSimWord (fun _ => 4) κ ∅).IsExtQueryBounded 1) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (comAndWordProtocol fun _ => 4) D fun _ _ => 5)
        (ucTypedPushGame (fHComAndWord fun _ => 4).toProtocol (comAndSimWord fun _ => 4)
          fun _ _ => 7)
        (fun κ (_ : Unit) test => ucWithinCalls κ 1 test)
        (fun κ _ => (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (comAndWordProtocol fun _ => 4) D fun _ _ => 5)
        (ucTypedPushGame (fHComAndWord fun _ => 4).toProtocol (comAndSimWord fun _ => 4)
          fun _ _ => 5)
        (fun κ (_ : Unit) test => test.corrupted = {0, 1} ∧
          ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1)
        (fun κ _ => (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  refine ⟨fun κ => ⟨(comAndSimWord_isExtQueryBounded_iff _ κ {0, 1} 1).mpr (by decide),
    fun h => absurd ((comAndSimWord_isExtQueryBounded_iff _ κ {0, 1} 0).mp h) (by decide),
    (comAndSimWord_isExtQueryBounded_iff _ κ ∅ 2).mpr (by decide),
    fun h => absurd ((comAndSimWord_isExtQueryBounded_iff _ κ ∅ 1).mp h) (by decide)⟩, ?_, ?_⟩
  · exact comAndWord_typedPush_dummy_indistinguishableWithin (fun _ => 4) (bZ := fun _ _ => 1)
      (fun _ _ _ h => h.of_le fun u => by cases u <;> simp) (fun _ _ _ _ => by decide)
      fun _ _ test _ => by
        simp only [ucPullBridgeFuel, comAndSimWordExtQueries]
        split_ifs <;> omega
  · exact comAndWord_typedPush_dummy_indistinguishableWithin (fun _ => 4) (bZ := fun _ _ => 1)
      (fun _ _ _ h => h.2) (fun _ _ _ _ => by decide)
      fun _ _ test h => by simp [h.1, ucPullBridgeFuel, comAndSimWordExtQueries]

-- Closed interactive `Profile.execCut` and strict-PPT witness (`C = {1}`, real `5`, ideal `7`).
private example :
    let Z := pushProbeEnv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverOpen []⟩)))
    let R κ z := exec (ucTypedPushSystem (comAndWordProtocol fun _ => 4)
      (dummyAdversary 2 _ _) {1} Z κ) z 5
    let I κ z := exec (ucTypedPushSystem (fHComAndWord fun _ => 4).toProtocol
      (comAndSimWord fun _ => 4) {1} Z κ) z 7
    Computational.Close R I ∧ IsPPT encBool R ∧ IsPPT encBool I := by
  dsimp only
  let q : RoutedNetQ 2 HComAndInput ComAndFullNetQ := .inr (.inr (.inr ⟨0, .deliverOpen []⟩))
  let iE := WordInterface.exec hcomAndPartyPort comAndRealNetPort
  have hp : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encNat := .const 4
  have hqPPT := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (comAndRealNetPort.query q))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have hZppt : (pushProbeEnv q).IsPPT hcomAndPartyPort comAndRealNetPort :=
    (hqPPT.bind_with (second := fun _ _ => pure true)
      (ComputableInPolyTime.const true).isOraclePPTOn).congr fun e _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [pushProbeEnv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery, bind_assoc, pure_bind,
          Function.comp_def, iE, WordInterface.exec, WordInterface.sum, WordInterface.net]
        rfl)
  have hT : (comAndWordExecCutSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
      (dummyAdversary 2 _ _) {1} (pushProbeEnv q) :=
    ⟨hZppt, fun _ => (comAndRealNetPort.query q).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hZb := fun κ z => pushProbeEnv_isExtQueryBounded (q := q) (κ := κ) z
  have hPoly : PolynomiallyBounded (fun _ : ℕ => 4) := polynomiallyBounded_iff_le.mpr
    ⟨4, 0, fun _ => by simp⟩
  exact ⟨((comAndWord_typedPush_dummy_execCut hp hPoly).2 {1} _ hT).2 hZb
      (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_comAndWord_typedPush_of_cost hp
      comAndWordExecCutSource_eligible_dummy.1
      comAndWordExecCutSource_eligible_dummy.2.requestCostBounded {1} hT.1 hT.2 hZb
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide),
    isPPT_ideal_exec_comAndSimWord_typedPush_execCut hp {1} hT hZb (fun _ _ => by decide)⟩

-- Closed honest-run completeness (`cap := 4, κ = 2`) and equal-fuel sharpness (`4` and `6`).
private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    (run (ucTypedPushSystem (comAndWordProtocol fun _ => 4) D ∅
      (comAndWordHonestEnv (fun _ => 4) 0 0 1 2 true true) 2) [] 89).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fHComAndWord fun _ => 4).toProtocol (comAndSimWord fun _ => 4) ∅
        (comAndWordHonestEnv (fun _ => 4) 0 0 1 2 true true) 2) [] 133).eval none = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (comAndWordProtocol fun _ => 4) D fun _ _ => 4)
        (ucTypedPushGame (fHComAndWord fun _ => 4).toProtocol (comAndSimWord fun _ => 4)
          fun _ _ => 4)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (comAndWordProtocol fun _ => 4) D fun _ _ => 6)
        (ucTypedPushGame (fHComAndWord fun _ => 4).toProtocol (comAndSimWord fun _ => 4)
          fun _ _ => 6)
        ucWithinCalls (fun _ _ => 1 / 2) := by
  obtain ⟨hR, hI0, _⟩ := eval_run_comAndWordHonestEnv_typedPush (fun _ => 4) 0
    (idA := 0) (idB := 1) (idD := 2) true true 2 []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fuel₁ := 89) (fuel₂ := 133) (by decide) (by decide)
  exact ⟨hR, hI0,
    not_comAndWord_typedPush_indistinguishableWithin_of_fuel_lt (fun _ => 4) ∅ (κ := 4) (z := [])
      (.inl (by decide)) (by norm_num),
    not_comAndWord_typedPush_indistinguishableWithin_of_fuel_lt (fun _ => 4) ∅ (κ := 4) (z := [])
      (.inr (by decide)) (by norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
