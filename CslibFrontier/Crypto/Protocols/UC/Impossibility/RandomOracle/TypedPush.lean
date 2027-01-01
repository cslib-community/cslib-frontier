/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Order

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Random-Oracle Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative consistency-vs-unpredictability trade-offs for `fro` / `froDyadic` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle` into the statically
typed three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.RO.TypedPush.eval_run_honestROEnv_real_typedPush`,
  `eval_run_splitViewROEnv_real_typedPush`, `eval_run_predictROEnv_real_typedPush`: exact real
  completion laws in `ucTypedPushSystem` at sufficient `ucPullBridgeFuel` budgets derived from
  `Machine.IsExtQueryBounded` (independent of internal coin counts of `P`).
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.eval_run_splitViewROEnv_ideal_typedPush_eq`: exact
  ideal `PMF.pure (some false)` completion law for `splitViewROEnv` against `fro 2 sample` at
  sufficient fuel `ucPullBridgeFuel (2 * |preSched| + |midSched| + 2) tS` (where `run`
  distinguishes timeout `none` from `some false`).
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.one_sub_le_advantage_typedPush_splitView_add_predict`:
  concrete `1 - pMax` quantitative trade-off in `ucTypedPushGame` for arbitrary unbounded
  simulators `S` and arbitrary ideal fuel schedules `fuelI` (using
  `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false` for `splitViewROEnv` and
  `eval_run_ucTypedPushSystem_some_le` for `predictROEnv`).
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.not_plainRO_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation for arbitrary unbounded simulators `S` and arbitrary ideal
  fuel schedules `fuelI`.
* `Cslib.Crypto.Protocols.UC.RO.TypedPush.not_plainRO_typedPush_negligible`,
  `not_plainRO_typedPush_negligible_froDyadic`: asymptotic statistical impossibility at
  `C = empty` (simulators `S` and ideal fuel schedules `fuelI` fixed before `(C, Z)`) against
  `fro 2 sample` (when `fun kappa => 1 - pMax kappa` is non-negligible) and
  `froDyadic 2 Query bits` (`1 <= bits kappa` infinitely often) in `ucTypedPushGame`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.RandomOracle.RandomOracle`. The `ucPullBridgeFuel` bounds are sufficient rather than
per-instance minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.RO.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.RO
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {Query Value S0 S1 Msg : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact real completion law for `honestROEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (2 * (preSched kappa).length + 2 * (midSched kappa).length + 2) 1 <= fuelR`. -/
public theorem eval_run_honestROEnv_real_typedPush [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (preSched κ).length + 2 * (midSched κ).length + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestROEnv Query Value Msg preSched midSched q) κ) z fuelR).eval =
      (P.honestAgreeGame κ (preSched κ) (midSched κ) (q κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestROEnv Query Value Msg preSched midSched q κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestROEnv]

/-- Exact real `C = empty` completion law for `splitViewROEnv` in `ucTypedPushSystem` at sufficient
fuel `ucPullBridgeFuel (2 * (preSched kappa).length + (midSched kappa).length + 2) 1 <= fuelR`. -/
public theorem eval_run_splitViewROEnv_real_typedPush [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (splitViewROEnv P preSched midSched q) κ) z fuelR).eval =
      (P.splitDisagreeGame κ (preSched κ) (midSched κ) (q κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_splitViewROEnv P preSched midSched q κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_splitViewROEnv]

/-- Exact real `C = empty` completion law for `predictROEnv` in `ucTypedPushSystem` at sufficient
fuel `ucPullBridgeFuel ((preSched kappa).length + 1) 1 <= fuelR`. -/
public theorem eval_run_predictROEnv_real_typedPush [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel ((preSched κ).length + 1) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (predictROEnv P preSched midSched q) κ) z fuelR).eval =
      (P.splitAgreeGame κ (preSched κ) (midSched κ) (q κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_predictROEnv P preSched midSched q κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_predictROEnv]

/-- Exact ideal `C = empty` completion law for `splitViewROEnv` against `fro 2 sample` with a
`tS`-external-query-bounded simulator `S` (required here because `run` distinguishes timeout `none`
from `some false`). -/
public theorem eval_run_splitViewROEnv_ideal_typedPush_eq [BEq Query] [LawfulBEq Query]
    [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fro 2 sample).toProtocol S ∅
        (splitViewROEnv P preSched midSched q) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem (fro 2 sample).toProtocol S ∅ _ κ z
      (isExtQueryBounded_splitViewROEnv P preSched midSched q κ z) hS hfuelI,
    eval_exec_fro_splitViewROEnv_eq_pure_false, PMF.pure_map]

/-! ### 2. Unconditional `ucTypedPushGame` trade-off and refutations -/

/-- **Concrete `ucTypedPushGame` quantitative trade-off**: at sufficient real fuel for
`splitViewROEnv` (which also covers `predictROEnv`), for every unbounded simulator `S` and every
ideal fuel schedule `fuelI`, the sum of `ucTypedPushGame` distinguishing advantages on
`splitViewROEnv` and `predictROEnv` against `fro 2 sample` is at least `1 - pMax`. -/
public theorem one_sub_le_advantage_typedPush_splitView_add_predict [BEq Query] [LawfulBEq Query]
    [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) {pMax : ℝ≥0}
    (hfR : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) 1 ≤ fuelR κ z)
    (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ) +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ) := by
  let gSR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ
  let gSI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ
  let gPR := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
    ⟨∅, predictROEnv P preSched midSched q, z⟩ κ
  let gPI := ucTypedPushGame (fro 2 sample).toProtocol S fuelI
    ⟨∅, predictROEnv P preSched midSched q, z⟩ κ
  have hsplitId : gSI = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fro 2 sample).toProtocol S ∅
      (splitViewROEnv P preSched midSched q) κ z
      (eval_exec_fro_splitViewROEnv_eq_pure_false sample P preSched midSched q S κ z) (fuelI κ z)
  have hsplitAdv :
      Game.advantage gSR gSI = P.splitDisagreeProb κ (preSched κ) (midSched κ) (q κ) := by
    rw [show gSR = ucGame P.toProtocol (dummyAdversary 2 _ _)
          ⟨∅, splitViewROEnv P preSched midSched q, z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_splitViewROEnv P preSched midSched q κ z)
          (Machine.isExtQueryBounded_id _) hfR,
      hsplitId, Game.advantage_pure_false, ucGame, eval_exec_real_splitViewROEnv,
      PlainROProtocol.splitDisagreeProb]
  have hpredReal : gPR = P.splitAgreeGame κ (preSched κ) (midSched κ) (q κ) := by
    rw [show gPR = ucGame P.toProtocol (dummyAdversary 2 _ _)
          ⟨∅, predictROEnv P preSched midSched q, z⟩ κ from
        ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          (isExtQueryBounded_predictROEnv P preSched midSched q κ z)
          (Machine.isExtQueryBounded_id _) ((ucPullBridgeFuel_mono (by omega) le_rfl).trans hfR),
      ucGame, eval_exec_real_predictROEnv]
  have hpredId : Game.succProbability gPI ≤ pMax := by
    refine (Game.succProbability_mono ?_).trans
      (succProbability_exec_fro_predictROEnv_le sample P preSched midSched q S κ z hpMax)
    rw [show gPI true = (run (ucTypedPushSystem (fro 2 sample).toProtocol S ∅
          (predictROEnv P preSched midSched q) κ) z (fuelI κ z)).eval (some true) from
        eval_typedPushGame_true _ z (fuelI κ z)]
    exact eval_run_ucTypedPushSystem_some_le (fro 2 sample).toProtocol S ∅
      (predictROEnv P preSched midSched q) κ z (fuelI κ z) true
  have hpred :
      P.splitAgreeProb κ (preSched κ) (midSched κ) (q κ) ≤ pMax + Game.advantage gPR gPI := by
    rw [PlainROProtocol.splitAgreeProb, ← hpredReal]
    exact (Game.succProbability_le_add_of_advantage_le (g₀ := gPR) (g₁ := gPI) le_rfl).trans
      (add_le_add hpredId le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = P.splitAgreeProb κ (preSched κ) (midSched κ) (q κ) +
        P.splitDisagreeProb κ (preSched κ) (midSched κ) (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ)).symm
    _ ≤ (pMax + Game.advantage gPR gPI) + Game.advantage gSR gSI := add_le_add hpred hsplitAdv.ge
    _ = Game.advantage gSR gSI + Game.advantage gPR gPI + pMax := by ring

/-- Concrete `ucTypedPushGame` statistical refutation: on any test class `Within` admitting
`splitViewROEnv` at `(kappa, rSplit, z)` and `predictROEnv` at `(kappa, rPred, z)` with sufficient
real fuel, no simulator `S` (even unbounded) and no ideal fuel schedule `fuelI` achieves
`eps kappa rSplit + eps kappa rPred + pMax < 1`. -/
public theorem not_plainRO_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {rSplit rPred : Resource} {z : List Bool} {pMax : ℝ≥0}
    (hWSplit : Within κ rSplit ⟨∅, splitViewROEnv P preSched midSched q, z⟩)
    (hWPred : Within κ rPred ⟨∅, predictROEnv P preSched midSched q, z⟩)
    (hfR : ucPullBridgeFuel (2 * (preSched κ).length + (midSched κ).length + 2) 1 ≤ fuelR κ z)
    (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax)
    (hlt : ε κ rSplit + ε κ rPred + pMax < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI) Within ε := fun hInd => by
  have h1 := hInd κ rSplit _ hWSplit
  have h2 := hInd κ rPred _ hWPred
  have htr := tsub_le_iff_right.mp
    (one_sub_le_advantage_typedPush_splitView_add_predict sample P preSched midSched q S
      fuelR fuelI κ z hfR hpMax)
  exact not_lt_of_ge (htr.trans (add_le_add (add_le_add h1 h2) le_rfl)) hlt

/-- Asymptotic statistical impossibility in `ucTypedPushGame` at `C = empty`: for every unbounded
simulator `S` and arbitrary ideal fuel schedule `fuelI` (fixed before `(C, Z)`), no
polynomial-query-bounded environment class admits negligible distinguishing advantage against
`fro 2 sample` whenever `fun kappa => 1 - pMax kappa` is non-negligible. -/
public theorem not_plainRO_typedPush_negligible [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (P : PlainROProtocol Query Value S0 S1 Msg)
    (q : ℕ → Query) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ᶠ κ in Filter.atTop, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ᶠ κ in Filter.atTop, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel 2 1 ≤ fuelR κ [])
    (pMax : ℕ → ℝ≥0)
    (hpMax : ∀ᶠ κ in Filter.atTop, ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax κ)
    (hgap : ¬ Negligible (fun κ => 1 - pMax κ))
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 Query Value
          (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fro 2 sample).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  classical
  intro hall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.and (h1.and (hIn0.and hIn1)))
  let qEnv : Polynomial ℕ := p0 + 2 * p1 + 2 * pStep + 2
  let ZSplit : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if N ≤ κ' then splitViewROEnv P (fun _ => []) (fun _ => []) q κ' z else pure false
  let ZPred : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if N ≤ κ' then predictROEnv P (fun _ => []) (fun _ => []) q κ' z else pure false
  obtain ⟨ν₁, hν₁, hbd₁⟩ := hall ∅ ZSplit qEnv fun κ' z' => by
    by_cases hκ : N ≤ κ'
    · obtain ⟨h0', h1', hIn0', _⟩ := hN κ' hκ
      simpa only [ZSplit, hκ, ↓reduceIte] using
        (isQueryBounded_splitViewROEnv_nil P q κ' z' h0' h1' hIn0').mono <| by
          simp only [qEnv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
          omega
    · simp only [ZSplit, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  obtain ⟨ν₂, hν₂, hbd₂⟩ := hall ∅ ZPred qEnv fun κ' z' => by
    by_cases hκ : N ≤ κ'
    · obtain ⟨h0', h1', hIn0', hIn1'⟩ := hN κ' hκ
      simpa only [ZPred, hκ, ↓reduceIte] using
        (isQueryBounded_predictROEnv_nil P q κ' z' h0' h1' hIn0' hIn1').mono <| by
          simp only [qEnv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
          omega
    · simp only [ZPred, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle : (fun κ => 1 - pMax κ) ≤ᶠ[Filter.atTop] (fun κ => ν₁ κ + ν₂ κ) := by
    filter_upwards [Filter.eventually_ge_atTop N, hfR, hpMax] with κ hκ hfuel hpm
    have htr := one_sub_le_advantage_typedPush_splitView_add_predict sample P
      (fun _ => []) (fun _ => []) q S fuelR fuelI κ []
      (by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hfuel) hpm
    have h1 : Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, splitViewROEnv P (fun _ => []) (fun _ => []) q, []⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, splitViewROEnv P (fun _ => []) (fun _ => []) q, []⟩ κ) ≤ ν₁ κ := by
      have heq1 : ucEnvComp ZSplit κ =
          ucEnvComp (splitViewROEnv P (fun _ => []) (fun _ => []) q) κ := by
        simp only [ucEnvComp, ZSplit, hκ, ↓reduceIte]
      have h := hbd₁ κ []
      simpa only [ucTypedPushGame, ucTypedPushSystem, heq1] using h
    have h2 : Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, predictROEnv P (fun _ => []) (fun _ => []) q, []⟩ κ)
        (ucTypedPushGame (fro 2 sample).toProtocol S fuelI
          ⟨∅, predictROEnv P (fun _ => []) (fun _ => []) q, []⟩ κ) ≤ ν₂ κ := by
      have heq2 : ucEnvComp ZPred κ =
          ucEnvComp (predictROEnv P (fun _ => []) (fun _ => []) q) κ := by
        simp only [ucEnvComp, ZPred, hκ, ↓reduceIte]
      have h := hbd₂ κ []
      simpa only [ucTypedPushGame, ucTypedPushSystem, heq2] using h
    exact htr.trans (add_le_add h1 h2)
  exact hgap (negligible_of_eventually_le (hν₁.add hν₂) hle)

/-- Sharp asymptotic statistical impossibility in `ucTypedPushGame` at `C = empty` (simulators
`S` and ideal fuel schedules `fuelI` fixed before `(C, Z)`) against `froDyadic 2 Query bits`
whenever `1 <= bits kappa` infinitely often (exact negation `bits kappa = 0` eventually makes
`froDyadic` eventually deterministic and constant `0`). -/
public theorem not_plainRO_typedPush_negligible_froDyadic [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (P : PlainROProtocol Query ℕ S0 S1 Msg) (q : ℕ → Query)
    (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ᶠ κ in Filter.atTop, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ᶠ κ in Filter.atTop, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel 2 1 ≤ fuelR κ [])
    (hbits : ∃ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (S : ExecAdversary 2 Query ℕ Query ℕ
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR ℕ (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 Query ℕ
          (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR ℕ (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (froDyadic 2 Query bits).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  refine not_plainRO_typedPush_negligible (fun κ _ => dyadicSample bits κ) P q p0 p1 pStep
    h0 h1 hIn0 hIn1 fuelR fuelI hfR (fun κ => ((2 : ℝ≥0) ^ bits κ)⁻¹)
    (Filter.Eventually.of_forall fun κ y => ?_) ?_ S
  · have hle : (dyadicSample bits κ).eval y ≤ ((((2 : ℝ≥0) ^ bits κ)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simpa only [ENNReal.coe_inv (pow_ne_zero (bits κ) (by norm_num : (2 : ℝ≥0) ≠ 0)),
        ENNReal.coe_pow, ENNReal.coe_ofNat] using eval_dyadicSample_le bits κ y
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)
  · intro hneg
    have hsmall : ∀ᶠ κ in Filter.atTop, 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ < (1 / 2 : ℝ≥0) := by
      simpa only [pow_zero, one_mul] using
        (hneg 0).eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)
    obtain ⟨κ, hκ, hlt⟩ := (hbits.and_eventually hsmall).exists
    have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ bits κ := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
    have hinv : ((2 : ℝ≥0) ^ bits κ)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) hpow
    have hge : (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
      refine le_tsub_of_add_le_left ?_
      have hadd : ((2 : ℝ≥0) ^ bits κ)⁻¹ + (1 / 2 : ℝ≥0) ≤ 1 / 2 + 1 / 2 :=
        add_le_add hinv le_rfl
      simpa only [add_halves] using hadd
    exact not_lt_of_ge hge hlt

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

-- Honest-run completion at `fuelR = 9 = ucPullBridgeFuel 2 1`.
private example :
    let P : PlainROProtocol Unit ℕ Unit Unit Unit :=
      { init0 := fun _ => pure ()
        init1 := fun _ => pure ()
        onInput0 := fun _ _ _ => pure (some 0, ())
        onInput1 := fun _ _ _ => pure (some 0, ())
        send0 := fun _ _ => pure (none, ())
        recv0 := fun _ _ _ => pure ()
        send1 := fun _ _ => pure (none, ())
        recv1 := fun _ _ _ => pure () }
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestROEnv Unit ℕ Unit (fun _ => []) (fun _ => []) (fun _ => ())) 0)
      [] 9).eval = PMF.pure (some true) := by
  intro P
  rw [eval_run_honestROEnv_real_typedPush P
      (fun _ => []) (fun _ => []) (fun _ => ()) 0 [] (by decide)]
  rw [PlainROProtocol.honestAgreeGame]
  simp [P, runDirectSched]

-- Closed concrete `ucTypedPushGame` refutation on a constant-zero protocol against 1-bit
-- `froDyadic` at `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary unbounded `S` and `fuelI`.
private example :
    let P : PlainROProtocol Unit ℕ Unit Unit Unit :=
      { init0 := fun _ => pure ()
        init1 := fun _ => pure ()
        onInput0 := fun _ _ _ => pure (some 0, ())
        onInput1 := fun _ _ _ => pure (some 0, ())
        send0 := fun _ _ => pure (none, ())
        recv0 := fun _ _ _ => pure ()
        send1 := fun _ _ => pure (none, ())
        recv1 := fun _ _ _ => pure () }
    ∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
        (RoutedNetQ 2 Unit (PlainRONetQ Unit)) (RoutedNetR ℕ (Option Unit)))
      (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 9))
          (ucTypedPushGame (froDyadic 2 Unit (fun _ => 1)).toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) := by
  intro P S fuelI
  exact not_plainRO_typedPush_indistinguishableWithin_of_lt
    (fun κ _ => dyadicSample (fun _ => 1) κ)
    P (fun _ => []) (fun _ => []) (fun _ => ()) S
      (κ := 0) (rSplit := ()) (rPred := ()) (z := []) (pMax := (1 / 2 : ℝ≥0))
      trivial trivial (by decide)
      (fun y => (ENNReal.toNNReal_mono ENNReal.coe_ne_top <|
        (eval_dyadicSample_le (fun _ => 1) 0 y).trans
          (by norm_num : ((2 : ℝ≥0∞) ^ 1)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞))).trans_eq
        (ENNReal.toNNReal_coe _))
      (by norm_num)

-- Closed concrete `ucTypedPushGame` refutation on a fractional coin-flip protocol against 3-bit
-- `froDyadic` at `fuelR = 9 = ucPullBridgeFuel 2 1`, arbitrary unbounded `S` and `fuelI`.
private example :
    let P : PlainROProtocol Unit ℕ Unit Unit Unit :=
      { init0 := fun _ => pure ()
        init1 := fun _ => pure ()
        onInput0 := fun _ _ _ => do
          let b ← ProbComp.uniform Bool
          pure (if b then some 0 else none, ())
        onInput1 := fun _ _ _ => do
          let b ← ProbComp.uniform Bool
          pure (if b then some 0 else none, ())
        send0 := fun _ _ => pure (none, ())
        recv0 := fun _ _ _ => pure ()
        send1 := fun _ _ => pure (none, ())
        recv1 := fun _ _ _ => pure () }
    ∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
        (RoutedNetQ 2 Unit (PlainRONetQ Unit)) (RoutedNetR ℕ (Option Unit)))
      (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 9))
          (ucTypedPushGame (froDyadic 2 Unit (fun _ => 3)).toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro P S fuelI
  exact not_plainRO_typedPush_indistinguishableWithin_of_lt
    (fun κ _ => dyadicSample (fun _ => 3) κ)
    P (fun _ => []) (fun _ => []) (fun _ => ()) S
      (κ := 0) (rSplit := ()) (rPred := ()) (z := []) (pMax := (1 / 8 : ℝ≥0))
      trivial trivial (by decide)
      (fun y => (ENNReal.toNNReal_mono ENNReal.coe_ne_top <|
        (eval_dyadicSample_le (fun _ => 3) 0 y).trans
          (by norm_num : ((2 : ℝ≥0∞) ^ 3)⁻¹ ≤ ((1 / 8 : ℝ≥0) : ℝ≥0∞))).trans_eq
        (ENNReal.toNNReal_coe _))
      (by norm_num)

end Cslib.Crypto.Protocols.UC.RO.TypedPush
