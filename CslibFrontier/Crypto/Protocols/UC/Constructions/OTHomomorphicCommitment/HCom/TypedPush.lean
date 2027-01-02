/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush.Sharpness
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.RealizePPT

/-!
# Typed-Push (`UC.TypedPush`) Lift of Single-Sender OT-Based Homomorphic Commitment

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) lifting both execution-capped word-state realizations of
`fHComWord 0 cap` (`hComProtocol0Word cap` over dynamic-SID `fotFixedLen (hComOTLen cap)` and
`hComBitOTWordProtocol cap` over nested dynamic-SID `fot Bool`) into the statically typed
three-role pull-to-push bridge `ucTypedPushSystem`.

This module re-exports `HCom.TypedPush.Budgets` (exact per-activation external-query budgets
`hComSimExtQueries` with sharp `iff` characterizations for both `hComSim0Word` and
`hComBitOTSimWord`) and adds concrete pointwise bounds, `Game.IndistinguishableWithin` transfers,
`RuntimeBudget`-indexed and asymptotic `Profile.execCut` lifts, closed uniform strict-PPT
(`IsPPT`) output-law transfers, honest-run completion for `hCom0HonestEnv`, and closed non-vacuity
and boundary witnesses (including checked instantiations of sibling `HCom.TypedPush.Sharpness`,
which is imported privately rather than re-exported).

## Main results

* `hComWord_typedPush_concrete_bound`, `hComBitOTWord_typedPush_concrete_bound`: zero timeout
  probability, pointwise distinguishing advantage bounds (`(κ + 1) * 2⁻¹ ^ κ` and
  `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`), and exact zero-error corruption regimes (`0 ∉ C ∨ 1 ∈ C` and
  `0 ∈ C ↔ 1 ∈ C`).
* `hComWord_exact_dummy_typedPush_indistinguishableWithin`,
  `hComWord_dummy_typedPush_indistinguishableWithin`,
  `hComWord_typedPush_indistinguishableWithin`,
  `hComBitOTWord_exact_dummy_typedPush_indistinguishableWithin`,
  `hComBitOTWord_dummy_typedPush_indistinguishableWithin`,
  `hComBitOTWord_typedPush_indistinguishableWithin`: `Game.IndistinguishableWithin` transfers with
  separate real and ideal `ucPullBridgeFuel` schedules.
* `hComWord_typedPush_execCut_concrete_bound`, `hComWord_typedPush_dummy_execCut`,
  `hComWord_typedPush_admissible_execCut`, `isPPT_real_exec_hComWord_typedPush_execCut`,
  `isPPT_ideal_exec_hComWord_typedPush_execCut`: `RuntimeBudget`-indexed, asymptotic
  `Profile.execCut`, and steadiness-free closed `IsPPT` lifts for `hComProtocol0Word`.
* `hComBitOTWord_typedPush_dummy_execCut`, `hComBitOTWord_typedPush_admissible_execCut`,
  `isPPT_real_exec_hComBitOTWord_typedPush_execCut`,
  `isPPT_ideal_exec_hComBitOTWord_typedPush_execCut`: asymptotic `Profile.execCut` and closed
  `IsPPT` lifts for `hComBitOTWordProtocol`.
* `eval_run_hCom0HonestEnv_typedPush`: honest-run completion (`PMF.pure (some true)`) of
  `hComProtocol0Word` and `fHComWord 0 cap` with `hComSim0Word` at `C = ∅`.

## Scope and model boundary

Wrapper-only: every statement quantifies strictly over embedded pull-model wrappers
(`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) in `ucTypedPushSystem`, not native `PushComponent`
adversaries or `EnvComponent` environments, and claims no equivalence with interactive Turing
machine UC [Canetti2020]. All results inherit the two-party (`Fin 2`), single-session,
static-corruption (`C : Finset (Fin 2)`), inline authenticated outer-channel model of
`HCom.WordExecCut` and `HCom.BitOTExecCut` (with `fotFixedLen` hybrid for `hComProtocol0Word` and
nested `fot Bool` hybrid for `hComBitOTWordProtocol`). General `Profile.execCut` lifts retain
`SteadyAdversaryAdmissible` and polynomial-time unary environment `WordInterface.requestCost`
bounds; `hComWord_typedPush_*` `IsPPT` lifts drop `SteadyAdversaryAdmissible` (matching
`HCom.WordExecCut`), while `hComBitOTWord_typedPush_*` `IsPPT` lifts inherit
`hComBitOTExecCutSource` eligibility from `HCom.BitOTExecCut`. `Computational.Close` quantifies over
uniform strict-PPT auxiliary-input samplers, and `IsPPT` output laws are transferred through
equality of distributions (`eval_exec_ucTypedPushSystem`) rather than a Turing machine running the
push scheduler directly. External-query budgets `{tA}` / `hAq` appear strictly inside
`Computational.Close` (and the advantage clause of `hComWord_typedPush_execCut_concrete_bound`) and
never gate target eligibility or `Tests` admission. The synchronous pull-bridge barrier
`ucPullBridgeFuel` is sufficient rather than minimal on arbitrary environments; for
`hCom0HonestEnv`, `ucPullBridgeFuel (4 * κ + 17) 1` suffices for both real and ideal runs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.1.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC HCom Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete pointwise bounds and `Game.IndistinguishableWithin` transfers -/

/-- Concrete `ucTypedPushSystem` realization of `fHComWord 0 cap` by `hComProtocol0Word cap`:
once fuels meet `ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * hComSimExtQueries C)`, both
runs have zero timeout probability, advantage at most `(κ + 1) * 2⁻¹ ^ κ`, and exact equality
whenever `0 ∉ C ∨ 1 ∈ C`. -/
theorem hComWord_typedPush_concrete_bound (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * hComSimExtQueries C) ≤ fuelI) :
    let real := ucTypedPushSystem (hComProtocol0Word cap) A C Z κ
    let ideal := ucTypedPushSystem (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A)
      C Z κ
    (run real z fuelR).eval none = 0 ∧ (run ideal z fuelI).eval none = 0 ∧
      Game.advantage (exec real z fuelR).eval (exec ideal z fuelI).eval ≤
        ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      (((0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C) →
        (exec real z fuelR).eval = (exec ideal z fuelI).eval) := by
  have hS := hA.comp ((hComSim0Word_isExtQueryBounded_iff cap κ C _).mpr le_rfl)
  have hr := eval_exec_ucTypedPushSystem (hComProtocol0Word cap) A C Z κ z hZ hA hfuelR
  have hi := eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol
    (compSim (hComSim0Word cap) A) C Z κ z hZ hS hfuelI
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuelR,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuelI, ?_, fun hC => ?_⟩
  · rw [hr, hi]
    exact advantage_hComProtocol0Word_compSim_le cap A C Z κ z
  · rw [hr, hi, exec_eq_exec_dummy, exec_compSim, eval_exec_hComProtocol0Word_eq,
      eval_exec_fHComWord_hComSim0Word_eq]
    exact eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hC _ κ z

/-- Exact `0`-error dummy `ucTypedPushGame` lift for `hComProtocol0Word cap` vs. `fHComWord 0 cap`
whenever `Within` enforces `0 ∉ C ∨ 1 ∈ C`, using separate real and ideal `ucPullBridgeFuel`
schedules. -/
theorem hComWord_exact_dummy_typedPush_indistinguishableWithin {Resource : Type*} (cap : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∉ test.corrupted ∨ (1 : Fin 2) ∈ test.corrupted)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComProtocol0Word cap) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComSim0Word cap) fuelI)
      Within (fun _ _ => 0) := fun κ r test hw => by
  simp only [ucTypedPushGame, typedPushGame,
    eval_exec_ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) test.corrupted
      test.env κ test.aux (hZ κ r test hw) (Machine.isExtQueryBounded_id _) (hfuelR κ r test hw),
    eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) test.corrupted
      test.env κ test.aux (hZ κ r test hw)
      ((hComSim0Word_isExtQueryBounded_iff cap κ _ _).mpr le_rfl) (hfuelI κ r test hw),
    eval_exec_hComProtocol0Word_eq, eval_exec_fHComWord_hComSim0Word_eq,
    eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (hC κ r test hw),
    Game.advantage_self, le_rfl]

/-- Unconditional concrete dummy `ucTypedPushGame` lift for `hComProtocol0Word cap` vs.
`fHComWord 0 cap` within `(κ + 1) * 2⁻¹ ^ κ` across all static corruption sets `C`. -/
theorem hComWord_dummy_typedPush_indistinguishableWithin {Resource : Type*} (cap : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComProtocol0Word cap) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComSim0Word cap) fuelI)
      Within (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => advantage_hComProtocol0Word_dummy_le cap t.corrupted t.env κ t.aux)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw,
      (hComSim0Word_isExtQueryBounded_iff cap κ _ _).mpr le_rfl, hfuelI κ r t hw⟩)

/-- Unconditional concrete general-adversary `ucTypedPushGame` lift for `hComProtocol0Word cap` vs.
`fHComWord 0 cap` within `(κ + 1) * 2⁻¹ ^ κ` across all static corruption sets `C`. -/
theorem hComWord_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (cap : ℕ → ℕ) (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComProtocol0Word cap) A fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A) fuelI)
      Within (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := fun κ r t hw =>
  (hComWord_typedPush_concrete_bound cap A t.corrupted t.env κ t.aux (hZ κ r t hw)
    (hA κ t.corrupted) (hfuelR κ r t hw) (hfuelI κ r t hw)).2.2.1

/-- Concrete `ucTypedPushSystem` realization of `fHComWord 0 cap` directly over nested dynamic-SID
`fot Bool` by `hComBitOTWordProtocol cap`: zero timeout probability, advantage at most
`max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`, and exact equality whenever `0 ∈ C ↔ 1 ∈ C`. -/
theorem hComBitOTWord_typedPush_concrete_bound (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * hComSimExtQueries C) ≤ fuelI) :
    let real := ucTypedPushSystem (hComBitOTWordProtocol cap) A C Z κ
    let ideal := ucTypedPushSystem (fHComWord 0 cap).toProtocol
      (compSim (hComBitOTSimWord cap) A) C Z κ
    (run real z fuelR).eval none = 0 ∧ (run ideal z fuelI).eval none = 0 ∧
      Game.advantage (exec real z fuelR).eval (exec ideal z fuelI).eval ≤
        ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      (((0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C) →
        (exec real z fuelR).eval = (exec ideal z fuelI).eval) := by
  have hS := hA.comp ((hComBitOTSimWord_isExtQueryBounded_iff cap κ C _).mpr le_rfl)
  have hr := eval_exec_ucTypedPushSystem (hComBitOTWordProtocol cap) A C Z κ z hZ hA hfuelR
  have hi := eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol
    (compSim (hComBitOTSimWord cap) A) C Z κ z hZ hS hfuelI
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuelR,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuelI, ?_, fun hC => ?_⟩
  · rw [hr, hi]
    exact advantage_hComBitOTWord_compSim_le cap A C Z κ z
  · rw [hr, hi, exec_eq_exec_dummy, exec_compSim]
    exact eval_exec_hComBitOTWord_dummy_eq cap hC _ κ z

/-- Exact `0`-error dummy `ucTypedPushGame` lift for `hComBitOTWordProtocol cap` vs.
`fHComWord 0 cap` whenever `Within` enforces `0 ∈ C ↔ 1 ∈ C`. -/
theorem hComBitOTWord_exact_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    (cap : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test →
      ((0 : Fin 2) ∈ test.corrupted ↔ (1 : Fin 2) ∈ test.corrupted))
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) fuelI)
      Within (fun _ _ => 0) := fun κ r test hw => by
  simp only [ucTypedPushGame, typedPushGame,
    eval_exec_ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) test.corrupted
      test.env κ test.aux (hZ κ r test hw) (Machine.isExtQueryBounded_id _) (hfuelR κ r test hw),
    eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) test.corrupted
      test.env κ test.aux (hZ κ r test hw)
      ((hComBitOTSimWord_isExtQueryBounded_iff cap κ _ _).mpr le_rfl) (hfuelI κ r test hw),
    eval_exec_hComBitOTWord_dummy_eq cap (hC κ r test hw), Game.advantage_self, le_rfl]

/-- Unconditional concrete dummy `ucTypedPushGame` lift for `hComBitOTWordProtocol cap` vs.
`fHComWord 0 cap` within `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` across all static corruption sets `C`. -/
theorem hComBitOTWord_dummy_typedPush_indistinguishableWithin {Resource : Type*} (cap : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) fuelI)
      Within (fun κ _ => ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => advantage_hComBitOTWord_dummy_le cap t.corrupted t.env κ t.aux)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw,
      (hComBitOTSimWord_isExtQueryBounded_iff cap κ _ _).mpr le_rfl, hfuelI κ r t hw⟩)

/-- Unconditional concrete general-adversary `ucTypedPushGame` lift for `hComBitOTWordProtocol cap`
vs. `fHComWord 0 cap` within `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` across all static corruption sets `C`.
-/
theorem hComBitOTWord_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (cap : ℕ → ℕ)
    (A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 HComInput HComOutput AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * hComSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (hComBitOTWordProtocol cap) A fuelR)
      (ucTypedPushGame (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) A) fuelI)
      Within (fun κ _ => ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := fun κ r t hw =>
  (hComBitOTWord_typedPush_concrete_bound cap A t.corrupted t.env κ t.aux (hZ κ r t hw)
    (hA κ t.corrupted) (hfuelR κ r t hw) (hfuelI κ r t hw)).2.2.1

/-! ### 2. `Profile.execCut` and closed uniform strict-PPT (`IsPPT`) lifts -/

/-- `Computational.RuntimeBudget`-indexed concrete transfer for `hComProtocol0Word cap` into
`hComExecCutRuntimeTarget cap control`: target test admission is unconditional on external-query
bounds, and the sampled `ucTypedPushSystem` advantage is at most `(κ + 1) * 2⁻¹ ^ κ` once fuels
meet `ucPullBridgeFuel` on the sampler's support. -/
theorem hComWord_typedPush_execCut_concrete_bound {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) {κ : ℕ}
    {b : Computational.RuntimeBudget} {C : Finset (Fin 2)}
    {Z : Environment 2 HComInput HComOutput Q R} {draw : Computational.Sampler}
    (hT : (hComExecCutRuntimeSource control).tester κ b A C Z draw) :
    (hComExecCutRuntimeTarget cap control).tester κ b (compSim (hComSim0Word cap) A) C Z draw ∧
      ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : List Bool → ℕ},
        (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
        (A κ C).IsExtQueryBounded tA →
        (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z) →
        (∀ z ∈ (draw κ).eval.support,
          ucPullBridgeFuel (bZ z) (tA * hComSimExtQueries C) ≤ fuelI z) →
        Game.advantage
          (Computational.sampled (fun κ' z => exec
            (ucTypedPushSystem (hComProtocol0Word cap) A C Z κ') z (fuelR z)) draw κ)
          (Computational.sampled (fun κ' z => exec
            (ucTypedPushSystem (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A) C Z κ')
            z (fuelI z)) draw κ) ≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
  ⟨(hComWord_execCut_concreteWitness hcap control hA).carry κ b C Z draw hT,
    fun hZq hAq hfR hfI => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      (hComWord_typedPush_concrete_bound cap A C Z κ z (hZq z hz) hAq (hfR z hz)
        (hfI z hz)).2.2.1⟩

/-- Execution-capped dummy-adversary lift of `hComWord_execCut_dummy_witness` into
`ucTypedPushSystem` (`hComBitOTExecCutTarget` is the shared ideal `fHComWord 0 cap` target from
`HCom.WordExecCut`), with target eligibility and `Tests` admission ungated by query bounds and
separate real/ideal fuels inside `Computational.Close`. -/
theorem hComWord_typedPush_dummy_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    let outer := hComRealNetPort
    (hComBitOTExecCutTarget cap outer).Eligible outer (hComSim0Word cap) ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)),
        (hComExecCutSource outer).Tests hcomPartyPort outer (dummyAdversary 2 _ _) C Z →
        (hComBitOTExecCutTarget cap outer).Tests hcomPartyPort outer (hComSim0Word cap) C Z ∧
        ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (hComSimExtQueries C) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => exec (ucTypedPushSystem (hComProtocol0Word cap)
              (dummyAdversary 2 _ _) C Z κ) z (fuelR κ z))
            (fun κ z => exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
              (hComSim0Word cap) C Z κ) z (fuelI κ z)) :=
  let w := hComWord_execCut_dummy_witness hcap
  ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => (hComSim0Word_isExtQueryBounded_iff cap κ C _).mpr le_rfl) hfR hfI⟩⟩

/-- Execution-capped general-adversary lift of `hComWord_execCut_admissible_witness` into
`ucTypedPushSystem` (`hComBitOTExecCutTarget` is the shared ideal `fHComWord 0 cap` target from
`HCom.WordExecCut`), with `{tA}` / `hAq` strictly inside `Computational.Close` (never gating
target eligibility or `Tests` admission). -/
theorem hComWord_typedPush_admissible_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) :
    let S := compSim (hComSim0Word cap) A
    (hComBitOTExecCutTarget cap control).Eligible control S ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R),
        (hComExecCutSource control).Tests hcomPartyPort control A C Z →
        (hComBitOTExecCutTarget cap control).Tests hcomPartyPort control S C Z ∧
        ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * hComSimExtQueries C) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => exec (ucTypedPushSystem (hComProtocol0Word cap) A C Z κ) z (fuelR κ z))
            (fun κ z => exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol S C Z κ)
              z (fuelI κ z)) :=
  let w := hComWord_execCut_admissible_witness hcap control hA
  ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hAq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp ((hComSim0Word_isExtQueryBounded_iff cap κ C _).mpr le_rfl))
      hfR hfI⟩⟩

/-- Closed uniform strict-PPT output law for fueled real `hComProtocol0Word cap` runs in
`ucTypedPushSystem` without requiring `SteadyAdversaryAdmissible` (transferred via
`eval_exec_ucTypedPushSystem`, not a TM executing the push scheduler directly). -/
theorem isPPT_real_exec_hComWord_typedPush_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (hComProtocol0Word cap) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_hComWord_execCut hcap control hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (hComProtocol0Word cap) A C Z κ z (hZq κ z) (hAq κ)
      (hfuel κ z)).symm

/-- Closed uniform strict-PPT output law for fueled ideal `fHComWord 0 cap` runs with
`compSim (hComSim0Word cap) A` in `ucTypedPushSystem` without requiring
`SteadyAdversaryAdmissible` (transferred via `eval_exec_ucTypedPushSystem`). -/
theorem isPPT_ideal_exec_hComWord_typedPush_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * hComSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
        (compSim (hComSim0Word cap) A) C Z κ) z (fuel κ z) :=
  (isPPT_ideal_exec_hComWord_execCut hcap control hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A)
      C Z κ z (hZq κ z)
      ((hAq κ).comp ((hComSim0Word_isExtQueryBounded_iff cap κ C _).mpr le_rfl))
      (hfuel κ z)).symm

/-- Execution-capped dummy-adversary lift of `hComBitOTWord_execCut_dummy_witness` into
`ucTypedPushSystem`, with target eligibility and `Tests` admission ungated by query bounds and
separate real/ideal fuels inside `Computational.Close`. -/
theorem hComBitOTWord_typedPush_dummy_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    let outer := hComBitOTRoutedNetPort
    (hComBitOTExecCutTarget cap outer).Eligible outer (hComBitOTSimWord cap) ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
          (RoutedNetR HComOutput HComBitOTCompNetR)),
        (hComBitOTExecCutSource outer).Tests hcomPartyPort outer (dummyAdversary 2 _ _) C Z →
        (hComBitOTExecCutTarget cap outer).Tests hcomPartyPort outer (hComBitOTSimWord cap) C Z ∧
        ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (hComSimExtQueries C) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => exec (ucTypedPushSystem (hComBitOTWordProtocol cap)
              (dummyAdversary 2 _ _) C Z κ) z (fuelR κ z))
            (fun κ z => exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
              (hComBitOTSimWord cap) C Z κ) z (fuelI κ z)) :=
  let w := hComBitOTWord_execCut_dummy_witness hcap
  ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => (hComBitOTSimWord_isExtQueryBounded_iff cap κ C _).mpr le_rfl) hfR hfI⟩⟩

/-- Execution-capped general-adversary lift of `hComBitOTWord_execCut_admissible_witness` into
`ucTypedPushSystem`, with `{tA}` / `hAq` strictly inside `Computational.Close` (never gating
target eligibility or `Tests` admission). -/
theorem hComBitOTWord_typedPush_admissible_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) :
    let S := compSim (hComBitOTSimWord cap) A
    (hComBitOTExecCutTarget cap control).Eligible control S ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R),
        (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z →
        (hComBitOTExecCutTarget cap control).Tests hcomPartyPort control S C Z ∧
        ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * hComSimExtQueries C) ≤ fuelI κ z) →
          Computational.Close
            (fun κ z => exec (ucTypedPushSystem (hComBitOTWordProtocol cap) A C Z κ)
              z (fuelR κ z))
            (fun κ z => exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol S C Z κ)
              z (fuelI κ z)) :=
  let w := hComBitOTWord_execCut_admissible_witness hcap control hA
  ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hAq hfR hfI =>
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp ((hComBitOTSimWord_isExtQueryBounded_iff cap κ C _).mpr le_rfl))
      hfR hfI⟩⟩

/-- Closed uniform strict-PPT output law for fueled real `hComBitOTWordProtocol cap` runs in
`ucTypedPushSystem` (transferred via `eval_exec_ucTypedPushSystem`; inherits
`hComBitOTExecCutSource` eligibility from `HCom.BitOTExecCut`). -/
theorem isPPT_real_exec_hComBitOTWord_typedPush_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (hComBitOTWordProtocol cap) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_hComBitOTWord_execCut hcap control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (hComBitOTWordProtocol cap) A C Z κ z (hZq κ z) (hAq κ)
      (hfuel κ z)).symm

/-- Closed uniform strict-PPT output law for fueled ideal `fHComWord 0 cap` runs with
`compSim (hComBitOTSimWord cap) A` in `ucTypedPushSystem` (transferred via
`eval_exec_ucTypedPushSystem`; inherits `hComBitOTExecCutSource` eligibility). -/
theorem isPPT_ideal_exec_hComBitOTWord_typedPush_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * hComSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
        (compSim (hComBitOTSimWord cap) A) C Z κ) z (fuel κ z) :=
  (isPPT_ideal_exec_hComBitOTWord_execCut hcap control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) A)
      C Z κ z (hZq κ z)
      ((hAq κ).comp ((hComBitOTSimWord_isExtQueryBounded_iff cap κ C _).mpr le_rfl))
      (hfuel κ z)).symm

/-! ### 3. Honest-run completion in `ucTypedPushSystem` -/

private theorem hCom0DeliverSubLoop_isQueryBounded :
    ∀ k, ProbOracleComp.IsQueryBounded (hCom0DeliverSubLoop k) k
  | 0 => .pure () 0
  | k + 1 =>
    ((hCom0DeliverSubLoop_isQueryBounded k).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega)

private theorem hCom0HonestEnv_isQueryBounded (id₀ id₁ : ℕ) (b₀ b₁ : Bool) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded (hCom0HonestEnv id₀ id₁ b₀ b₁ κ z) (4 * κ + 17) := by
  have hqb {α : Type} {q : _} {k : HComExecSpec q → ProbOracleComp HComExecSpec α} {n : ℕ}
      (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) n) :
      ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) :=
    ((ProbOracleComp.IsQueryBounded.query q).bind hk).mono (Nat.add_comm 1 n).le
  have hloop := hCom0DeliverSubLoop_isQueryBounded (4 * κ)
  dsimp only [hCom0HonestEnv, queryParty, queryAdv]
  refine hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ => ?_
  refine (hloop.bind fun _ =>
    hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ =>
    hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ => hqb fun _ =>
    hqb fun _ => .pure _ 0).mono (by omega)

/-- Honest-run completion in `ucTypedPushSystem`: at `C = ∅` and distinct slots `id₀, id₁ < cap κ`,
`hCom0HonestEnv` (`4 * κ + 17` queries) finishes with `PMF.pure (some true)` on both
`hComProtocol0Word cap` (with `dummyAdversary`) and `(fHComWord 0 cap).toProtocol` (with
`hComSim0Word cap`) once both fuels meet `ucPullBridgeFuel (4 * κ + 17) 1` (sufficient, not
minimal). -/
theorem eval_run_hCom0HonestEnv_typedPush (cap : ℕ → ℕ) {id₀ id₁ : ℕ} (b₀ b₁ : Bool) (κ : ℕ)
    (z : List Bool) (h0 : id₀ < cap κ) (h1 : id₁ < cap κ) (hne : id₀ ≠ id₁)
    {fuelR fuelI : ℕ} (hfuelR : ucPullBridgeFuel (4 * κ + 17) 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel (4 * κ + 17) 1 ≤ fuelI) :
    (run (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅
        (hCom0HonestEnv id₀ id₁ b₀ b₁) κ) z fuelR).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) ∅
        (hCom0HonestEnv id₀ id₁ b₀ b₁) κ) z fuelI).eval = PMF.pure (some true) := by
  have hZ := hCom0HonestEnv_isQueryBounded id₀ id₁ b₀ b₁ κ z
  have hS : (hComSim0Word cap κ ∅).IsExtQueryBounded 1 := by
    simpa [hComSimExtQueries] using (hComSim0Word_isExtQueryBounded_iff cap κ ∅ _).mpr le_rfl
  have hreal := eval_exec_hCom0HonestEnv cap b₀ b₁ κ z h0 h1 hne
  refine ⟨?_, ?_⟩
  · rw [eval_run_ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅ _ κ z hZ
        (Machine.isExtQueryBounded_id _) hfuelR, eval_exec_hComProtocol0Word_eq, hreal,
      PMF.pure_map]
  · rw [eval_run_ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) ∅ _ κ z hZ hS
        hfuelI, eval_exec_fHComWord_hComSim0Word_eq,
      ← eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (Or.inl (Finset.notMem_empty 0)),
      hreal, PMF.pure_map]

/-! ### 4. Closed non-vacuity and boundary witnesses -/

-- Exact `hComSimExtQueries` values across all four static corruption sets and tightness at `κ = 0`.
private example :
    hComSimExtQueries {0, 1} = 0 ∧ hComSimExtQueries ∅ = 1 ∧
      hComSimExtQueries {1} = 1 ∧ hComSimExtQueries {0} = 2 ∧
      ¬ (hComSim0Word (fun _ => 0) 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (hComBitOTSimWord (fun _ => 0) 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (hComSim0Word (fun _ => 0) 0 {1}).IsExtQueryBounded 0 ∧
      ¬ (hComBitOTSimWord (fun _ => 0) 0 ∅).IsExtQueryBounded 0 :=
  ⟨by simp [hComSimExtQueries], by simp [hComSimExtQueries],
    by simp [hComSimExtQueries], by simp [hComSimExtQueries],
    by simp [hComSim0Word_isExtQueryBounded_iff, hComSimExtQueries],
    by simp [hComBitOTSimWord_isExtQueryBounded_iff, hComSimExtQueries],
    by simp [hComSim0Word_isExtQueryBounded_iff, hComSimExtQueries],
    by simp [hComBitOTSimWord_isExtQueryBounded_iff, hComSimExtQueries]⟩

-- Asymmetric `sendCommit` thresholds at probe parameter `2` (`3` queries total:
-- `ucPullBridgeFuel 3 0 < 11`, `ucPullBridgeFuel 3 1 = 13`), `C = ∅`, `κ = 0` for
-- `hComProtocol0Word`: advantage `1` in both truncation directions (`(11, 11)` and `(13, 10)`).
private example :
    let cap : ℕ → ℕ := fun _ => 2
    let Z : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) :=
      hComSendCommitProbeEnv 2
    Game.advantage
        (exec (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅ Z 0) [] 11).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) ∅ Z 0)
          [] 11).eval = 1 ∧
      Game.advantage
        (exec (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅ Z 0) [] 13).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) ∅ Z 0)
          [] 10).eval = 1 ∧
      ucPullBridgeFuel 3 0 < 11 := by
  intro cap Z
  have hw := hComWord_typedPush_sendCommit_fuel_sharpness cap (Finset.notMem_empty 0) 2 0 []
  refine ⟨?_, ?_, by decide⟩
  · convert hw.2.2.2.2.1 11 11 (by omega) (by omega)
  · convert hw.2.2.2.2.2 13 10 (by omega) (by omega)

-- Asymmetric `sendCommit` thresholds at probe parameter `2` (`3` queries total:
-- `ucPullBridgeFuel 3 0 < 11`, `ucPullBridgeFuel 3 1 = 13`), `C = ∅`, `κ = 0` for
-- `hComBitOTWordProtocol`: advantage `1` at `(11, 11)` and advantage `0` at `(13, 11)`.
private example :
    let cap : ℕ → ℕ := fun _ => 2
    let Zb : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR) :=
      hComSendCommitProbeEnv 2
    Game.advantage
        (exec (ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) ∅ Zb 0)
          [] 11).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) ∅ Zb 0)
          [] 11).eval = 1 ∧
      Game.advantage
        (exec (ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) ∅ Zb 0)
          [] 13).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) ∅ Zb 0)
          [] 11).eval = 0 := by
  intro cap Zb
  have hb := hComBitOTWord_typedPush_sendCommit_fuel_sharpness cap (Finset.notMem_empty 0) 2 0 []
  have h4 := advantage_typedPushGame_of_eval_run_eq_pure (hb.2.2.2.1 13 (by omega))
    (hb.2.1 11 (by omega))
  dsimp only [typedPushGame, Option.getD] at h4
  rw [ite_eq_left rfl] at h4
  refine ⟨?_, ?_⟩
  · convert hb.2.2.2.2.1 11 11 (by omega) (by omega)
  · convert h4

-- Concrete statistical bound (`≤ 1 / 2`) at `κ = 3`, `cap = fun κ => κ + 2` for
-- `hComProtocol0Word`.
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    Game.advantage
        (exec (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) {0}
          (repeatPushProbeEnv (.inr (.outer .startCommitterSetup)) 1) 3) [] 5).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) {0}
          (repeatPushProbeEnv (.inr (.outer .startCommitterSetup)) 1) 3) [] 7).eval ≤ 1 / 2 := by
  intro cap
  let q : RoutedNetQ 2 HComInput HComCompNetQ := .inr (.outer .startCommitterSetup)
  have h1 := hComWord_dummy_typedPush_indistinguishableWithin cap
    (Within := fun κ (_ : Unit) t =>
      κ = 3 ∧ t.corrupted = {0} ∧ t.env = repeatPushProbeEnv q 1 ∧ t.aux = [])
    (bZ := fun _ _ => 1) (fuelR := fun _ _ => 5) (fuelI := fun _ _ => 7)
    (fun κ _ t ⟨hκ, _, hE, ha⟩ => by
      rw [hκ, hE, ha]
      exact (repeatPushProbeEnv_isQueryBounded q 1 3 []).of_le fun op => by cases op <;> simp)
    (fun _ _ _ _ => by decide)
    (fun _ _ _ ⟨_, hC, _, _⟩ => by
      rw [hC]
      simp [ucPullBridgeFuel, hComSimExtQueries])
    3 () ⟨{0}, repeatPushProbeEnv q 1, []⟩ ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [ucTypedPushGame, typedPushGame] at h1
  refine le_trans ?_ (by norm_num : ((3 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 3 ≤ 1 / 2)
  convert h1

-- Concrete statistical bound (`≤ 3 / 4`) at `κ = 3`, `cap = fun κ => κ + 2` for
-- `hComBitOTWordProtocol`.
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    Game.advantage
        (exec (ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) {1}
          (repeatPushProbeEnv (.inr (.outer .startCommitterSetup)) 1) 3) [] 5).eval
        (exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) {1}
          (repeatPushProbeEnv (.inr (.outer .startCommitterSetup)) 1) 3) [] 5).eval ≤ 3 / 4 := by
  intro cap
  let qb : RoutedNetQ 2 HComInput HComBitOTCompNetQ := .inr (.outer .startCommitterSetup)
  have h2 := hComBitOTWord_dummy_typedPush_indistinguishableWithin cap
    (Within := fun κ (_ : Unit) t =>
      κ = 3 ∧ t.corrupted = {1} ∧ t.env = repeatPushProbeEnv qb 1 ∧ t.aux = [])
    (bZ := fun _ _ => 1) (fuelR := fun _ _ => 5) (fuelI := fun _ _ => 5)
    (fun κ _ t ⟨hκ, _, hE, ha⟩ => by
      rw [hκ, hE, ha]
      exact (repeatPushProbeEnv_isQueryBounded qb 1 3 []).of_le fun op => by cases op <;> simp)
    (fun _ _ _ _ => by decide)
    (fun _ _ _ ⟨_, hC, _, _⟩ => by
      rw [hC]
      simp [ucPullBridgeFuel, hComSimExtQueries])
    3 () ⟨{1}, repeatPushProbeEnv qb 1, []⟩ ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [ucTypedPushGame, typedPushGame] at h2
  refine le_trans ?_ (by norm_num : ((max (3 + 1) (2 * 3) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 3 ≤ 3 / 4)
  convert h2

-- Honest-run completion on `hCom0HonestEnv` at `cap = fun _ => 4`, `κ = 1`, `fuel = 85`.
private example :
    (run (ucTypedPushSystem (hComProtocol0Word fun _ => 4) (dummyAdversary 2 _ _) ∅
        (hCom0HonestEnv 0 2 true false) 1) [] 85).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fHComWord 0 fun _ => 4).toProtocol (hComSim0Word fun _ => 4) ∅
        (hCom0HonestEnv 0 2 true false) 1) [] 85).eval = PMF.pure (some true) :=
  eval_run_hCom0HonestEnv_typedPush (fun _ => 4) (id₀ := 0) (id₁ := 2) true false 1 []
    (by decide) (by decide) (by decide) (fuelR := 85) (fuelI := 85) (by decide) (by decide)

-- Non-trivial querying (`κ + 1` adversary queries) strict-PPT `execCut` and `IsPPT` witnesses at
-- scaling capacity `cap κ = κ` across every static corruption set `C`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let q : RoutedNetQ 2 HComInput HComCompNetQ := .inr (.outer .startCommitterSetup)
    let qb : RoutedNetQ 2 HComInput HComBitOTCompNetQ := .inr (.outer .startCommitterSetup)
    let Z : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) := fun κ _ =>
      OracleComp.iterate (κ + 1) (fun _ => (fun _ => ([] : List Bool)) <$> queryAdv q) [true] >>=
        fun _ => pure true
    let Zb : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR) :=
      fun κ _ =>
        OracleComp.iterate (κ + 1) (fun _ => (fun _ => ([] : List Bool)) <$> queryAdv qb) [true] >>=
          fun _ => pure true
    let fR := fun κ (_ : List Bool) => ucPullBridgeFuel (κ + 1) 1
    let fI := fun κ (_ : List Bool) => ucPullBridgeFuel (κ + 1) (hComSimExtQueries C)
    IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ) z (fR κ z)) ∧
      IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
          (compSim (hComSim0Word cap) (dummyAdversary 2 _ _)) C Z κ) z (fI κ z)) ∧
      Computational.Close
        (fun κ z =>
          exec (ucTypedPushSystem (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ) z (fR κ z))
        (fun κ z =>
          exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ) z (fI κ z))
      ∧ IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Zb κ)
          z (fR κ z)) ∧
      IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol
          (compSim (hComBitOTSimWord cap) (dummyAdversary 2 _ _)) C Zb κ) z (fI κ z)) ∧
      Computational.Close
        (fun κ z =>
          exec (ucTypedPushSystem (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Zb κ)
            z (fR κ z))
        (fun κ z =>
          exec (ucTypedPushSystem (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C Zb κ)
            z (fI κ z)) := by
  intro cap q qb Z Zb fR fI
  have hcap : ComputableInPolyTime cap encUnary encUnary := ComputableInPolyTime.id'
  have hZ : Z.IsPPT hcomPartyPort hComRealNetPort :=
    isPPT_echoEnv hcomPartyPort hComRealNetPort (fun _ => q) (fun _ => [])
      (fun _ => hComRealNetPort.query q) (fun _ => []) (.const _) (.const _)
      (fun _ => Nat.zero_le _) (fun _ => rfl) (fun _ => rfl)
  have hZb : Zb.IsPPT hcomPartyPort hComBitOTRoutedNetPort :=
    isPPT_echoEnv hcomPartyPort hComBitOTRoutedNetPort (fun _ => qb) (fun _ => [])
      (fun _ => hComBitOTRoutedNetPort.query qb) (fun _ => []) (.const _) (.const _)
      (fun _ => Nat.zero_le _) (fun _ => rfl) (fun _ => rfl)
  have hZq κ z : ProbOracleComp.IsQueryBounded (Z κ z) (κ + 1) :=
    ((OracleComp.IsCostBounded.iterate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) (κ + 1) [true]).bind fun _ => .pure true 0).mono
        (by omega)
  have hZbq κ z : ProbOracleComp.IsQueryBounded (Zb κ z) (κ + 1) :=
    ((OracleComp.IsCostBounded.iterate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) (κ + 1) [true]).bind fun _ => .pure true 0).mono
        (by omega)
  have hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort hComRealNetPort).requestCost (Z κ z) (B (κ, z)) := by
    let c := (hComRealNetPort.query q).length + 1
    refine ⟨fun x => (x.1 + 1) * c, by realize_ppt, fun κ _ => ?_⟩
    exact ((OracleComp.IsCostBounded.iterate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := (WordInterface.exec hcomPartyPort
        hComRealNetPort).requestCost) (.inr (.inr q)))) (κ + 1) [true]).bind fun _ =>
        .pure true 0).mono (by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, c])
  have hcostb : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort hComBitOTRoutedNetPort).requestCost (Zb κ z) (B (κ, z)) :=
    by
    let c := (hComBitOTRoutedNetPort.query qb).length + 1
    refine ⟨fun x => (x.1 + 1) * c, by realize_ppt, fun κ _ => ?_⟩
    exact ((OracleComp.IsCostBounded.iterate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := (WordInterface.exec hcomPartyPort
        hComBitOTRoutedNetPort).requestCost) (.inr (.inr qb)))) (κ + 1) [true]).bind fun _ =>
        .pure true 0).mono (by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, c])
  have hD := hComSource_eligible_dummy
  have hDb := hComBitOTSource_eligible_dummy
  exact ⟨isPPT_real_exec_hComWord_typedPush_execCut hcap hComRealNetPort hD.1
      hD.2.requestCostBounded C hZ hcost hZq (fun _ => Machine.isExtQueryBounded_id _)
      (fun _ _ => le_rfl),
    isPPT_ideal_exec_hComWord_typedPush_execCut hcap hComRealNetPort hD.1
      hD.2.requestCostBounded C hZ hcost hZq (fun _ => Machine.isExtQueryBounded_id _)
      (fun _ _ => by simp [fI]),
    ((hComWord_typedPush_dummy_execCut hcap).2 C Z ⟨hZ, hcost⟩).2 hZq
      (fun _ _ => le_rfl) (fun _ _ => le_rfl),
    isPPT_real_exec_hComBitOTWord_typedPush_execCut hcap hComBitOTRoutedNetPort hDb C ⟨hZb, hcostb⟩
      hZbq (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => le_rfl),
    isPPT_ideal_exec_hComBitOTWord_typedPush_execCut hcap hComBitOTRoutedNetPort hDb C
      ⟨hZb, hcostb⟩ hZbq (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by simp [fI]),
    ((hComBitOTWord_typedPush_dummy_execCut hcap).2 C Zb ⟨hZb, hcostb⟩).2 hZbq
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)⟩

end Cslib.Crypto.Protocols.UC.TypedPush

end
