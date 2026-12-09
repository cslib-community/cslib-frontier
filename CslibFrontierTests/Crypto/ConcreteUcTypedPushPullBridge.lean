/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Languages.Probabilistic.Rational
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `UC.TypedPush.PullBridgeConcrete`

Exercises concrete sampling-call budgets (`ucPullBridgeFuel`, `ucPullBridgeFuel_mono`,
`isQueryBounded_advance`, `isBounded_ucProtoComp`, `isQueryBounded_ucEnvComp_handle`,
`isQueryBounded_ucAdvComp_handle`, `isQueryBounded_step_ucTypedPushSystem`,
`isQueryBounded_run_ucTypedPushSystem`), arbitrary-fuel
`CloseTo` and `{Resource := ULift.{1} ℕ}` partial-fuel / external-query / `UC.compose` transfers
in non-reflexive `< 1` statistical regimes (`closeTo_exec_ucTypedPushSystem_ucExec`,
`closeTo_exec_ucTypedPushSystem_of_ucExec`, `eval_run_ucTypedPushSystem_none_eq_zero`,
`pullBridgeGame_indistinguishableWithin_ucGame_of_timeout`,
`pullBridgeGame_indistinguishableWithin_of_timeout`,
`pullBridgeGame_indistinguishableWithin_of_extQueries`,
`pullBridgeGame_compose_dummy_indistinguishableWithin`), and parametric off-by-one `= 1` plus
interior fractional `= p` sharpness refutations via `Game.IndistinguishableWithin.not_of_lt`
across both `C = ∅` and `C = {(0 : Fin 1)}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcTypedPushPullBridge

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Non-reflexive `< 1` coin protocol for distinct-protocol transfers -/

private def coinEchoProto (p : ℚ) : Protocol 1 Unit Bool Bool Bool :=
  fun _ _ =>
    { State := Bool
      init := ProbComp.bernoulliRat p
      handle := fun
        | .inl (_, ()) => get >>= fun b => pure (some b)
        | .inr q => pure (!q) }

private theorem coinEchoProto_init_closeTo {p₁ p₂ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₂1 : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    CloseTo (ProbComp.bernoulliRat p₁).eval (ProbComp.bernoulliRat p₂).eval
      (Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ) : ℝ≥0∞) := by
  rw [Game.closeTo_iff_coe_advantage_le]
  have heq : Game.advantage (ProbComp.bernoulliRat p₁).eval (ProbComp.bernoulliRat p₂).eval =
      Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ) := by
    apply NNReal.eq
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp₁0 (hle.trans hp₂1),
      ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc (hp₁0.trans hle) hp₂1,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub,
      Real.coe_toNNReal _ (by exact_mod_cast sub_nonneg.mpr hle)]
    push_cast
    rfl
  rw [heq]

private theorem closeTo_exec_coinEchoProto {p₁ p₂ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₂1 : p₂ ≤ 1) (hle : p₁ ≤ p₂)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Bool Bool AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    CloseTo (UC.exec (coinEchoProto p₁) A C Z κ z).eval
      (UC.exec (coinEchoProto p₂) A C Z κ z).eval
      (Real.toNNReal ((p₂ - p₁ : ℚ) : ℝ) : ℝ≥0∞) := by
  have hrun : ∀ (prog : ProbOracleComp (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Bool)
        (RoutedNetR Bool Bool)) Bool) (b : Bool),
      (Machine.closeEval ((corruptRouter C (coinEchoProto p₁ κ C)).runFrom prog b)).map Prod.fst =
        (Machine.closeEval ((corruptRouter C (coinEchoProto p₂ κ C)).runFrom prog b)).map
          Prod.fst := by
    intro prog b
    have hmap := Machine.runFrom_map_state (corruptRouter C (coinEchoProto p₂ κ C))
      (corruptRouter C (coinEchoProto p₁ κ C)) (fun b : Bool => b) (fun q s => ?_) prog b
    · rw [Machine.closeEval, Machine.closeEval, hmap, Machine.closeProgram_map, ProbComp.eval_map,
        PMF.map_comp]
      rfl
    · rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | q⟩
      · by_cases hi : i ∈ C
        · simp only [corruptRouter_handle_inl_of_mem _ _ hi]
          rfl
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi,
            corruptRouter_handle_inl_of_notMem _ _ hi]
          rfl
      · by_cases hi : i ∈ C
        · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi,
            corruptRouter_handle_inr_inl_of_mem _ _ hi]
          erw [StateT.run_map, StateT.run_map]
          rfl
        · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
          rfl
      · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
        simp only [coinEchoProto]
        rfl
  rw [exec_eq_exec_dummy (coinEchoProto p₁) A, exec_eq_exec_dummy (coinEchoProto p₂) A,
    exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have h1 := (coinEchoProto_init_closeTo hp₁0 hp₂1 hle).bind_left fun b =>
    (Machine.closeEval ((corruptRouter C (coinEchoProto p₂ κ C)).runFrom
      (absorbAdversary C A Z κ z) b)).map Prod.fst
  have heq1 : ((corruptRouter C (coinEchoProto p₁ κ C)).init.eval.bind fun s =>
      (Machine.closeEval ((corruptRouter C (coinEchoProto p₁ κ C)).runFrom
        (absorbAdversary C A Z κ z) s)).map Prod.fst) =
    ((ProbComp.bernoulliRat p₁).eval.bind fun b =>
      (Machine.closeEval ((corruptRouter C (coinEchoProto p₂ κ C)).runFrom
        (absorbAdversary C A Z κ z) b)).map Prod.fst) :=
    congrArg ((ProbComp.bernoulliRat p₁).eval.bind) (funext fun b => hrun _ b)
  rw [heq1]
  exact h1

/-! ### 2. Concrete sampling budgets and fuel monotonicity across `C = ∅` and `C = {0}` -/

private theorem concrete_budgets_and_component_preservation (κ : ℕ) (z : List Bool)
    (sA : (bridgeNetLoopAdv 2 κ {(0 : Fin 1)}).State) :
    ucPullBridgeFuel 1 2 ≤ ucPullBridgeFuel 3 2 ∧
      (UC.advance (bridgeAdvLoopEnv 3 κ z)).IsQueryBounded 3 ∧
      (ucProtoComp bridgeEchoProto κ ∅).IsBounded 0 ∧
      (ucProtoComp bridgeEchoProto κ {(0 : Fin 1)}).IsBounded 0 ∧
      ((ucEnvComp (bridgeAdvLoopEnv 3) κ).handle (.start z) none).IsQueryBounded 3 ∧
      ((ucAdvComp (bridgeNetLoopAdv 2) κ {(0 : Fin 1)}).handle
        ⟨.advQuery, ()⟩ (.idle sA)).IsQueryBounded 2 ∧
      (step (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv 2) {(0 : Fin 1)}
        (bridgeAdvLoopEnv 3) κ) (SchedulerState.initial z)
        (SystemState.mk none (fun j =>
          match j with | .adv => .idle sA | .proto => ()))).IsQueryBounded 3 ∧
      (run (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv 2) {(0 : Fin 1)}
        (bridgeAdvLoopEnv 3) κ) z 5).IsQueryBounded 17 := by
  have hP0 : (bridgeEchoProto κ ∅).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hP1 : (bridgeEchoProto κ {(0 : Fin 1)}).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hE := isQueryBounded_ucEnvComp_handle (Z := bridgeAdvLoopEnv 3) (κ := κ) (tZ := 3)
    (d := .start z) (sE := none)
    (fun z' hz => by
      cases hz
      exact bridgeAdvLoopEnv_withinCalls 3 ∅ z κ)
    (fun _ _ h => by cases h)
  have hA := isQueryBounded_ucAdvComp_handle (bridgeNetLoopAdv_isBounded 2 κ {(0 : Fin 1)})
    ⟨.advQuery, ()⟩ (.idle sA) (fun _ h => by cases h)
  let st₀ : SystemState (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv 2) {(0 : Fin 1)}
      (bridgeAdvLoopEnv 3) κ) :=
    SystemState.mk none (fun j => match j with | .adv => .idle sA | .proto => ())
  have hStep := isQueryBounded_step_ucTypedPushSystem hP1
    (bridgeNetLoopAdv_isBounded 2 κ {(0 : Fin 1)})
    (bridgeAdvLoopEnv_withinCalls 3 {(0 : Fin 1)} z κ)
    (SchedulerState.initial z, st₀)
    ⟨(fun _ hz => by
      cases hz
      rfl), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  have hRun := isQueryBounded_run_ucTypedPushSystem hP1
    (bridgeNetLoopAdv_isBounded 2 κ {(0 : Fin 1)})
    (bridgeAdvLoopEnv_withinCalls 3 {(0 : Fin 1)} z κ) 5
  exact ⟨ucPullBridgeFuel_mono (by decide) le_rfl,
    isQueryBounded_advance (bridgeAdvLoopEnv_withinCalls 3 ∅ z κ),
    isBounded_ucProtoComp hP0, isBounded_ucProtoComp hP1, hE.1, hA.1,
    hStep.1.mono (by norm_num), hRun.mono (by norm_num)⟩

/-! ### 3. Arbitrary-fuel `CloseTo` and `{Resource := ULift.{1} ℕ}` partial-fuel `< 1` transfer -/

private theorem bridgeNetLoopAdv_one_extQueryBounded (κ : ℕ) (C : Finset (Fin 1)) (q : Unit)
    (s : (bridgeNetLoopAdv 1 κ C).State) :
    ProbOracleComp.IsQueryBounded (((bridgeNetLoopAdv 1 κ C).handle q).run s) 1 :=
  ((bridgeNetLoopAdv_isBounded 1 κ C).2 q s).of_le fun q' => by cases q' <;> simp

private theorem arbitrary_fuel_closeTo_non_reflexive (κ : ℕ) (z : List Bool) :
    CloseTo
      (exec (ucTypedPushSystem (coinEchoProto 0) (bridgeNetLoopAdv 1) ∅
        (bridgeBranchCoinEnv 1 (1 / 4)) κ) z 5).eval
      (UC.exec (coinEchoProto 0) (bridgeNetLoopAdv 1) ∅
        (bridgeBranchCoinEnv 1 (1 / 4)) κ z).eval 0 ∧
    CloseTo
      (exec (ucTypedPushSystem (coinEchoProto 0) (bridgeNetLoopAdv 1) ∅
        (bridgeBranchCoinEnv 1 (1 / 4)) κ) z 5).eval
      (exec (ucTypedPushSystem (coinEchoProto (1 / 4)) (bridgeNetLoopAdv 1) ∅
        (bridgeBranchCoinEnv 1 (1 / 4)) κ) z 5).eval
      (Real.toNNReal ((1 / 4 : ℚ) : ℝ) : ℝ≥0∞) := by
  have hZ1 := bridgeBranchCoinEnv_extQueryBounded 1 (1 / 4) κ z
  have hz0 : (run (ucTypedPushSystem (coinEchoProto 0) (bridgeNetLoopAdv 1) ∅
      (bridgeBranchCoinEnv 1 (1 / 4)) κ) z 5).eval none = 0 :=
    eval_run_ucTypedPushSystem_none_eq_zero _ _ ∅ _ κ z hZ1
      (bridgeNetLoopAdv_one_extQueryBounded κ ∅) (by decide)
  have hz1 : (run (ucTypedPushSystem (coinEchoProto (1 / 4)) (bridgeNetLoopAdv 1) ∅
      (bridgeBranchCoinEnv 1 (1 / 4)) κ) z 5).eval none = 0 :=
    eval_run_ucTypedPushSystem_none_eq_zero _ _ ∅ _ κ z hZ1
      (bridgeNetLoopAdv_one_extQueryBounded κ ∅) (by decide)
  have hcl_one := closeTo_exec_ucTypedPushSystem_ucExec (coinEchoProto 0) (bridgeNetLoopAdv 1)
    ∅ (bridgeBranchCoinEnv 1 (1 / 4)) κ z 5 hZ1 (bridgeNetLoopAdv_one_extQueryBounded κ ∅)
  rw [hz0] at hcl_one
  have hcl_two := closeTo_exec_ucTypedPushSystem_of_ucExec
    (closeTo_exec_coinEchoProto (p₁ := 0) (p₂ := 1 / 4) le_rfl (by norm_num) (by norm_num)
      (bridgeNetLoopAdv 1) ∅ (bridgeBranchCoinEnv 1 (1 / 4)) κ z)
    hZ1 (bridgeNetLoopAdv_one_extQueryBounded κ ∅) (bridgeNetLoopAdv_one_extQueryBounded κ ∅) 5 5
  rw [hz0, hz1, zero_add, add_zero] at hcl_two
  exact ⟨hcl_one, by simpa only [sub_zero] using hcl_two⟩

private theorem partial_fuel_ulift_ucGame_and_extQueries :
    Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 1) (fun _ _ => 1))
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 1))
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        test.env = bridgeBranchCoinEnv (r.down + 1) (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ)) ∧
    Game.IndistinguishableWithin
      (pullBridgeGame (coinEchoProto 0) (bridgeNetLoopAdv 1) (fun _ _ => 5))
      (pullBridgeGame (coinEchoProto (1 / 4)) (bridgeNetLoopAdv 1) (fun _ _ => 5))
      (fun (κ' : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := by
  have hpart : Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 1) (fun _ _ => 1))
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 1))
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        test.env = bridgeBranchCoinEnv (r.down + 1) (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ)) := by
    refine pullBridgeGame_indistinguishableWithin_ucGame_of_timeout
      bridgeEchoProto (bridgeNetLoopAdv 1) (fun _ _ => 1)
      (bZ := fun _ r => r.down + 1) (tA := fun _ => 1)
      (fun κ' r test hw =>
        hw ▸ bridgeBranchCoinEnv_extQueryBounded (r.down + 1) (1 / 3) κ' test.aux)
      bridgeNetLoopAdv_one_extQueryBounded (fun κ' r test hw => ?_)
    rcases test with ⟨C, Z, aux⟩
    dsimp only at hw
    subst hw
    exact (succProbability_pullBridgeTimeout_branchCoin (bZ := r.down + 1) (tA := 1) (fuel := 1)
      le_rfl (by
        unfold ucPullBridgeFuel
        omega) (by norm_num) (by norm_num) C κ' aux).le
  have hEm : Game.IndistinguishableWithin
      (UC.ucGame (coinEchoProto 0) (bridgeNetLoopAdv 1))
      (UC.ucGame (coinEchoProto (1 / 4)) (bridgeNetLoopAdv 1))
      (fun (κ' : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := fun κ' _ test _ => by
    rw [UC.ucGame, UC.ucGame]
    exact Game.closeTo_iff_advantage_le.mp (by
      simpa only [sub_zero] using closeTo_exec_coinEchoProto (p₁ := 0) (p₂ := 1 / 4) le_rfl
        (by norm_num) (by norm_num) (bridgeNetLoopAdv 1) test.corrupted test.env κ' test.aux)
  have hext := pullBridgeGame_indistinguishableWithin_of_extQueries
    hEm (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 5)
    (bZ := fun _ r => r.down) (tA := fun _ => 1) (tS := fun _ => 1)
    (fun _ _ _ hw => hw.2) bridgeNetLoopAdv_one_extQueryBounded
    bridgeNetLoopAdv_one_extQueryBounded
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)
  exact ⟨hpart, hext⟩

private theorem bridgeEcho_ucGame_eq_coinEcho_one (κ : ℕ) (test : UCTest 1 Unit Bool Unit Bool) :
    UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 1) test κ =
      UC.ucGame (coinEchoProto 1) (bridgeNetLoopAdv 1) test κ := by
  have hrun : ∀ (prog : ProbOracleComp (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Bool)
        (RoutedNetR Bool Bool)) Bool),
      (Machine.closeEval ((corruptRouter test.corrupted
        (bridgeEchoProto κ test.corrupted)).runFrom prog ())).map Prod.fst =
      (Machine.closeEval ((corruptRouter test.corrupted
        (coinEchoProto 1 κ test.corrupted)).runFrom prog true)).map Prod.fst := by
    intro prog
    have hmap := Machine.runFrom_map_state
      (corruptRouter test.corrupted (coinEchoProto 1 κ test.corrupted))
      (corruptRouter test.corrupted (bridgeEchoProto κ test.corrupted))
      (fun (_ : Unit) => true) (fun q () => ?_) prog ()
    · rw [Machine.closeEval, Machine.closeEval, hmap, Machine.closeProgram_map,
        ProbComp.eval_map, PMF.map_comp]
      rfl
    · rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | q⟩
      · by_cases hi : i ∈ test.corrupted
        · simp only [corruptRouter_handle_inl_of_mem _ _ hi]
          rfl
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi,
            corruptRouter_handle_inl_of_notMem _ _ hi]
          rfl
      · by_cases hi : i ∈ test.corrupted
        · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi,
            corruptRouter_handle_inr_inl_of_mem _ _ hi]
          erw [StateT.run_map, StateT.run_map]
          rfl
        · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
          rfl
      · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
        erw [StateT.run_map, StateT.run_map]
        rfl
  rw [UC.ucGame, UC.ucGame, exec_eq_exec_dummy bridgeEchoProto,
    exec_eq_exec_dummy (coinEchoProto 1), exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  simp only [corruptRouter, bridgeEchoProto, coinEchoProto, ProbComp.eval_pure,
    ProbComp.eval_bernoulliRat_of_one_le le_rfl, PMF.pure_bind]
  exact hrun _

private theorem two_sided_partial_fuel_ulift_transfer :
    Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 1) (fun _ _ => 1))
      (pullBridgeGame (coinEchoProto (3 / 4)) (bridgeNetLoopAdv 1) (fun _ _ => 5))
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down = 0 ∧ test.env = bridgeBranchCoinEnv 1 (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ) + Real.toNNReal ((1 / 4 : ℚ) : ℝ) + 0) := by
  have hEm_echo : Game.IndistinguishableWithin
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 1))
      (UC.ucGame (coinEchoProto (3 / 4)) (bridgeNetLoopAdv 1))
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down = 0 ∧ test.env = bridgeBranchCoinEnv 1 (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := by
    intro κ' _ test _
    rw [bridgeEcho_ucGame_eq_coinEcho_one, Game.advantage_comm, UC.ucGame, UC.ucGame]
    exact Game.closeTo_iff_advantage_le.mp (by
      simpa only [show (1 : ℚ) - 3 / 4 = 1 / 4 by norm_num] using
        closeTo_exec_coinEchoProto (p₁ := 3 / 4) (p₂ := 1) (by norm_num) le_rfl (by norm_num)
          (bridgeNetLoopAdv 1) test.corrupted test.env κ' test.aux)
  refine pullBridgeGame_indistinguishableWithin_of_timeout hEm_echo
    (fuel₁ := fun _ _ => 1) (fuel₂ := fun _ _ => 5)
    (bZ := fun _ _ => 1) (tA := fun _ => 1) (tS := fun _ => 1)
    (fun κ' _ test hw => hw.2 ▸ bridgeBranchCoinEnv_extQueryBounded 1 (1 / 3) κ' test.aux)
    bridgeNetLoopAdv_one_extQueryBounded bridgeNetLoopAdv_one_extQueryBounded
    (fun κ' _ test hw => by
      rcases test with ⟨C, Z, aux⟩
      dsimp only at hw
      cases hw.2
      exact (succProbability_pullBridgeTimeout_branchCoin (bZ := 1) (tA := 1) (fuel := 1)
        le_rfl (by decide) (by norm_num) (by norm_num) C κ' aux).le)
    (fun κ' _ test hw => by
      rcases test with ⟨C, Z, aux⟩
      dsimp only at hw
      cases hw.2
      rw [Game.succProbability, pullBridgeTimeoutGame, ProbComp.eval_map, PMF.map_apply,
        tsum_eq_single none]
      · have hnone := eval_run_ucTypedPushSystem_none_eq_zero (coinEchoProto (3 / 4))
          (bridgeNetLoopAdv 1) C (bridgeBranchCoinEnv 1 (1 / 3)) κ' aux (fuel := 5)
          (bridgeBranchCoinEnv_extQueryBounded 1 (1 / 3) κ' aux)
          (bridgeNetLoopAdv_one_extQueryBounded κ' C) (by decide)
        rw [hnone]
        simp
      · intro r hr
        cases r with
        | none => exact absurd rfl hr
        | some _ => simp)

/-! ### 4. Single-session `UC.compose` dummy-adversary bridge over `{Resource := ULift.{1} ℕ}` -/

private def passHybrid : HybridProtocol 1 Unit Bool Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (i, ()) => StateT.lift (ProbOracleComp.query (i, ()))
        | .inr b => pure (!b) }

private theorem passHybrid_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (passHybrid κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure () 1, fun q () => ?_⟩
  rcases q with ⟨i, ⟨⟩⟩ | b
  · dsimp only [passHybrid]
    rw [StateT.run_lift]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (partySpec 1 Unit Bool)) (Sum.inr (i, ())))
  · exact OracleComp.IsCostBounded.pure _ 1

private theorem compose_dummy_bridge_non_reflexive :
    Game.IndistinguishableWithin
      (pullBridgeGame (UC.compose passHybrid (coinEchoProto 0))
        (UC.dummyAdversary 1 _ _) (fun _ _ => 5))
      (pullBridgeGame (UC.compose passHybrid (coinEchoProto (1 / 4)))
        (UC.hybridSim (UC.dummyAdversary 1 _ _)) (fun _ _ => 7))
      (fun κ (r : ULift.{1} ℕ) test => r.down ≤ 1 ∧ UC.ucWithinCalls κ r.down test)
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := by
  have hReal : Game.IndistinguishableWithin
      (UC.ucDummyGame (coinEchoProto 0))
      (UC.ucGame (coinEchoProto (1 / 4)) (UC.dummyAdversary 1 _ _))
      UC.ucWithinCalls (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := fun κ _ test _ => by
    rw [UC.ucDummyGame, UC.ucGame, UC.ucGame]
    exact Game.closeTo_iff_advantage_le.mp (by
      simpa only [sub_zero] using closeTo_exec_coinEchoProto (p₁ := 0) (p₂ := 1 / 4) le_rfl
        (by norm_num) (by norm_num) (UC.dummyAdversary 1 _ _) test.corrupted test.env κ test.aux)
  exact pullBridgeGame_compose_dummy_indistinguishableWithin
    (qρ := fun _ => 1) (qD := fun _ => 1) (bZ := fun _ r => r.down)
    passHybrid_isBounded (fun _ _ => Machine.isBounded_id _) hReal
    (fun _ _ _ hw => hw.2)
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)

/-! ### 5. Parametric off-by-one `= 1` & interior fractional `= p` sharpness refutations -/

private theorem parametric_fuel_sharpness_refutations (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem bridgeEchoProto (bridgeNetLoopAdv 3) {(0 : Fin 1)}
      (bridgeAdvLoopEnv 2) κ) z 16).eval = PMF.pure none ∧
    (¬ Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 0) (fun _ _ => 0))
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 0))
      (fun κ' (r : ULift.{1} ℕ) test => UC.ucWithinCalls κ' r.down test)
      (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 3) (fun _ _ => 16))
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 3))
      (fun κ' (r : ULift.{1} ℕ) test => UC.ucWithinCalls κ' r.down test)
      (fun _ _ => (9 / 10 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (pullBridgeGame bridgeEchoProto (bridgeNetLoopAdv 1) (fun _ _ => 1))
      (UC.ucGame bridgeEchoProto (bridgeNetLoopAdv 1))
      (fun κ' (r : ULift.{1} ℕ) test =>
        ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
      (fun _ _ => (1 / 4 : ℝ≥0))) := by
  refine ⟨eval_run_bridgeLoop_lt (bZ := 2) (tA := 3) (fuel := 16) (by decide) {(0 : Fin 1)} κ z,
    ?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ ⟨0⟩ ⟨∅, bridgeAdvLoopEnv 0, z⟩
      (bridgeAdvLoopEnv_withinCalls 0 ∅ z κ) ?_
    rw [advantage_pullBridge_loop_eq_one (bZ := 0) (tA := 0) (fuel := 0) (by decide) ∅ κ z]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt κ ⟨2⟩ ⟨{(0 : Fin 1)}, bridgeAdvLoopEnv 2, z⟩
      (bridgeAdvLoopEnv_withinCalls 2 {(0 : Fin 1)} z κ) ?_
    rw [advantage_pullBridge_loop_eq_one (bZ := 2) (tA := 3) (fuel := 16) (by decide)
      {(0 : Fin 1)} κ z]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt κ ⟨1⟩
      ⟨{(0 : Fin 1)}, bridgeBranchCoinEnv 1 (1 / 3), z⟩
      (bridgeBranchCoinEnv_extQueryBounded 1 (1 / 3) κ z) ?_
    rw [advantage_pullBridge_branchCoin_eq (bZ := 1) (tA := 1) (fuel := 1) le_rfl (by decide)
      (by norm_num) (by norm_num) {(0 : Fin 1)} κ z]
    exact NNReal.coe_lt_coe.mp (by
      rw [Real.coe_toNNReal _ (by norm_num)]
      norm_num)

end CslibFrontierTests.Crypto.ConcreteUcTypedPushPullBridge
