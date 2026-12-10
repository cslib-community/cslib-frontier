/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Languages.Probabilistic.Rational
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `UC.TypedPush.PullBridgeConcrete`

Exercises concrete sampling-call budgets (`ucPullBridgeFuel`, `isBounded_ucProtoComp`,
`isQueryBounded_ucEnvComp_handle`, `isQueryBounded_ucAdvComp_handle`,
`isQueryBounded_step_ucTypedPushSystem`, `isQueryBounded_run_ucTypedPushSystem`), arbitrary-fuel
`CloseTo` and `{Resource := ULift.{1} ℕ}` partial-fuel / external-query / `UC.compose` transfers
in non-reflexive `< 1` statistical regimes (`closeTo_exec_ucTypedPushSystem_ucExec`,
`eval_run_ucTypedPushSystem_none_eq_zero`,
`pullBridgeGame_indistinguishableWithin_ucGame_of_timeout`,
`pullBridgeGame_indistinguishableWithin_of_timeout`,
`pullBridgeGame_indistinguishableWithin_of_extQueries`,
`pullBridgeGame_compose_dummy_indistinguishableWithin`), and existential parametric off-by-one
`= 1` plus interior fractional `= p` sharpness refutations (`pullBridgeFuel_sharp`,
`pullBridgeGame_branchCoin_sharp`) via `Game.IndistinguishableWithin.not_of_lt` across both
`C = ∅` and `C = {(0 : Fin 1)}`.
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

/-! ### 2. Concrete sampling budgets and component preservation across `C = ∅` and `C = {0}` -/

private def echoProto : Protocol 1 Unit Bool Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, ()) => pure (some true)
        | .inr b => pure (!b) }

private def netEchoAdv : ExecAdversary 1 Unit Bool Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () =>
        ProbOracleComp.query (.inr false) >>= fun _ => pure (true, ()) }

private theorem netEchoAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (netEchoAdv κ C).IsBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure () 1, fun () () => by
    change OracleComp.IsCostBounded (fun _ => 1)
      (OracleComp.query (spec := probOracleSpec
        (netSpec (RoutedNetQ 1 Unit Bool) (RoutedNetR Bool Bool))) (.inr (.inr false)) >>=
        fun _ => pure (true, ())) 1
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec
      (netSpec (RoutedNetQ 1 Unit Bool) (RoutedNetR Bool Bool))) (.inr (.inr false))).bind
        fun _ => OracleComp.IsCostBounded.pure (true, ()) 0).mono (by omega)⟩

private def twoQueryEnv : Environment 1 Unit Bool Unit Bool :=
  fun _ _ =>
    ProbOracleComp.query (.inr ()) >>= fun _ =>
      ProbOracleComp.query (.inr ()) >>= fun _ => pure true

private theorem twoQueryEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (twoQueryEnv κ z) 2 := by
  have h1 : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool) (.inr ()) >>=
        fun _ => pure true) 1 := by
    change OracleComp.IsCostBounded (fun _ => 1)
      (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool))
        (.inr (.inr ())) >>= fun _ => pure true) 1
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool)) (.inr (.inr ()))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0
  change OracleComp.IsCostBounded (fun _ => 1)
    (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool))
      (.inr (.inr ())) >>= fun _ =>
        ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool) (.inr ()) >>=
          fun _ => pure true) 2
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool)) (.inr (.inr ()))).bind
      fun _ => h1

private theorem concrete_budgets_and_component_preservation (κ : ℕ) (z : List Bool) :
    (ucProtoComp echoProto κ ∅).IsBounded 0 ∧
      (ucProtoComp echoProto κ {(0 : Fin 1)}).IsBounded 0 ∧
      ((ucEnvComp twoQueryEnv κ).handle (.start z) none).IsQueryBounded 2 ∧
      ((ucAdvComp netEchoAdv κ {(0 : Fin 1)}).handle ⟨.advQuery, ()⟩ (.idle ())).IsQueryBounded 1 ∧
      (step (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} twoQueryEnv κ)
        (SchedulerState.initial z)
        (SystemState.mk none (fun j =>
          match j with | .adv => .idle () | .proto => ()))).IsQueryBounded 2 ∧
      (run (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} twoQueryEnv κ) z 5).IsQueryBounded
        11 := by
  have hP0 : (echoProto κ ∅).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hP1 : (echoProto κ {(0 : Fin 1)}).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun q () => by
      rcases q with ⟨_, ⟨⟩⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0⟩
  have hA : (netEchoAdv κ {(0 : Fin 1)}).IsBounded 1 := netEchoAdv_isBounded κ {(0 : Fin 1)}
  have hE := isQueryBounded_ucEnvComp_handle (Z := twoQueryEnv) (κ := κ) (tZ := 2)
    (d := .start z) (sE := none)
    (fun z' hz => by
      cases hz
      exact twoQueryEnv_isQueryBounded κ z)
    (fun _ _ h => by cases h)
  have hAdv := isQueryBounded_ucAdvComp_handle hA ⟨.advQuery, ()⟩ (.idle ()) (fun _ h => by
    cases h)
  let st₀ : SystemState (ucTypedPushSystem echoProto netEchoAdv {(0 : Fin 1)} twoQueryEnv κ) :=
    SystemState.mk none (fun j => match j with | .adv => .idle () | .proto => ())
  have hStep := isQueryBounded_step_ucTypedPushSystem hP1 hA
    (twoQueryEnv_isQueryBounded κ z) (SchedulerState.initial z, st₀)
    ⟨(fun _ hz => by
      cases hz
      rfl), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  have hRun := isQueryBounded_run_ucTypedPushSystem hP1 hA (twoQueryEnv_isQueryBounded κ z) 5
  exact ⟨isBounded_ucProtoComp hP0, isBounded_ucProtoComp hP1, hE.1, hAdv.1, hStep.1, hRun⟩

/-! ### 3. Arbitrary-fuel `CloseTo` and `{Resource := ULift.{1} ℕ}` partial-fuel `< 1` transfer -/

private def branchCoinEnv (p : ℚ) : Environment 1 Unit Bool Unit Bool :=
  fun _ _ =>
    ProbOracleComp.sample (ProbComp.bernoulliRat p) >>= fun b =>
      if b then ProbOracleComp.query (.inr ()) >>= fun _ => pure true else pure false

private theorem branchCoinEnv_extQueryBounded (p : ℚ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (branchCoinEnv p κ z) 1 := by
  have h1 := ProbOracleComp.IsQueryBounded.sample
    (spec := execSpec 1 Unit Bool Unit Bool) (ProbComp.bernoulliRat p)
  refine (h1.bind fun b => ?_).mono (Nat.zero_add 1).le
  cases b
  · exact OracleComp.IsCostBounded.pure false 1
  · change OracleComp.IsCostBounded (fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
      (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool))
        (.inr (.inr ())) >>= fun _ => pure true) 1
    exact ((OracleComp.IsCostBounded.query (cost := fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Bool)) (.inr (.inr ()))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)

private theorem netEchoAdv_extQueryBounded (κ : ℕ) (C : Finset (Fin 1)) (q : Unit)
    (s : (netEchoAdv κ C).State) :
    ProbOracleComp.IsQueryBounded (((netEchoAdv κ C).handle q).run s) 1 :=
  ((netEchoAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp

private theorem eval_run_branchCoinEnv_one_none (π : Protocol 1 Unit Bool Bool Bool)
    (A : ExecAdversary 1 Unit Bool Bool Bool Unit Bool)
    (C : Finset (Fin 1)) (p : ℚ) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem π A C (branchCoinEnv p) κ) z 1).eval none =
      (ProbComp.bernoulliRat p).eval true := by
  rw [eval_run, PMF.bind_apply]
  have hrun : ∀ st₀ : SystemState (ucTypedPushSystem π A C (branchCoinEnv p) κ),
      ((runFrom (ucTypedPushSystem π A C (branchCoinEnv p) κ) 1
          (SchedulerState.initial z) st₀).eval.map (fun x => x.1.output)) none =
        (ProbComp.bernoulliRat p).eval true := by
    intro st₀
    rw [← ProbComp.eval_map,
      runFrom_succ_env (ucTypedPushSystem π A C (branchCoinEnv p) κ) 0 rfl rfl]
    have hstep : (ucTypedPushSystem π A C (branchCoinEnv p) κ).env.handle (.start z) st₀.env =
        ProbComp.bernoulliRat p >>= fun b =>
          pure (ucEnvAction (if b then .wait (.inr ()) (fun _ => pure true)
            else .done false)) := by
      change ucEnvAction <$> UC.advance (ProbOracleComp.sample (ProbComp.bernoulliRat p) >>=
          fun b =>
            if b then ProbOracleComp.query (.inr ()) >>= fun _ => pure true else pure false) = _
      rw [UC.advance_sample_bind, map_bind]
      exact bind_congr fun b => by cases b <;> rfl
    have heq : ProbComp.eval ((fun x => x.1.output) <$>
        ((ucTypedPushSystem π A C (branchCoinEnv p) κ).env.handle (.start z) st₀.env >>=
          fun x => runFrom (ucTypedPushSystem π A C (branchCoinEnv p) κ) 0
            ((SchedulerState.initial z).stepEnv
              (ucTypedPushSystem π A C (branchCoinEnv p) κ).wiring x.1)
            { st₀ with env := x.2 })) =
        (ProbComp.bernoulliRat p).eval.map (fun b => if b then none else some false) := by
      erw [hstep, bind_assoc, map_bind, ProbComp.eval_bind]
      rw [PMF.map]
      refine congrArg ((ProbComp.bernoulliRat p).eval.bind) (funext fun b => ?_)
      erw [pure_bind]
      dsimp only [Function.comp_apply]
      cases b <;> simp [ucEnvAction, runFrom, OracleComp.iterate_zero, SchedulerState.initial,
        SchedulerState.stepEnv, ProbComp.eval_pure]
    rw [heq, PMF.map_apply, tsum_eq_single true]
    · simp
    · intro b hb
      cases b <;> simp_all
  simp only [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem arbitrary_fuel_closeTo_non_reflexive (κ : ℕ) (z : List Bool) :
    CloseTo
      (exec (ucTypedPushSystem (coinEchoProto 0) netEchoAdv ∅
        (branchCoinEnv (1 / 4)) κ) z 5).eval
      (UC.exec (coinEchoProto 0) netEchoAdv ∅
        (branchCoinEnv (1 / 4)) κ z).eval 0 ∧
    CloseTo
      (exec (ucTypedPushSystem (coinEchoProto 0) netEchoAdv ∅
        (branchCoinEnv (1 / 4)) κ) z 5).eval
      (exec (ucTypedPushSystem (coinEchoProto (1 / 4)) netEchoAdv ∅
        (branchCoinEnv (1 / 4)) κ) z 5).eval
      (Real.toNNReal ((1 / 4 : ℚ) : ℝ) : ℝ≥0∞) := by
  have hZ1 := branchCoinEnv_extQueryBounded (1 / 4) κ z
  have hz0 : (run (ucTypedPushSystem (coinEchoProto 0) netEchoAdv ∅
      (branchCoinEnv (1 / 4)) κ) z 5).eval none = 0 :=
    eval_run_ucTypedPushSystem_none_eq_zero _ _ ∅ _ κ z hZ1
      (netEchoAdv_extQueryBounded κ ∅) (by decide)
  have hz1 : (run (ucTypedPushSystem (coinEchoProto (1 / 4)) netEchoAdv ∅
      (branchCoinEnv (1 / 4)) κ) z 5).eval none = 0 :=
    eval_run_ucTypedPushSystem_none_eq_zero _ _ ∅ _ κ z hZ1
      (netEchoAdv_extQueryBounded κ ∅) (by decide)
  have hcl_one := closeTo_exec_ucTypedPushSystem_ucExec (coinEchoProto 0)
    netEchoAdv ∅ (branchCoinEnv (1 / 4)) κ z 5 hZ1
    (netEchoAdv_extQueryBounded κ ∅)
  rw [hz0] at hcl_one
  have hcl_three := closeTo_exec_ucTypedPushSystem_ucExec (coinEchoProto (1 / 4))
    netEchoAdv ∅ (branchCoinEnv (1 / 4)) κ z 5 hZ1
    (netEchoAdv_extQueryBounded κ ∅)
  rw [hz1] at hcl_three
  have hcl_mid := closeTo_exec_coinEchoProto (p₁ := 0) (p₂ := 1 / 4) le_rfl (by norm_num)
    (by norm_num) netEchoAdv ∅ (branchCoinEnv (1 / 4)) κ z
  have hcl_two := (hcl_one.trans hcl_mid).trans hcl_three.symm
  rw [zero_add, add_zero] at hcl_two
  exact ⟨hcl_one, by simpa only [sub_zero] using hcl_two⟩

private theorem partial_fuel_ulift_ucGame_and_extQueries :
    Game.IndistinguishableWithin
      (pullBridgeGame (coinEchoProto 1) netEchoAdv (fun _ _ => 1))
      (UC.ucGame (coinEchoProto 1) netEchoAdv)
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 2 ∧ test.env = branchCoinEnv (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ)) ∧
    Game.IndistinguishableWithin
      (pullBridgeGame (coinEchoProto 0) netEchoAdv (fun _ _ => 5))
      (pullBridgeGame (coinEchoProto (1 / 4)) netEchoAdv (fun _ _ => 5))
      (fun (κ' : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := by
  have hpart : Game.IndistinguishableWithin
      (pullBridgeGame (coinEchoProto 1) netEchoAdv (fun _ _ => 1))
      (UC.ucGame (coinEchoProto 1) netEchoAdv)
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 2 ∧ test.env = branchCoinEnv (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ)) := by
    refine pullBridgeGame_indistinguishableWithin_ucGame_of_timeout
      (coinEchoProto 1) netEchoAdv (fun _ _ => 1)
      (bZ := fun _ _ => 1) (tA := fun _ => 1)
      (fun κ' _ test hw => hw.2 ▸ branchCoinEnv_extQueryBounded (1 / 3) κ' test.aux)
      netEchoAdv_extQueryBounded (fun κ' _ test hw => ?_)
    rcases test with ⟨C, Z, aux⟩
    dsimp only at hw
    cases hw.2
    rw [Game.succProbability, pullBridgeTimeoutGame, ProbComp.eval_map, PMF.map_apply,
      tsum_eq_single none]
    · simp only [Option.isNone_none, ↓reduceIte]
      rw [eval_run_branchCoinEnv_one_none, ← ENNReal.coe_le_coe,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (by norm_num),
        ← ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc (by norm_num) (by norm_num),
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
    · intro r hr
      cases r with
      | none => exact absurd rfl hr
      | some _ => simp
  have hEm : Game.IndistinguishableWithin
      (UC.ucGame (coinEchoProto 0) netEchoAdv)
      (UC.ucGame (coinEchoProto (1 / 4)) netEchoAdv)
      (fun (κ' : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := fun κ' _ test _ => by
    rw [UC.ucGame, UC.ucGame]
    exact Game.closeTo_iff_advantage_le.mp (by
      simpa only [sub_zero] using closeTo_exec_coinEchoProto (p₁ := 0) (p₂ := 1 / 4) le_rfl
        (by norm_num) (by norm_num) netEchoAdv test.corrupted test.env κ' test.aux)
  have hext := pullBridgeGame_indistinguishableWithin_of_extQueries
    hEm (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 5)
    (bZ := fun _ r => r.down) (tA := fun _ => 1) (tS := fun _ => 1)
    (fun _ _ _ hw => hw.2) netEchoAdv_extQueryBounded netEchoAdv_extQueryBounded
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)
    (fun _ r _ hw => by
      unfold ucPullBridgeFuel
      omega)
  exact ⟨hpart, hext⟩

private theorem two_sided_partial_fuel_ulift_transfer :
    Game.IndistinguishableWithin
      (pullBridgeGame (coinEchoProto 1) netEchoAdv (fun _ _ => 1))
      (pullBridgeGame (coinEchoProto (3 / 4)) netEchoAdv (fun _ _ => 5))
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down = 0 ∧ test.env = branchCoinEnv (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 3 : ℚ) : ℝ) + Real.toNNReal ((1 / 4 : ℚ) : ℝ) + 0) := by
  have hEm_echo : Game.IndistinguishableWithin
      (UC.ucGame (coinEchoProto 1) netEchoAdv)
      (UC.ucGame (coinEchoProto (3 / 4)) netEchoAdv)
      (fun (_ : ℕ) (r : ULift.{1} ℕ) (test : UCTest 1 Unit Bool Unit Bool) =>
        r.down = 0 ∧ test.env = branchCoinEnv (1 / 3))
      (fun _ _ => Real.toNNReal ((1 / 4 : ℚ) : ℝ)) := by
    intro κ' _ test _
    rw [Game.advantage_comm, UC.ucGame, UC.ucGame]
    exact Game.closeTo_iff_advantage_le.mp (by
      simpa only [show (1 : ℚ) - 3 / 4 = 1 / 4 by norm_num] using
        closeTo_exec_coinEchoProto (p₁ := 3 / 4) (p₂ := 1) (by norm_num) le_rfl (by norm_num)
          netEchoAdv test.corrupted test.env κ' test.aux)
  refine pullBridgeGame_indistinguishableWithin_of_timeout hEm_echo
    (fuel₁ := fun _ _ => 1) (fuel₂ := fun _ _ => 5)
    (bZ := fun _ _ => 1) (tA := fun _ => 1) (tS := fun _ => 1)
    (fun κ' _ test hw => hw.2 ▸ branchCoinEnv_extQueryBounded (1 / 3) κ' test.aux)
    netEchoAdv_extQueryBounded netEchoAdv_extQueryBounded
    (fun κ' _ test hw => by
      rcases test with ⟨C, Z, aux⟩
      dsimp only at hw
      cases hw.2
      rw [Game.succProbability, pullBridgeTimeoutGame, ProbComp.eval_map, PMF.map_apply,
        tsum_eq_single none]
      · simp only [Option.isNone_none, ↓reduceIte]
        rw [eval_run_branchCoinEnv_one_none, ← ENNReal.coe_le_coe,
          ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (by norm_num),
          ← ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc (by norm_num) (by norm_num),
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
      · intro r hr
        cases r with
        | none => exact absurd rfl hr
        | some _ => simp)
    (fun κ' _ test hw => by
      rcases test with ⟨C, Z, aux⟩
      dsimp only at hw
      cases hw.2
      rw [Game.succProbability, pullBridgeTimeoutGame, ProbComp.eval_map, PMF.map_apply,
        tsum_eq_single none]
      · have hnone := eval_run_ucTypedPushSystem_none_eq_zero (coinEchoProto (3 / 4))
          netEchoAdv C (branchCoinEnv (1 / 3)) κ' aux (fuel := 5)
          (branchCoinEnv_extQueryBounded (1 / 3) κ' aux)
          (netEchoAdv_extQueryBounded κ' C) (by decide)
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
    (∃ (π₀ : Protocol 1 Unit Bool Bool Bool)
        (A₀ : ExecAdversary 1 Unit Bool Bool Bool Unit Bool),
        ¬ Game.IndistinguishableWithin
          (pullBridgeGame π₀ A₀ (fun _ _ => 0)) (UC.ucGame π₀ A₀)
          (fun κ' (r : ULift.{1} ℕ) test => UC.ucWithinCalls κ' r.down test)
          (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (∃ (π₁ : Protocol 1 Unit Bool Bool Bool)
        (A₁ : ExecAdversary 1 Unit Bool Bool Bool Unit Bool)
        (Z₁ : Environment 1 Unit Bool Unit Bool),
        (run (ucTypedPushSystem π₁ A₁ {(0 : Fin 1)} Z₁ κ) z 16).eval = PMF.pure none ∧
        ¬ Game.IndistinguishableWithin
          (pullBridgeGame π₁ A₁ (fun _ _ => 16)) (UC.ucGame π₁ A₁)
          (fun κ' (r : ULift.{1} ℕ) test => UC.ucWithinCalls κ' r.down test)
          (fun _ _ => (9 / 10 : ℝ≥0))) ∧
      (∃ (π₂ : Protocol 1 Unit Bool Bool Bool)
        (A₂ : ExecAdversary 1 Unit Bool Bool Bool Unit Bool)
        (Z₂ : Environment 1 Unit Bool Unit Bool),
        (Game.succProbability (pullBridgeTimeoutGame π₂ A₂ (fun _ _ => 1)
          ⟨{(0 : Fin 1)}, Z₂, z⟩ κ) = Real.toNNReal ((1 / 3 : ℚ) : ℝ)) ∧
        ¬ Game.IndistinguishableWithin
          (pullBridgeGame π₂ A₂ (fun _ _ => 1)) (UC.ucGame π₂ A₂)
          (fun κ' (r : ULift.{1} ℕ) test =>
            ProbOracleComp.IsQueryBounded (test.env κ' test.aux) r.down)
          (fun _ _ => (1 / 4 : ℝ≥0))) := by
  obtain ⟨π₀, A₀, Z₀, _, hZ₀, hS₀⟩ := pullBridgeFuel_sharp 0 0
  obtain ⟨π₁, A₁, Z₁, _, hZ₁, hS₁⟩ := pullBridgeFuel_sharp 2 3
  obtain ⟨π₂, A₂, Z₂, _, hZ₂, hS₂⟩ :=
    pullBridgeGame_branchCoin_sharp (bZ := 1) (tA := 1) (p := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨⟨π₀, A₀, ?_⟩, ⟨π₁, A₁, Z₁, ?_⟩, ⟨π₂, A₂, Z₂, ?_⟩⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ ⟨0⟩ ⟨∅, Z₀, z⟩ (hZ₀ ∅ κ z) ?_
    rw [(hS₀ ∅ κ z (by decide)).2]
    norm_num
  · refine ⟨(hS₁ {(0 : Fin 1)} κ z (by decide)).1, ?_⟩
    refine Game.IndistinguishableWithin.not_of_lt κ ⟨2⟩ ⟨{(0 : Fin 1)}, Z₁, z⟩
      (hZ₁ {(0 : Fin 1)} κ z) ?_
    rw [(hS₁ {(0 : Fin 1)} κ z (by decide)).2]
    norm_num
  · refine ⟨(hS₂ {(0 : Fin 1)} κ z le_rfl (by decide)).1, ?_⟩
    refine Game.IndistinguishableWithin.not_of_lt κ ⟨1⟩ ⟨{(0 : Fin 1)}, Z₂, z⟩
      (hZ₂ κ z) ?_
    rw [(hS₂ {(0 : Fin 1)} κ z le_rfl (by decide)).2]
    exact NNReal.coe_lt_coe.mp (by
      rw [Real.coe_toNNReal _ (by norm_num)]
      norm_num)

end CslibFrontierTests.Crypto.ConcreteUcTypedPushPullBridge
