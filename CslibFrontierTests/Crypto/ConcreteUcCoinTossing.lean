/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Concrete UC tests for ideal coin tossing (`fcoin`)

Standalone private tests exercising every public declaration of
`CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete`:
* passive monitor equivalence (`fcoinMonitor`, `exec_fcoinMonitor_false_eq`), exact
  `0`-error agreement (`CoinTossMonitorState`, `coinAgreementGame`,
  `coinAgreementGame_false_eq_pure_false`, `fcoin_agreement_succWithin`), non-vacuous
  `ucWithinCalls` witnesses, and `6`-query equivocation separations (`coinEquivAttack`,
  `coinEquivAttack_isQueryBounded`, `succProbability_coinEquivAttack_eq_one` via
  `Game.SuccWithin.not_of_lt`);
* non-degeneracy of `flipCoinOutput`, `flipCoinPartyEnv`, and `flipCoinAdv` against biased
  `fcoinWith (pure true)` (`advantage = 1`), contrasted with `0`-error symmetry against fair
  `fcoin` (`fcoinWith_unifBool_eq`, `exec_fcoin_bitFlip_eq`,
  `fcoin_bitFlip_indistinguishableWithin`);
* pre-delivery `1 / 2` unpredictability even with `1 ∈ C` (`coinGuessGame`,
  `succProbability_coinGuessGame_le_half`, `fcoin_guess_succWithin`), the `deliv0 = false` boundary,
  `2`-query `1 / 2` tightness and constant-coin break (`coinGuessAttack`,
  `coinGuessAttack_isQueryBounded`, `succProbability_coinGuessAttack_unifBool_eq_half`,
  `succProbability_coinGuessAttack_biased_eq_one`), plus a `3`-query `C = {0}` counterexample
  proving `0 ∉ C` cannot be dropped.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcCoinTossing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-- Four-query environment exercising party `toss`, backdoor `deliver0`, and party `query`. -/
private def sampleEnv :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv (.inr .deliver0)
    let r ← queryParty 0 .query
    pure (r == some (.coin true))

private theorem sampleEnv_withinCalls (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ucWithinCalls κ 4 ⟨C, sampleEnv, z⟩ :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

/-- Non-trivial adversary that first polls backdoor status, then forwards each query. -/
private def probeAdv :
    FcoinAdversary (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle q := StateT.lift do
        let _ ← queryNet (NetQ := RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
          (NetR := RoutedNetR CoinTossOutput (Option CoinTossStatus)) (.inr .query)
        queryNet q }

/-- Helper evaluating a biased/fair `fcoinWith coinDraw` execution of `sampleEnv` with `∅`. -/
private theorem exec_sampleEnv_fcoinWith (coinDraw : ProbComp Bool) (κ : ℕ) (z : List Bool) :
    (exec (fcoinWith coinDraw).toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z).eval =
      coinDraw.eval := by
  let M := corruptRouter ∅ ((fcoinWith coinDraw).toProtocol κ ∅)
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s2 : Bool → CoinTossState := fun c => { s1 with started1 := true, coin := some c }
  let s3 : Bool → CoinTossState := fun c => { s2 c with deliv0 := true }
  have hinit : M.init = pure s0 := rfl
  have hs1 : (M.handle (.inl (0, .toss))).run s0 = pure (none, s1) := rfl
  have hs2 :
      Machine.closeEval ((M.handle (.inl (1, .toss))).run s1) =
        coinDraw.eval.map fun c => (none, s2 c) := by
    dsimp only [M, corruptRouter, IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run,
      s0, s1, s2]
    simp only [Finset.notMem_empty, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      Option.isNone_none, Bool.false_eq_true, Bool.true_and]
    uc_norm [PMF.bind_pure_comp]
  rw [exec_dummyAdversary,
    Machine.eval_run_of_init_pure M _ (by rw [hinit]; exact ProbComp.eval_pure s0)]
  dsimp only [sampleEnv]
  erw [Machine.runFrom_query_bind_of_pure M hs1, Machine.closeEval_runFrom_query_bind, hs2,
    PMF.bind_map, PMF.map_bind]
  change (coinDraw.eval.bind fun c =>
    (Machine.closeEval (M.runFrom (do
      let _ ← queryAdv (.inr .deliver0)
      let r ← queryParty 0 .query
      pure (r == some (.coin true))) (s2 c))).map Prod.fst) = coinDraw.eval
  trans coinDraw.eval.bind PMF.pure
  · refine congrArg coinDraw.eval.bind (funext fun c => ?_)
    have hd0 : (M.handle (.inr (.inr .deliver0))).run (s2 c) = pure (.inr none, s3 c) := rfl
    have hq0 : (M.handle (.inl (0, .query))).run (s3 c) = pure (some (.coin c), s3 c) := rfl
    erw [Machine.runFrom_query_bind_of_pure M hd0, Machine.runFrom_query_bind_of_pure M hq0,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    cases c <;> rfl
  · exact PMF.bind_pure _

/-- Passive monitor equivalence preserves concrete execution (`succProbability = 1 / 2` for `∅`,
agreeing with `exec_fcoinMonitor_false_eq`), while `fcoin_agreement_succWithin` holds with error `0`
at a non-vacuous `ucWithinCalls` client `⟨{1}, sampleEnv, z⟩`. -/
example (κ : ℕ) (z : List Bool) :
    exec (fcoinMonitor false).toProtocol probeAdv {1} sampleEnv κ z =
        exec fcoin.toProtocol probeAdv {1} sampleEnv κ z ∧
      Game.succProbability
        (exec (fcoinMonitor false).toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z).eval =
        1 / 2 ∧
      coinAgreementGame false probeAdv {1} z sampleEnv κ = PMF.pure false ∧
      Game.SuccWithin (coinAgreementGame false probeAdv {1} z)
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨{1}, env, z⟩) (fun _ _ => 0) ∧
      ucWithinCalls κ 4 ⟨{1}, sampleEnv, z⟩ := by
  have hexec : exec (fcoinMonitor false).toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z =
      exec fcoin.toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z :=
    exec_fcoinMonitor_false_eq (dummyAdversary 2 _ _) ∅ sampleEnv κ z
  have hhalf : (exec fcoin.toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z).eval true =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← fcoinWith_unifBool_eq, exec_sampleEnv_fcoinWith, eval_unifBool_apply]
    simp [one_div]
  refine ⟨exec_fcoinMonitor_false_eq probeAdv {1} sampleEnv κ z, ?_,
    coinAgreementGame_false_eq_pure_false probeAdv {1} z sampleEnv κ,
    fcoin_agreement_succWithin probeAdv {1} _ z, sampleEnv_withinCalls κ {1} z⟩
  rw [hexec]
  exact Game.succProbability_eq_iff_apply_true_eq.mpr hhalf

/-- Equivocating `fcoinMonitor true` breaks agreement for any concrete error `< 1` under both
`Game.WithinQueries` and `ucWithinCalls` via `Game.SuccWithin.not_of_lt` (`6` queries). -/
example (κ : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (coinAgreementGame true (dummyAdversary 2 _ _) ∅ []) Game.WithinQueries
        (fun _ _ => ε) ∧
      ¬ Game.SuccWithin (coinAgreementGame true (dummyAdversary 2 _ _) ∅ [])
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨∅, env, []⟩) (fun _ _ => ε) := by
  have huc : ucWithinCalls κ 6 ⟨∅, coinEquivAttack, []⟩ :=
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
  refine ⟨Game.SuccWithin.not_of_lt κ 6 coinEquivAttack (coinEquivAttack_isQueryBounded κ []) ?_,
    Game.SuccWithin.not_of_lt κ 6 coinEquivAttack huc ?_⟩ <;>
    simpa [succProbability_coinEquivAttack_eq_one] using hε

/-- Non-degeneracy of `flipCoinPartyEnv` / `flipCoinOutput` against biased `fcoinWith (pure true)`
(advantage `1`, refuting `< 1` bounds), contrasted with `0`-error bit-flip symmetry on fair `fcoin`
(`fcoinWith_unifBool_eq`, `exec_fcoin_bitFlip_eq`, `fcoin_bitFlip_indistinguishableWithin`). -/
example (κ : ℕ) (z : List Bool) {ε : ℝ≥0} (hε : ε < 1) :
    Game.advantage
        (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z).eval
        (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅
          (flipCoinPartyEnv sampleEnv) κ z).eval = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ' => (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅ Z κ' z).eval)
        (fun Z κ' => (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅
          (flipCoinPartyEnv Z) κ' z).eval) Game.WithinQueries (fun _ _ => ε) ∧
      (exec (fcoinWith unifBool).toProtocol (flipCoinAdv probeAdv) {1}
        (flipCoinPartyEnv sampleEnv) κ z).eval =
        (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval ∧
      Game.IndistinguishableWithin
        (fun Z κ' => (exec fcoin.toProtocol probeAdv {1} Z κ' z).eval)
        (fun Z κ' => (exec fcoin.toProtocol (flipCoinAdv probeAdv) {1}
          (flipCoinPartyEnv Z) κ' z).eval)
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨{1}, env, z⟩) (fun _ _ => 0) := by
  have htrue : (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅
      sampleEnv κ z).eval = PMF.pure true := by
    rw [exec_sampleEnv_fcoinWith, ProbComp.eval_pure]
  have hfalse : (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅
      (flipCoinPartyEnv sampleEnv) κ z).eval = PMF.pure false := by
    rw [exec_dummyAdversary]
    let M := corruptRouter ∅ ((fcoinWith (pure true)).toProtocol κ ∅)
    let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
    let s1 : CoinTossState := { s0 with started0 := true }
    let s2 : CoinTossState := { s1 with started1 := true, coin := some true }
    let s3 : CoinTossState := { s2 with deliv0 := true }
    have hs1 : (M.handle (.inl (0, .toss))).run s0 = pure (none, s1) := rfl
    have hs2 : (M.handle (.inl (1, .toss))).run s1 = pure (none, s2) := rfl
    have hd0 : (M.handle (.inr (.inr .deliver0))).run s2 = pure (.inr none, s3) := rfl
    have hq0 : (M.handle (.inl (0, .query))).run s3 = pure (some (.coin true), s3) := rfl
    rw [Machine.eval_run_of_init_pure M _ rfl]
    dsimp only [flipCoinPartyEnv, sampleEnv]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_query,
      OracleComp.sumHandler, ProbOracleComp.query, ← bind_pure_comp, bind_assoc, pure_bind]
    erw [Machine.runFrom_query_bind_of_pure M hs1,
      Machine.runFrom_query_bind_of_pure M hs2,
      Machine.runFrom_query_bind_of_pure M hd0,
      Machine.runFrom_query_bind_of_pure M hq0,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hadv : Game.advantage
      (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅ sampleEnv κ z).eval
      (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) ∅
        (flipCoinPartyEnv sampleEnv) κ z).eval = 1 := by
    rw [htrue, hfalse]
    exact Game.advantage_pure_of_ne (by decide)
  have hqb : (sampleEnv κ []).IsQueryBounded 4 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt κ 4 sampleEnv ?_ (by rw [hadv]; exact hε),
    ?_, fcoin_bitFlip_indistinguishableWithin probeAdv {1} _ z⟩
  · simpa [Game.WithinQueries] using hqb
  · simp only [fcoinWith_unifBool_eq]
    exact exec_fcoin_bitFlip_eq probeAdv {1} sampleEnv κ z

/-- Concrete `CoinTossMonitorState` field, inequality, and `flipCoinOutput` checks. -/
example (b : Bool) :
    flipCoinOutput (.coin b) = .coin (!b) ∧
      flipCoinOutput .abort = .abort ∧
      ({ base := ({ started0 := true, started1 := true, coin := some true } : CoinTossState),
          coin0 := some true, coin1 := some false, disagreed := true } :
          CoinTossMonitorState) ≠
        { base := { started0 := true, started1 := true, coin := some true } } ∧
      let s : CoinTossMonitorState :=
        CoinTossMonitorState.mk { coin := some b } (some b) (some (!b)) true
      s.base.coin = some b ∧ s.coin0 = some b ∧ s.coin1 = some (!b) ∧ s.disagreed = true := by
  refine ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩

/-- `3`-query guessing strategy for `C = {0}`: starts corrupted party `0` and honest party `1`,
then reads `coin` from `CoinTossBackdoor.query` while `deliv0 = false`. -/
private def corrupt0GuessAttack :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .toss))
    let _ ← queryParty 1 .toss
    let res ← queryAdv (.inr .query)
    pure (match res with
      | .inr (some st) => st.coin.getD false
      | _ => false)

private theorem corrupt0GuessAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (corrupt0GuessAttack κ z).IsQueryBounded 3 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

/-- Helper evaluating `(execMachine (fcoinWith (pure true)).toProtocol A κ {0})` on
`corrupt0GuessAttack` for any single-state adversary `A`. -/
private theorem exec_corrupt0Guess_eval (κ : ℕ) (z : List Bool)
    (A : FcoinAdversary (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)))
    (sA : (A κ {0}).State) (b : Bool)
    (hinitA : (A κ {0}).init = pure sA)
    (hs1 : ((execMachine (fcoinWith (pure true)).toProtocol A κ {0}).handle
        (.inr (.inl (0, .toss)))).run (sA, { corrupt0 := true }) =
      pure (.inl none, (sA, { corrupt0 := true, started0 := true })))
    (hs3 : ((execMachine (fcoinWith (pure true)).toProtocol A κ {0}).handle
        (.inr (.inr .query))).run
          (sA, { corrupt0 := true, started0 := true, started1 := true, coin := some true }) =
      pure (.inr (some { started0 := true, started1 := true, coin := some b }),
        (sA, { corrupt0 := true, started0 := true, started1 := true, coin := some true }))) :
    (exec (fcoinWith (pure true)).toProtocol A {0} corrupt0GuessAttack κ z).eval =
      PMF.pure b := by
  let M := execMachine (fcoinWith (pure true)).toProtocol A κ {0}
  let s0 : CoinTossState := { corrupt0 := true, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s2 : CoinTossState := { s1 with started1 := true, coin := some true }
  have hinit : M.init = pure (sA, s0) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, s0]
    rw [hinitA]
    simp only [Finset.mem_singleton, decide_true, show (1 : Fin 2) ≠ 0 by decide,
      decide_false, pure_bind]
  have hs2 : (M.handle (.inl (1, .toss))).run (sA, s1) = pure (none, (sA, s2)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _
      (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
    uc_norm [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0, s1, s2]
  rw [exec, Machine.eval_run_of_init_pure M _ (by rw [hinit]; exact ProbComp.eval_pure (sA, s0))]
  dsimp only [corrupt0GuessAttack]
  erw [Machine.runFrom_query_bind_of_pure M hs1, Machine.runFrom_query_bind_of_pure M hs2,
    Machine.runFrom_query_bind_of_pure M hs3, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  rfl

/-- Non-degeneracy of `flipCoinAdv` on backdoor queries against `fcoinWith (pure true)` at `C = {0}`
(advantage `1`). -/
example (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) {0}
        corrupt0GuessAttack κ z).eval
      (exec (fcoinWith (pure true)).toProtocol (flipCoinAdv (dummyAdversary 2 _ _)) {0}
        corrupt0GuessAttack κ z).eval = 1 := by
  have h0 : (exec (fcoinWith (pure true)).toProtocol (dummyAdversary 2 _ _) {0}
      corrupt0GuessAttack κ z).eval = PMF.pure true := by
    refine exec_corrupt0Guess_eval κ z (dummyAdversary 2 _ _) () true rfl ?_ ?_
    · erw [execMachine_handle_inr, StateT.run_lift]
      dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter, IdealFunctionality.toProtocol,
        fcoinWith, fcoin, StateT.run]
      simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query, bind_pure_comp]
      rfl
    · erw [execMachine_handle_inr, StateT.run_lift]
      dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter, IdealFunctionality.toProtocol,
        fcoinWith, fcoin, StateT.run]
      simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query, bind_pure_comp]
      rfl
  have h1 : (exec (fcoinWith (pure true)).toProtocol (flipCoinAdv (dummyAdversary 2 _ _)) {0}
      corrupt0GuessAttack κ z).eval = PMF.pure false := by
    refine exec_corrupt0Guess_eval κ z (flipCoinAdv (dummyAdversary 2 _ _)) () false rfl ?_ ?_
    · erw [execMachine_handle_inr]
      dsimp only [flipCoinAdv, dummyAdversary, Machine.id, liftNet, corruptRouter,
        IdealFunctionality.toProtocol, fcoinWith, fcoin]
      erw [StateT.run_lift]
      simp only [OracleComp.sumHandler, Machine.liftRightProgram_map,
        Machine.liftRightProgram_query, bind_pure_comp, StateT.run]
      rfl
    · erw [execMachine_handle_inr]
      dsimp only [flipCoinAdv, dummyAdversary, Machine.id, liftNet, corruptRouter,
        IdealFunctionality.toProtocol, fcoinWith, fcoin]
      erw [StateT.run_lift]
      simp only [OracleComp.sumHandler, Machine.liftRightProgram_map,
        Machine.liftRightProgram_query, bind_pure_comp, StateT.run]
      rfl
  rw [h0, h1]
  exact Game.advantage_pure_of_ne (by decide)

/-- Post-delivery guessing boundary (`deliv0 = true` yields `PMF.pure false` in `coinGuessGame`),
plus non-vacuous `1 / 2` unpredictability even with `1 ∈ C`
(`succProbability_coinGuessGame_le_half`, `fcoin_guess_succWithin`). -/
example (κ : ℕ) (z : List Bool) :
    coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ z sampleEnv κ = PMF.pure false ∧
      Game.succProbability (coinGuessGame unifBool probeAdv {1} z sampleEnv κ) ≤ 1 / 2 ∧
      Game.SuccWithin (coinGuessGame unifBool probeAdv {1} z)
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨{1}, env, z⟩) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ucWithinCalls κ 4 ⟨{1}, sampleEnv, z⟩ := by
  refine ⟨?_, succProbability_coinGuessGame_le_half probeAdv (by decide) z sampleEnv κ,
    fcoin_guess_succWithin probeAdv (by decide) _ z, sampleEnv_withinCalls κ {1} z⟩
  let M := execMachine (fcoinWith unifBool).toProtocol (dummyAdversary 2 _ _) κ ∅
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s2 : Bool → CoinTossState := fun c => { s1 with started1 := true, coin := some c }
  let s3 : Bool → CoinTossState := fun c => { s2 c with deliv0 := true }
  have hinit : M.init = pure ((), s0) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, dummyAdversary, liftAdversary]
    simp only [Finset.notMem_empty, decide_false, pure_bind]; rfl
  have hs1 : (M.handle (.inl (0, .toss))).run ((), s0) = pure (none, ((), s1)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
    uc_norm [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0, s1]
  have hs2 :
      Machine.closeEval ((M.handle (.inl (1, .toss))).run ((), s1)) =
        unifBool.eval.map fun c => (none, ((), s2 c)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 1), Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0, s1, s2]
    simp only [show (1 : Fin 2) ≠ 0 by decide, Option.isNone_none, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and]
    uc_norm [PMF.bind_pure_comp]
  dsimp only [coinGuessGame, sampleEnv]
  erw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure M hs1, Machine.closeEval_runFrom_query_bind, hs2,
    PMF.bind_map, PMF.map_bind, ← PMF.bind_const unifBool.eval (PMF.pure false)]
  refine congrArg unifBool.eval.bind (funext fun c => ?_)
  dsimp only [Function.comp]
  have hd0 : (M.handle (.inr (.inr .deliver0))).run ((), s2 c) =
      pure (.inr none, ((), s3 c)) := by
    erw [execMachine_handle_inr, StateT.run_lift]
    dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter, IdealFunctionality.toProtocol,
      fcoinWith, fcoin, StateT.run, s2, s3]
    simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query, bind_pure_comp]
    rfl
  have hq0 : (M.handle (.inl (0, .query))).run ((), s3 c) =
      pure (some (.coin c), ((), s3 c)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
    uc_norm [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s3, s2, s1, s0]
  erw [Machine.runFrom_query_bind_of_pure M hd0, Machine.runFrom_query_bind_of_pure M hq0,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [s3, s2]

private theorem succProbability_corrupt0GuessAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (coinGuessGame unifBool (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  let M := execMachine (fcoinWith unifBool).toProtocol (dummyAdversary 2 _ _) κ {0}
  let s0 : CoinTossState := { corrupt0 := true, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s2 : Bool → CoinTossState := fun c => { s1 with started1 := true, coin := some c }
  have hinit : M.init = pure ((), s0) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, dummyAdversary, liftAdversary]
    simp only [Finset.mem_singleton, decide_true, show (1 : Fin 2) ≠ 0 by decide,
      decide_false, pure_bind]; rfl
  have hs1 : (M.handle (.inr (.inl (0, .toss)))).run ((), s0) = pure (.inl none, ((), s1)) := by
    erw [execMachine_handle_inr, StateT.run_lift]
    dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter, IdealFunctionality.toProtocol,
      fcoinWith, fcoin, StateT.run, s0, s1]
    simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query, bind_pure_comp]
    rfl
  have hs2 :
      Machine.closeEval ((M.handle (.inl (1, .toss))).run ((), s1)) =
        unifBool.eval.map fun c => (none, ((), s2 c)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
      Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0, s1, s2]
    simp only [show (1 : Fin 2) ≠ 0 by decide, Option.isNone_none, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and]
    uc_norm [PMF.bind_pure_comp]
  dsimp only [coinGuessGame, corrupt0GuessAttack]
  erw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure M hs1, Machine.closeEval_runFrom_query_bind, hs2,
    PMF.bind_map, PMF.map_bind, ← PMF.bind_const unifBool.eval (PMF.pure true)]
  refine congrArg unifBool.eval.bind (funext fun c => ?_)
  dsimp only [Function.comp]
  have hs3 : (M.handle (.inr (.inr .query))).run ((), s2 c) =
      pure (.inr (some { started0 := true, started1 := true, coin := some c }),
        ((), s2 c)) := by
    erw [execMachine_handle_inr, StateT.run_lift]
    dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter, IdealFunctionality.toProtocol,
      fcoinWith, fcoin, StateT.run, s2, s1, s0]
    simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query, bind_pure_comp]
    rfl
  erw [Machine.runFrom_query_bind_of_pure M hs3, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  simp [s2, s1, s0]

/-- Sharp `1 / 2` tightness (`fcoin`), constant-coin break (`fcoinWith (pure b)`), and `C = {0}`
counterexample proving `(0 : Fin 2) ∉ C` cannot be dropped in `fcoin_guess_succWithin`
(under both `Game.WithinQueries` and `ucWithinCalls`). -/
example (b : Bool) (κ : ℕ) :
    ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ []) Game.WithinQueries
        (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ [])
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨∅, env, []⟩) (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (coinGuessGame (pure b) (dummyAdversary 2 _ _) ∅ []) Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (coinGuessGame (pure b) (dummyAdversary 2 _ _) ∅ [])
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨∅, env, []⟩) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) {0} []) Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) {0} [])
        (fun κ' qZ env => ucWithinCalls κ' qZ ⟨{0}, env, []⟩) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have h2uc : ucWithinCalls κ 2 ⟨∅, coinGuessAttack b, []⟩ :=
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have h3uc : ucWithinCalls κ 3 ⟨{0}, corrupt0GuessAttack, []⟩ :=
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  refine ⟨Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b)
      (coinGuessAttack_isQueryBounded b κ []) ?_,
    Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b) h2uc ?_,
    Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b)
      (coinGuessAttack_isQueryBounded b κ []) ?_,
    Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b) h2uc ?_,
    Game.SuccWithin.not_of_lt κ 3 corrupt0GuessAttack
      (corrupt0GuessAttack_isQueryBounded κ []) ?_,
    Game.SuccWithin.not_of_lt κ 3 corrupt0GuessAttack h3uc ?_⟩
  · rw [succProbability_coinGuessAttack_unifBool_eq_half]; norm_num
  · rw [succProbability_coinGuessAttack_unifBool_eq_half]; norm_num
  · rw [succProbability_coinGuessAttack_biased_eq_one]; norm_num
  · rw [succProbability_coinGuessAttack_biased_eq_one]; norm_num
  · rw [succProbability_corrupt0GuessAttack_eq_one]; norm_num
  · rw [succProbability_corrupt0GuessAttack_eq_one]; norm_num

end CslibFrontierTests.Crypto.ConcreteUcCoinTossing
