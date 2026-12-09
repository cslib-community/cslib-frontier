/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete

/-!
# Concrete UC tests for ideal coin tossing (`fcoin`)

Standalone private tests exercising every public declaration of
`CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete`:
* monitor state/transition behavior (`CoinTossMonitorState`, `CoinTossMonitorState.input`,
  `fcoinMonitor`), passive monitor equivalence (`exec_fcoinMonitor_false_eq`), unconditional
  `0`-error agreement (`coinAgreementGame`, `coinAgreementGame_false_eq_pure_false`,
  `fcoin_agreement_succWithin`), and the `6`-query equivocation separation (`coinEquivAttack`,
  `coinEquivAttack_isQueryBounded`, `succProbability_coinEquivAttack_eq_one` via
  `Game.SuccWithin.not_of_lt`);
* bit-flip port transforms (`flipCoinOutput`, `flipCoinStatus`, `flipCoinNetR`,
  `flipCoinPartyEnv`, `flipCoinAdv`) and `0`-error execution/indistinguishability symmetry
  (`exec_fcoin_bitFlip_eq`, `fcoin_bitFlip_indistinguishableWithin`);
* parameterized `fcoinWith`, pre-delivery `1 / 2` unpredictability even with `1 ∈ C`
  (`fcoinWith_unifBool_eq`, `coinGuessGame`, `succProbability_coinGuessGame_le_half`,
  `fcoin_guess_succWithin`), `2`-query `1 / 2` tightness and constant-coin break
  (`coinGuessAttack`, `coinGuessAttack_isQueryBounded`,
  `succProbability_coinGuessAttack_unifBool_eq_half`,
  `succProbability_coinGuessAttack_biased_eq_one` via `Game.SuccWithin.not_of_lt`), plus a
  `3`-query `C = {0}` counterexample proving `0 ∉ C` cannot be dropped.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcCoinTossing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-- Non-trivial environment exercising party `toss`, backdoor `deliver0`, and party `query`. -/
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

private theorem monitor_input_toss_smoke :
    (CoinTossMonitorState.input false 0 .toss { base := {} }).eval =
      PMF.pure (none, { base := { started0 := true } }) := by
  rfl

private theorem monitor_equivocate_query_smoke :
    let s : CoinTossMonitorState :=
      { base := { started0 := true, started1 := true, coin := some true, deliv1 := true } }
    (CoinTossMonitorState.input true 1 .query s).eval =
      PMF.pure (some (.coin false), { s with coin1 := some false }) := by
  rfl

private theorem test_fcoinMonitor_backdoor_smoke :
    let s : CoinTossMonitorState := { base := { started0 := true, started1 := true } }
    ((fcoinMonitor false).onBackdoor .deliver0).run s =
      pure (none, { s with base := { s.base with deliv0 := true } }) := by
  rfl

private theorem test_exec_fcoinMonitor_false_eq (κ : ℕ) (z : List Bool) :
    exec (fcoinMonitor false).toProtocol probeAdv {1} sampleEnv κ z =
      exec fcoin.toProtocol probeAdv {1} sampleEnv κ z :=
  exec_fcoinMonitor_false_eq probeAdv {1} sampleEnv κ z

private theorem test_coinAgreementGame_false_eq_pure_false (κ : ℕ) (z : List Bool) :
    coinAgreementGame false probeAdv {1} z sampleEnv κ = PMF.pure false :=
  coinAgreementGame_false_eq_pure_false probeAdv {1} z sampleEnv κ

private theorem test_fcoin_agreement_succWithin (z : List Bool) :
    Game.SuccWithin (coinAgreementGame false probeAdv {1} z) Game.WithinQueries
      (fun _ _ => 0) :=
  fcoin_agreement_succWithin probeAdv {1} Game.WithinQueries z

private theorem test_fcoin_agreement_ucWithinCalls :
    Game.SuccWithin (coinAgreementGame false probeAdv {1} [])
      (fun κ qZ env => ucWithinCalls κ qZ ⟨{1}, env, []⟩) (fun _ _ => 0) :=
  fcoin_agreement_succWithin probeAdv {1}
    (fun κ qZ env => ucWithinCalls κ qZ ⟨{1}, env, []⟩) []

private theorem test_coinEquivAttack_breaks_agreement (κ : ℕ) :
    ¬ Game.SuccWithin (coinAgreementGame true (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt κ 6 coinEquivAttack (coinEquivAttack_isQueryBounded κ []) ?_
  rw [succProbability_coinEquivAttack_eq_one]
  norm_num

private theorem test_flipCoin_transforms :
    flipCoinOutput (.coin true) = .coin false ∧
      flipCoinOutput .abort = .abort ∧
      flipCoinStatus { started0 := true, started1 := false, coin := some false } =
        { started0 := true, started1 := false, coin := some true } ∧
      flipCoinNetR (.inl (some (.coin false))) = .inl (some (.coin true)) ∧
      flipCoinNetR (.inr (some { started0 := true, started1 := false, coin := some true })) =
        .inr (some { started0 := true, started1 := false, coin := some false }) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem test_exec_fcoin_bitFlip_eq (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol (flipCoinAdv probeAdv) {1} (flipCoinPartyEnv sampleEnv) κ z).eval =
      (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval :=
  exec_fcoin_bitFlip_eq probeAdv {1} sampleEnv κ z

private theorem test_fcoin_bitFlip_indistinguishableWithin (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec fcoin.toProtocol probeAdv {1} Z κ z).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol (flipCoinAdv probeAdv) {1} (flipCoinPartyEnv Z) κ z).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  fcoin_bitFlip_indistinguishableWithin probeAdv {1} Game.WithinQueries z

private theorem test_exec_fcoinWith_unifBool_bitFlip (κ : ℕ) (z : List Bool) :
    (exec (fcoinWith unifBool).toProtocol (flipCoinAdv probeAdv) {1}
        (flipCoinPartyEnv sampleEnv) κ z).eval =
      (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval := by
  rw [fcoinWith_unifBool_eq]
  exact exec_fcoin_bitFlip_eq probeAdv {1} sampleEnv κ z

private theorem test_coinGuessGame_le_half_corrupt1 (κ : ℕ) (z : List Bool) :
    Game.succProbability (coinGuessGame unifBool probeAdv {1} z sampleEnv κ) ≤ 1 / 2 :=
  succProbability_coinGuessGame_le_half probeAdv (by decide) z sampleEnv κ

private theorem test_fcoin_guess_succWithin_corrupt1 (z : List Bool) :
    Game.SuccWithin (coinGuessGame unifBool probeAdv {1} z) Game.WithinQueries
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  fcoin_guess_succWithin probeAdv (by decide) Game.WithinQueries z

private theorem test_coinGuessAttack_tight_unif (b : Bool) (κ : ℕ) :
    ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => (1 / 3 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b)
    (coinGuessAttack_isQueryBounded b κ []) ?_
  rw [succProbability_coinGuessAttack_unifBool_eq_half]
  norm_num

private theorem test_coinGuessAttack_breaks_biased (b : Bool) (κ : ℕ) :
    ¬ Game.SuccWithin (coinGuessGame (pure b) (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt κ 2 (coinGuessAttack b)
    (coinGuessAttack_isQueryBounded b κ []) ?_
  rw [succProbability_coinGuessAttack_biased_eq_one]
  norm_num

/-- `3`-query guessing strategy for `C = {0}` proving `(0 : Fin 2) ∉ C` cannot be dropped in
`fcoin_guess_succWithin`: starts corrupted party `0` and honest party `1`, then reads `coin` from
`CoinTossBackdoor.query` while `deliv0 = false`. -/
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

private theorem succProbability_corrupt0GuessAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGame unifBool (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  let M := execMachine (fcoinWith unifBool).toProtocol (dummyAdversary 2 _ _) κ {0}
  let s0 : CoinTossState := { corrupt0 := true, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  have hrun : coinGuessGame unifBool (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ =
      PMF.pure true := by
    dsimp only [coinGuessGame, corrupt0GuessAttack]
    have hc0 : decide ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))) = true := by decide
    have hc1 : decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) = false := by decide
    have hinit : M.init = pure ((), s0) := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
        IdealFunctionality.toProtocol, dummyAdversary, liftAdversary]
      simp only [hc0, hc1, pure_bind]
      rfl
    erw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind]
    have hs1 : Machine.closeEval ((M.handle (.inr (.inl (0, .toss)))).run ((), s0)) =
        PMF.pure (.inl none, ((), s1)) := by
      dsimp only [M]
      erw [execMachine_handle_inr]
      dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter]
      erw [StateT.run_lift]
      simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query,
        IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, bind_pure_comp, s0, s1]
      erw [Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
      rfl
    erw [Machine.closeEval_runFrom_query_pure M (.inr (.inl (0, .toss))) ((), s0) (.inl none)
      ((), s1) _ hs1, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    have hs2 : Machine.closeEval ((M.handle (.inl (1, .toss))).run ((), s1)) =
        unifBool.eval.map fun c =>
          (none, ((), { s1 with started1 := true, coin := some c })) := by
      dsimp only [M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _
          (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
        Machine.closeEval_map]
      dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run]
      erw [Machine.closeEval_sample]
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [s0, s1, h10, Option.isNone_none, ↓reduceIte, Bool.false_eq_true, Bool.true_and,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      rfl
    erw [hs2, PMF.bind_map, PMF.map_bind]
    dsimp only [M, Function.comp]
    rw [← PMF.bind_const unifBool.eval (PMF.pure true)]
    refine congrArg unifBool.eval.bind (funext fun c => ?_)
    let s2 : CoinTossState := { s1 with started1 := true, coin := some c }
    let st3 : CoinTossStatus :=
      { started0 := true, started1 := true, coin := some c }
    have hs3 : Machine.closeEval ((M.handle (.inr (.inr .query))).run ((), s2)) =
        PMF.pure (.inr (some st3), ((), s2)) := by
      dsimp only [M]
      erw [execMachine_handle_inr]
      dsimp only [dummyAdversary, Machine.id, liftNet, corruptRouter]
      erw [StateT.run_lift]
      simp only [Machine.liftRightProgram_map, Machine.liftRightProgram_query,
        IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, bind_pure_comp,
        s2, s1, s0, st3]
      erw [Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
      rfl
    erw [Machine.closeEval_runFrom_query_pure M (.inr (.inr .query)) ((), s2) _ ((), s2) _ hs3,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [st3, s2, s1, s0]
  simp [hrun, Game.succProbability]

private theorem test_fcoin_guess_requires_honest0 (κ : ℕ) :
    ¬ Game.SuccWithin (coinGuessGame unifBool (dummyAdversary 2 _ _) {0} [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt κ 3 corrupt0GuessAttack
    (corrupt0GuessAttack_isQueryBounded κ []) ?_
  rw [succProbability_corrupt0GuessAttack_eq_one]
  norm_num

end CslibFrontierTests.Crypto.ConcreteUcCoinTossing
