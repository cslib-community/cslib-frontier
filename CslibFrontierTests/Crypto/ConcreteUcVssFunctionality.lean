/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.VSSConcrete

/-!
# Concrete UC tests for deal-phase privacy of `fvss`

Cross-`module` checks of pointwise deal privacy: equal-leakage secrets `2` and `4` modulo two give
identical executions both for the preloaded functionality `fvssAfterDeal` and behind an explicit
`.deal` prefix with an honest dealer, and with a corrupt dealer the prefix is discarded even for
secrets `1` and `2` with different leakage. The environment body polls the backdoor status, which
reveals the leakage of the submission.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcVssFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Game
open scoped NNReal

private def mod2Leak : ℕ → ℕ := fun x => x % 2

/-- `1`-call body polling the backdoor status and checking that the submitted leakage is `0`. -/
private def leakProbe : Environment 3 (VSSInput ℕ) (VSSOutput ℕ)
    (RoutedNetQ 3 (VSSInput ℕ) (VSSBackQ 3 ℕ)) (RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) :=
  fun _ _ => do
    let r ← queryAdv (.inr .poll)
    match r with
    | .inr (.status st) => return decide (st.submittedLeak = some 0)
    | _ => return false

private theorem leakProbe_noHonestOpenReq (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (leakProbe κ z) := by
  dsimp only [leakProbe, queryAdv, ProbOracleComp.query]
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial)) fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _

/-- Honest dealer, equal-leakage secrets `2` and `4`: the preloaded and the explicitly prefixed
executions coincide, and the prefixed challenge game has advantage `0` for every admitted body. -/
private theorem test_honestDealer_privacy :
    exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 [] =
      exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 4).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 [] ∧
    exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) leakProbe) 0 [] =
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 4) leakProbe) 0 [] ∧
    IndistinguishableWithin
      (fun body => ucGame (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _)
        ⟨{1}, vssDealEnv 0 (fun _ => 2) body, []⟩)
      (fun body => ucGame (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _)
        ⟨{1}, vssDealEnv 0 (fun _ => 4) body, []⟩)
      (fun κ (_ : Unit) body => ProbOracleComp.QueriesSatisfy
        (NoHonestOpenReq ({1} : Finset (Fin 3))) (body κ []))
      (fun _ _ => 0) :=
  ⟨fvss_dealPrivacy_eq 0 mod2Leak _ _ leakProbe 0 [] (by decide) (leakProbe_noHonestOpenReq _ 0 []),
    exec_fvss_dealEnv_eq 0 mod2Leak _ leakProbe 0 [] (leakProbe_noHonestOpenReq _ 0 [])
      fun _ => by decide,
    fvss_dealPrivacy_indistinguishableWithin 0 mod2Leak _ (s₀ := fun _ => 2) (s₁ := fun _ => 4)
      (fun _ _ => by decide) _ [] fun _ _ _ h => h⟩

/-- With a corrupt dealer the `.deal` prefix is discarded, so even secrets `1` and `2` with
different leakage `mod2Leak` give the same execution. -/
private theorem test_corruptDealer_execEq :
    exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({0} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 1) leakProbe) 0 [] =
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({0} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) leakProbe) 0 [] ∧
      mod2Leak 1 ≠ mod2Leak 2 :=
  ⟨exec_fvss_dealEnv_eq 0 mod2Leak _ leakProbe 0 [] (leakProbe_noHonestOpenReq _ 0 [])
      fun h => absurd (Finset.mem_singleton_self 0) h,
    by decide⟩

/-- Cross-module ordinary-`import` definitional access to `(fvssAfterDeal ...).State`, `.init`,
`.onInput`, and `.onBackdoor`. -/
private theorem test_fvssAfterDeal_interface :
    (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).State = VSSState 3 ℕ ∧
      (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).init 0 {1} =
        pure (VSSState.onInput 0 0 (.deal 2) { corrupt := {1} }).2 ∧
      (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).onInput = (fvss 3 0 ℕ ℕ mod2Leak).onInput ∧
      (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).onBackdoor = (fvss 3 0 ℕ ℕ mod2Leak).onBackdoor :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Cross-module ordinary-`import` unfolding of `vssDealEnv` to establish a concrete `ucWithinCalls`
total-call budget of `2` queries. -/
private theorem test_vssDealEnv_ucWithinCalls (κ : ℕ) (s : ℕ → ℕ) :
    ucWithinCalls κ 2 ⟨{1}, vssDealEnv 0 s leakProbe, []⟩ := by
  dsimp only [ucWithinCalls, vssDealEnv, leakProbe, queryParty, queryAdv, ProbOracleComp.query]
  refine .liftBind _ _ 1 fun _ => ?_
  refine .liftBind _ _ 0 fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _ 0

private theorem closeEval_leakProbe_postDeal
    (init : ℕ → Finset (Fin 3) → ProbComp (VSSState 3 ℕ)) (s : ℕ) :
    PMF.map Prod.fst (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 3))
        (({ fvss 3 0 ℕ ℕ mod2Leak with init := init } :
            IdealFunctionality 3 (VSSInput ℕ) (VSSOutput ℕ) (VSSBackQ 3 ℕ)
              (VSSBackR 3 ℕ ℕ)).toProtocol 0 {1})).runFrom
        (leakProbe 0 [])
        (VSSState.onInput 0 0 (.deal s) ({ corrupt := {1} } : VSSState 3 ℕ)).2)) =
      PMF.pure (decide (s % 2 = 0)) := by
  dsimp only [leakProbe, queryAdv]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    closeEval_corruptRouter_inr_inr]
  have hback : Machine.closeEval
      (((({ fvss 3 0 ℕ ℕ mod2Leak with init := init } :
          IdealFunctionality 3 (VSSInput ℕ) (VSSOutput ℕ) (VSSBackQ 3 ℕ)
            (VSSBackR 3 ℕ ℕ)).toProtocol 0 {1}).handle (.inr .poll)).run
        (VSSState.onInput 0 0 (.deal s) ({ corrupt := {1} } : VSSState 3 ℕ)).2) =
      PMF.pure
        (((VSSState.onInput 0 0 (.deal s) ({ corrupt := {1} } : VSSState 3 ℕ)).2).onBackdoor
          0 mod2Leak .poll) := by
    dsimp only [IdealFunctionality.toProtocol, fvss, StateT.run]
    exact (Machine.closeEval_sample _).trans (ProbComp.eval_pure _)
  erw [hback, PMF.pure_map, PMF.pure_bind]
  dsimp only [VSSState.onInput, VSSState.onBackdoor]
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp only [VSSState.status, Option.map_some, mod2Leak, Option.some.injEq]

private theorem eval_fvssAfterDeal_leakProbe (s : ℕ) :
    (exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak s).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 []).eval =
      PMF.pure (decide (s % 2 = 0)) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter ({1} : Finset (Fin 3))
      ((fvssAfterDeal 3 0 ℕ ℕ mod2Leak s).toProtocol 0 {1})).init.eval =
      PMF.pure (VSSState.onInput 0 0 (.deal s) { corrupt := {1} }).2 := by
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvssAfterDeal]
    exact ProbComp.eval_pure _
  erw [hinit, PMF.pure_bind]
  exact closeEval_leakProbe_postDeal _ s

private theorem eval_fvss_vssDealEnv_leakProbe (s : ℕ) :
    (exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => s) leakProbe) 0 []).eval =
      PMF.pure (decide (s % 2 = 0)) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter ({1} : Finset (Fin 3))
      ((fvss 3 0 ℕ ℕ mod2Leak).toProtocol 0 {1})).init.eval =
      PMF.pure ({ corrupt := {1} } : VSSState 3 ℕ) := by
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvss]
    exact ProbComp.eval_pure _
  erw [hinit, PMF.pure_bind]
  dsimp only [vssDealEnv, queryParty]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  have hdeal : Machine.closeEval
      (((corruptRouter ({1} : Finset (Fin 3))
        ((fvss 3 0 ℕ ℕ mod2Leak).toProtocol 0 {1})).handle (.inl (0, .deal s))).run
          { corrupt := {1} }) =
      PMF.pure (none, (VSSState.onInput 0 0 (.deal s) { corrupt := {1} }).2) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (by decide)]
    dsimp only [IdealFunctionality.toProtocol, fvss, StateT.run]
    exact (Machine.closeEval_sample _).trans (ProbComp.eval_pure _)
  erw [hdeal, PMF.pure_bind]
  exact closeEval_leakProbe_postDeal _ s

/-- Concrete non-trivial evaluations of `fvssAfterDeal` and `vssDealEnv` (`true` for secret `2` vs
`false` for secret `1`), together with `fvssAfterDeal_indistinguishableWithin` instantiated on the
exposed `leakProbe` test. -/
private theorem test_honestDealer_eval_and_afterDeal_indistinguishable :
    (exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 []).eval = PMF.pure true ∧
      (exec (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 1).toProtocol (dummyAdversary 3 _ _)
        ({1} : Finset (Fin 3)) leakProbe 0 []).eval = PMF.pure false ∧
      (exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) leakProbe) 0 []).eval = PMF.pure true ∧
      (exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 1) leakProbe) 0 []).eval = PMF.pure false ∧
      Game.succProbability
        (ucGame (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).toProtocol (dummyAdversary 3 _ _)
          ⟨{1}, leakProbe, []⟩ 0) = 1 ∧
      Game.succProbability
        (ucGame (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 1).toProtocol (dummyAdversary 3 _ _)
          ⟨{1}, leakProbe, []⟩ 0) = 0 ∧
      Game.advantage
        (ucGame (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 2).toProtocol (dummyAdversary 3 _ _)
          ⟨{1}, leakProbe, []⟩ 0)
        (ucGame (fvssAfterDeal 3 0 ℕ ℕ mod2Leak 4).toProtocol (dummyAdversary 3 _ _)
          ⟨{1}, leakProbe, []⟩ 0) ≤ 0 :=
  ⟨by simpa using eval_fvssAfterDeal_leakProbe 2,
    by simpa using eval_fvssAfterDeal_leakProbe 1,
    by simpa using eval_fvss_vssDealEnv_leakProbe 2,
    by simpa using eval_fvss_vssDealEnv_leakProbe 1,
    by rw [ucGame, eval_fvssAfterDeal_leakProbe]; simp [Game.succProbability],
    by rw [ucGame, eval_fvssAfterDeal_leakProbe]; simp [Game.succProbability],
    fvssAfterDeal_indistinguishableWithin (Resource := Unit) 0 mod2Leak
      (dummyAdversary 3 _ _) (by decide) 0 () ⟨{1}, leakProbe, []⟩
      (leakProbe_noHonestOpenReq _ 0 [])⟩

end CslibFrontierTests.Crypto.ConcreteUcVssFunctionality
