/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatchConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `Functionality/SubmitLatchConcrete`

Scoped `module` usability and boundary witnesses for
`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatchConcrete.lean` (`0` `import all`,
`0` exported declarations):
* honest `submit -> finalize -> release -> read` liveness and `execMachine` invariant/read validity
  with a stateful non-dummy adversary (`State := ℕ`);
* `decide` non-vacuity of all four `SubmitLatchGuardState.badTransition` safety clauses;
* `{Resource := ULift ℕ}` soundness (`allowOverwrite = false`) vs `2`-call `allowOverwrite = true`
  refutation, pre-finalization non-interference vs `3`-call post-finalize sharpness (plus
  `submitter ∈ C` and `m₀ = m₁` tightness), `4`-call `Overwritable` / `2`-call `EarlyRelease`
  refutations, and `IsBounded 0` budget composition.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSubmitLatch

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-- Honest liveness: `submit true -> finalize -> release -> read` delivers `some (.latched (some
true))` to party `1` with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    let env : Environment 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (RoutedNetQ 2 (SubmitLatchInput Bool) (SubmitLatchBackQ Bool))
        (RoutedNetR (SubmitLatchOutput Bool) (SubmitLatchBackR Bool)) := fun _ _ => do
      let _ ← queryParty (0 : Fin 2) (.submit true)
      let _ ← queryAdv (.inr .finalize)
      let _ ← queryAdv (.inr .release)
      let out ← queryParty (1 : Fin 2) .read
      pure <| decide (out = some (.latched (some true)))
    (exec (fsubmitLatch 2 0 Bool).toProtocol (dummyAdversary 2 _ _) ∅ env κ z).eval =
      PMF.pure true := by
  intro env
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [env]
  uc_norm [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsubmitLatch, queryParty,
    queryAdv, SubmitLatchState.onInput, SubmitLatchState.onBackdoor, Finset.notMem_empty,
    ↓reduceIte, StateT.run]
  simp

/-- `fsubmitLatch_rel_of_mem_support_execMachine` and `fsubmitLatch_honest_read_eq_submitted` on a
stateful non-dummy adversary (`State := ℕ`, `C = {1}`). -/
example (κ : ℕ) (prog : ProbOracleComp
      (execSpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool) Unit Unit) Bool) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    ∀ {a : Bool} {st₁ : (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).State},
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).runFrom prog
          ((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool)))).support →
      ∀ {v : Option Bool},
        (st₁.2.onInput (0 : Fin 2) (1 : Fin 2) .read).1 = some (.latched v) →
        st₁.2.submitterCorrupt = false ∧ st₁.2.released = true ∧
          ∃ m, st₁.2.submitted = some m ∧ v = some m := by
  intro countAdv a st₁ hx v hread
  have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hinit : ((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool)) ∈
      (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).init.eval.support := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fsubmitLatch, countAdv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, decide_eq_false hs]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨(fsubmitLatch_rel_of_mem_support_execMachine 0 countAdv κ {1} prog _ hx).1.honest_iff.mpr
      rfl,
    fsubmitLatch_honest_read_eq_submitted 0 countAdv κ hs prog hinit hx hread⟩

/-- Non-vacuity of all four `SubmitLatchGuardState.badTransition` clauses vs valid transitions. -/
example :
    SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := true, outcome := some (some false) } : SubmitLatchState Bool)
        { submitterCorrupt := true, outcome := some (some true) } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false, outcome := some (some true) } =
          true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, outcome := some none } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, released := true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false,
          outcome := some (some false) } = false ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false,
           outcome := some (some false) } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false,
          outcome := some (some false), released := true } = false := by
  decide

/-- Soundness (`allowOverwrite = false`, `{Resource := ULift ℕ}`, stateful adversary) vs `2`-call
`Game.SuccWithin.not_of_lt` refutation (`allowOverwrite = true`, `C = {1}`). -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool false countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool true countAdv)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro countAdv
  refine ⟨succWithin_submitLatchSoundnessGame (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_⟩
  exact Game.SuccWithin.not_of_lt 0 2 ⟨{1}, submitLatchOverwriteEnv 0 false true, []⟩
    (submitLatchOverwriteEnv_isQueryBounded 0 false true 0 [])
    (lt_of_lt_of_eq (by norm_num)
      (succProbability_submitLatchOverwrite_eq_one 0 countAdv (by decide) (by decide) 0 []).symm)

/-- Pre-finalization non-interference (`{Resource := ULift ℕ}`) vs `3`-call post-finalize
`Game.IndistinguishableWithin.not_of_lt` refutation, plus `submitter ∈ C` / `m₀ = m₁` tightness. -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchChallengeInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.IndistinguishableWithin
        (ucGame (fsubmitLatchChallenge 2 0 Bool false false).toProtocol countAdv)
        (ucGame (fsubmitLatchChallenge 2 0 Bool false true).toProtocol countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true false).toProtocol)
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true true).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      advantage (fsubmitLatchChallenge 2 0 Bool true false).toProtocol
        (fsubmitLatchChallenge 2 0 Bool true true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {0}
        (submitLatchFinalizeDist 0 false true) 0 [] = 0 ∧
      advantage (fsubmitLatchChallenge 2 0 Bool true false).toProtocol
        (fsubmitLatchChallenge 2 0 Bool true true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅
        (submitLatchFinalizeDist 0 false false) 0 [] = 0 := by
  intro countAdv
  refine ⟨indistinguishableWithin_fsubmitLatchChallenge_preFinalize
      (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_, ?_, ?_⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 3
      ⟨{1}, submitLatchFinalizeDist 0 false true, []⟩
      (submitLatchFinalizeDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatchChallenge_eq_one 0 (by decide) (by decide) 0 []).symm)
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]

/-- `4`-call `Overwritable` and `2`-call `EarlyRelease` (`C = ∅`, `C = {0}`) separations, plus
`IsBounded 0` budget composition with a stateful non-dummy adversary. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchOverwritable 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ C).IsBounded 1 ∧
      (execMachine (fsubmitLatchGuard 2 0 Bool false).toProtocol countAdv κ C).IsBounded 1 := by
  intro countAdv
  have hAdv : (countAdv κ C).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hLift := Machine.isBounded_liftRight
    (partySpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)) hAdv
  refine ⟨?_, ?_, ?_, hLift.comp (isBounded_routeCorrupt C (fsubmitLatch_isBounded 2 0 Bool κ C)),
    hLift.comp (isBounded_routeCorrupt C (fsubmitLatchGuard_isBounded 2 0 Bool false κ C))⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 4 ⟨{1}, submitLatchResubmitDist 0 false true, []⟩
      (submitLatchResubmitDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatch_vs_overwritable_eq_one 0 (by decide) (by decide) 0 []).symm)
  · exact Game.IndistinguishableWithin.not_of_lt 0 2 ⟨{0}, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 [])
      (lt_of_lt_of_eq (by norm_num) (advantage_fsubmitLatch_vs_earlyRelease_eq_one 0 {0} 0 []).symm)
  · exact Game.IndistinguishableWithin.not_of_lt 0 2 ⟨∅, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 [])
      (lt_of_lt_of_eq (by norm_num) (advantage_fsubmitLatch_vs_earlyRelease_eq_one 0 ∅ 0 []).symm)

end CslibFrontierTests.Crypto.ConcreteUcSubmitLatch
