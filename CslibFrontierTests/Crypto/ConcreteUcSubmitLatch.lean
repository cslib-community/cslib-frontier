/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatchConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `Functionality/SubmitLatchConcrete`

Standalone `example`-only verification checks on
`CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatchConcrete.lean` (`0` non-`Init`
`public import`s, `0` declarations):

* honest liveness (`submit true -> finalize -> release -> read` returns `some (.latched (some
  true))`) and `fsubmitLatch_honest_read_eq_submitted` /
  `fsubmitLatch_rel_of_mem_support_execMachine` on a stateful non-dummy adversary;
* individual non-vacuity of all four `SubmitLatchGuardState.badTransition` safety clauses plus
  concrete `SubmitLatchGuardState.onInput`/`onBackdoor` and
  `SubmitLatchState.challengeInput` traces;
* `{Resource := ULift ℕ}`-polymorphic `succWithin_submitLatchSoundnessGame` (`< 1 / 2` bound check)
  on a stateful non-dummy adversary vs direct `Game.SuccWithin.not_of_lt` refutation at `2` calls
  (`ucWithinCalls`) when `allowOverwrite = true` with non-empty corruption set `C = {1}`;
* `{Resource := ULift ℕ}`-polymorphic pre-finalization non-interference
  (`exec_fsubmitLatchChallenge_preFinalize_eq`,
  `indistinguishableWithin_fsubmitLatchChallenge_preFinalize`) vs direct
  `Game.IndistinguishableWithin.not_of_lt` refutation at `3` calls once `finalize` is enabled, plus
  necessity of `submitter ∉ C` and `m₀ ≠ m₁`;
* direct `Game.IndistinguishableWithin.not_of_lt` refutations separating `fsubmitLatch` from
  `fsubmitLatchOverwritable` (`4` calls, plus `m₀ = m₁` and `submitter ∈ C` tightness) and from
  `fsubmitLatchEarlyRelease` (`2` calls across `C = ∅`, `C = {0}`, and a coin-flipped fractional
  `1 / 2` distinguisher);
* concrete call-budget composition combining `fsubmitLatch_isBounded` /
  `fsubmitLatchGuard_isBounded` with a stateful non-dummy adversary.

Every check is an `example`; the file declares nothing.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSubmitLatch

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-- Honest liveness: `submit true -> finalize -> release -> read` delivers `some (.latched (some
true))` to party `1` with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    let honestLivenessEnv :
        Environment 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
          (RoutedNetQ 2 (SubmitLatchInput Bool) (SubmitLatchBackQ Bool))
          (RoutedNetR (SubmitLatchOutput Bool) (SubmitLatchBackR Bool)) :=
      fun _ _ => do
        let _ ← queryParty (0 : Fin 2) (.submit true)
        let _ ← queryAdv (.inr .finalize)
        let _ ← queryAdv (.inr .release)
        let out ← queryParty (1 : Fin 2) .read
        pure <| decide (out = some (.latched (some true)))
    (exec (fsubmitLatch 2 0 Bool).toProtocol (dummyAdversary 2 _ _) ∅
      honestLivenessEnv κ z).eval = PMF.pure true := by
  intro honestLivenessEnv
  let F := fsubmitLatch 2 0 Bool
  let onIn : Fin 2 → SubmitLatchInput Bool → F.State →
      Option (SubmitLatchOutput Bool) × F.State :=
    fun i x s => SubmitLatchState.onInput 0 i x s
  let onBack : SubmitLatchBackQ Bool → F.State → SubmitLatchBackR Bool × F.State :=
    fun q s => SubmitLatchState.onBackdoor q s
  let s₀ : F.State := ({ submitterCorrupt := false } : SubmitLatchState Bool)
  have hInStep : ∀ (i : Fin 2) x (s : F.State) (cont : _ → ProbOracleComp _ Bool),
      Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
        (queryParty i x >>= cont) s) =
        Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
          (cont (if i ∈ (∅ : Finset (Fin 2)) then (none, s) else onIn i x s).1)
          (if i ∈ (∅ : Finset (Fin 2)) then (none, s) else onIn i x s).2) :=
    fun i x s cont => Machine.closeEval_runFrom_query_pure
      (corruptRouter ∅ (F.toProtocol κ ∅)) (Sum.inl (i, x)) s _ _ cont
      (congrArg Machine.closeEval
        (F.corruptRouter_handle_inl_run_pure κ ∅ (fun _ _ _ => rfl) i x s))
  have hBackStep : ∀ bq (s : F.State) (cont : _ → ProbOracleComp _ Bool),
      Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
        (queryAdv (Sum.inr bq) >>= cont) s) =
        Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
          (cont (.inr (onBack bq s).1)) (onBack bq s).2) := by
    intro bq s cont
    refine Machine.closeEval_runFrom_query_pure (corruptRouter ∅ (F.toProtocol κ ∅))
      (Sum.inr (Sum.inr bq)) s _ _ cont ?_
    rw [F.corruptRouter_handle_inr_run_pure κ ∅ (onIn := onIn) (onBack := onBack)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (Sum.inr bq) s]
    exact congrArg (fun p => Machine.closeEval (pure p)) (routedPure_inr ∅ onIn onBack bq s)
  have hpureEnd : ∀ (a : Bool) (s : F.State),
      PMF.map Prod.fst
          (Machine.closeEval ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom (pure a) s)) =
        PMF.pure a :=
    fun a s => (congrArg (PMF.map Prod.fst)
      ((congrArg Machine.closeEval
        (Machine.runFrom_pure (corruptRouter ∅ (F.toProtocol κ ∅)) a s)).trans
        (Machine.closeEval_pure _))).trans (PMF.pure_map _ _)
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ (ProbComp.eval_pure s₀)]
  dsimp only [honestLivenessEnv]
  rw [hInStep, hBackStep, hBackStep, hInStep]
  refine (hpureEnd _ _).trans ?_
  simp [s₀, onIn, onBack, SubmitLatchState.onInput, SubmitLatchState.onBackdoor]

/-- `fsubmitLatch_rel_of_mem_support_execMachine` and `fsubmitLatch_honest_read_eq_submitted` on a
stateful non-dummy adversary (`State := ℕ`) with non-empty corruption set `C = {1}` (`0 ∉ {1}`). -/
example (κ : ℕ) (prog : ProbOracleComp
      (execSpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool) Unit Unit) Bool) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    ∀ {a : Bool} {st₁ : (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).State},
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).runFrom prog
          (((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool)) :
            (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).State))).support →
      ∀ {v : Option Bool},
        (st₁.2.onInput (0 : Fin 2) (1 : Fin 2) .read).1 = some (.latched v) →
        st₁.2.submitterCorrupt = false ∧ st₁.2.released = true ∧
          ∃ m, st₁.2.submitted = some m ∧ v = some m := by
  intro countAdv a st₁ hx v hread
  have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let st₀ : (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).State :=
    ((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool))
  have hinit : st₀ ∈
      (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).init.eval.support := by
    dsimp only [st₀, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fsubmitLatch, countAdv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, decide_eq_false hs]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hrel := (fsubmitLatch_rel_of_mem_support_execMachine 0 countAdv κ {1} prog st₀ hx).1
  have hvalid := fsubmitLatch_honest_read_eq_submitted 0 countAdv κ hs prog hinit hx hread
  exact ⟨hrel.honest_iff.mpr rfl, hvalid⟩

/-- Non-vacuity of all four `SubmitLatchGuardState.badTransition` safety clauses on concrete forged
transitions, contrasted with valid honest submit/finalize/release transitions. -/
example :
    SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := true, outcome := some (some false) } : SubmitLatchState Bool)
        { submitterCorrupt := true, outcome := some (some true) } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false, outcome := some (some true) } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, outcome := some none } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, released := true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false } = false ∧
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

/-- Concrete `SubmitLatchGuardState.onInput`/`onBackdoor` and `SubmitLatchState.challengeInput`
step evaluations across protected (`allowOverwrite = false`), overwritable (`allowOverwrite =
true`), and left/right challenge traces. -/
example :
    let g₀ : SubmitLatchGuardState Bool := { latch := { submitterCorrupt := false } }
    let g₁ := (g₀.onInput false (0 : Fin 2) 0 (.submit false)).2
    let g₂ := (g₁.onBackdoor .finalize).2
    let g₃ := (g₂.onBackdoor .release).2
    let bad := (g₁.onInput true (0 : Fin 2) 0 (.submit true)).2
    g₃.violated = false ∧
      g₃.latch = ⟨false, some false, some (some false), true⟩ ∧
      bad.violated = true ∧
      (({ submitterCorrupt := false } : SubmitLatchState Bool).challengeInput
          (0 : Fin 2) 0 false (.submitPair false true)).2.submitted = some false ∧
      (({ submitterCorrupt := false } : SubmitLatchState Bool).challengeInput
          (0 : Fin 2) 0 true (.submitPair false true)).2.submitted = some true ∧
      (({ submitterCorrupt := false, outcome := some (some true),
          released := true } : SubmitLatchState Bool).challengeInput
          (0 : Fin 2) 1 false .read).1 = some (.latched (some true)) ∧
      ({ submitterCorrupt := true } : SubmitLatchState Bool).onBackdoor
          (.corruptLatch (some true)) =
        (.ack, { submitterCorrupt := true, outcome := some (some true) }) := by
  simp [SubmitLatchGuardState.onInput, SubmitLatchGuardState.onBackdoor,
    SubmitLatchGuardState.badTransition, SubmitLatchState.onInput,
    SubmitLatchState.onBackdoor, SubmitLatchState.challengeInput]

/-- Concrete `{Resource := ULift ℕ}` latch soundness (`allowOverwrite = false`) on a stateful
non-dummy adversary (`< 1 / 2` bound check) and non-vacuity refutation (`allowOverwrite = true`) via
direct `Game.SuccWithin.not_of_lt` at `2` calls with non-empty corruption set `C = {1}`. -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool false countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      Game.succProbability (submitLatchSoundnessGame 2 0 Bool false countAdv
        ⟨{1}, submitLatchOverwriteEnv 0 false true, []⟩ 0) < (1 / 2 : ℝ≥0) ∧
      ¬ Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool true countAdv)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro countAdv
  refine ⟨succWithin_submitLatchSoundnessGame (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_, ?_⟩
  · rw [submitLatchSoundnessGame_eq_pure_false, Game.succProbability_eq_zero_iff.mpr rfl]
    norm_num
  · have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hne : false ≠ true := by decide
    exact Game.SuccWithin.not_of_lt 0 2
      ⟨{1}, submitLatchOverwriteEnv 0 false true, []⟩
      (submitLatchOverwriteEnv_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_submitLatchOverwrite_eq_one 0 countAdv hs hne 0 []).symm)

/-- `{Resource := ULift ℕ}` pre-finalization non-interference (`finalizeEnabled = false`) on a
stateful non-dummy adversary vs direct `Game.IndistinguishableWithin.not_of_lt` refutation at `3`
calls once `finalize` is enabled (`C = {1}`, `0 ∉ {1}`), plus necessity of `submitter ∉ C` and
`m₀ ≠ m₁`. -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchChallengeInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.IndistinguishableWithin
        (ucGame (fsubmitLatchChallenge 2 0 Bool false false).toProtocol countAdv)
        (ucGame (fsubmitLatchChallenge 2 0 Bool false true).toProtocol countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      advantage (fsubmitLatchChallenge 2 0 Bool false false).toProtocol
        (fsubmitLatchChallenge 2 0 Bool false true).toProtocol countAdv countAdv {1}
        (fun _ _ => queryParty (0 : Fin 2) (.submitPair false true) *> pure true) 0 [] = 0 ∧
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
  have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : false ≠ true := by decide
  refine ⟨indistinguishableWithin_fsubmitLatchChallenge_preFinalize
      (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_, ?_, ?_, ?_⟩
  · simp only [advantage, exec_fsubmitLatchChallenge_preFinalize_eq, Game.advantage_self]
  · have hadv : Game.advantage
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true false).toProtocol
          ⟨{1}, submitLatchFinalizeDist 0 false true, []⟩ 0)
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true true).toProtocol
          ⟨{1}, submitLatchFinalizeDist 0 false true, []⟩ 0) = 1 :=
      advantage_fsubmitLatchChallenge_eq_one 0 hs hne 0 []
    exact Game.IndistinguishableWithin.not_of_lt 0 3
      ⟨{1}, submitLatchFinalizeDist 0 false true, []⟩
      (submitLatchFinalizeDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num) hadv.symm)
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]

/-- Re-submission overwrite sharpness (`fsubmitLatch` vs `fsubmitLatchOverwritable`) via direct
`Game.IndistinguishableWithin.not_of_lt` at `4` calls (`C = {1}`, `false ≠ true`), plus `m₀ = m₁`
and `submitter ∈ C` tightness checks. -/
example :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchOverwritable 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      advantage (fsubmitLatch 2 0 Bool).toProtocol (fsubmitLatchOverwritable 2 0 Bool).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅
        (submitLatchResubmitDist 0 true true) 0 [] = 0 ∧
      advantage (fsubmitLatch 2 0 Bool).toProtocol (fsubmitLatchOverwritable 2 0 Bool).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {0}
        (submitLatchResubmitDist 0 false true) 0 [] = 0 := by
  have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : false ≠ true := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hadv : Game.advantage
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol
          ⟨{1}, submitLatchResubmitDist 0 false true, []⟩ 0)
        (ucDummyGame (fsubmitLatchOverwritable 2 0 Bool).toProtocol
          ⟨{1}, submitLatchResubmitDist 0 false true, []⟩ 0) = 1 :=
      advantage_fsubmitLatch_vs_overwritable_eq_one 0 hs hne 0 []
    exact Game.IndistinguishableWithin.not_of_lt 0 4
      ⟨{1}, submitLatchResubmitDist 0 false true, []⟩
      (submitLatchResubmitDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num) hadv.symm)
  · rw [advantage, eval_exec_fsubmitLatch_resubmitDist,
      eval_exec_fsubmitLatchOverwritable_resubmitDist]
    simp [Game.advantage]
  · rw [advantage, eval_exec_fsubmitLatch_resubmitDist,
      eval_exec_fsubmitLatchOverwritable_resubmitDist]
    simp [Game.advantage]

/-- Release-before-submit sharpness (`fsubmitLatch` vs `fsubmitLatchEarlyRelease`) via direct
`Game.IndistinguishableWithin.not_of_lt` at `2` calls across both `C = ∅` and `C = {0}`, plus a
coin-flipped probabilistic distinguisher achieving exact fractional advantage `1 / 2` (`< 1`). -/
example :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 2
      ⟨∅, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatch_vs_earlyRelease_eq_one 0 ∅ 0 []).symm)
  · exact Game.IndistinguishableWithin.not_of_lt 0 2
      ⟨{0}, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatch_vs_earlyRelease_eq_one 0 {0} 0 []).symm)

/-- Coin-flipped probabilistic separation (`advantage = 1 / 2 < 1`, `3` total calls = `1` coin
sample + `2` external queries): tossing `ProbComp.uniform Bool` before invoking
`submitLatchEarlyReleaseDist 2 Bool` under corrupted submitter `{0}` yields exact fractional
advantage `1 / 2` and refutes `Game.IndistinguishableWithin` at `1 / 4`. -/
example :
    let coinEarlyReleaseDist :
        Environment 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
          (RoutedNetQ 2 (SubmitLatchInput Bool) (SubmitLatchBackQ Bool))
          (RoutedNetR (SubmitLatchOutput Bool) (SubmitLatchBackR Bool)) := fun κ z => do
      let c ← ProbOracleComp.sample (ProbComp.uniform Bool)
      cond c (submitLatchEarlyReleaseDist 2 Bool κ z) (pure false)
    advantage (fsubmitLatch 2 0 Bool).toProtocol (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {0} coinEarlyReleaseDist 0 [] =
        (1 / 2 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro coinEarlyReleaseDist
  have hqb : OracleComp.IsQueryBounded (coinEarlyReleaseDist 0 []) 3 := by
    refine ((?_ : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (ProbComp.uniform Bool)) 1).bind fun c =>
        (by
          cases c
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)
          · exact submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 [] :
          OracleComp.IsQueryBounded
            (cond c (submitLatchEarlyReleaseDist 2 Bool 0 []) (pure false)) 2)).mono (by decide)
    rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, ProbOracleComp.sample_map,
      OracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff, ProbOracleComp.sample,
      ProbComp.unifFin, OracleComp.substitute_query]
    exact OracleComp.IsCostBounded.query (Sum.inl _)
  have heval : ∀ (F : IdealFunctionality 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool))
      {onIn : Fin 2 → SubmitLatchInput Bool → F.State → Option (SubmitLatchOutput Bool) × F.State}
      {onBack : SubmitLatchBackQ Bool → F.State → SubmitLatchBackR Bool × F.State}
      (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
      (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
      {s₀ : F.State} (hInit : F.init 0 {0} = pure s₀),
      (exec F.toProtocol (dummyAdversary 2 _ _) {0} coinEarlyReleaseDist 0 []).eval =
        (ProbComp.uniform Bool).eval.bind fun c =>
          PMF.pure (c && decide ((onBack .poll (onBack .release s₀).2).1 =
            .status false none true)) := by
    intro F onIn onBack hIn hBack s₀ hInit
    have hAdvStep : ∀ bq (s : F.State) (cont : _ → ProbOracleComp _ Bool), Machine.closeEval
        ((corruptRouter {0} (F.toProtocol 0 {0})).runFrom (queryAdv (Sum.inr bq) >>= cont) s) =
        Machine.closeEval ((corruptRouter {0} (F.toProtocol 0 {0})).runFrom
          (cont (.inr (onBack bq s).1)) (onBack bq s).2) := fun bq s cont =>
      Machine.closeEval_runFrom_query_pure (corruptRouter {0} (F.toProtocol 0 {0}))
        (Sum.inr (Sum.inr bq)) s _ _ cont
        (by rw [F.corruptRouter_handle_inr_run_pure 0 {0} hIn hBack (Sum.inr bq) s]
            exact congrArg (fun p => Machine.closeEval (pure p))
              (routedPure_inr {0} onIn onBack bq s))
    have hClosePure : ∀ (a : Bool) (s : F.State), PMF.map Prod.fst (Machine.closeEval
        ((corruptRouter {0} (F.toProtocol 0 {0})).runFrom (pure a) s)) = PMF.pure a :=
      fun a s => (congrArg (PMF.map Prod.fst) ((congrArg Machine.closeEval
        (Machine.runFrom_pure (corruptRouter {0} (F.toProtocol 0 {0})) a s)).trans
        (Machine.closeEval_pure _))).trans (PMF.pure_map _ _)
    rw [exec_dummyAdversary, Machine.eval_run_sample_bind]
    refine congrArg (PMF.bind (ProbComp.uniform Bool).eval) (funext fun c => ?_)
    rw [Machine.eval_run_of_init_pure _ _ (ProbComp.eval_pure s₀ ▸ congrArg ProbComp.eval hInit)]
    cases c
    · exact hClosePure false s₀
    · dsimp only [cond, submitLatchEarlyReleaseDist]
      rw [hAdvStep, hAdvStep]
      exact (hClosePure _ _).trans (by simp)
  have hadv : advantage (fsubmitLatch 2 0 Bool).toProtocol
      (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol (dummyAdversary 2 _ _)
      (dummyAdversary 2 _ _) {0} coinEarlyReleaseDist 0 [] = (1 / 2 : ℝ≥0) := by
    rw [advantage, heval (fsubmitLatch 2 0 Bool) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl,
      heval (fsubmitLatchEarlyRelease 2 0 Bool) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl]
    simp [SubmitLatchState.onBackdoor, Game.advantage_pure_false_left,
      Game.succProbability_eq_iff_apply_true_eq, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply]
  exact ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 3
    ⟨{0}, coinEarlyReleaseDist, []⟩ hqb (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

/-- Concrete call-budget composition: combining `fsubmitLatch_isBounded` and
`fsubmitLatchGuard_isBounded` (`IsBounded 0`) with a stateful non-dummy adversary yields
`IsBounded 1` `execMachine` bounds through `routeCorrupt`. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ C).IsBounded 1 ∧
      (execMachine (fsubmitLatchGuard 2 0 Bool false).toProtocol countAdv κ C).IsBounded 1 := by
  intro countAdv
  have hAdv : (countAdv κ C).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hLift := Machine.isBounded_liftRight
    (partySpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)) hAdv
  have h1 := hLift.comp (isBounded_routeCorrupt C (fsubmitLatch_isBounded 2 0 Bool κ C))
  have h2 := hLift.comp (isBounded_routeCorrupt C (fsubmitLatchGuard_isBounded 2 0 Bool false κ C))
  exact ⟨h1, h2⟩

end CslibFrontierTests.Crypto.ConcreteUcSubmitLatch
