/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Concrete UC tests for `fcomVal` hiding, binding, and separation breaks

Standalone non-vacuous checks (`0` non-`Init` `public import`s, `0` user exports) over `Fin 5`
and `Bool` (`fcom := fcomVal 0 Bool`) exercising every public declaration of
`CslibFrontier/Crypto/Protocols/UC/Functionality/CommitmentConcrete.lean`:

1. Pre-open hiding (`exec_fcomVal_comHidingEnv_eq`, `fcomVal_hiding_indistinguishableWithin`) at
   corrupted receiver `C = {1}` (`0 ∉ C`) alongside the `2`-query `leakyFcomVal` separation at
   `1 / 2 < 1` (`leakyComDistinguishEnv_isQueryBounded`,
   `advantage_leakyFcomVal_comHidingEnv_eq_one` composed with
   `Game.IndistinguishableWithin.not_of_lt`).
2. Active-state preservation (`execMachine_fcomVal_mem_support_active`), `PMF.pure false` evaluation
   (`comBindGame_fcomVal_eq_pure_false`), and `0`-error binding (`fcomVal_binding_succWithin`) at
   corrupted committer `C = {0}` (`1 ∉ C`), `recDel = true`, paired with the `(1, 4)`-query
   `equivocalFcomVal` separation at `1 / 3 < 1` (`equivocalBindWitness_isQueryBounded`,
   `succProbability_comBindGame_equivocalFcomVal_eq_one` composed with `Game.SuccWithin.not_of_lt`).
3. Direct specialization to bit commitment `fcom` with a non-vacuous bounded `Within` predicate and
   concrete `equivocalFcomVal 0 Bool` separation at `1 / 3 < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def hideScheduleEnv :
    Environment 2 ComHidingInput (ValComOutput (Fin 5))
      (RoutedNetQ 2 (ValComInput (Fin 5)) CommitmentBackdoor)
      (RoutedNetR (ValComOutput (Fin 5)) (Option (ValComOutput (Fin 5)))) :=
  fun _ _ => do
    let _ ← queryParty 0 .commit
    let _ ← queryAdv (.inr .deliverCommit)
    let r ← queryAdv (.inl (1, .query))
    pure (decide (r = .inl (some .receipt)))

private def bindWithin (E : Type) :
    ℕ → Unit →
      ComBindInstance E (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) → Prop :=
  fun κ _ cfg => (cfg.adv κ {0}).IsBounded 1 ∧ (cfg.body κ cfg.aux).IsQueryBounded 4 ∧ cfg.aux = []

/-- Pre-open hiding of `fcomVal 0 (Fin 5)` at corrupted receiver `C = {1}` (`0 ∉ C`) alongside
simultaneous `Game.WithinQueries` refutation (`2`-query `leakyComDistinguishEnv`, `1 / 2 < 1`)
for `leakyFcomVal`. -/
example (κ : ℕ) :
    (exec (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (0 : Fin 5) hideScheduleEnv) κ [] =
      exec (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (1 : Fin 5) hideScheduleEnv) κ []) ∧
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (0 : Fin 5) Z) κ' []).eval)
      (fun Z κ' => (exec (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (1 : Fin 5) Z) κ' []).eval)
      Game.WithinQueries (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (0 : Fin 5) Z) κ' []).eval)
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (1 : Fin 5) Z) κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have h0C : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : (0 : Fin 5) ≠ 1 := by decide
  exact ⟨exec_fcomVal_comHidingEnv_eq 0 0 1 (dummyAdversary 2 _ _) {1} h0C hideScheduleEnv κ [],
    fcomVal_hiding_indistinguishableWithin 0 0 1 (dummyAdversary 2 _ _) {1} h0C []
      Game.WithinQueries,
    Game.IndistinguishableWithin.not_of_lt κ 2 (leakyComDistinguishEnv 0 (0 : Fin 5))
      (leakyComDistinguishEnv_isQueryBounded 0 0 κ [])
      (by rw [advantage_leakyFcomVal_comHidingEnv_eq_one 0 hne {1} h0C κ []]; norm_num)⟩

/-- Post-commit active-state preservation (with an explicit reachable witness after
`.deliverCommit`), `0`-error binding of `fcomVal 0 (Fin 5)` at corrupted committer `C = {0}` and
`recDel = true`, and joint `bindWithin (Fin 5)` separation against `equivocalFcomVal` via the
`(1, 4)`-query witness `equivocalBindWitness` at `1 / 3 < 1`. -/
example (κ : ℕ) :
    (∃ st₁ : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State,
      (.inr none, st₁) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support ∧
      ∃ ph', st₁.2 = .active (2 : Fin 5) ph') ∧
    Game.succProbability (comBindGame (fcomVal 0 (Fin 5)).toProtocol {0}
      (fun _ => .committed 2 true) 0 2 (equivocalBindWitness 0 3 []) κ) = 0 ∧
    Game.SuccWithin (comBindGame (fcomVal 0 (Fin 5)).toProtocol {0}
      (fun _ => .committed 2 true) 0 2) (bindWithin (Fin 5)) (fun _ _ => 0) ∧
    ¬ Game.SuccWithin (comBindGame (equivocalFcomVal 0 (Fin 5)).toProtocol {0}
      (fun _ => .committed 2 true) 0 2) (bindWithin (Fin 5)) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have h0C : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1C : (1 - (0 : Fin 2)) ∉ ({0} : Finset (Fin 2)) := by decide
  have hne : (2 : Fin 5) ≠ 3 := by decide
  have hqb := equivocalBindWitness_isQueryBounded (E := Fin 5) 0 3 [] κ {0} []
  have hmem : bindWithin (Fin 5) κ () (equivocalBindWitness 0 (3 : Fin 5) []) :=
    ⟨hqb.1, hqb.2, rfl⟩
  let sMid : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State :=
    ((), .committed (2 : Fin 5) true)
  have hsup :
      (.inr none, sMid) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support := by
    uc_norm [execMachine_handle_inr, liftNet, queryNet, corruptRouter_handle_inr_inr,
      IdealFunctionality.toProtocol, fcomVal, ValComState.stepBackdoor,
      ValComState.applyDeliverCommit]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine ⟨⟨sMid, hsup,
      execMachine_fcomVal_mem_support_active 0 2 _ (dummyAdversary 2 _ _) κ {0} _ () hsup⟩,
    ?_, fcomVal_binding_succWithin 0 2 _ {0} (bindWithin (Fin 5)),
    Game.SuccWithin.not_of_lt κ () (equivocalBindWitness 0 (3 : Fin 5) []) hmem (by
      rw [succProbability_comBindGame_equivocalFcomVal_eq_one 0 hne true {0} h0C h1C [] κ]
      norm_num)⟩
  rw [ValComState.committed, comBindGame_fcomVal_eq_pure_false]
  simp [Game.succProbability]

/-- Specialization of concrete hiding (`C = {1}`) and concrete binding (`C = {0}`) to bit
commitment `fcom := fcomVal 0 Bool`, under non-vacuous bounded `Within` predicates paired with
the `(1, 4)`-query `equivocalFcomVal 0 Bool` separation at `1 / 3 < 1`. -/
example (κ : ℕ) (phase : CommitmentPhase) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec fcom.toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv false Z) κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv true Z) κ' []).eval)
      Game.WithinQueries (fun _ _ => 0) ∧
    Game.SuccWithin
      (comBindGame fcom.toProtocol {0} (fun _ => .active true phase) 0 true)
      (bindWithin Bool) (fun _ _ => 0) ∧
    ¬ Game.SuccWithin
      (comBindGame (equivocalFcomVal 0 Bool).toProtocol {0}
        (fun _ => .committed true phase.recDelivered) 0 true)
      (bindWithin Bool) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hqb := equivocalBindWitness_isQueryBounded (E := Bool) 0 false [] κ {0} []
  have hmem : bindWithin Bool κ () (equivocalBindWitness 0 false []) := ⟨hqb.1, hqb.2, rfl⟩
  refine ⟨fcomVal_hiding_indistinguishableWithin 0 false true (dummyAdversary 2 _ _) {1}
      (by decide) [] Game.WithinQueries,
    fcomVal_binding_succWithin 0 true phase {0} (bindWithin Bool),
    Game.SuccWithin.not_of_lt κ () (equivocalBindWitness 0 false []) hmem (by
      rw [succProbability_comBindGame_equivocalFcomVal_eq_one 0 (by decide) phase.recDelivered
        {0} (by decide) (by decide) [] κ]
      norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcCommitment
