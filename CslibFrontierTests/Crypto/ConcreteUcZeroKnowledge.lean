/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Functionality Tests for `fzkMembership`

Standalone private checks exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledgeConcrete.lean`:
* `0`-error concrete witness hiding via `exec_fzkMembership_mapWitnessEnv_eq` and
  `fzkMembership_witnessHiding_indistinguishableWithin` under both a global witness swap
  `Equiv.swap 0 2` and a statement-localized witness swap, across all static corruption sets
  `C : Finset (Fin 2)` and unrestricted `{Resource : Type*}` / `Within`;
* `0`-error concrete ideal soundness via `execMachine_fzkMembership_mem_support_sound`,
  `fzkMembership_soundnessProgram_support_false`, and `fzkMembership_soundness_succWithin` even at
  `C = {0}` against `zkCorruptProveAttack` (`0` success probability on `fzkMembership` under
  `Game.WithinQueries` vs `1` on `fzkUnchecked`);
* explicit query-bounded non-vacuity and `Game.WithinQueries` refutations of both sharpness
  separations via `Game.IndistinguishableWithin.not_of_lt` (`fzkLeaky`, `zkWitnessLeakEnv`,
  `ZKLeakyBackdoor`, `ZKLeakyBackR`) and `Game.SuccWithin.not_of_lt` (`fzkUnchecked`,
  `zkCorruptProveAttack`, `zkSoundnessProgram`, `zkSoundnessGame`).

All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcZeroKnowledge

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Parity witness relation on `ℕ`: any two even numbers are valid witnesses for `x = true`,
while `x = false` has no witnesses. -/
private def evenBitRel : ℕ → Bool → Prop
  | w, true => w % 2 = 0
  | _, false => False

/-- Global witness swap `Equiv.swap 0 2` preserves `evenBitRel`. -/
private theorem evenBitRel_swap_iff (x : Bool) (w : ℕ) :
    evenBitRel (Equiv.swap 0 2 w) x ↔ evenBitRel w x := by
  cases x
  · rfl
  · simp only [evenBitRel]
    rcases eq_or_ne w 0 with rfl | h0
    · decide
    · rcases eq_or_ne w 2 with rfl | h2
      · decide
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

/-- Global witness swap `Equiv.swap 0 2`: exact execution equality via
`exec_fzkMembership_mapWitnessEnv_eq` on an honest prover call, universal `{Resource : Type*}` /
`Within` `0`-error concrete witness hiding via
`fzkMembership_witnessHiding_indistinguishableWithin`, and `2`-query `Game.WithinQueries`
refutation via `Game.IndistinguishableWithin.not_of_lt` on `fzkLeaky` and `zkWitnessLeakEnv`
(checking all `ZKLeakyBackdoor` / `ZKLeakyBackR` variants). -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2)
          (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true)) κ [] =
      exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true) κ []) ∧
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      Within (fun _ _ => 0) ∧
    (zkWitnessLeakEnv true 0 κ [] =
      (queryParty 0 (.prove true 0) >>= fun _ =>
        queryAdv (.inr (ZKLeakyBackdoor.leakWitness)) >>= fun
          | .inr (ZKLeakyBackR.wit (some w)) => pure (decide (w = 0))
          | _ => pure false)) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨exec_fzkMembership_mapWitnessEnv_eq evenBitRel _ evenBitRel_swap_iff _ C _ κ [],
    fzkMembership_witnessHiding_indistinguishableWithin evenBitRel _ evenBitRel_swap_iff _ C []
      Within,
    by
      have hq : (fun q : ZKLeakyBackdoor Bool => match q with
        | .base _ => true
        | .leakWitness => false) (.base .query) = true := rfl
      have hr : (fun r : ZKLeakyBackR Bool ℕ => match r with
        | .stmt _ => true
        | .wit _ => false) (.stmt (some true)) = true := rfl
      dsimp only [zkWitnessLeakEnv]
      congr 1
      funext _
      congr 1
      funext r
      rcases r with _ | ⟨_ | ⟨_ | w⟩⟩ <;> rfl,
    ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt κ 2 (zkWitnessLeakEnv true 0)
    (zkWitnessLeakEnv_isQueryBounded true 0 κ [])
    (lt_of_lt_of_eq (by norm_num)
      (advantage_zkWitnessLeakEnv_fzkLeaky evenBitRel ∅ (by decide) true 0
        (fun _ => Equiv.swap 0 2) (by simp [evenBitRel] : evenBitRel 0 true)
        (by simp [evenBitRel] : evenBitRel (Equiv.swap 0 2 0) true) (by decide) κ []).symm)

/-- Relation whose valid witnesses for `false` and `true` differ (`0` is valid for `false`, `2` is
not), illustrating a statement-localized witness swap `if x then Equiv.swap 0 2 w else w`. -/
private def localBitRel : ℕ → Bool → Prop
  | w, true => w % 2 = 0
  | 0, false => True
  | _, false => False

private theorem localBitRel_localSwap_iff (x : Bool) (w : ℕ) :
    localBitRel (if x then Equiv.swap 0 2 w else w) x ↔ localBitRel w x := by
  cases x
  · rfl
  · exact evenBitRel_swap_iff true w

/-- Statement-localized witness swaps preserve `0`-error witness hiding over arbitrary
`{Resource : Type*}` and `Within`, even when a global swap would not preserve witness validity
across all statements (`localBitRel 0 false` vs. `2`), while `fzkLeaky` fails at query budget `2`.
-/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership localBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun x w => if x then Equiv.swap 0 2 w else w) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership localBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      Within (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky localBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun x w => if x then Equiv.swap 0 2 w else w) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky localBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_witnessHiding_indistinguishableWithin localBitRel _
      localBitRel_localSwap_iff _ C [] Within, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt κ 2 (zkWitnessLeakEnv true 0)
    (zkWitnessLeakEnv_isQueryBounded true 0 κ [])
    (lt_of_lt_of_eq (by norm_num)
      (advantage_zkWitnessLeakEnv_fzkLeaky localBitRel ∅ (by decide) true 0
        (fun x w => if x then Equiv.swap 0 2 w else w) (by simp [localBitRel])
        (by simp [localBitRel]) (by decide) κ []).symm)

/-- Under `fzkMembership evenBitRel`, soundness holds unconditionally over arbitrary
`{Resource : Type*}` and `Within` at `C = {0}`, `execMachine_fzkMembership_mem_support_sound` rules
out storing false statement `false`, `fzkMembership_soundnessProgram_support_false` bounds `support`
to `false`, and `Game.WithinQueries` yields `Game.succProbability = 0` on
`zkCorruptProveAttack false` — contrasting `fzkUnchecked` (`1` and `Game.SuccWithin.not_of_lt`
below `1` at budget `2`). -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Within (fun _ _ => 0) ∧
    (∀ st₀ st₁ b,
      st₀ ∈ (execMachine (fzkMembership evenBitRel).toProtocol
        (dummyAdversary 2 _ _) κ {0}).init.eval.support →
      (b, st₁) ∈ (Machine.closeEval
        ((execMachine (fzkMembership evenBitRel).toProtocol
          (dummyAdversary 2 _ _) κ {0}).runFrom
          (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) st₀)).support →
      st₁.2.stmt ≠ some false) ∧
    (∀ Z, ¬ true ∈ (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [] Z κ).support) ∧
    Game.succProbability (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [] (zkCorruptProveAttack false) κ) = 0 ∧
    ¬ Game.SuccWithin (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_soundness_succWithin evenBitRel (dummyAdversary 2 _ _) {0} [] Within,
    ?_, ?_, ?_, ?_⟩
  · intro st₀ st₁ b hst₀ hx hfalse
    obtain ⟨w, hw⟩ := execMachine_fzkMembership_mem_support_sound evenBitRel
      (dummyAdversary 2 _ _) κ {0}
      (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) hst₀ hx false hfalse
    exact hw
  · intro Z hmem
    exact Bool.false_ne_true
      (fzkMembership_soundnessProgram_support_false evenBitRel (dummyAdversary 2 _ _) {0} [] Z κ
        hmem).symm
  · have hq : Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} []) Game.WithinQueries (fun _ _ => 0) :=
      fzkMembership_soundness_succWithin evenBitRel (dummyAdversary 2 _ _) {0} []
        Game.WithinQueries
    exact le_antisymm
      (hq κ 2 (zkCorruptProveAttack false) (zkCorruptProveAttack_isQueryBounded false κ []))
      zero_le
  · refine Game.SuccWithin.not_of_lt κ 2 (zkCorruptProveAttack false)
      (zkCorruptProveAttack_isQueryBounded false κ []) ?_
    exact lt_of_lt_of_eq (by norm_num)
      (succProbability_zkCorruptProveAttack_fzkUnchecked evenBitRel {0} (by decide) (by decide)
        false (by rintro ⟨_, hw⟩; exact hw) κ []).symm

end CslibFrontierTests.Crypto.ConcreteUcZeroKnowledge
