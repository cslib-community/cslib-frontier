/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeConcrete
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Functionality Tests for `fzkMembership`

Standalone private checks exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledgeConcrete.lean`:
* `0`-error concrete witness hiding via `fzkMembership_witnessHiding_indistinguishableWithin` under
  both a global witness swap `Equiv.swap w₀ w₁` and a statement-localized witness swap, across all
  static corruption sets `C : Finset (Fin 2)` and unrestricted `Within`;
* `0`-error concrete ideal soundness via `fzkMembership_soundness_succWithin` even at `C = {0}`
  against `zkCorruptProveAttack` (succeeding with probability `0` on `fzkMembership` vs. `1` on
  `fzkUnchecked`);
* non-vacuity and `Game.WithinQueries` refutation of both sharpness separations via
  `Game.IndistinguishableWithin.not_of_lt` (`fzkLeaky` / `zkWitnessLeakEnv`) and
  `Game.SuccWithin.not_of_lt` (`fzkUnchecked` / `zkCorruptProveAttack`).

All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcZeroKnowledge

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Parity witness relation on `ℕ`: any two numbers with matching parity are valid witnesses for
`x = true`, while `x = false` has no witnesses. -/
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

/-- Swapping distinct valid witnesses `0` and `2` achieves `0`-error concrete witness hiding in
`fzkMembership evenBitRel` across all `A`, `C`, and `Within` (including `C = ∅`, `{0}`, `{1}`),
while `zkWitnessLeakEnv true 0` separates `fzkLeaky evenBitRel` at `C = ∅` and refutes
`Game.IndistinguishableWithin` below `1` under `Game.WithinQueries` at query budget `2`. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_witnessHiding_indistinguishableWithin
      evenBitRel _ evenBitRel_swap_iff _ C [] _, ?_⟩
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

/-- Statement-localized witness swaps preserve `0`-error witness hiding even when a global swap
would not preserve witness validity across all statements (`localBitRel 0 false` vs. `2`). -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership localBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun x w => if x then Equiv.swap 0 2 w else w) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership localBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky localBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun x w => if x then Equiv.swap 0 2 w else w) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky localBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_witnessHiding_indistinguishableWithin localBitRel _
      localBitRel_localSwap_iff _ C [] _, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt κ 2 (zkWitnessLeakEnv true 0)
    (zkWitnessLeakEnv_isQueryBounded true 0 κ [])
    (lt_of_lt_of_eq (by norm_num)
      (advantage_zkWitnessLeakEnv_fzkLeaky localBitRel ∅ (by decide) true 0
        (fun x w => if x then Equiv.swap 0 2 w else w) (by simp [localBitRel])
        (by simp [localBitRel]) (by decide) κ []).symm)

/-- Under `fzkMembership evenBitRel`, soundness holds unconditionally with `0` error at `C = {0}`,
including against `zkCorruptProveAttack false` (probability `0`), whereas under `fzkUnchecked`,
`zkCorruptProveAttack false` wins with probability `1` and refutes `Game.SuccWithin` below `1`
under `Game.WithinQueries` at query budget `2`. -/
example (κ : ℕ) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.succProbability (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [] (zkCorruptProveAttack false) κ) = 0 ∧
    ¬ Game.SuccWithin (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hzero :
      Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
          (dummyAdversary 2 _ _) {0} [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    fzkMembership_soundness_succWithin evenBitRel (dummyAdversary 2 _ _) {0} [] _
  refine ⟨hzero, ?_, ?_⟩
  · exact le_antisymm (hzero κ () (zkCorruptProveAttack false) True.intro) zero_le
  · refine Game.SuccWithin.not_of_lt κ 2 (zkCorruptProveAttack false)
      (zkCorruptProveAttack_isQueryBounded false κ []) ?_
    exact lt_of_lt_of_eq (by norm_num)
      (succProbability_zkCorruptProveAttack_fzkUnchecked evenBitRel {0} (by decide) (by decide)
        false (by rintro ⟨_, hw⟩; exact hw) κ []).symm

end CslibFrontierTests.Crypto.ConcreteUcZeroKnowledge
