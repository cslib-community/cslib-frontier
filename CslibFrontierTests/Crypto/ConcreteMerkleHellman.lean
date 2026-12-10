/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MerkleHellmanConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `CslibFrontier.Crypto.Computational.MerkleHellmanConcrete`

Exercises `IndAdversary`, `merkleHellmanIndGame`, `merkleHellmanGuessGame`,
`reencryptIndAdversary`, `advantage_reencryptIndAdversary`, `greedyDecodeAdversary`, and
`succProbability_greedyDecodeAdversary` on finite `Fin 3` instances (`q = 11, r = 7` and unmasked
`q = 11, r = 12` with `12 % 11 = 1`), applying `Game.IndistinguishableWithin.not_of_lt` and
`Game.SuccWithin.not_of_lt` directly with `0` user test exports.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ConcreteMerkleHellman

open Cslib Cslib.Crypto Cslib.Crypto.MerkleHellman Cslib.Probability
open scoped NNReal

private def testCost (k : ℕ) : ℕ := 3 * k + 2

private abbrev withinIndCost (dim : ℕ → ℕ) (cost : ℕ → ℕ) (n q : ℕ)
    (adv : IndAdversary dim) : Prop :=
  ∀ pk msgs c,
    OracleComp.IsCostBounded cost (adv.choose n pk) q ∧
      OracleComp.IsCostBounded cost (adv.guess n pk msgs c) q

private abbrev withinGuessCost (dim : ℕ → ℕ) (cost : ℕ → ℕ) (n q : ℕ)
    (adv : ∀ m, (Fin (dim m) → ℕ) → ℕ → ProbComp (Fin (dim m) → Bool)) : Prop :=
  ∀ pk c, OracleComp.IsCostBounded cost (adv n pk c) q

example :
    Game.advantage
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) false (reencryptIndAdversary (fun _ => 3)) 0)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) true (reencryptIndAdversary (fun _ => 3)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) false)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) true)
      (withinIndCost (fun _ => 3) testCost) (fun _ _ => 3 / 4) := by
  have hpos : ∃ i : Fin 3, pubKey 11 7 (superincreasingPow 3) i ≠ 0 :=
    ⟨⟨0, by decide⟩, Nat.ne_of_gt <| pubKey_pos_of_valid (superincreasing_superincreasingPow 3)
      (by rw [sum_superincreasingPow]; decide) (by decide) ⟨0, by decide⟩⟩
  have hadv := advantage_reencryptIndAdversary (dim := fun _ => 3) (q := fun _ => 11)
    (r := fun _ => 7) (w := fun _ => superincreasingPow 3) (n := 0) hpos
  have hadm : withinIndCost (fun _ => 3) testCost 0 0 (reencryptIndAdversary (fun _ => 3)) := by
    intro pk msgs c
    dsimp only [reencryptIndAdversary]
    constructor
    · cases Fin.find? (fun i => decide (pk i ≠ 0)) <;> exact OracleComp.IsCostBounded.pure _ 0
    · cases Fin.find? (fun i => decide (pk i ≠ 0)) <;> exact OracleComp.IsCostBounded.pure _ 0
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0 _ hadm ?_⟩
  rw [hadv]
  norm_num

example :
    Game.succProbability
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) (greedyDecodeAdversary (fun _ => 3)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3))
      (withinGuessCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) := by
  have hpk : Superincreasing (pubKey 11 12 (superincreasingPow 3)) := by
    rw [pubKey_eq_of_mod_eq_one (superincreasingPow 3)
      (by rw [sum_superincreasingPow]; decide) (by decide)]
    exact superincreasing_superincreasingPow 3
  have hsucc := succProbability_greedyDecodeAdversary (dim := fun _ => 3) (q := fun _ => 11)
    (r := fun _ => 12) (w := fun _ => superincreasingPow 3) (n := 0) hpk
  have hadm : withinGuessCost (fun _ => 3) testCost 0 0 (greedyDecodeAdversary (fun _ => 3)) :=
    fun pk c => OracleComp.IsCostBounded.pure _ 0
  refine ⟨hsucc, Game.SuccWithin.not_of_lt 0 0 _ hadm ?_⟩
  rw [hsucc]
  norm_num

end CslibFrontierTests.ConcreteMerkleHellman
