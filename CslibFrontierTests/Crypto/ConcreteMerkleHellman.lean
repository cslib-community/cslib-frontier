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
# Concrete tests for `Cslib.Crypto.MerkleHellman` bounds, games, and separations

Exercises all public definitions, structures, growth bounds, completeness games, and explicit
zero-coin attacks in `CslibFrontier.Crypto.Computational.MerkleHellmanConcrete` over concrete
`Fin 3` / `Fin 4` parameters (`q = 11, r = 7`; `r = 12` with `12 % 11 = 1`; `q = 7, r = 3`
overflow; `q = 8, r = 4` divisibility collision; `q = 6, r = 6` collapsed ciphertext), with `0`
user test exports.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ConcreteMerkleHellman

open Cslib Cslib.Crypto Cslib.Crypto.MerkleHellman Cslib.Probability
open scoped NNReal

section ConcreteFixtures

private def wAlt : Fin 3 → ℕ := ![2, 5, 10]
private def wEven : Fin 3 → ℕ := ![2, 4, 8]
private def pkOdd : Fin 3 → ℕ := ![3, 5, 11]
private def wDouble (d : ℕ) (i : Fin d) : ℕ := 2 * superincreasingPow d i
private def testCost (k : ℕ) : ℕ := 3 * k + 2

private abbrev withinDecCost (dim : ℕ → ℕ) (cost : ℕ → ℕ) (n q : ℕ)
    (adv : ∀ m, (Fin (dim m) → ℕ) → ProbComp (Fin (dim m) → Bool)) : Prop :=
  ∀ pk, OracleComp.IsCostBounded cost (adv n pk) q

private abbrev withinGuessCost (dim : ℕ → ℕ) (cost : ℕ → ℕ) (n q : ℕ)
    (adv : ∀ m, (Fin (dim m) → ℕ) → ℕ → ProbComp (Fin (dim m) → Bool)) : Prop :=
  ∀ pk c, OracleComp.IsCostBounded cost (adv n pk c) q

private abbrev withinIndCost (dim : ℕ → ℕ) (cost : ℕ → ℕ) (n q : ℕ)
    (adv : IndAdversary dim) : Prop :=
  ∀ pk msgs c,
    OracleComp.IsCostBounded cost (adv.choose n pk) q ∧
      OracleComp.IsCostBounded cost (adv.guess n pk msgs c) q

private theorem superincreasing_wAlt : Superincreasing wAlt := by
  intro i
  fin_cases i <;> decide

private theorem sum_wAlt : ∑ i : Fin 3, wAlt i = 17 := by decide

private theorem sum_wDouble_three : ∑ i : Fin 3, wDouble 3 i = 14 := by decide

private theorem coprime_7_11 : Nat.Coprime 7 11 := by decide
private theorem coprime_3_7 : Nat.Coprime 3 7 := by decide
private theorem coprime_5_8 : Nat.Coprime 5 8 := by decide

end ConcreteFixtures

section GrowthAndMinimalPowers

example : firstIdx (fun i : Fin 0 => decide (i.val = 0)) = none := rfl

example : firstIdx (fun i : Fin 4 => decide (2 ≤ i.val)) = some ⟨2, by decide⟩ := rfl

example :
    superincreasingPow 3 = ![1, 2, 4] ∧
      Superincreasing (superincreasingPow 3) ∧
      ∑ i : Fin 3, superincreasingPow 3 i = 7 ∧
      ∑ i : Fin 3, superincreasingPow 3 i < 2 ^ 3 ∧
      ∑ i : Fin 3, superincreasingPow 3 i < 2 ^ 3 + 1 :=
  ⟨funext fun i => by fin_cases i <;> rfl,
   superincreasing_superincreasingPow 3,
   by simpa using sum_superincreasingPow 3,
   sum_superincreasingPow_lt_two_pow 3,
   sum_superincreasingPow_lt_two_pow_add_one 3⟩

example : 2 ^ 2 ≤ wAlt 2 ∧ 2 ^ 3 ≤ ∑ i : Fin 3, wAlt i + 1 ∧ 2 ^ 3 ≤ 18 :=
  ⟨superincreasing_wAlt.pow_le ⟨2, by decide⟩,
   superincreasing_wAlt.sum_add_one_ge_two_pow,
   two_pow_le_of_sum_lt superincreasing_wAlt (by rw [sum_wAlt]; decide)⟩

example : 0 < pubKey 11 7 (superincreasingPow 3) ⟨1, by decide⟩ :=
  pubKey_pos_of_valid (superincreasing_superincreasingPow 3)
    (by rw [sum_superincreasingPow]; decide) coprime_7_11 ⟨1, by decide⟩

example : pubKey 11 12 (superincreasingPow 3) = superincreasingPow 3 :=
  pubKey_eq_of_mod_eq_one (superincreasingPow 3)
    (by rw [sum_superincreasingPow]; decide) (by decide)

end GrowthAndMinimalPowers

section CorrectnessAndCollapseGames

example (adv : ∀ _, (Fin 3 → ℕ) → ProbComp (Fin 3 → Bool)) :
    Game.succProbability
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) adv 2) ≤ 0 :=
  succWithin_merkleHellmanDecError (Resource := Unit)
    (fun _ => 3) (fun _ => 11) (fun _ => 7) (fun _ => superincreasingPow 3)
    (fun _ _ _ => True)
    (fun _ => superincreasing_superincreasingPow 3)
    (fun _ => by rw [sum_superincreasingPow]; decide)
    (fun _ => coprime_7_11) 2 () adv trivial

example (adv : ∀ _, (Fin 3 → ℕ) → ProbComp ((Fin 3 → Bool) × (Fin 3 → Bool))) :
    Game.succProbability
      (merkleHellmanAddDecErrorGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) adv 0) ≤ 0 :=
  succWithin_merkleHellmanAddDecError (Resource := Unit)
    (fun _ => 3) (fun _ => 11) (fun _ => 7) (fun _ => superincreasingPow 3)
    (fun _ _ _ => True)
    (fun _ => superincreasing_superincreasingPow 3)
    (fun _ => coprime_7_11) 0 () adv trivial

example (adv : ∀ n, (Fin (n + 1) → ℕ) → ProbComp (Fin (n + 1) → Bool)) :
    Game.succProbability
      (merkleHellmanDecErrorGame (fun n => n + 1) (fun n => 2 ^ (n + 1) + 1) (fun _ => 2)
        (fun n => superincreasingPow (n + 1)) adv 3) ≤ 0 :=
  succWithin_merkleHellmanDecError_superincreasingPow (Resource := Unit)
    (fun n => n + 1) (fun _ => by omega) (fun _ _ _ => True) 3 () adv trivial

example (adv : IndAdversary (fun _ => 3)) :
    Game.advantage
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
        (fun _ => superincreasingPow 3) false adv 1)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
        (fun _ => superincreasingPow 3) true adv 1) ≤ 0 :=
  indistinguishableWithin_merkleHellmanInd_of_all_dvd (Resource := Unit)
    (fun _ => 3) (fun _ => 6) (fun _ => 6) (fun _ => superincreasingPow 3)
    (fun _ _ _ => True) (fun _ _ => ⟨superincreasingPow 3 _, rfl⟩) 1 () adv trivial

example (adv : ∀ _, (Fin 3 → ℕ) → ℕ → ProbComp (Fin 3 → Bool)) :
    Game.succProbability
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
        (fun _ => superincreasingPow 3) adv 1) = (1 / 8 : ℝ≥0) ∧
    Game.succProbability
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
        (fun _ => superincreasingPow 3) adv 1) ≤ (1 / 8 : ℝ≥0) := by
  have heq :
      Game.succProbability
        (merkleHellmanGuessGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
          (fun _ => superincreasingPow 3) adv 1) = ((2 : ℝ≥0) ^ 3)⁻¹ :=
    merkleHellmanGuessGame_succProbability_of_all_dvd
      (fun _ => 3) (fun _ => 6) (fun _ => 6) (fun _ => superincreasingPow 3)
      adv 1 (fun _ => ⟨superincreasingPow 3 _, rfl⟩)
  have hle :
      Game.succProbability
        (merkleHellmanGuessGame (fun _ => 3) (fun _ => 6) (fun _ => 6)
          (fun _ => superincreasingPow 3) adv 1) ≤ ((2 : ℝ≥0) ^ 3)⁻¹ :=
    succWithin_merkleHellmanGuess_of_all_dvd (Resource := Unit)
      (fun _ => 3) (fun _ => 6) (fun _ => 6) (fun _ => superincreasingPow 3)
      (fun _ _ _ => True) (fun _ _ => ⟨superincreasingPow 3 _, rfl⟩) 1 () adv trivial
  have hcast : ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) := by
    rw [← NNReal.coe_inj]
    norm_num
  exact ⟨heq.trans hcast, hle.trans_eq hcast⟩

end CorrectnessAndCollapseGames

section AttacksAndSeparations

example (pk : Fin 3 → ℕ) (msgs : (Fin 3 → Bool) × (Fin 3 → Bool)) (c : ℕ) :
    OracleComp.IsCostBounded testCost ((reencryptIndAdversary (fun _ => 3)).choose 0 pk) 0 ∧
    OracleComp.IsCostBounded testCost ((reencryptIndAdversary (fun _ => 3)).guess 0 pk msgs c) 0 ∧
    OracleComp.IsCostBounded testCost ((greedyIndAdversary (fun _ => 3)).choose 0 pk) 0 ∧
    OracleComp.IsCostBounded testCost ((greedyIndAdversary (fun _ => 3)).guess 0 pk msgs c) 0 ∧
    OracleComp.IsCostBounded testCost ((parityIndAdversary (fun _ => 3)).choose 0 pk) 0 ∧
    OracleComp.IsCostBounded testCost ((parityIndAdversary (fun _ => 3)).guess 0 pk msgs c) 0 ∧
    OracleComp.IsCostBounded testCost (greedyDecodeAdversary (fun _ => 3) 0 pk c) 0 ∧
    OracleComp.IsCostBounded testCost
      (collidingMsgAdv (fun _ => 3) (fun _ => 8) (fun _ => 4)
        (fun _ => superincreasingPow 3) 0 pk) 0 ∧
    OracleComp.IsCostBounded testCost (allOnesMsgAdv (fun _ => 3) 0 pk) 0 :=
  isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 8) (r := fun _ => 4)
    (w := fun _ => superincreasingPow 3) testCost 0 0 pk msgs c

example :
    Game.advantage
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) false (reencryptIndAdversary (fun _ => 3)) 0)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) true (reencryptIndAdversary (fun _ => 3)) 0) = 1 :=
  advantage_reencryptIndAdversary ⟨⟨0, by decide⟩, by decide⟩

example :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) false)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) true)
      (withinIndCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) :=
  not_merkleHellmanInd_of_pubKey_ne_zero (withinIndCost (fun _ => 3) testCost) 0 0
    (fun pk msgs c =>
      ⟨(isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk msgs c).1,
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.1⟩)
    ⟨⟨0, by decide⟩, by decide⟩ (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) false)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
        (fun _ => superincreasingPow 3) true)
      (withinIndCost (fun _ => 3) testCost) (fun _ _ => 3 / 4) :=
  not_merkleHellmanInd_of_valid (withinIndCost (fun _ => 3) testCost) 0 4 (by decide)
    (superincreasing_superincreasingPow 3) (by rw [sum_superincreasingPow]; decide) coprime_7_11
    (fun pk msgs c =>
      ⟨(isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 4 pk msgs c).1,
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 4 pk msgs c).2.1⟩)
    (by norm_num)

example :
    Game.advantage
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) false (greedyIndAdversary (fun _ => 3)) 0)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) true (greedyIndAdversary (fun _ => 3)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) false)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) true)
      (withinIndCost (fun _ => 3) testCost) (fun _ _ => 1 / 3) ∧
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 1)
        (fun _ => superincreasingPow 3) false)
      (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 1)
        (fun _ => superincreasingPow 3) true)
      (withinIndCost (fun _ => 3) testCost) (fun _ _ => 1 / 3) :=
  ⟨advantage_greedyIndAdversary (by decide)
      ((pubKey_eq_of_mod_eq_one (q := 11) (r := 12) (superincreasingPow 3)
          (by rw [sum_superincreasingPow]; decide) (by decide)).symm ▸
        superincreasing_superincreasingPow 3),
   not_merkleHellmanInd_of_superincreasing_pubKey (withinIndCost (fun _ => 3) testCost) 0 0
     (by decide)
     ((pubKey_eq_of_mod_eq_one (q := 11) (r := 12) (superincreasingPow 3)
         (by rw [sum_superincreasingPow]; decide) (by decide)).symm ▸
       superincreasing_superincreasingPow 3)
     (fun pk msgs c =>
       ⟨(isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.1,
        (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.2.1⟩)
     (by norm_num),
   not_merkleHellmanInd_of_mod_eq_one (withinIndCost (fun _ => 3) testCost) 0 0 (by decide)
     (superincreasing_superincreasingPow 3) (by rw [sum_superincreasingPow]; decide) (by decide)
     (fun pk msgs c =>
       ⟨(isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.1,
        (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.2.1⟩)
     (by norm_num)⟩

example :
    Game.succProbability
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3) (greedyDecodeAdversary (fun _ => 3)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 11) (fun _ => 12)
        (fun _ => superincreasingPow 3))
      (withinGuessCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (merkleHellmanGuessGame (fun _ => 3) (fun _ => 11) (fun _ => 1)
        (fun _ => superincreasingPow 3))
      (withinGuessCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) :=
  ⟨succProbability_greedyDecodeAdversary
      ((pubKey_eq_of_mod_eq_one (q := 11) (r := 12) (superincreasingPow 3)
          (by rw [sum_superincreasingPow]; decide) (by decide)).symm ▸
        superincreasing_superincreasingPow 3),
   not_merkleHellmanGuess_of_superincreasing_pubKey
     (withinGuessCost (fun _ => 3) testCost) 0 0
     ((pubKey_eq_of_mod_eq_one (q := 11) (r := 12) (superincreasingPow 3)
         (by rw [sum_superincreasingPow]; decide) (by decide)).symm ▸
       superincreasing_superincreasingPow 3)
     (fun pk c =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk (fun _ => false, fun _ => false) c).2.2.2.2.2.2.1)
     (by norm_num),
   not_merkleHellmanGuess_of_mod_eq_one (withinGuessCost (fun _ => 3) testCost) 0 0
     (superincreasing_superincreasingPow 3) (by rw [sum_superincreasingPow]; decide) (by decide)
     (fun pk c =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk (fun _ => false, fun _ => false) c).2.2.2.2.2.2.1)
     (by norm_num)⟩

example :
    subsetSum pkOdd ![true, false, true] % 2 = 0 ∧
      subsetSum wEven ![true, true, false] % 2 = 0 ∧
      Game.advantage
        (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
          (fun _ => superincreasingPow 3) false (parityIndAdversary (fun _ => 3)) 0)
        (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
          (fun _ => superincreasingPow 3) true (parityIndAdversary (fun _ => 3)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
          (fun _ => superincreasingPow 3) false)
        (merkleHellmanIndGame (fun _ => 3) (fun _ => 11) (fun _ => 7)
          (fun _ => superincreasingPow 3) true)
        (withinIndCost (fun _ => 3) testCost) (fun _ _ => 3 / 4) :=
  ⟨by
     have hodd : ∀ i, pkOdd i % 2 = 1 := fun i => by fin_cases i <;> decide
     rw [subsetSum_mod_two_eq_of_odd pkOdd ![true, false, true] hodd]
     decide,
   subsetSum_mod_two_eq_zero_of_even wEven ![true, true, false]
     (fun i => by fin_cases i <;> decide),
   advantage_parityIndAdversary ⟨⟨0, by decide⟩, by decide⟩,
   not_merkleHellmanInd_of_odd_pubKey (withinIndCost (fun _ => 3) testCost) 0 0
     (fun pk msgs c =>
       ⟨(isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.2.2.1,
        (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
           (w := fun _ _ => 0) testCost 0 0 pk msgs c).2.2.2.2.2.1⟩)
     ⟨⟨0, by decide⟩, by decide⟩ (by norm_num)⟩

example :
    Game.succProbability
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 8) (fun _ => 4)
        (fun _ => superincreasingPow 3)
        (collidingMsgAdv (fun _ => 3) (fun _ => 8) (fun _ => 4)
          (fun _ => superincreasingPow 3)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 8) (fun _ => 4)
        (fun _ => superincreasingPow 3))
      (withinDecCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 2 ^ (3 : ℕ)) (fun _ => 2 ^ ((3 : ℕ) - 1))
        (fun _ => superincreasingPow 3))
      (withinDecCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) :=
  ⟨succProbability_collidingMsgAdv ⟨⟨1, by decide⟩, by decide⟩,
   not_merkleHellmanDecError_of_dvd (withinDecCost (fun _ => 3) testCost) 0 0
     ⟨⟨1, by decide⟩, by decide⟩
     (fun pk =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 8) (r := fun _ => 4)
          (w := fun _ => superincreasingPow 3) testCost 0 0 pk
          (fun _ => false, fun _ => false) 0).2.2.2.2.2.2.2.1)
     (by norm_num),
   not_merkleHellmanDecError_superincreasingPow_two_pow_even_r
     (withinDecCost (fun _ => 3) testCost) 0 0 (by decide)
     (fun pk =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 2 ^ (3 : ℕ))
          (r := fun _ => 2 ^ ((3 : ℕ) - 1)) (w := fun _ => superincreasingPow 3)
          testCost 0 0 pk (fun _ => false, fun _ => false) 0).2.2.2.2.2.2.2.1)
     (by norm_num)⟩

example :
    subsetSum pkOdd (greedyDecode pkOdd 10) ≤ 10 ∧
    Game.succProbability
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 7) (fun _ => 3)
        (fun _ => superincreasingPow 3) (allOnesMsgAdv (fun _ => 3)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 7) (fun _ => 3)
        (fun _ => superincreasingPow 3))
      (withinDecCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 2 ^ 3 - 1) (fun _ => 3)
        (fun _ => superincreasingPow 3))
      (withinDecCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame (fun _ => 3) (fun _ => 2 ^ 3) (fun _ => 5) (fun _ => wDouble 3))
      (withinDecCost (fun _ => 3) testCost) (fun _ _ => 1 / 2) :=
  ⟨subsetSum_greedyDecode_le pkOdd 10,
   succProbability_allOnesMsgAdv (by decide) coprime_3_7 (by rw [sum_superincreasingPow]; decide),
   not_merkleHellmanDecError_of_le_sum (withinDecCost (fun _ => 3) testCost) 0 0 (by decide)
     coprime_3_7 (by rw [sum_superincreasingPow]; decide)
     (fun pk =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk (fun _ => false, fun _ => false) 0).2.2.2.2.2.2.2.2)
     (by norm_num),
   not_merkleHellmanDecError_superincreasingPow_pred
     (withinDecCost (fun _ => 3) testCost) 0 0 (by decide) coprime_3_7
     (fun pk =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk (fun _ => false, fun _ => false) 0).2.2.2.2.2.2.2.2)
     (by norm_num),
   not_merkleHellmanDecError_of_two_pow_le_sum (withinDecCost (fun _ => 3) testCost) 0 0 coprime_5_8
     (by rw [sum_wDouble_three]; decide)
     (fun pk =>
       (isCostBounded_attacks (dim := fun _ => 3) (q := fun _ => 0) (r := fun _ => 0)
          (w := fun _ _ => 0) testCost 0 0 pk (fun _ => false, fun _ => false) 0).2.2.2.2.2.2.2.2)
     (by norm_num)⟩

end AttacksAndSeparations

end CslibFrontierTests.ConcreteMerkleHellman
