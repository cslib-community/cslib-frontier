/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MillerRabin.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Regression checks for Miller–Rabin `4⁻ᵗ` soundness and strong-liar tightness

Private standalone test module exercising the tightened `4⁻ᵗ` soundness bounds, prime completeness,
and `constCandidate` sharpness lower bounds in
`CslibFrontier.Crypto.Computational.MillerRabin.Concrete`:
* per-round / multi-round `(4 ^ t)⁻¹` soundness on `0`, `1`, `9`, and `rounds = 0`;
* statistical `Game.SuccWithin` `(4 ^ rounds n)⁻¹` bound on unrestricted `Within`;
* exact `1 / 16` tightness on `constCandidate 9` and `(2 / 15) ^ 2` lower bound on
  `constCandidate 15`, strict-PPT witness `isPPTOn_constCandidate`, and `not_le_of_gt` refutations
  on unrestricted `Within`;
* zero false-negative error on prime `7` (`succProbability_millerRabinFalseNegativeGame_eq_zero`).
-/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMillerRabin

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private theorem millerRabin_quarter_soundness_edge_checks :
    ProbComp.eval (millerRabinTest 0 2) true ≤ (4 ^ 2)⁻¹ ∧
      ProbComp.eval (millerRabinTest 1 2) true ≤ (4 ^ 2)⁻¹ ∧
      ProbComp.eval (millerRabinTest 9 0) true ≤ (4 ^ 0)⁻¹ ∧
      ProbComp.eval (millerRabinTest 9 2) true ≤ (4 ^ 2)⁻¹ ∧
      ProbComp.eval (millerRabinTest 7 3) true = 1 :=
  ⟨eval_millerRabinTest_le_quarter_pow_of_not_prime Nat.not_prime_zero 2,
    eval_millerRabinTest_le_quarter_pow_of_not_prime Nat.not_prime_one 2,
    eval_millerRabinTest_le_quarter_pow_of_not_prime (by decide) 0,
    eval_millerRabinTest_le_quarter_pow_of_not_prime (by decide) 2,
    eval_millerRabinTest_of_prime (by norm_num) 3⟩

private theorem millerRabin_concrete_game_and_tightness_checks :
    Game.SuccWithin (millerRabinFoolGame fun _ => 2)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) ∧
      Game.succProbability (millerRabinFoolGame (fun _ => 2) (constCandidate 9) 0) =
        (1 / 16 : ℝ≥0) ∧
      ((4 : ℝ≥0) / 225) ≤
        Game.succProbability (millerRabinFoolGame (fun _ => 2) (constCandidate 15) 0) ∧
      IsPPTOn encUnary encNat (constCandidate 9) ∧
      IsPPTOn encUnary encNat (constCandidate 15) ∧
      (¬ Game.SuccWithin (millerRabinFoolGame fun _ => 2)
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 32 : ℝ≥0))) ∧
      (¬ Game.SuccWithin (millerRabinFoolGame fun _ => 2)
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 100 : ℝ≥0))) ∧
      Game.succProbability (millerRabinFalseNegativeGame (fun _ => 2) (constCandidate 7) 0) =
        0 := by
  have hsound : Game.SuccWithin (millerRabinFoolGame fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) := by
    simpa only [show ((4 ^ 2 : ℝ≥0)⁻¹) = (1 / 16 : ℝ≥0) by norm_num] using
      millerRabinFool_succWithin_quarter_pow (fun _ => 2) (fun (_ : ℕ) (_ : Unit) _ => True)
  have h9 : Game.succProbability (millerRabinFoolGame (fun _ => 2) (constCandidate 9) 0) =
      (1 / 16 : ℝ≥0) := by
    simpa only [show ((4 ^ 2 : ℝ≥0)⁻¹) = (1 / 16 : ℝ≥0) by norm_num] using
      succProbability_millerRabinFoolGame_constCandidate_nine (fun _ => 2) 0
  have h15 : ((4 : ℝ≥0) / 225) ≤
      Game.succProbability (millerRabinFoolGame (fun _ => 2) (constCandidate 15) 0) := by
    simpa only [show (((2 : ℝ≥0) / (15 : ℕ)) ^ 2) = (4 : ℝ≥0) / 225 by norm_num] using
      le_succProbability_millerRabinFoolGame_constCandidate (rounds := fun _ => 2) (m := 15)
        (by decide) (by decide) (by decide) 0
  refine ⟨hsound, h9, h15, isPPTOn_constCandidate 9, isPPTOn_constCandidate 15, ?_, ?_,
    succProbability_millerRabinFalseNegativeGame_eq_zero _ _ _⟩
  · intro hsec
    exact absurd (h9.symm.le.trans (hsec 0 () _ trivial)) (by norm_num)
  · intro hsec
    exact absurd (h15.trans (hsec 0 () _ trivial)) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteMillerRabin
