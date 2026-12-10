/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Problems.Permanent.Lipton
import Mathlib.Algebra.Field.ZMod

/-! Concrete faulty-oracle witness for Lipton's random self-reduction over `ZMod 5` (`n = 1`):
`badOracle` corrupts `!![1]` to `0` yet errs on only `1 ≤ 5¹ / 3` matrix. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LiptonPermanent

open scoped ENNReal Finset Matrix
open Cslib Cslib.Code Cslib.Complexity

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem zmod5_n1_canonicalNodes : 3 * 1 < Fintype.card (ZMod 5) := by
  rw [ZMod.card 5]; decide

private def badOracle : Matrix (Fin 1) (Fin 1) (ZMod 5) → ZMod 5 :=
  fun M => if M 0 0 = 1 then 0 else M.permanent

private theorem badOracle_errors_le :
    #{M | badOracle M ≠ M.permanent} ≤ Fintype.card (ZMod 5) ^ (1 * 1) / (3 * 1) := by
  rw [ZMod.card 5]; decide

example :
    badOracle !![1] ≠ (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 5)).permanent ∧
    ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 5),
      let ν := nonzeroNodes (add_two_le_card_of_three_mul_lt (by decide) zmod5_n1_canonicalNodes)
      1 - ((1 : ℕ) + 1 : ℝ≥0∞) / (3 * 1 : ℕ) ≤
        ProbComp.eval ((liptonPermanentTrial ν A).run (fun M => pure (badOracle M))) A.permanent :=
  ⟨by decide, fun A =>
    liptonPermanentTrial_prob_ge_of_three_mul_lt (by decide) zmod5_n1_canonicalNodes
      badOracle badOracle_errors_le A⟩

end CslibFrontierTests.LiptonPermanent
