/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Core

/-!
# Tests for `FpFourierSwitching.Core`

Concrete checks for `Cslib.Circuits.Boolean.FpFourierSwitching` at `p = 3, n = 2`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.Core

open Finset Cslib.Circuits.Boolean.FpFourierSwitching

private instance : NeZero 3 := ⟨by decide⟩

/-- Depth-1 ternary decision tree on `2` variables returning `1`, `-1`, `0` on `x 0 = 0, 1, 2`. -/
def sampleTree : FpTree 3 2 :=
  .branch 0 fun | 0 => .leaf 1 | 1 => .leaf (-1) | 2 => .leaf 0

private lemma sampleTree_norm_le_one (x : Fin 2 → ZMod 3) : ‖sampleTree.eval x‖ ≤ 1 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h (x 0) with hx | hx | hx <;> simp [sampleTree, FpTree.eval, hx]

example : freqSupp (p := 3) (n := 2) ![1, 0] = {0} := by decide
example : #(univ.filter fun α : Fin 2 → ZMod 3 =>
    #(freqSupp α) = 1 ∧ freqSupp α ⊆ univ) = 4 := by rw [card_freqSupp_eq_subset]; decide
example : chiFp (p := 3) (n := 2) 0 ![1, 2] = 1 := by simp [chiFp]
example : sampleTree.depth = 1 := by decide
example : sampleTree.eval ![0, 2] = 1 ∧ sampleTree.eval ![1, 2] = -1 := ⟨rfl, rfl⟩
example : (sampleTree.subst 0 1).depth ≤ sampleTree.depth := FpTree.depth_subst_le _ 0 1
example (x : Fin 2 → ZMod 3) :
    (sampleTree.subst 0 1).eval x = sampleTree.eval (Function.update x 0 1) :=
  FpTree.eval_subst sampleTree 0 1 x
example : fpFourierCoeff sampleTree.eval ![1, 2] = 0 :=
  fpFourierCoeff_eval_eq_zero_of_depth_lt sampleTree (by decide)
example : fpFourierLevelL1 sampleTree.eval 1 ≤ 2 := by
  have h := fpFourierLevelL1_eval_le_choose sampleTree sampleTree_norm_le_one 1
  rw [show sampleTree.depth = 1 from by decide, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
    at h
  exact h.trans_eq (sub_eq_iff_eq_add.2 (by exact_mod_cast (rfl : 3 = 2 + 1)))
example : fpFourierL1 sampleTree.eval ≤ 3 := by
  have h := fpFourierL1_eval_le_pow sampleTree sampleTree_norm_le_one
  rw [show sampleTree.depth = 1 from by decide] at h; simpa using h
example : fpFourierTail sampleTree.eval 1 ≤ 1 :=
  fpFourierTail_le_one sampleTree.eval sampleTree_norm_le_one 1

end CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.Core
