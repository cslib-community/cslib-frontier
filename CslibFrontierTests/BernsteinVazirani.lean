/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.BernsteinVazirani

/-! Sharpness of the error threshold `1/2` in the randomized Bernstein–Vazirani lower bound:
guessing `s ∈ {0, 1}¹` uniformly without querying errs with probability `1/2` and depth `0 < 1`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.BernsteinVazirani

open Cslib Cslib.QueryComplexity Cslib.BitString Convexity

private noncomputable def e2 : Fin 2 ≃ (Fin 1 → Bool) := Fintype.equivOfCardEq (by simp)

private noncomputable def guess : RandomizedDecisionTree (Fin 2) (Fin 1 → Bool) :=
  .duple (.leaf fun _ => true) (.leaf fun _ => false) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem weights_guess : guess.weights = Finsupp.single (.leaf fun _ => true) (1 / 2) +
    Finsupp.single (.leaf fun _ => false) (1 / 2) := rfl

private theorem depth_guess : guess.depth = 0 := by
  classical
  refine Nat.le_zero.mp (RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_)
  rw [weights_guess] at ht
  have h := Finsupp.support_add ht
  simp only [Finset.mem_union] at h
  rcases h with h | h <;> rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)] <;> rfl

private theorem errorProb_guess (s : Fin 1 → Bool) :
    guess.errorProb (linearDecode e2) (linearTable e2 s) = 1 / 2 := by
  classical
  rw [RandomizedDecisionTree.errorProb_eq_sum, linearDecode_linearTable]
  rw [weights_guess, Finsupp.sum_add_index' (by simp) (by intros; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  have hs : s = (fun _ => true) ∨ s = (fun _ => false) := by
    cases h : s 0
    · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0, h])
    · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0, h])
  rcases hs with rfl | rfl
  · simp only [DecisionTree.eval_leaf]
    norm_num [funext_iff]
  · simp only [DecisionTree.eval_leaf]
    norm_num [funext_iff]

-- Error `1/2` with depth `0 < 1`: the threshold `ε < 1/2` cannot be relaxed to `ε ≤ 1/2`.
example : guess.depth < Fintype.card (Fin 1) ∧
    ∀ s, guess.errorProb (linearDecode e2) (linearTable e2 s) ≤ 1 / 2 :=
  ⟨by rw [depth_guess]; simp, fun s => (errorProb_guess s).le⟩

end CslibFrontierTests.BernsteinVazirani
