/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import CslibFrontier.Tactic.ENNRealToNNReal

/-! # `ennreal_to_nnreal`: reading finite `ℝ≥0∞` statements in `ℝ≥0` -/

namespace CslibFrontierTests.ENNRealToNNReal

open scoped ENNReal NNReal

variable {α ι : Type*}

example : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ = 3 / 4 := by
  ennreal_to_nnreal
  norm_num

example (p : PMF α) (a : α) (h : (p a).toNNReal ≤ 1 / 2) : p a ≤ 1 / 2 := by
  ennreal_to_nnreal
  exact h

example {q k t : ℕ} [NeZero q] [NeZero t] (p : PMF α) (f : ι → PMF α)
    (s : Finset ι) (a : α) (c : ℝ≥0)
    (h1 : p a ≤ ((q : ℝ≥0∞)⁻¹) ^ k) (h2 : p a ≤ (1 : ℝ≥0∞) / (t : ℝ≥0∞))
    (hsum : p a ≤ ∑ i ∈ s, f i a + (c : ℝ≥0∞) * p a)
    (heq : p a = ((2 : ℝ≥0∞) / 3) ^ k) :
    (p a).toNNReal ≤ ((q : ℝ≥0)⁻¹) ^ k ∧ (p a).toNNReal ≤ (1 : ℝ≥0) / t ∧
      (p a).toNNReal ≤ ∑ i ∈ s, (f i a).toNNReal + c * (p a).toNNReal ∧
      (p a).toNNReal = ((2 : ℝ≥0) / 3) ^ k :=
  ⟨by ennreal_to_nnreal using h1, by ennreal_to_nnreal using h2,
    by ennreal_to_nnreal using hsum, by ennreal_to_nnreal using heq⟩

example {q : ℕ} [NeZero q] (p : PMF Bool) (h : p true ≤ (q : ℝ≥0∞)⁻¹) :
    let prob := (p true).toNNReal
    prob ≤ (q : ℝ≥0)⁻¹ := by
  intro prob
  ennreal_to_nnreal [prob] using h

example (p : PMF Bool) (h : p true ≤ 1 / 2) : (p true).toNNReal ≤ 1 / 2 := by
  ennreal_to_nnreal at h
  exact h

/--
error: ennreal_to_nnreal: could not show that
  x + 1
is finite. `finiteness` is left with
  x ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (x : ℝ≥0∞) : x + 1 ≤ 3 := by ennreal_to_nnreal

/--
error: ennreal_to_nnreal made no progress: no `ℝ≥0∞` relation to transfer and no `toNNReal` to push (check that every summand under `toNNReal` is known finite).
-/
#guard_msgs in
example (x y : ℝ≥0) (_ : x ≤ y) : x ≤ y := by ennreal_to_nnreal

end CslibFrontierTests.ENNRealToNNReal
