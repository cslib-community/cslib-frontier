/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.ENNRealToNNReal

/-! # `ennreal_to_nnreal`: reading finite `ℝ≥0∞` statements in `ℝ≥0` -/

set_option linter.privateModule false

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

/--
error: ennreal_to_nnreal: `at *` is not supported; name the hypotheses
-/
#guard_msgs in
example (p : PMF Bool) (h : p true ≤ 1) : (p true).toNNReal ≤ 1 := by
  ennreal_to_nnreal at *

-- `finiteness` runs at a fresh metavariable depth, so unassigned outer metavariables in both
-- `proveNeTop` and `ennreal_to_nnreal_side` are never silently instantiated.
example (p : PMF Bool) : ∃ x : ℝ≥0∞, x ≤ 1 ∧ x = p true := by
  apply Exists.intro
  · constructor
    · fail_if_success ennreal_to_nnreal
      exact PMF.coe_le_one p true
    · rfl

example (p : PMF Bool) : ∃ x : ℝ≥0∞, (x + 1).toNNReal ≤ 2 ∧ x = p true := by
  apply Exists.intro
  · constructor
    · fail_if_success ennreal_to_nnreal
      have hle : p true + 1 ≤ 2 := by
        simpa [one_add_one_eq_two] using add_le_add (PMF.coe_le_one p true) (le_refl (1 : ℝ≥0∞))
      simpa only [ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono (by finiteness) hle
    · rfl

-- `NeZero.natCast_ne` discharges `[Fact Nat.Prime]`, `[Fintype] [Nonempty]`, and `ℕ+`.
example {q : ℕ} [Fact q.Prime] [Fintype α] [Nonempty α] (k : ℕ+) (p : PMF Bool)
    (hq : p true ≤ (q : ℝ≥0∞)⁻¹) (hc : p true ≤ (Fintype.card α : ℝ≥0∞)⁻¹)
    (hk : p true ≤ ((k : ℕ) : ℝ≥0∞)⁻¹) :
    (p true).toNNReal ≤ (q : ℝ≥0)⁻¹ ∧ (p true).toNNReal ≤ (Fintype.card α : ℝ≥0)⁻¹ ∧
      (p true).toNNReal ≤ ((k : ℕ) : ℝ≥0)⁻¹ :=
  ⟨by ennreal_to_nnreal using hq, by ennreal_to_nnreal using hc, by ennreal_to_nnreal using hk⟩

end CslibFrontierTests.ENNRealToNNReal
