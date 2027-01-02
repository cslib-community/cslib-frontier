/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Reciprocal costs for two statistical tests

For each interior point `t` of a uniform grid, the two costs are `1/t` and `1/(1-t)`.
Their sum is at least four. For any nonnegative weights, one grid point makes both
weighted costs at most `k/(k-1)` times the sum of the weights.
-/

public section

namespace Cslib.Probability.InteractiveTesting

/-- Reciprocal distance of the grid point from the left endpoint. -/
noncomputable def leftCost {k : ℕ} (i : Fin (k - 1)) : ℝ :=
  (k : ℝ) / ((i.val : ℝ) + 1)

/-- Reciprocal distance of the grid point from the right endpoint. -/
noncomputable def rightCost {k : ℕ} (i : Fin (k - 1)) : ℝ :=
  (k : ℝ) / ((k : ℝ) - ((i.val : ℝ) + 1))

private theorem denominator_bounds {k : ℕ} (i : Fin (k - 1)) :
    1 ≤ (i.val : ℝ) + 1 ∧ 1 ≤ (k : ℝ) - ((i.val : ℝ) + 1) := by
  have hi : (i.val : ℝ) + 2 ≤ k := by
    exact_mod_cast (show i.val + 2 ≤ k by omega)
  constructor
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · linarith only [hi]

/-- Both costs belong to `[0,k]`, and their sum is at least four. -/
theorem cost_bounds {k : ℕ} (i : Fin (k - 1)) :
    0 ≤ leftCost i ∧ leftCost i ≤ k ∧ 0 ≤ rightCost i ∧ rightCost i ≤ k ∧
      4 ≤ leftCost i + rightCost i := by
  obtain ⟨hl, hr⟩ := denominator_bounds i
  have hl' := lt_of_lt_of_le zero_lt_one hl
  have hr' := lt_of_lt_of_le zero_lt_one hr
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  unfold leftCost rightCost
  refine ⟨div_nonneg hk hl'.le, div_le_self hk hl, div_nonneg hk hr'.le,
    div_le_self hk hr, ?_⟩
  rw [div_add_div _ _ hl'.ne' hr'.ne', le_div_iff₀ (mul_pos hl' hr')]
  linarith only [sq_nonneg ((k : ℝ) - 2 * ((i.val : ℝ) + 1))]

private theorem exists_cell (m : ℕ) {s z : ℝ} (hz : 0 ≤ z)
    (hm : z ≤ ((m : ℝ) + 1) * s) :
    ∃ j : ℕ, j ≤ m ∧ (j : ℝ) * s ≤ z ∧ z ≤ ((j : ℝ) + 1) * s := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simpa using hz, hm⟩
  | succ m ih =>
    by_cases h : z ≤ ((m : ℝ) + 1) * s
    · obtain ⟨j, hj, lower, upper⟩ := ih h
      exact ⟨j, hj.trans (Nat.le_succ m), lower, upper⟩
    · exact ⟨m.succ, le_rfl, by simpa only [Nat.cast_succ] using (le_of_not_ge h), hm⟩

/-- A single index controls both weighted costs, even when one or both weights vanish. -/
theorem exists_cost_le {k : ℕ} (hk : 2 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ i : Fin (k - 1), x * leftCost i ≤ (x + y) * ((k : ℝ) / (k - 1 : ℝ)) ∧
      y * rightCost i ≤ (x + y) * ((k : ℝ) / (k - 1 : ℝ)) := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) - 1 := by linarith only [hk']
  have h : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_two]
    linarith
  have htop : ((k : ℝ) - 1) * x ≤ (((k - 2 : ℕ) : ℝ) + 1) * (x + y) := by
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hd.le
  obtain ⟨j, hj, lower, upper⟩ := exists_cell (k - 2) (mul_nonneg hd.le hx) htop
  let i : Fin (k - 1) := ⟨j, by omega⟩
  obtain ⟨hl, hr⟩ := denominator_bounds i
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  refine ⟨i, ?_, ?_⟩
  · unfold leftCost
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (zero_lt_one.trans_le hl) hd]
    change x * k * ((k : ℝ) - 1) ≤ (x + y) * k * ((j : ℝ) + 1)
    linarith only [mul_le_mul_of_nonneg_left upper hk0]
  · unfold rightCost
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (zero_lt_one.trans_le hr) hd]
    change y * k * ((k : ℝ) - 1) ≤ (x + y) * k * ((k : ℝ) - ((j : ℝ) + 1))
    linarith only [mul_le_mul_of_nonneg_left lower hk0]

end Cslib.Probability.InteractiveTesting
