/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.Serial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Sharpness of the factor two for serial versus simultaneous tests

In the one-sided flag model, each launch draws an independent uniform grid label.
Seeing every label before the first finish allows choosing just one side for all
finishes, using the larger of the two total charges. Every serial rule has a path
that keeps both charges small. This gives a finite separation at arbitrarily large
horizons without invoking an asymptotic minimax theorem.

## Main results

* `errorSum_allLabels_le` bounds the error sum of the simultaneous policy.
* `exists_rate_separation` approaches the factor two from below, with a fixed
  experiment working for every sufficiently large horizon.

Original mathematical development. Only common-path decisions of this family are
modeled here. A correspondence with execution-based simulation is separate.
-/

public section

namespace Cslib.Probability.InteractiveTesting

variable {n k : ℕ}

/-- Select the same side for every finish after observing the entire label string. -/
@[expose] noncomputable def allLabels (s : Fin n → Fin (k - 1)) (_ : Fin n) : Bool :=
  decide ((∑ i, rightCost (s i)) ≤ ∑ i, leftCost (s i))

private theorem allLabels_charge (s : Fin n → Fin (k - 1)) :
    (2 : ℝ) * n ≤ max (leftSum leftCost s (allLabels s))
      (rightSum rightCost s (allLabels s)) := by
  have ht : (4 : ℝ) * n ≤ (∑ i, leftCost (s i)) + ∑ i, rightCost (s i) := by
    rw [← Finset.sum_add_distrib]
    have h (i : Fin n) : 4 ≤ leftCost (s i) + rightCost (s i) := by
      obtain ⟨_, _, _, _, hi⟩ := cost_bounds (s i)
      exact hi
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  by_cases h : (∑ i, rightCost (s i)) ≤ ∑ i, leftCost (s i)
  · apply le_max_of_le_left
    simp only [leftSum, allLabels, decide_eq_true h, ↓reduceIte]
    linarith
  · apply le_max_of_le_right
    simp only [rightSum, allLabels, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- All labels can be used to force error at most `exp (-2 B n)`. -/
theorem errorSum_allLabels_le {B : ℝ} (hB : 0 ≤ B) (hk : 2 ≤ k) (n : ℕ) :
    errorSum B leftCost rightCost (allLabels (k := k) (n := n)) ≤
      Real.exp (-(n : ℝ) * (2 * B)) := by
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (allLabels_charge s) hB]

private theorem rate_lower (m : ℕ) (hm : 1 ≤ m)
    (hn : 2 * (m + 1) ^ 2 * m ^ 2 ≤ n)
    {π : (Fin n → Fin (m + 1 - 1)) → Fin n → Bool} (hπ : IsSerial π) :
    Real.exp (-(n : ℝ) * ((m : ℝ) ^ 2 + 3 * m)) ≤
      errorSum ((m : ℝ) ^ 2) (leftCost (k := m + 1)) rightCost π := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have hr : n * (2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ ((n : ℝ) / m) ^ 2 := by
    have hn' : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ n := by
      exact_mod_cast hn
    rw [div_pow, le_div_iff₀ (pow_pos hp 2)]
    linarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans _ (hπ.errorSum_lower (k := m + 1) (by omega) (sq_nonneg _) (by positivity) hr)
  rw [Real.exp_le_exp, Nat.cast_add_one, add_sub_cancel_right]
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
    (Nat.cast_nonneg (α := ℝ) n)
  have he : (m : ℝ) ^ 2 * (n * (((m : ℝ) + 1) / m) + n / (m : ℝ)) =
      n * ((m : ℝ) ^ 2 + 2 * m) := by
    field_simp
    ring
  rw [he]
  linarith

/-- For each requested ratio below two, one fixed grid and scale separate the best
serial error from the all-label error at every sufficiently large horizon. -/
theorem exists_rate_separation {r : ℝ} (hr : r < 2) :
    ∃ (k : ℕ) (B a : ℝ), 2 ≤ k ∧ 0 < B ∧ 0 < a ∧ r * a < 2 * B ∧
      ∃ N : ℕ, ∀ n ≥ N,
        errorSum B leftCost rightCost (allLabels (k := k) (n := n)) ≤
          Real.exp (-(n : ℝ) * (2 * B)) ∧
        ∀ π : (Fin n → Fin (k - 1)) → Fin n → Bool, IsSerial π →
          Real.exp (-(n : ℝ) * a) ≤ errorSum B leftCost rightCost π := by
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / (2 - r))
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  refine ⟨m + 1, (m : ℝ) ^ 2, (m : ℝ) ^ 2 + 3 * m, by omega, by positivity,
    by positivity, ?_, 2 * (m + 1) ^ 2 * m ^ 2, ?_⟩
  · have h := (div_lt_iff₀ (sub_pos.mpr hr)).mp hm
    have h' : 3 * r < (m : ℝ) * (2 - r) := by linarith
    linarith only [mul_lt_mul_of_pos_left h' hp]
  · intro n hn
    exact ⟨errorSum_allLabels_le (sq_nonneg _) (by omega) n, fun _ => rate_lower m hm' hn⟩

-- For four labels the simultaneous policy already has strictly smaller error than
-- every serial rule at this explicit horizon. The scale is 16 and the rates are 32 and 28.
private example {π : (Fin 800 → Fin (5 - 1)) → Fin 800 → Bool} (hπ : IsSerial π) :
    errorSum (((4 : ℕ) : ℝ) ^ 2) leftCost rightCost (allLabels (n := 800) (k := 5)) <
      errorSum (((4 : ℕ) : ℝ) ^ 2) leftCost rightCost π := by
  apply lt_of_le_of_lt (errorSum_allLabels_le (sq_nonneg _) (by decide) _)
  have h := rate_lower 4 (by decide) (by decide : 2 * (4 + 1) ^ 2 * 4 ^ 2 ≤ 800) hπ
  refine lt_of_lt_of_le ?_ h
  rw [Real.exp_lt_exp]
  norm_num

end Cslib.Probability.InteractiveTesting
