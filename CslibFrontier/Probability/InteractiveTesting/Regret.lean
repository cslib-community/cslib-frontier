/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing two accumulated costs with rounded online weights

An interactive test incurs two costs in each block. Starting halfway between the
two endpoints, the next proposal moves toward the larger cost by a step proportional
to their difference. A rounded weight charges the current costs. Only the unrounded
projection enters the next update.

## Main definitions

* `blockProposal` retains the proposed weight before projection onto the unit interval.

## Main results

* `max_sum_add_projectionLoss_le` charges the squared distance discarded by every
  projection and bounds the regret with the unrounded weights.
* `max_sum_le_rounded` bounds the regret for a known horizon by a square-root term
  plus the rounding tolerance times the sum of absolute cost differences.

## References

Original pathwise formulation for interactive testing. The update is scalar projected
gradient ascent. Keeping the pre-projection proposals makes the discarded distance
available even when the charged weights lie on a grid.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset

noncomputable section

/-- The proposal for block `t` uses the previous blocks only. The weight actually
charged in each block may be rounded separately, without perturbing later updates. -/
@[expose] def blockProposal (X Y : ℕ → ℝ) (η : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 => ↑(Set.projIcc 0 1 zero_le_one (blockProposal X Y η t)) + η * (X t - Y t)

private theorem clipping {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    let w := (Set.projIcc 0 1 zero_le_one z : ℝ)
    (z - w) ^ 2 + (w - u) ^ 2 ≤ (z - u) ^ 2 := by
  dsimp only
  rcases le_total z 0 with h | h
  · rw [Set.projIcc_of_le_left _ h]
    dsimp only
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hu.1]
  rcases le_total 1 z with k | k
  · rw [Set.projIcc_of_right_le _ k]
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hu.2)]
  rw [Set.projIcc_of_mem _ ⟨h, k⟩]
  simp

private theorem compare_weight (X Y : ℕ → ℝ) (B : ℕ) {η u : ℝ} (hη : 0 < η)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let z := blockProposal X Y η
    let w := fun t => (Set.projIcc 0 1 zero_le_one (z t) : ℝ)
    (∑ t ∈ range B, (u * X t + (1 - u) * Y t)) +
        (∑ t ∈ range B, (z (t + 1) - w (t + 1)) ^ 2) / (2 * η) ≤
      (∑ t ∈ range B, (w t * X t + (1 - w t) * Y t)) + 1 / (8 * η) +
        η * (∑ t ∈ range B, (X t - Y t) ^ 2) / 2 := by
  intro z w
  have step (t : ℕ) :
      2 * η * ((u * X t + (1 - u) * Y t) -
        (w t * X t + (1 - w t) * Y t)) +
        (z (t + 1) - w (t + 1)) ^ 2 ≤
      ((w t - u) ^ 2 - (w (t + 1) - u) ^ 2) + η ^ 2 * (X t - Y t) ^ 2 := by
    have proj : (z (t + 1) - w (t + 1)) ^ 2 + (w (t + 1) - u) ^ 2 ≤
        (z (t + 1) - u) ^ 2 := clipping hu _
    have next : z (t + 1) = w t + η * (X t - Y t) := rfl
    rw [next] at proj ⊢
    linarith only [proj]
  have total := sum_le_sum (s := range B) fun i _ => step i
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub' (fun t => (w t - u) ^ 2),
    ← mul_sum, ← mul_sum, sum_sub_distrib] at total
  have half : w 0 = 1 / 2 := by norm_num [w, z, blockProposal, Set.coe_projIcc]
  rw [half] at total
  have start : (1 / 2 - u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [hu.2]) (by linarith [hu.1])
  field_simp
  linarith only [total, start, sq_nonneg (w B - u)]

/-- For any positive fixed step, compare both endpoint totals to the cost at the
projected weights. Each nonzero overshoot improves the estimate, including at the
final block. -/
theorem max_sum_add_projectionLoss_le (X Y : ℕ → ℝ) (B : ℕ) {η : ℝ} (hη : 0 < η) :
    let z := blockProposal X Y η
    let w := fun t => (Set.projIcc 0 1 zero_le_one (z t) : ℝ)
    max (∑ t ∈ range B, X t) (∑ t ∈ range B, Y t) +
        (∑ t ∈ range B, (z (t + 1) - w (t + 1)) ^ 2) / (2 * η) ≤
      (∑ t ∈ range B, (w t * X t + (1 - w t) * Y t)) + 1 / (8 * η) +
        η * (∑ t ∈ range B, (X t - Y t) ^ 2) / 2 := by
  intro z w
  rw [max_add, max_le_iff]
  constructor
  · simpa using compare_weight X Y B hη (Set.right_mem_Icc.mpr zero_le_one)
  · simpa using compare_weight X Y B hη (Set.left_mem_Icc.mpr zero_le_one)

private theorem rounding_le (X Y w a : ℕ → ℝ) (B : ℕ) {ε : ℝ}
    (ha : ∀ t < B, |w t - a t| ≤ ε) :
    (∑ t ∈ range B, (w t * X t + (1 - w t) * Y t)) ≤
      (∑ t ∈ range B, (a t * X t + (1 - a t) * Y t)) +
        ε * ∑ t ∈ range B, |X t - Y t| := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h := mul_le_mul_of_nonneg_right (ha t (mem_range.mp ht)) (abs_nonneg (X t - Y t))
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

/-- With `B` blocks and step size `1 / (D √B)`, rounding each projected weight
by at most `ε` costs at most `ε` times the total absolute difference. The midpoint
initialization gives coefficient `5/8` in the square-root term. For an empty horizon
or a zero bound `D`, the step size is zero and the comparison remains valid. -/
theorem max_sum_le_rounded (X Y a : ℕ → ℝ) (B : ℕ) {D ε : ℝ}
    (hD : ∀ t < B, |X t - Y t| ≤ D) :
    let z := blockProposal X Y (1 / (D * √(B : ℝ)))
    let w := fun t => (Set.projIcc 0 1 zero_le_one (z t) : ℝ)
    (∀ t < B, |w t - a t| ≤ ε) →
    max (∑ t ∈ range B, X t) (∑ t ∈ range B, Y t) ≤
      (∑ t ∈ range B, (a t * X t + (1 - a t) * Y t)) +
        5 / 8 * D * √(B : ℝ) + ε * ∑ t ∈ range B, |X t - Y t| := by
  intro z w ha
  rcases B.eq_zero_or_pos with rfl | hB
  · simp
  have hround := rounding_le X Y w a B ha
  have hD₀ := (abs_nonneg _).trans (hD 0 hB)
  rcases hD₀.eq_or_lt with rfl | hpos
  · have heq (t : ℕ) (ht : t ∈ range B) : X t = Y t :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (hD t (mem_range.mp ht)))
    have hw : (∑ t ∈ range B, (w t * X t + (1 - w t) * Y t)) = ∑ t ∈ range B, Y t := by
      refine sum_congr rfl fun i hi => ?_
      rw [heq i hi]
      ring
    rw [hw] at hround
    rw [sum_congr rfl heq, max_self, mul_zero, zero_mul, add_zero]
    exact hround
  let η := 1 / (D * √(B : ℝ))
  have hη : 0 < η := by
    unfold η
    positivity
  have hsum := max_sum_add_projectionLoss_le X Y B hη
  have hclip : 0 ≤ (∑ t ∈ range B, (z (t + 1) - w (t + 1)) ^ 2) / (2 * η) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hsq := sum_le_card_nsmul (range B) (fun t => (X t - Y t) ^ 2) (D ^ 2)
    (fun i hi => sq_le_sq.mpr ((hD i (mem_range.mp hi)).trans (le_abs_self D)))
  rw [card_range, nsmul_eq_mul] at hsq
  have hscale : 1 / (8 * η) + η * ((B : ℝ) * D ^ 2) / 2 = 5 / 8 * D * √(B : ℝ) := by
    unfold η
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  linarith only [hsum, hclip, hround, hscale, mul_le_mul_of_nonneg_left hsq hη.le]

-- After the first overshoot, the next step starts from the endpoint 1.
private example :
    let z := blockProposal (fun _ => 2) (fun _ => 0) 1
    z 1 = 5 / 2 ∧ z 2 = 3 := by
  norm_num [blockProposal, Set.coe_projIcc]

end

end Cslib.Probability.InteractiveTesting
