/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tilting a reply by its continuation value

At a fixed action, weight each common reply by the geometric interpolation of its
two masses times its continuation value. For orders strictly between zero and one,
zero input masses and zero continuation values disappear from the tilted support.
The input rows can therefore be padded by zeros to use a single finite alphabet.

## Main definitions

* `tiltMass` is the action's normalizing sum.
* `tiltedReply` is the auxiliary reply weight after normalization.

## Main results

* `sum_tiltedReply` and `tiltedReply_pos_iff` give normalization and the exact support.
* `sum_tiltedReply_cost_le` bounds the weighted log costs along a supported path,
  charging a single shift to the ideal cost at launch.

## References

Original formulation for finite interactive testing. The path argument uses only the
local Bellman inequality for the chosen actions. It does not require an optimal action.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset
open scoped NNReal

noncomputable section

variable {Y : Type*} [Fintype Y]

/-- The sum for a chosen action with reply masses `p`, `q` and child values `V`. -/
@[expose] def tiltMass (α : ℝ) (p q V : Y → ℝ≥0) : ℝ :=
  ∑ y, (p y : ℝ) ^ α * (q y : ℝ) ^ (1 - α) * (V y : ℝ)

/-- A tilted reply has weight zero when the entire normalizing sum vanishes.
Only a positive normalizer yields a distribution. -/
@[expose] def tiltedReply (α : ℝ) (p q V : Y → ℝ≥0) (y : Y) : ℝ :=
  (p y : ℝ) ^ α * (q y : ℝ) ^ (1 - α) * (V y : ℝ) / tiltMass α p q V

variable {α : ℝ} {p q V : Y → ℝ≥0} {y : Y}

omit [Fintype Y] in
private theorem term_nonneg (α : ℝ) (p q V : Y → ℝ≥0) (y : Y) :
    0 ≤ (p y : ℝ) ^ α * (q y : ℝ) ^ (1 - α) * (V y : ℝ) :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (p y).coe_nonneg _)
    (Real.rpow_nonneg (q y).coe_nonneg _)) (V y).coe_nonneg

/-- Every tilted mass is nonnegative, even for an action with zero normalizer. -/
theorem tiltedReply_nonneg (α : ℝ) (p q V : Y → ℝ≥0) (y : Y) :
    0 ≤ tiltedReply α p q V y :=
  div_nonneg (term_nonneg α p q V y) (sum_nonneg fun i _ => term_nonneg α p q V i)

/-- A positive normalizing sum suffices, even for unnormalized input rows. -/
theorem sum_tiltedReply (h : 0 < tiltMass α p q V) :
    ∑ y, tiltedReply α p q V y = 1 := by
  simp only [tiltedReply, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

/-- A reply can occur precisely when it is common to the two rows and its child
value is positive. Such a reply already witnesses positivity of the normalizer. -/
theorem tiltedReply_pos_iff (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tiltedReply α p q V y ↔
      0 < (p y : ℝ) ∧ 0 < (q y : ℝ) ∧ 0 < (V y : ℝ) := by
  constructor
  · intro h
    have hnum := (div_ne_zero_iff.mp h.ne').1
    rw [mul_ne_zero_iff, mul_ne_zero_iff, ne_eq, Real.rpow_eq_zero (p y).coe_nonneg hα.1.ne',
      ne_eq, Real.rpow_eq_zero (q y).coe_nonneg (sub_pos.mpr hα.2).ne'] at hnum
    obtain ⟨⟨hp, hq⟩, hV⟩ := hnum
    exact ⟨lt_of_le_of_ne' (p y).coe_nonneg hp, lt_of_le_of_ne' (q y).coe_nonneg hq,
      lt_of_le_of_ne' (V y).coe_nonneg hV⟩
  · rintro ⟨hp, hq, hV⟩
    have hn := mul_pos (mul_pos (Real.rpow_pos_of_pos hp α)
      (Real.rpow_pos_of_pos hq (1 - α))) hV
    exact div_pos hn (hn.trans_le (single_le_sum
      (fun i _ => term_nonneg α p q V i) (mem_univ y)))

/-- The two log costs cancel the input masses, leaving the child value and the
normalizer. Restricting to the tilted support excludes zero arguments of the logs. -/
theorem tiltedReply_cost_eq (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hy : 0 < tiltedReply α p q V y) :
    α * Real.log (tiltedReply α p q V y / p y) +
      (1 - α) * Real.log (tiltedReply α p q V y / q y) =
        Real.log (V y) - Real.log (tiltMass α p q V) := by
  obtain ⟨hp, hq, hV⟩ := (tiltedReply_pos_iff hα).mp hy
  have hpn := (Real.rpow_pos_of_pos hp α).ne'
  have hqn := (Real.rpow_pos_of_pos hq (1 - α)).ne'
  have hn := div_ne_zero_iff.mp hy.ne'
  rw [Real.log_div hy.ne' hp.ne', Real.log_div hy.ne' hq.ne', tiltedReply,
    Real.log_div hn.1 hn.2, Real.log_mul (mul_ne_zero hpn hqn) hV.ne',
    Real.log_mul hpn hqn, Real.log_rpow hp, Real.log_rpow hq]
  ring

/-- On a path of `N + 1` activations, let `p i`, `q i` and `V i` be the two rows and
child values at activation `i`. The chosen next action has normalizer at least the
preceding selected child value. With terminal value at most one, the weighted log
costs telescope against the initial normalizer. Only the first ideal cost pays `-r`. -/
theorem sum_tiltedReply_cost_le (hα : α ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (r : ℝ)
    (p q V : ℕ → Y → ℝ≥0) (y : ℕ → Y)
    (hsupp : ∀ i ≤ N, 0 < tiltedReply α (p i) (q i) (V i) (y i))
    (hstep : ∀ i < N, (V i (y i) : ℝ) ≤ tiltMass α (p (i + 1)) (q (i + 1)) (V (i + 1)))
    (hend : (V N (y N) : ℝ) ≤ 1) :
    let t := fun i => tiltedReply α (p i) (q i) (V i) (y i)
    (∑ i ∈ range (N + 1), (α * Real.log (t i / p i (y i)) +
      (1 - α) * (Real.log (t i / q i (y i)) - if i = 0 then r else 0))) ≤
        -Real.log (tiltMass α (p 0) (q 0) (V 0)) - (1 - α) * r := by
  intro t
  let C := fun i => Real.log (V i (y i))
  let D := fun i => Real.log (tiltMass α (p i) (q i) (V i))
  have step (i : ℕ) (hi : i ∈ range (N + 1)) :
      α * Real.log (t i / p i (y i)) +
        (1 - α) * (Real.log (t i / q i (y i)) - if i = 0 then r else 0) =
      (C i - D i) - if i = 0 then (1 - α) * r else 0 := by
    have h := tiltedReply_cost_eq hα (hsupp i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [mul_sub, ← add_sub_assoc, mul_ite, mul_zero]
    exact congrArg (fun z => z - if i = 0 then (1 - α) * r else 0) h
  have telescope : ∑ i ∈ range N, C i ≤ ∑ i ∈ range N, D (i + 1) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨_, _, hpos⟩ := (tiltedReply_pos_iff hα).mp (hsupp i (mem_range.mp hi).le)
    exact Real.log_le_log hpos (hstep i (mem_range.mp hi))
  have terminal : C N ≤ 0 := Real.log_nonpos (V N (y N)).coe_nonneg hend
  rw [sum_congr rfl step, sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_range.mpr (Nat.succ_pos N)),
    sum_sub_distrib, sum_range_succ C, sum_range_succ' D]
  change _ ≤ -D 0 - (1 - α) * r
  linarith only [telescope, terminal]

-- Two common replies, only one with positive continuation value.
private example (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let P := fun _ : Bool => (1 / 2 : ℝ≥0)
    let W := fun b : Bool => if b then (1 : ℝ≥0) else 0
    0 < tiltedReply α P P W true ∧ tiltedReply α P P W false = 0 := by
  intro P W
  constructor
  · rw [tiltedReply_pos_iff hα]
    norm_num [P, W]
  · simp [tiltedReply, W]

end

end Cslib.Probability.InteractiveTesting
