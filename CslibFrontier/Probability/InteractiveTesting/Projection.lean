/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scores from maximization of the mean log likelihood

Fix an empirical law `w` on plan and reply pairs. If `p` maximizes the `w`-mean
log likelihood over a convex family of ideal laws, then `w / p` has mean at
most one under every candidate `q`. The proof only needs local optimality
on the line segment from `p` to `q`. We use a quadratic estimate so no
differentiability of the feasible family is required.

The arrays `p` and `q` may have missing mass outside the empirical support.
Lean's real division sets the score to zero off support, including at `0 / 0`.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset

private theorem log_mix_lower {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    t * (y / x - 1) - 2 * t ^ 2 * (y / x - 1) ^ 2 ≤
      Real.log ((1 - t) * x + t * y) - Real.log x := by
  let d := t * (y / x - 1)
  have hd : 1 / 2 ≤ 1 + d := by
    unfold d
    linarith [mul_nonneg ht.le (div_nonneg hy hx.le)]
  have hpos : 0 < 1 + d := by linarith
  have hmix : (1 - t) * x + t * y = (1 + d) * x := by
    unfold d
    field_simp
    ring
  rw [hmix, Real.log_mul hpos.ne' hx.ne', add_sub_cancel_right]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hpos]
  have h := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd)
  unfold d at h ⊢
  linarith only [h]

private theorem le_zero_of_linear_bound {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t * a - 2 * t ^ 2 * b ≤ 0) : a ≤ 0 := by
  by_contra! ha
  let t := min (1 / 2) (a / (2 * (b + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos ha (by linarith))
  have hu : t * (2 * (b + 1)) ≤ a := (le_div_iff₀ (by linarith : 0 < 2 * (b + 1))).mp
    (min_le_right _ _)
  linarith only [h t ht (min_le_left _ _), mul_le_mul_of_nonneg_left hu ht.le, sq_pos_of_pos ht]

/-- The empirical likelihood ratio against a maximizer has expectation at most
one for any competing law along which a short initial segment is feasible. -/
theorem sum_mul_score_le_one {X : Type*} [Fintype X] {w p q : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1) (hp : ∀ x, 0 < w x → 0 < p x)
    (hq : ∀ x, 0 ≤ q x)
    (hopt : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ∑ x, w x * Real.log ((1 - t) * p x + t * q x) ≤ ∑ x, w x * Real.log (p x)) :
    ∑ x, q x * (w x / p x) ≤ 1 := by
  let d := fun x => q x / p x - 1
  have he : ∑ x, w x * d x ≤ 0 := by
    apply le_zero_of_linear_bound (b := ∑ x, w x * (d x) ^ 2)
      (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    intro t ht ht'
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine le_trans ?_ (sub_nonpos.mpr (hopt t ht ht'))
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rcases (hw x).eq_or_lt with hx | hx
    · simp [← hx]
    have h := mul_le_mul_of_nonneg_left (log_mix_lower (hp x hx) (hq x) ht ht') hx.le
    unfold d
    linarith only [h]
  have eq (x : X) : w x * d x = q x * (w x / p x) - w x := by
    simp only [d, div_eq_mul_inv]
    ring
  simp_rw [eq] at he
  rw [sum_sub_distrib, h₁] at he
  exact sub_nonpos.mp he

end Cslib.Probability.InteractiveTesting
