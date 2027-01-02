/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
# Reflection of controlled scores

An absolute-value update reflects the overshoot at zero. Lindley's recursion instead
discards the overshoot. A uniform bound on the size of a downward step controls the
resulting gap for the whole path, even when the increments vary with past observations.

## Main definitions

* `absoluteScore` and `lindley` apply these two rules to a list of real increments.
* `downwardExcursion` is the magnitude of the smallest partial sum, including zero.

## Main results

* `lindley_eq_sum_add_max` unrolls Lindley's recursion using the running minimum.
* `exp_absoluteScore_bounds` compares an arbitrary control and the outward control
  after cancellation of the common terminal sum in the exponential weight.

## References

Original pathwise formulation for interactive testing, using the classical Lindley
recursion. No distribution on paths or change of measure is assumed.
-/

public section

namespace Cslib.Probability.InteractiveTesting

noncomputable section

/-- Starting at `r`, add each increment in order and reflect at zero. -/
@[expose] def absoluteScore (r : ℝ) (xs : List ℝ) : ℝ :=
  xs.foldl (fun s x => |s + x|) r

/-- Starting at `r`, replace negative scores by zero after each addition. -/
@[expose] def lindley (r : ℝ) (zs : List ℝ) : ℝ :=
  zs.foldl (fun s z => max 0 (s + z)) r

/-- The maximum of the negated prefix sums, including the empty prefix. -/
@[expose] def downwardExcursion (zs : List ℝ) : ℝ :=
  (zs.inits.map fun ys => -ys.sum).max (by cases zs <;> simp)

private theorem excursion_append (zs : List ℝ) (z : ℝ) :
    downwardExcursion (zs ++ [z]) = max (downwardExcursion zs) (-(zs.sum + z)) := by
  refine eq_of_forall_ge_iff fun c => ?_
  simp only [downwardExcursion, List.max_le_iff, max_le_iff]
  rw [List.inits_append, List.map_append, List.forall_mem_append]
  simp

/-- The clipping rule adds the larger of the initial score and the downward excursion
to the terminal sum of the unreflected path. -/
theorem lindley_eq_sum_add_max {r : ℝ} (hr : 0 ≤ r) (zs : List ℝ) :
    lindley r zs = zs.sum + max r (downwardExcursion zs) := by
  induction zs using List.reverseRecOn with
  | nil => simp [lindley, downwardExcursion, hr]
  | append_singleton zs z ih =>
    change (zs ++ [z]).foldl _ r = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change max 0 (lindley r zs + z) = _
    rw [ih, excursion_append, List.sum_append, List.sum_singleton, ← max_assoc,
      add_max (zs.sum + z), add_neg_cancel, max_comm 0, add_right_comm]

private theorem lindley_le_absoluteScore {l r : ℝ} (hlr : l ≤ r) (zs : List ℝ) :
    lindley l zs ≤ absoluteScore r zs := by
  induction zs generalizing l r with
  | nil => exact hlr
  | cons z zs ih =>
    exact ih (l := max 0 (l + z)) (r := |r + z|)
      (max_le (abs_nonneg _) ((add_le_add_left hlr z).trans (le_abs_self _)))

private theorem absoluteScore_le_lindley_add {r l D : ℝ} {xs zs : List ℝ}
    (hr : 0 ≤ r) (hrl : r ≤ l + D)
    (h : List.Forall₂ (fun x z => -D ≤ x ∧ x ≤ z) xs zs) :
    absoluteScore r xs ≤ lindley l zs + D := by
  induction h generalizing r l with
  | nil => exact hrl
  | @cons x z xs zs hx _ ih =>
    apply ih (r := |r + x|) (l := max 0 (l + z)) (abs_nonneg _)
    rw [abs_le]
    constructor
    · linarith [le_max_left (0 : ℝ) (l + z), hx.1]
    · linarith [le_max_right (0 : ℝ) (l + z), hx.2]

/-- On a common noise path, use outward increments `z = g + e` and arbitrary controlled
increments `x = g * v + e`. If `g ≥ 0`, `|v| ≤ 1` and `e ≥ -d`, the step condition holds
with `D = d + g`. After multiplying by the exponential of the unreflected outward sum,
the comparison costs a single factor `exp (-D)`, independent of the number of steps. -/
theorem exp_absoluteScore_bounds {r D : ℝ} {xs zs : List ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (h : List.Forall₂ (fun x z => -D ≤ x ∧ x ≤ z) xs zs) :
    Real.exp (-D) * Real.exp (-max r (downwardExcursion zs)) ≤
        Real.exp (zs.sum - absoluteScore r xs) ∧
      Real.exp (zs.sum - absoluteScore r zs) ≤ Real.exp (-max r (downwardExcursion zs)) := by
  have h₁ := absoluteScore_le_lindley_add hr (le_add_of_nonneg_right hD) h
  have h₂ := lindley_le_absoluteScore (le_refl r) zs
  rw [lindley_eq_sum_add_max hr] at h₁ h₂
  rw [← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

-- A single downward step from zero can cost the entire allowance.
private example {D : ℝ} (hD : 0 ≤ D) :
    List.Forall₂ (fun x z : ℝ => -D ≤ x ∧ x ≤ z) [-D] [0] ∧
      absoluteScore 0 [-D] = lindley 0 [0] + D := by
  exact ⟨.cons ⟨le_rfl, neg_nonpos.mpr hD⟩ .nil,
    by simp [absoluteScore, lindley, abs_of_nonneg hD]⟩

end

end Cslib.Probability.InteractiveTesting
