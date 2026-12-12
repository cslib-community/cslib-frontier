/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Real-valued expectations under discrete distributions

Basic calculus for real-valued expectations `∑ a, (p a).toReal * f a` (over finite types) and
`∑' a, (p a).toReal * f a` (over arbitrary types) under `p : PMF α`. This completes the real-valued
side of `CslibFrontier.Probability.PMF.SupportTsum` and extends the finite constant, affine, and
triangle-inequality bounds of `CslibFrontier.Probability.PMF.Expect` to support-restricted
hypotheses, lower bounds, and infinite ambient types.

## Main results

* `Cslib.Probability.PMF.sum_toReal_mul_const`: finite real expectation of a constant score equals
  the constant.
* `Cslib.Probability.PMF.sum_toReal_mul_nonneg`, `.tsum_toReal_mul_nonneg`: scores nonnegative on
  the support have nonnegative expectation.
* `Cslib.Probability.PMF.sum_toReal_mul_le_of_support`, `.le_sum_toReal_mul_of_support`: pointwise
  upper and lower bounds on `p.support` transfer to finite real expectations.
* `Cslib.Probability.PMF.sum_toReal_mul_one_sub`: finite real expectation of `1 - f`.
* `Cslib.Probability.PMF.abs_sum_toReal_mul_le_of_support`: uniform absolute bound on `p.support`
  transfers to finite real expectations.
* `Cslib.Probability.PMF.summable_toReal_mul_of_le_one`: real scores in `[0, 1]` are summable
  against `(p ·).toReal` on arbitrary types.
* `Cslib.Probability.PMF.tsum_toReal_mul_mono_support`, `.tsum_toReal_mul_le_of_support`:
  support-restricted monotonicity and constant upper bounds for summable real scores on arbitrary
  types.
* `Cslib.Probability.PMF.tsum_toReal_mul_affine`, `.tsum_toReal_mul_le_affine_of_support`: affine
  linearity and pointwise affine bounds for summable real scores on arbitrary types.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

variable {α : Type*}

/-! ### Finite real expectations -/

/-- The finite real expectation of a constant score is that constant. -/
theorem sum_toReal_mul_const [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c := by
  rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- A real score nonnegative on `p.support` has nonnegative finite expectation. -/
theorem sum_toReal_mul_nonneg [Fintype α] (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑ a, (p a).toReal * f a := by
  simpa only [mul_zero, Finset.sum_const_zero] using sum_toReal_mul_mono_support p h

/-- A real score bounded above by `c` on `p.support` has finite expectation at most `c`. -/
theorem sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑ a, (p a).toReal * f a ≤ c :=
  (sum_toReal_mul_mono_support p h).trans_eq (sum_toReal_mul_const p c)

/-- A real score bounded below by `c` on `p.support` has finite expectation at least `c`. -/
theorem le_sum_toReal_mul_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, c ≤ f a) :
    c ≤ ∑ a, (p a).toReal * f a :=
  (sum_toReal_mul_const p c).symm.trans_le (sum_toReal_mul_mono_support p h)

/-- The finite real expectation of `1 - f` is one minus the expectation of `f`. -/
theorem sum_toReal_mul_one_sub [Fintype α] (p : PMF α) (f : α → ℝ) :
    ∑ a, (p a).toReal * (1 - f a) = 1 - ∑ a, (p a).toReal * f a := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]

/-- A real score with `|f a| ≤ c` on `p.support` has finite expectation of absolute value
at most `c`. -/
theorem abs_sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, |f a| ≤ c) :
    |∑ a, (p a).toReal * f a| ≤ c :=
  ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans (sum_toReal_mul_le_of_support p h)

/-! ### Infinite (`tsum`) real expectations -/

/-- A real score bounded in `[0, 1]` is summable against `(p ·).toReal`. -/
theorem summable_toReal_mul_of_le_one (p : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    Summable fun a => (p a).toReal * f a :=
  (summable_toReal p).of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a))
    fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a)

/-- A real score nonnegative on `p.support` has nonnegative expectation on any ambient type. -/
theorem tsum_toReal_mul_nonneg (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑' a, (p a).toReal * f a := by
  refine tsum_nonneg fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_nonneg ENNReal.toReal_nonneg (h a ha)
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul]

/-- Summable real expectations are monotone under pointwise inequalities on `p.support`. -/
theorem tsum_toReal_mul_mono_support (p : PMF α) {f g : α → ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (hg : Summable fun a => (p a).toReal * g a)
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    ∑' a, (p a).toReal * f a ≤ ∑' a, (p a).toReal * g a := by
  refine hf.tsum_le_tsum (fun a => ?_) hg
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- A summable real score bounded above by `c` on `p.support` has expectation at most `c`. -/
theorem tsum_toReal_mul_le_of_support (p : PMF α) {f : α → ℝ} {c : ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑' a, (p a).toReal * f a ≤ c :=
  (tsum_toReal_mul_mono_support p hf ((summable_toReal p).mul_right c) h).trans_eq
    (by rw [tsum_mul_right, tsum_toReal, one_mul])

/-- Affine linearity of real expectations on arbitrary types. -/
theorem tsum_toReal_mul_affine (p : PMF α) (a b : ℝ) {f : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x) :
    (∑' x, (p x).toReal * (a + b * f x)) = a + b * ∑' x, (p x).toReal * f x := by
  have hrew : (fun x => (p x).toReal * (a + b * f x)) =
      fun x => (p x).toReal * a + b * ((p x).toReal * f x) := by
    funext x
    rw [mul_add, mul_left_comm]
  rw [hrew, ((summable_toReal p).mul_right a).tsum_add (hf.mul_left b),
    tsum_mul_right, tsum_toReal, one_mul, tsum_mul_left]

/-- Pointwise affine upper bounds on `p.support` survive averaging over any discrete
distribution. -/
theorem tsum_toReal_mul_le_affine_of_support (p : PMF α) {a b : ℝ} {f g : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x)
    (hg : Summable fun x => (p x).toReal * g x)
    (h : ∀ x ∈ p.support, f x ≤ a + b * g x) :
    (∑' x, (p x).toReal * f x) ≤ a + b * ∑' x, (p x).toReal * g x := by
  have hsum : Summable fun x => (p x).toReal * (a + b * g x) := by
    have hrew : (fun x => (p x).toReal * (a + b * g x)) =
        fun x => (p x).toReal * a + b * ((p x).toReal * g x) := by
      funext x
      rw [mul_add, mul_left_comm]
    rw [hrew]
    exact ((summable_toReal p).mul_right a).add (hg.mul_left b)
  exact (tsum_toReal_mul_mono_support p hf hsum h).trans_eq (tsum_toReal_mul_affine p a b hg)

end Cslib.Probability.PMF
