/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eventual inequalities from little-o bounds

Small zero-meta combinators for extracting eventual real inequalities from `=o[atTop]` hypotheses on
`ℕ → ℝ` without repeating `Real.norm_eq_abs`, `Nat.abs_cast`, `le_abs_self`, and ceiling-threshold
arithmetic across asymptotic lower-bound proofs. For natural-valued functions over an arbitrary
filter, the floor-quotient bound handles both scaling and casting.

## Main results

* `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul`: `f =o[atTop] (n : ℝ)` yields
  `∀ᶠ n, f n ≤ ε * n`.
* `Asymptotics.IsLittleO.eventually_nat_mul_le_div`: a fixed positive divisor preserves
  eventual natural-number domination.
* `Asymptotics.IsLittleO.logb`: changing from `Real.log` to `Real.logb b` preserves `=o`.
* `Asymptotics.IsLittleO.of_eventually_le`: a nonnegative sequence eventually dominated by a `=o`
  sequence is `=o`.
* `Asymptotics.eventually_const_le_mul`: every real constant `c` eventually satisfies `c ≤ δ * n`.
* `Asymptotics.isLittleO_sqrt_natCast`: `√n = o(n)` as `n → ∞`.
-/

public section

open Filter Asymptotics

namespace Cslib.ForMathlib.Asymptotics

/-- If `f =o[atTop] (fun n : ℕ => (n : ℝ))` and `0 < ε`, then eventually `f n ≤ ε * n`. -/
theorem IsLittleO.eventually_le_mul {f : ℕ → ℝ} (hf : f =o[atTop] fun n => (n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, f n ≤ ε * n := by
  filter_upwards [hf.bound hε] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hn
  exact (le_abs_self _).trans hn

end Cslib.ForMathlib.Asymptotics

namespace Asymptotics

/-- A fixed positive divisor preserves eventual domination by a little-o upper clock. -/
theorem IsLittleO.eventually_nat_mul_le_div {α : Type*} {l : Filter α} {small clock : α → ℕ}
    (h : (fun n => (small n : ℝ)) =o[l] (fun n => (clock n : ℝ)))
    (factor divisor : ℕ) (hdivisor : 0 < divisor) :
    ∀ᶠ n in l, factor * small n ≤ clock n / divisor := by
  filter_upwards [Asymptotics.isLittleO_iff_nat_mul_le.mp h (factor * divisor)] with n hn
  rw [Nat.le_div_iff_mul_le hdivisor]
  simpa only [Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le, Nat.mul_right_comm] using hn

/-- Changing from the natural logarithm to base `b` preserves `=o`. -/
theorem IsLittleO.logb {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : (fun x => Real.log (f x)) =o[l] g) (b : ℝ) :
    (fun x => Real.logb b (f x)) =o[l] g :=
  (h.const_mul_left (Real.log b)⁻¹).congr_left fun _ => by rw [Real.logb, div_eq_inv_mul]

/-- A nonnegative real sequence eventually bounded above by a `=o` sequence is `=o`. -/
theorem IsLittleO.of_eventually_le {α : Type*} {l : Filter α} {f g h : α → ℝ}
    (hgh : g =o[l] h) (hf0 : ∀ᶠ x in l, 0 ≤ f x) (hfg : ∀ᶠ x in l, f x ≤ g x) :
    f =o[l] h := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO hgh
  filter_upwards [hf0, hfg] with x hx0 hle
  rw [Real.norm_of_nonneg hx0, Real.norm_of_nonneg (hx0.trans hle)]
  exact hle

/-- Every real constant `c` eventually satisfies `c ≤ δ * n` for any `δ > 0`. -/
theorem eventually_const_le_mul (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c ≤ δ * n :=
  Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul
    (isLittleO_const_id_atTop c).natCast_atTop hδ

/-- `√n = o(n)` as `n → ∞`. -/
theorem isLittleO_sqrt_natCast :
    (fun n : ℕ => √(n : ℝ)) =o[atTop] fun n => (n : ℝ) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [eventually_const_le_mul 1 (sq_pos_of_pos hε)] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsq : (√(n : ℝ)) ^ 2 ≤ (ε * n) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, sq (n : ℝ), ← mul_assoc]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

/-- The integer square root of a sequence eventually bounded by its index is sublinear. -/
theorem isLittleO_nat_sqrt_of_eventually_le {f : ℕ → ℕ} (hf : ∀ᶠ n in atTop, f n ≤ n) :
    (fun n ↦ (Nat.sqrt (f n) : ℝ)) =o[atTop] fun n ↦ (n : ℝ) := by
  refine isLittleO_sqrt_natCast.of_eventually_le (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
  filter_upwards [hf] with n hn
  exact Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))

end Asymptotics
