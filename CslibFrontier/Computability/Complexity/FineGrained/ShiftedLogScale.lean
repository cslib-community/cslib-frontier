/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Shifted iterated-logarithm sublinear scale

Defines the parametric sublinear scale
`shiftedLogScale c n = n * (log (log (n + c))) ^ 2 / √(log (n + c))` for a real shift `c : ℝ`
and natural number `n : ℕ`, proves that it is nonnegative for all `c` and `n` and `o(n)` as
`n → ∞` for every fixed `c`, and records the iterated-logarithm lower bound `1 < log (log x)` for
`16 ≤ x` (since `e ^ e < 16`).

## Main results

* `Cslib.Complexity.SubexponentialSAT.shiftedLogScale`: the shifted scale
  `n * (log (log (n + c))) ^ 2 / √(log (n + c))`.
* `Cslib.Complexity.SubexponentialSAT.isLittleO_shiftedLogScale`: `shiftedLogScale c =o[atTop] id`
  for every shift `c : ℝ`.
* `Cslib.Complexity.SubexponentialSAT.shiftedLogScale_nonneg`: `0 ≤ shiftedLogScale c n` for all
  `c : ℝ` and `n : ℕ`.
* `Cslib.Complexity.SubexponentialSAT.one_lt_log_log_of_sixteen_le`: `1 < log (log x)` whenever
  `16 ≤ x`.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

open Filter Asymptotics
open scoped Topology

/-- Shifted iterated-logarithm sublinear scale
`n * (log (log (n + c))) ^ 2 / √(log (n + c))` for real shift `c` and `n : ℕ`. -/
@[expose] noncomputable def shiftedLogScale (c : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log ((n : ℝ) + c)) ^ 2 / Real.sqrt (Real.log ((n : ℝ) + c))

/-- For every fixed shift `c : ℝ`, `shiftedLogScale c n` is `o(n)` as `n → ∞`. -/
theorem isLittleO_shiftedLogScale (c : ℝ) :
    shiftedLogScale c =o[atTop] fun n : ℕ => (n : ℝ) := by
  have hu : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + c)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)
  have hratio : Tendsto
      (fun n : ℕ => Real.log (Real.log ((n : ℝ) + c)) ^ 2 /
        Real.sqrt (Real.log ((n : ℝ) + c))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := (1 / 2 : ℝ))
      (by norm_num)).tendsto_div_nhds_zero.comp hu
    simpa only [Function.comp_def, Real.rpow_two, Real.sqrt_eq_rpow] using h
  have hmul := (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr hratio)
  have hfun : shiftedLogScale c = fun n : ℕ =>
      (n : ℝ) * (Real.log (Real.log ((n : ℝ) + c)) ^ 2 / Real.sqrt (Real.log ((n : ℝ) + c))) :=
    funext fun n => mul_div_assoc (n : ℝ) _ _
  simpa only [hfun, mul_one] using hmul

/-- `shiftedLogScale c n` is nonnegative for every `c : ℝ` and `n : ℕ`. -/
theorem shiftedLogScale_nonneg (c : ℝ) (n : ℕ) : 0 ≤ shiftedLogScale c n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- Since `e ^ e < 16`, every real number `x ≥ 16` satisfies `1 < log (log x)`. -/
theorem one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  have hexp_lt : Real.exp (Real.exp 1) < 16 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    calc Real.exp (Real.exp 1) ^ 4
        = Real.exp (4 * Real.exp 1) := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp 11 := Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9])
      _ = Real.exp 1 ^ 11 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < (30 / 11 : ℝ) ^ 11 :=
          pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
            (by norm_num)
      _ < (16 : ℝ) ^ 4 := by norm_num
  have hlogx : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp_lt.trans_le hx)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hlogx)).mpr hlogx

end Cslib.Complexity.SubexponentialSAT
