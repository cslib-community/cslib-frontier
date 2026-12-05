/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.BaseBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the base bounds on the capacity of a two-slit ring

The two-slit ring with plates `[0, κ ^ 2]` and `[1, ∞]` at `κ = 4 / 5` (so `κ' = 3 / 5` and
`t = (1 - κ') / (1 + κ') = 1 / 4`) has capacity `2 K(κ) / K'(κ) ≈ 2.2794` ([Dubinin2014],
Exercises 5.5(1)–(2), p. 154; the value is untrusted numerics, mpmath). The semicircle
bound gives `(2 / π) log (41 / 9) ≈ 0.965` and the annulus bound gives `2 π / log 4 ≈ 4.532`, and
the test certifies that the capacity lies in `[0.85, 4.6]`, an interval containing that value. The
logarithm and `π` inequalities are decided with Mathlib's bounds on `log 2` and `π`.
-/

open Complex Set Real

/-- The two bounds sandwich the capacity of the two-slit ring at `κ = 4 / 5`. -/
example :
    ENNReal.ofReal (17 / 20) ≤
        condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (16 / 25)) (((↑) : ℝ → ℂ) '' Ici 1) ∧
      condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (16 / 25)) (((↑) : ℝ → ℂ) '' Ici 1) ≤
        ENNReal.ofReal (23 / 5) := by
  have hlog2 := Real.log_two_gt_d9
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_gt_three
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  constructor
  · refine le_trans ?_ (ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit (s := 16 / 25)
      (by norm_num) (by norm_num))
    refine ENNReal.ofReal_le_ofReal ?_
    have h : Real.log 4 ≤ Real.log ((1 + 16 / 25) / (1 - 16 / 25)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [hlog4] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have h := condenserCap_twoSlit_le (t := 1 / 4) (by norm_num) (by norm_num)
    rw [show (4 : ℝ) * (1 / 4) / (1 + 1 / 4) ^ 2 = 16 / 25 by norm_num,
      show (1 : ℝ) / (1 / 4) = 4 by norm_num, hlog4] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The pole branch of the annulus bound at `t = 1 / 4`: the outer-plate point `8 / 5 ≥ 1` is a
pole of `m_t`, where the denominator `(5 / 4) z - 2` vanishes and the numerator is `-3 / 2 ≠ 0`.
So the outer-plate hypothesis of the pull-back lemma holds there through its pole alternative,
and the no-common-zero hypothesis is not vacuous at this point. -/
example :
    (mobiusDen (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = 0 ∧
      (mobiusNum (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = -3 / 2 ∧
      (mobiusNum (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) ≠ 0 := by
  have h0 : (mobiusDen (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = 0 := by norm_num
  exact ⟨h0, by norm_num, eval_mobiusNum_ne_zero (by norm_num) h0⟩
