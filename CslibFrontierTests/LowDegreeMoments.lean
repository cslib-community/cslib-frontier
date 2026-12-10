/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments

/-!
# Boundary test: the low-degree tail bound requires `f ≢ 0`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LowDegreeMoments

open Finset Cslib Cslib.BitString

-- For `f = 0`, the event of the tail bound is everything, while the bound is `e⁻¹ < 1`.
example : ¬ (dens {x : Fin 1 → Bool | √(2 * Real.exp 1) * lpNorm 2 (0 : (Fin 1 → Bool) → ℝ) ≤
      |(0 : (Fin 1 → Bool) → ℝ) x|} : ℝ) ≤
    Real.exp (-(1 / (2 * Real.exp 1) * √(2 * Real.exp 1) ^ (2 / 1 : ℝ))) := by
  have he : 0 < 2 * Real.exp 1 := by positivity
  have hrhs : 1 / (2 * Real.exp 1) * √(2 * Real.exp 1) ^ (2 / 1 : ℝ) = 1 := by
    rw [div_one, Real.rpow_two, Real.sq_sqrt he.le, one_div_mul_cancel he.ne']
  have hset : ({x : Fin 1 → Bool | √(2 * Real.exp 1) * lpNorm 2 (0 : (Fin 1 → Bool) → ℝ) ≤
      |(0 : (Fin 1 → Bool) → ℝ) x|} : Finset (Fin 1 → Bool)) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, lpNorm_two, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Fintype.expect_const, Real.sqrt_zero,
      mul_zero, abs_zero, le_refl]
  rw [hrhs, hset, dens_univ, NNRat.cast_one, not_le]
  exact Real.exp_lt_one_iff.2 (by norm_num)

end CslibFrontierTests.LowDegreeMoments
