/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecificLimits/Normed.lean`)

public import CslibFrontier.Init
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow

/-!
# The tensor-power trick

If `x ^ N ≤ C (N + 1) ^ a B ^ N` for every `N`, then `x ≤ B`: a factor polynomial in `N` is lost
under `N`-th roots. Bounds on ranks and spectral points of tensors are proved this way, by
applying a bound with a polynomial loss to every tensor power.

## Main results

* `Cslib.le_of_forall_pow_le_poly_mul_pow`: the real form, with a polynomial factor.
* `Cslib.le_of_forall_pow_le_mul_pow`: the `ℝ≥0` form, with a constant factor.
-/

public section

open scoped NNReal

namespace Cslib

/-- **The tensor-power trick.** If `x ^ N ≤ C (N + 1) ^ a B ^ N` for every `N` and `B ≥ 0`, then
`x ≤ B`. -/
theorem le_of_forall_pow_le_poly_mul_pow {x B C : ℝ} (a : ℕ) (hB : 0 ≤ B)
    (h : ∀ N : ℕ, x ^ N ≤ C * ((N : ℝ) + 1) ^ a * B ^ N) : x ≤ B := by
  by_contra! hlt
  rcases hB.eq_or_lt with rfl | hB
  · have : x ≤ 0 := by simpa using h 1
    linarith
  obtain ⟨N, hN⟩ := (eventually_mul_add_one_pow_lt_pow C a ((one_lt_div hB).2 hlt)).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hB N)] at hN
  exact (h N).not_gt hN

/-- **The tensor-power trick** in `ℝ≥0` with a constant factor: if `x ^ r ≤ C y ^ r` for every
`r`, then `x ≤ y`. -/
theorem le_of_forall_pow_le_mul_pow {x y : ℝ≥0} {C : ℕ} (h : ∀ r : ℕ, x ^ r ≤ C * y ^ r) :
    x ≤ y :=
  NNReal.coe_le_coe.1 <| le_of_forall_pow_le_poly_mul_pow (C := C) 0 y.property fun N => by
    simpa using NNReal.coe_le_coe.2 (h N)

end Cslib
