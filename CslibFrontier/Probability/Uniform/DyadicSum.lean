/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Scaling identity for zero-padded uniform averages

When a uniform average over `Fin N` (`0 < N`) is embedded into a larger uniform domain `Fin M`
(`N ≤ M`, such as `M = dyadicSize N`) by returning `0` on padding indices `i ≥ N`, rescaling each
average by its domain size gives the same total sum. Kept in this leaf module (following
`CslibFrontier.Probability.Uniform.Translate`) because `CslibFrontier.Probability.UniformNat` has
over 500 transitive importers.

## Main results

* `Cslib.Probability.mul_uniform_eq_padded_ite`: `N` times the average of `f` on `Fin N` equals
  `M` times the average of `fun i => if i < N then f i else 0` on `Fin M` whenever `0 < N ≤ M`.
-/

public section

namespace Cslib.Probability

open scoped BigOperators

/-- Embedding a uniform real average over `Fin N` (`0 < N`) into `Fin M` (`N ≤ M`) with zero
padding on indices `i ≥ N` preserves the size-scaled average. -/
theorem mul_uniform_eq_padded_ite (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (f : ℕ → ℝ) :
    (N : ℝ) * ((∑ i : Fin N, f i.val) / N) =
      (M : ℝ) * ((∑ i : Fin M, if i.val < N then f i.val else 0) / M) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hN hNM).ne'
  rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hMne,
    Fin.sum_univ_eq_sum_range f N,
    Fin.sum_univ_eq_sum_range (fun i => if i < N then f i else 0) M,
    ← Finset.sum_range_add_sum_Ico _ hNM]
  have h1 : ∑ i ∈ Finset.range N, (if i < N then f i else 0) = ∑ i ∈ Finset.range N, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.Ico N M, (if i < N then f i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)
  rw [h1, h2, add_zero]

end Cslib.Probability
