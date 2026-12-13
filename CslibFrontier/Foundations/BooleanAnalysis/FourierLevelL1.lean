/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Level-`k` Fourier `ℓ₁` weight on the Boolean cube

The level-`k` Fourier `ℓ₁` weight of a real function `f : (ι → Bool) → ℝ` on the Boolean cube is
`L_{1, k}(f) = ∑_{|S| = k} |f̂(S)|` (`Cslib.BitString.fourierLevelL1`) [Tal2017].

## Main definitions

* `Cslib.BitString.fourierLevelL1`: the level-`k` Fourier `ℓ₁` weight `∑_{|S| = k} |f̂(S)|`.

## Main results

* `Cslib.BitString.fourierLevelL1_nonneg`: nonnegativity of `fourierLevelL1`.
* `Cslib.BitString.fourierLevelL1_const`: a constant function has zero level-`k` Fourier `ℓ₁`
  weight for every `k > 0`.
* `Cslib.BitString.fourierLevelL1_le_choose_card`: if `|f x| ≤ 1` pointwise, then
  `fourierLevelL1 f k ≤ (Fintype.card ι).choose k`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level-`k` Fourier `ℓ₁` weight `L_{1, k}(f) = ∑_{|S| = k} |f̂(S)|` of a real function on
the Boolean cube [Tal2017]. -/
@[expose] noncomputable def fourierLevelL1 (f : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, |fourierCoeff f S|

/-- The level-`k` Fourier `ℓ₁` weight is nonnegative. -/
theorem fourierLevelL1_nonneg (f : (ι → Bool) → ℝ) (k : ℕ) : 0 ≤ fourierLevelL1 f k :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- A constant function has zero level-`k` Fourier `ℓ₁` weight for every `k > 0`. -/
theorem fourierLevelL1_const (c : ℝ) {k : ℕ} (hk : 0 < k) :
    fourierLevelL1 (ι := ι) (fun _ => c) k = 0 := by
  refine sum_eq_zero fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  have hne : S ≠ ∅ := by
    rintro rfl
    simp only [card_empty] at hS
    omega
  simp only [fourierCoeff_const, hne, ↓reduceIte, abs_zero]

/-- Trivial upper bound on `fourierLevelL1`: when `|f x| ≤ 1` pointwise,
`fourierLevelL1 f k ≤ (Fintype.card ι).choose k`. -/
theorem fourierLevelL1_le_choose_card {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (k : ℕ) :
    fourierLevelL1 f k ≤ (Fintype.card ι).choose k := by
  calc fourierLevelL1 f k
      ≤ ∑ _S : Finset ι with #_S = k, (1 : ℝ) :=
        sum_le_sum fun S _ => abs_fourierCoeff_le_one_of_abs_le_one hf S
    _ = ((univ : Finset ι).powersetCard k).card := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    _ = (Fintype.card ι).choose k := by
        rw [card_powersetCard, card_univ]

end Cslib.BitString
