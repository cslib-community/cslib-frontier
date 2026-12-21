/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.DyadicBoundedLittlewoodOfford
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete boundary and non-vacuity tests for `DyadicBoundedLittlewoodOfford`

Exercises the five strengthened theorems of
`CslibFrontier.Foundations.Combinatorics.DyadicBoundedLittlewoodOfford` on both positive-weight
witnesses and degenerate boundaries (zero weights, `δ ≤ 0`).
-/

namespace CslibFrontierTests.Foundations.Combinatorics.DyadicBoundedLittlewoodOfford

open Finset Cslib.Combinatorics.LittlewoodOfford

/-- Zero-weight boundary for `isDyadicBoundedOn_one_iff_twoLacunary` on `![0, 0, 1]`. -/
example : IsDyadicBoundedOn 1 (univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 → ℝ) := by
  rw [isDyadicBoundedOn_one_iff_twoLacunary]
  intro i _ j _ hne
  fin_cases i <;> fin_cases j <;> simp_all

/-- Forward direction of `isDyadicBoundedOn_one_iff_twoLacunary` with repeated zero weights. -/
example :
    ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)), i ≠ j →
      2 * |(![0, 0, 1] : Fin 3 → ℝ) i| ≤ |(![0, 0, 1] : Fin 3 → ℝ) j| ∨
      2 * |(![0, 0, 1] : Fin 3 → ℝ) j| ≤ |(![0, 0, 1] : Fin 3 → ℝ) i| := by
  refine isDyadicBoundedOn_one_iff_twoLacunary.mp ?_
  rw [isDyadicBoundedOn_one_iff_twoLacunary]
  intro i _ j _ hne
  fin_cases i <;> fin_cases j <;> simp_all

/-- Zero-weight boundary for `sum_abs_le_two_mul_of_isDyadicBoundedOn`. -/
example :
    ∑ i ∈ (univ : Finset (Fin 3)), |(![0, 1, 2] : Fin 3 → ℝ) i| ≤ 2 * ((1 : ℕ) : ℝ) * 2 := by
  refine sum_abs_le_two_mul_of_isDyadicBoundedOn (r := 1) univ (![0, 1, 2] : Fin 3 → ℝ) (M := 2)
    (by norm_num) ?_ ?_
  · intro i _; fin_cases i <;> norm_num
  · rw [isDyadicBoundedOn_one_iff_twoLacunary]
    intro i _ j _ hne
    fin_cases i <;> fin_cases j <;> simp_all

/-- Zero-weight boundary for `isDyadicBoundedOn_of_qLacunary` (`q = 2`, `r = 1`). -/
example : IsDyadicBoundedOn 1 (univ : Finset (Fin 3)) (![0, 1, 2] : Fin 3 → ℝ) := by
  refine isDyadicBoundedOn_of_qLacunary (q := 2) (by norm_num) (by norm_num) ?_
  intro i _ j _ hne
  fin_cases i <;> fin_cases j <;> simp_all

/-- Non-positive `δ = 0` boundary for `card_filter_sum_bool_le_of_isDyadicBoundedOn`. -/
example :
    (#{w : Fin 2 → Bool | (fun x => 0 ≤ x ∧ x < 0)
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card (Fin 2) / (2 : ℝ) ^ ((#(univ : Finset (Fin 2)) + 1 - 1) / 1) := by
  refine card_filter_sum_bool_le_of_isDyadicBoundedOn (r := 1) (by decide)
    (![1, 2] : Fin 2 → ℝ) univ (δ := 0) (fun x => 0 ≤ x ∧ x < 0)
    (fun i _ => abs_nonneg _) ?_ (fun x y hx _ => by linarith)
  rw [isDyadicBoundedOn_one_iff_twoLacunary]
  intro i _ j _ hne
  fin_cases i <;> fin_cases j <;> simp_all

/-- Positive-`δ` non-vacuous witness for `card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn`. -/
example :
    (#{w : Fin 2 → Bool | (0 : ℝ) ≤ ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (w i).toNat ∧
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (w i).toNat) < 0 + (1 : ℕ) * (1 : ℝ)} : ℝ) ≤
      (1 : ℕ) * ((2 : ℝ) ^ Fintype.card (Fin 2) /
        (2 : ℝ) ^ ((#(univ : Finset (Fin 2)) + 1 - 1) / 1)) := by
  refine card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn (r := 1) (by decide)
    (![1, 2] : Fin 2 → ℝ) univ 0 (δ := 1) 1 ?_ ?_
  · intro i _; fin_cases i <;> norm_num
  · rw [isDyadicBoundedOn_one_iff_twoLacunary]
    intro i _ j _ hne
    fin_cases i <;> fin_cases j <;> simp_all

/-- Negative-`δ` boundary for `card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn`. -/
example :
    (#{w : Fin 2 → Bool | (0 : ℝ) ≤ ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (w i).toNat ∧
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (w i).toNat) < 0 + (2 : ℕ) * (-1 : ℝ)} : ℝ) ≤
      (2 : ℕ) * ((2 : ℝ) ^ Fintype.card (Fin 2) /
        (2 : ℝ) ^ ((#(univ : Finset (Fin 2)) + 1 - 1) / 1)) := by
  refine card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn (r := 1) (by decide)
    (![1, 2] : Fin 2 → ℝ) univ 0 (δ := -1) 2
    (fun i _ => by linarith [abs_nonneg ((![1, 2] : Fin 2 → ℝ) i)]) ?_
  rw [isDyadicBoundedOn_one_iff_twoLacunary]
  intro i _ j _ hne
  fin_cases i <;> fin_cases j <;> simp_all

end CslibFrontierTests.Foundations.Combinatorics.DyadicBoundedLittlewoodOfford
