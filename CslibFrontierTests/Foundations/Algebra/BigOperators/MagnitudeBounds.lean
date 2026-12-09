/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Algebra.BigOperators.MagnitudeBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `Foundations.Algebra.BigOperators.MagnitudeBounds`

Behavioral checks across `ℤ`, `ℚ`, and `ℝ` covering empty index sets, negative bounds on empty
sets, zero-filtered support strictly below `K`, unit-magnitude signs in `{-1, 0, 1}`, fractional
factors, and mapped lists whose ambient function violates `|f a| ≤ 1` outside the list.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.BigOperators.MagnitudeBounds

open Finset

/-! ### `Finset.abs_sum_le_card_mul_of_abs_le` -/

/-- On `ℤ`, summing `[-3, 2, -3]` over `Fin 3` satisfies `|∑| ≤ 3 * 3`. -/
example :
    |∑ i : Fin 3, (![-3, 2, -3] : Fin 3 → ℤ) i| ≤ ((univ : Finset (Fin 3)).card : ℤ) * 3 :=
  Finset.abs_sum_le_card_mul_of_abs_le univ fun i _ => by fin_cases i <;> decide

/-- Boundary check: empty `Finset` admits a strictly negative bound `A = -5` over `ℤ`. -/
example :
    |∑ i ∈ (∅ : Finset ℕ), ((i : ℤ) * 100)| ≤ ((∅ : Finset ℕ).card : ℤ) * (-5 : ℤ) :=
  Finset.abs_sum_le_card_mul_of_abs_le ∅ fun _ hi => (Finset.notMem_empty _ hi).elim

/-- On `ℚ`, fractional summands bounded by `3 / 2`. -/
example :
    |∑ i : Fin 2, (![(-3 / 2 : ℚ), 1 / 2] : Fin 2 → ℚ) i| ≤
      ((univ : Finset (Fin 2)).card : ℚ) * (3 / 2 : ℚ) :=
  Finset.abs_sum_le_card_mul_of_abs_le univ fun i _ => by fin_cases i <;> norm_num

/-- On `ℝ`, empty set with negative bound `A = -1`. -/
example :
    |∑ i ∈ (∅ : Finset ℕ), (i : ℝ)| ≤ ((∅ : Finset ℕ).card : ℝ) * (-1 : ℝ) :=
  Finset.abs_sum_le_card_mul_of_abs_le ∅ fun _ hi => (Finset.notMem_empty _ hi).elim

/-! ### `Finset.sum_mul_le_of_card_ne_zero_le` -/

/-- Sparse support strictly smaller than `K` (`2 < 3`) with a negative entry in `A` over `ℤ`. -/
example :
    let s : Finset (Fin 5) := univ
    let A : Fin 5 → ℤ := ![4, 0, -3, 0, 0]
    let D : Fin 5 → ℤ := ![2, 5, 1, 5, 3]
    ∑ i ∈ s, A i * D i ≤ (3 : ℕ) * (4 : ℤ) * (5 : ℤ) := by
  intro s A D
  have hK : #{i ∈ s | A i ≠ 0} ≤ 3 := by decide
  exact Finset.sum_mul_le_of_card_ne_zero_le s (CA := (4 : ℤ)) (CD := (5 : ℤ)) (K := 3)
    (by decide) (by decide)
    (fun i _ => by fin_cases i <;> decide)
    (fun i _ => by fin_cases i <;> decide)
    (fun i _ => by fin_cases i <;> decide)
    hK

/-- Sparse support check over `ℚ` where `#{i ∈ s | A i ≠ 0} = 1 < 2 = K`. -/
example :
    let s : Finset (Fin 3) := univ
    let A : Fin 3 → ℚ := ![0, 3 / 2, 0]
    let D : Fin 3 → ℚ := ![1 / 4, 1 / 2, 1 / 3]
    ∑ i ∈ s, A i * D i ≤ (2 : ℕ) * (2 : ℚ) * (1 / 2 : ℚ) := by
  intro s A D
  have hK : #{i ∈ s | A i ≠ 0} ≤ 2 := by
    have hsub : {i ∈ s | A i ≠ 0} ⊆ ({1} : Finset (Fin 3)) := by
      intro i hi
      simp only [mem_filter] at hi
      fin_cases i <;> simp [A] at hi ⊢
    exact (Finset.card_le_card hsub).trans (by decide)
  exact Finset.sum_mul_le_of_card_ne_zero_le s (CA := (2 : ℚ)) (CD := (1 / 2 : ℚ)) (K := 2)
    (by norm_num) (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num [A])
    (fun i _ => by fin_cases i <;> norm_num [D])
    (fun i _ => by fin_cases i <;> norm_num [D])
    hK

/-- Empty set check over `ℝ` with `K = 2`, `CA = 3`, `CD = 1 / 2`. -/
example :
    ∑ i ∈ (∅ : Finset ℕ), ((i : ℝ) * (i : ℝ)) ≤ (2 : ℕ) * (3 : ℝ) * (1 / 2 : ℝ) :=
  Finset.sum_mul_le_of_card_ne_zero_le ∅ (CA := (3 : ℝ)) (CD := (1 / 2 : ℝ)) (K := 2)
    (by norm_num) (by norm_num)
    (fun _ hi => (Finset.notMem_empty _ hi).elim)
    (fun _ hi => (Finset.notMem_empty _ hi).elim)
    (fun _ hi => (Finset.notMem_empty _ hi).elim)
    (by simp)

/-! ### `Finset.abs_sum_mul_le_card_mul` -/

/-- Unit-trinary weights `{-1, 0, 1}` over `ℤ`. -/
example :
    |∑ i : Fin 4, (![-1, 0, 1, -1] : Fin 4 → ℤ) i * (![5, -7, 3, 7] : Fin 4 → ℤ) i| ≤
      ((univ : Finset (Fin 4)).card : ℤ) * 7 :=
  Finset.abs_sum_mul_le_card_mul univ
    (fun i _ => by fin_cases i <;> decide)
    (fun i _ => by fin_cases i <;> decide)

/-- Fractional weights in `[-1, 1]` over `ℝ`. -/
example :
    |∑ i : Fin 3, (![(-1 : ℝ), 0, (1 / 2 : ℝ)] : Fin 3 → ℝ) i * (![2, -3, 1] : Fin 3 → ℝ) i| ≤
      ((univ : Finset (Fin 3)).card : ℝ) * (3 : ℝ) :=
  Finset.abs_sum_mul_le_card_mul univ
    (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num)

/-- Boundary check: empty set with negative `A = -2` over `ℚ`. -/
example :
    |∑ i ∈ (∅ : Finset ℕ), (i : ℚ) * (i : ℚ)| ≤ ((∅ : Finset ℕ).card : ℚ) * (-2 : ℚ) :=
  Finset.abs_sum_mul_le_card_mul ∅
    (fun _ hi => (Finset.notMem_empty _ hi).elim)
    (fun _ hi => (Finset.notMem_empty _ hi).elim)

/-! ### `Finset.abs_prod_le_one_of_abs_le_one` -/

/-- Product of `{-1, 0, 1}` factors over `ℤ`. -/
example : |∏ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℤ) i| ≤ 1 :=
  Finset.abs_prod_le_one_of_abs_le_one univ fun i _ => by fin_cases i <;> decide

/-- Product of fractional factors in `[-1, 1]` over `ℚ`. -/
example : |∏ i : Fin 3, (![(-1 / 2 : ℚ), 3 / 4, -1] : Fin 3 → ℚ) i| ≤ 1 :=
  Finset.abs_prod_le_one_of_abs_le_one univ fun i _ => by fin_cases i <;> norm_num

/-- Empty product boundary check over `ℝ`. -/
example : |∏ i ∈ (∅ : Finset ℕ), ((i : ℝ) + 10)| ≤ 1 :=
  Finset.abs_prod_le_one_of_abs_le_one ∅ fun _ hi => (Finset.notMem_empty _ hi).elim

/-- Non-empty product of factors in `[-1, 1]` over `ℝ`. -/
example : |∏ i : Fin 2, (![(-1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ) i| ≤ 1 :=
  Finset.abs_prod_le_one_of_abs_le_one univ fun i _ => by fin_cases i <;> norm_num

/-! ### `List.abs_sum_map_le_length` -/

/-- Empty list boundary check over `ℤ`. -/
example : |(([] : List ℕ).map fun n => (n : ℤ) * 100).sum| ≤ (([] : List ℕ).length : ℤ) :=
  List.abs_sum_map_le_length [] fun _ h => (List.not_mem_nil h).elim

/-- Membership-scoped hypothesis check on `ℤ`: `f 3 = 100` violates `|f a| ≤ 1` outside the list,
yet `List.abs_sum_map_le_length` applies to `[0, 1, 2, 0]`. -/
example :
    let f : ℕ → ℤ := fun n => if n = 0 then -1 else if n = 1 then 0 else if n = 2 then 1 else 100
    (1 < |f 3|) ∧ |(([0, 1, 2, 0] : List ℕ).map f).sum| ≤ (([0, 1, 2, 0] : List ℕ).length : ℤ) := by
  intro f
  refine ⟨by decide, List.abs_sum_map_le_length [0, 1, 2, 0] fun a ha => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Generalization beyond `ℤ`: mapped list sum over `ℚ` with an out-of-list violation `f 9 = 50`. -/
example :
    let f : ℕ → ℚ := fun n => if n = 0 then -1 / 2 else if n = 1 then 1 else 50
    (1 < |f 9|) ∧ |(([0, 1, 0] : List ℕ).map f).sum| ≤ (([0, 1, 0] : List ℕ).length : ℚ) := by
  intro f
  refine ⟨by norm_num [f], List.abs_sum_map_le_length [0, 1, 0] fun a ha => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [f]

/-- Generalization beyond `ℤ`: mapped list sum over `ℝ` with out-of-list violation `f 5 = -10`. -/
example :
    let f : ℕ → ℝ := fun n => if n = 0 then -1 / 4 else if n = 1 then 3 / 4 else -10
    (1 < |f 5|) ∧ |(([0, 1, 1] : List ℕ).map f).sum| ≤ (([0, 1, 1] : List ℕ).length : ℝ) := by
  intro f
  refine ⟨by norm_num [f], List.abs_sum_map_le_length [0, 1, 1] fun a ha => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [f]

end CslibFrontierTests.Foundations.Algebra.BigOperators.MagnitudeBounds
