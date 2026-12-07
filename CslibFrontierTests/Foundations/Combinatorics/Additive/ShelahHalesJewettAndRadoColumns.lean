/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns
import Mathlib.Data.Finset.Insert
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Shelah's Hales–Jewett Theorem and Rado's Columns Condition

Zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) client
tests covering:
* computable evaluations of `shelahHJ`, `shelahVDW`, `deuberBound`, and `lastNonzeroBaseDigit`;
* Rado's columns condition and single-equation `iff` on Schur (`x + y = z`), 3-AP (`x + y = 2z`),
  rational-span (`2x - 2y + z = 0`), zero-coefficient (`0·x + y - z = 0`), vacuous `s = 0`, 4-AP,
  and non-partition-regular negative controls (`2x = 0`, `0·x + y + z = 0`, `x + y = 3z` with
  single-prime obstruction).
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns

open Cslib.Combinatorics.RamseyAdditive

/-! ### 1. Exact computational thresholds and base-`p` digits -/

example : shelahHJ 1 5 = 1 ∧ shelahHJ 2 4 = 4 ∧ shelahHJ 3 1 = 1 ∧ shelahHJ 2 1 = 1 := by decide
example : shelahVDW 1 5 = 1 ∧ shelahVDW 2 4 = 5 ∧ shelahVDW 3 1 = 3 := by decide
example : deuberBound 0 3 4 2 = 4 ∧ deuberBound 1 2 1 1 = 27 := by decide

example : lastNonzeroBaseDigit 3 18 = 2 ∧ lastNonzeroBaseDigit 5 75 = 3 ∧
    lastNonzeroBaseDigit 7 49 = 1 := by
  simp [lastNonzeroBaseDigit.eq_def]

/-! ### 2. Rado's columns condition, rational-span witness `!![2, -2, 1]`, & prime obstructions -/

/-- `2 x₀ - 2 x₁ + x₂ = 0` requires genuine `ℚ`-span (`1 ∈ ℚ · 2`, `1 ∉ 2ℤ`) and is PR. -/
example : IsNatPosPartitionRegular !![(2 : ℤ), -2, 1] := by
  have heq : !![(2 : ℤ), -2, 1] = Matrix.of fun _ j => ![(2 : ℤ), -2, 1] j := by decide
  rw [heq, rado_singleEquation_iff (by decide)]
  right
  exact ⟨{0, 1}, ⟨0, by simp, by decide⟩, by decide⟩

/-- `0 · x₀ + x₁ - x₂ = 0` with a zero coefficient is partition regular. -/
example : IsNatPosPartitionRegular !![(0 : ℤ), 1, -1] := by
  have heq : !![(0 : ℤ), 1, -1] = Matrix.of fun _ j => ![(0 : ℤ), 1, -1] j := by decide
  rw [heq, rado_singleEquation_iff (by decide)]
  right
  exact ⟨{1, 2}, ⟨1, by simp, by decide⟩, by decide⟩

/-- Vacuous `s = 0` system is partition regular for every `t ≥ 1`. -/
example {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin 0) (Fin t) ℤ) : IsNatPosPartitionRegular A := by
  rw [rado_partitionRegular_iff_columns ht]
  refine ⟨1, fun _ => Finset.univ, fun _ => ⟨⟨0, ht⟩, Finset.mem_univ _⟩,
    fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
    fun _ _ i => Fin.elim0 i, fun u hu => by
      have := u.isLt
      omega⟩

/-- Concrete Rado benchmark cases: `!![2]`, `!![0, 1, 1]`, Schur `!![1, 1, -1]`,
scaled Schur `!![2, 2, -2]`, 3-AP `!![1, 1, -2]`, `!![1, 1, -3]`, and 4-AP. -/
example :
    ¬ IsNatPosPartitionRegular !![(2 : ℤ)] ∧
    ¬ IsNatPosPartitionRegular !![(0 : ℤ), 1, 1] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), 1, -1] ∧
    IsNatPosPartitionRegular !![(2 : ℤ), 2, -2] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), 1, -2] ∧
    ¬ IsNatPosPartitionRegular !![(1 : ℤ), 1, -3] ∧
    IsNatPosPartitionRegular !![(1 : ℤ), -2, 1, 0; 0, 1, -2, 1] := by
  have eq_of_oneRow : ∀ {t : ℕ} (M : Matrix (Fin 1) (Fin t) ℤ),
      M = Matrix.of (fun (_ : Fin 1) (j : Fin t) => M 0 j) := fun M => by
    ext i j
    fin_cases i
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_of_oneRow !![(2 : ℤ)], rado_singleEquation_iff (by decide)]
    decide
  · rw [eq_of_oneRow !![(0 : ℤ), 1, 1], rado_singleEquation_iff (by decide)]
    decide
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -1], rado_singleEquation_iff (by decide)]
    right
    exact ⟨{0, 2}, ⟨0, by simp, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(2 : ℤ), 2, -2], rado_singleEquation_iff (by decide)]
    right
    exact ⟨{0, 2}, ⟨0, by simp, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -2], rado_singleEquation_iff (by decide)]
    right
    exact ⟨Finset.univ, ⟨0, Finset.mem_univ 0, by decide⟩, by decide⟩
  · rw [eq_of_oneRow !![(1 : ℤ), 1, -3], rado_singleEquation_iff (by decide)]
    decide
  · rw [rado_partitionRegular_iff_columns (by decide)]
    refine ⟨1, fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ 0⟩,
      fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
      fun _ _ i => by
        dsimp only
        fin_cases i
        · decide
        · decide,
      fun u hu => by
        have := u.isLt
        omega⟩

/-- Single-prime Rado obstruction for `x₀ + x₁ - 3 x₂ = 0`. -/
example : ∃ p : ℕ, p.Prime ∧ ∀ x : Fin 3 → ℕ, (∀ j : Fin 3, 1 ≤ x j) →
    (!![(1 : ℤ), 1, -3]).mulVec (fun j => (x j : ℤ)) = 0 →
    ∃ j₁ j₂ : Fin 3, lastNonzeroBaseDigit p (x j₁) ≠ lastNonzeroBaseDigit p (x j₂) := by
  apply exists_prime_radoColoring_no_mono_solution (by decide)
  have heq : !![(1 : ℤ), 1, -3] = Matrix.of fun _ j => ![(1 : ℤ), 1, -3] j := by decide
  rw [← rado_partitionRegular_iff_columns (by decide), heq, rado_singleEquation_iff (by decide)]
  decide

end CslibFrontierTests.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns
