/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.BigOperators.UnionLe
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Finset.sum_union_le_of_nonneg` and `Finset.sum_biUnion_le_of_nonneg`

Concrete checks on overlapping, disjoint, and empty unions over `ℕ` and `ℤ`.
-/

namespace CslibFrontierTests.Foundations.Algebra.BigOperators.UnionLe

/-- Binary union bound on overlapping sets `{0, 1}` and `{1, 2}` over `ℕ`. -/
example :
    ∑ x ∈ ({0, 1} : Finset ℕ) ∪ {1, 2}, (x + 1) ≤
      (∑ x ∈ ({0, 1} : Finset ℕ), (x + 1)) + ∑ x ∈ ({1, 2} : Finset ℕ), (x + 1) :=
  Finset.sum_union_le_of_nonneg (s := {0, 1}) (t := {1, 2}) fun _ => Nat.zero_le _

/-- On `{0, 1}` and `{1, 2}`, the union sum is strictly smaller (`6 < 8`). -/
example :
    ∑ x ∈ ({0, 1} : Finset ℕ) ∪ {1, 2}, (x + 1) = 6 ∧
      (∑ x ∈ ({0, 1} : Finset ℕ), (x + 1)) + ∑ x ∈ ({1, 2} : Finset ℕ), (x + 1) = 8 := by
  decide

/-- Indexed union bound on overlapping sets `![{0, 1}, {1, 2}, {0, 2}]` over `ℤ`. -/
example :
    let t : Fin 3 → Finset ℤ := ![{0, 1}, {1, 2}, {0, 2}]
    let f : ℤ → ℤ := fun n => n * n + 1
    ∑ x ∈ Finset.univ.biUnion t, f x ≤ ∑ i : Fin 3, ∑ x ∈ t i, f x := by
  intro t f
  exact Finset.sum_biUnion_le_of_nonneg Finset.univ t fun n =>
    add_nonneg (mul_self_nonneg n) zero_le_one

/-- Indexed union bound on the empty index set and on a singleton empty-set family. -/
example :
    (∑ x ∈ (∅ : Finset ℕ).biUnion (fun i => {i, i + 1}), (x + 1) ≤
      ∑ i ∈ (∅ : Finset ℕ), ∑ x ∈ ({i, i + 1} : Finset ℕ), (x + 1)) ∧
    (∑ x ∈ ({0} : Finset ℕ).biUnion (fun _ => (∅ : Finset ℕ)), (x + 1) ≤
      ∑ _i ∈ ({0} : Finset ℕ), ∑ x ∈ (∅ : Finset ℕ), (x + 1)) :=
  ⟨Finset.sum_biUnion_le_of_nonneg ∅ (fun i => {i, i + 1}) fun _ => Nat.zero_le _,
   Finset.sum_biUnion_le_of_nonneg {0} (fun _ => (∅ : Finset ℕ)) fun _ => Nat.zero_le _⟩

end CslibFrontierTests.Foundations.Algebra.BigOperators.UnionLe
