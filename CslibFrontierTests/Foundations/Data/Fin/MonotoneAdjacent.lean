module
-- upstream: local-only (tests)

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.Fin.MonotoneAdjacent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete tests for monotone `Fin`-indexed adjacency lemmas

Exercises `Fin.exists_ne_eq_iff_adjacent` and `Fin.exists_adjacent_ne_of_monotone_key` on
concrete finite sequences, including boundary sizes, non-linear partial orders (`Bool × Bool`),
repeated records before a collision, and a non-monotone counterexample.
-/

namespace CslibFrontierTests.Foundations.Data.Fin.MonotoneAdjacent

/-- On `![1, 2, 2, 5]`, interior duplicates detect their right/left neighbor while unique
endpoints have no equal index elsewhere. -/
example :
    let f : Fin 4 → ℕ := ![1, 2, 2, 5]
    (¬ ∃ j, j ≠ 0 ∧ f j = f 0) ∧
    (∃ j, j ≠ 1 ∧ f j = f 1) ∧
    (∃ j, j ≠ 2 ∧ f j = f 2) ∧
    (¬ ∃ j, j ≠ 3 ∧ f j = f 3) := by
  intro f
  have hmono : Monotone f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.exists_ne_eq_iff_adjacent f hmono 0]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact absurd (show 2 = 1 from h) (by decide)
  · exact (Fin.exists_ne_eq_iff_adjacent f hmono 1).mpr (Or.inr ⟨by decide, rfl⟩)
  · exact (Fin.exists_ne_eq_iff_adjacent f hmono 2).mpr (Or.inl ⟨by decide, rfl⟩)
  · rw [Fin.exists_ne_eq_iff_adjacent f hmono 3]
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

/-- A singleton sequence has no duplicate index. -/
example : ¬ ∃ j : Fin 1, j ≠ 0 ∧ (![7] : Fin 1 → ℕ) j = (![7] : Fin 1 → ℕ) 0 := by
  rw [Fin.exists_ne_eq_iff_adjacent (![7] : Fin 1 → ℕ)
    (fun a b _ => by fin_cases a; fin_cases b; decide) 0]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

/-- Monotonicity is necessary: `![1, 2, 1]` repeats `1` at `0` and `2` with no adjacent match. -/
example :
    let f : Fin 3 → ℕ := ![1, 2, 1]
    (∃ j, j ≠ 0 ∧ f j = f 0) ∧
      ¬ ((∃ _ : 0 < (0 : Fin 3).val,
            f ⟨(0 : Fin 3).val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (0 : Fin 3).isLt⟩ = f 0) ∨
          (∃ h : (0 : Fin 3).val + 1 < 3, f ⟨(0 : Fin 3).val + 1, h⟩ = f 0)) := by
  refine ⟨⟨2, by decide, rfl⟩, ?_⟩
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd (show 2 = 1 from h) (by decide)

/-- Both lemmas work over a non-linear partial order (`Bool × Bool` with product order). -/
example :
    let f : Fin 4 → Bool × Bool := ![(false, false), (false, true), (false, true), (true, true)]
    (∃ j, j ≠ 1 ∧ f j = f 1) ∧ (¬ ∃ j, j ≠ 3 ∧ f j = f 3) := by
  intro f
  have hmono : Monotone f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine ⟨(Fin.exists_ne_eq_iff_adjacent f hmono 1).mpr (Or.inr ⟨by decide, rfl⟩), ?_⟩
  rw [Fin.exists_ne_eq_iff_adjacent f hmono 3]
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

/-- When a key-block starts with identical records before a distinct record with the same key,
an adjacent pair of distinct colliding records is still guaranteed. -/
example :
    let records : Fin 4 → (Bool × Bool) × ℕ :=
      ![((false, false), 0), ((false, false), 0), ((false, false), 1), ((false, true), 0)]
    ∃ (p : ℕ) (hp : p + 1 < 4),
      records ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ records ⟨p + 1, hp⟩ ∧
      (records ⟨p, Nat.lt_of_succ_lt hp⟩).1 = (records ⟨p + 1, hp⟩).1 ∧
      (records ⟨p, Nat.lt_of_succ_lt hp⟩).1 = (records 0).1 :=
  Fin.exists_adjacent_ne_of_monotone_key
    ![((false, false), 0), ((false, false), 0), ((false, false), 1), ((false, true), 0)]
    Prod.fst
    (fun a b hab => by fin_cases a <;> fin_cases b <;> revert hab <;> decide)
    0 2 (by decide) rfl

/-- Symmetry check: reversed index order `j < i` also produces an adjacent colliding pair. -/
example :
    let records : Fin 4 → (Bool × Bool) × ℕ :=
      ![((false, false), 0), ((false, false), 0), ((false, false), 1), ((false, true), 0)]
    ∃ (p : ℕ) (hp : p + 1 < 4),
      records ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ records ⟨p + 1, hp⟩ ∧
      (records ⟨p, Nat.lt_of_succ_lt hp⟩).1 = (records ⟨p + 1, hp⟩).1 ∧
      (records ⟨p, Nat.lt_of_succ_lt hp⟩).1 = (records 2).1 :=
  Fin.exists_adjacent_ne_of_monotone_key
    ![((false, false), 0), ((false, false), 0), ((false, false), 1), ((false, true), 0)]
    Prod.fst
    (fun a b hab => by fin_cases a <;> fin_cases b <;> revert hab <;> decide)
    2 0 (by decide) rfl

end CslibFrontierTests.Foundations.Data.Fin.MonotoneAdjacent
