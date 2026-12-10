/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.BinaryBranching
import CslibFrontier.Foundations.Data.Fin.MonotoneAdjacent
import CslibFrontier.Foundations.Data.RatQ
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for binary branchings

The Fibonacci tree on `ℕ`: the states `n ≤ 1` are leaves, and an inner state `n` branches to
`n - 1` (`false`) and `n - 2` (`true`).
-/

namespace CslibFrontierTests.BinaryBranching

open Cslib

/-- The Fibonacci tree. -/
def fib : BinaryBranching ℕ where
  IsLeaf n := n ≤ 1
  next n b := if b then n - 2 else n - 1

/-- The Fibonacci tree terminates: the state decreases at every inner node. -/
theorem fib_terminating : fib.Terminating :=
  .of_lt id fun n hn b => by cases b <;> simp [fib] at hn ⊢ <;> omega

-- `4 → 2 → 1`: the word `[true, false]` reaches the leaf `1`, so it is a leaf word.
example : fib.walk 4 [true, false] = 1 := rfl

example : fib.IsLeafWord 4 [true, false] := by simp [BinaryBranching.IsLeafWord, fib]

-- Continuing past the leaf `1` is not a leaf word, and `[true]` stops at the inner state `2`.
example : ¬ fib.IsLeafWord 4 [true, false, true] := by simp [BinaryBranching.IsLeafWord, fib]

example : ¬ fib.IsLeafWord 4 [true] := by simp [BinaryBranching.IsLeafWord, fib]

-- The following branch sequence `true, false, true, …` stops at the leaf `1` after two steps.
example : fib.walkSeq 10 4 (fun i => decide (i % 2 = 0)) = 1 :=
  BinaryBranching.walkSeq_eq_walk (w := [true, false]) (f := fun i => decide (i % 2 = 0))
    (by simp [BinaryBranching.IsLeafWord, fib]) (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
      all_goals rfl) (by simp)

/-- The state `4` has five leaves: `n ↦ Nat.fib (n + 1)` is additive at inner states and `1` at
the leaves, so `sum_leafWords_eq` counts them as `Nat.fib 5`. -/
example {W : Finset (List Bool)} (hW : ∀ w, w ∈ W ↔ fib.IsLeafWord 4 w) : W.card = 5 := by
  have hsum := BinaryBranching.sum_leafWords_eq fib_terminating (g := fun n => Nat.fib (n + 1))
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp [fib] at hn; omega⟩
      simp only [fib, Bool.false_eq_true, ↓reduceIte]
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, Nat.fib_add_two,
        add_comm]) 4 hW
  rw [Finset.sum_congr rfl fun w hw => (?_ : Nat.fib (fib.walk 4 w + 1) = 1)] at hsum
  · simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum.trans (by decide)
  · have hleaf : fib.walk 4 w ≤ 1 := ((hW w).mp hw).isLeaf_walk
    obtain h | h : fib.walk 4 w = 0 ∨ fib.walk 4 w = 1 := by omega
    all_goals rw [h]; rfl

end CslibFrontierTests.BinaryBranching

/-! ## Consolidated tests from `Data/Fin/MonotoneAdjacent.lean` -/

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

/-! ## Consolidated tests from `Data/RatQ.lean` -/

namespace CslibFrontierTests.Foundations.Data.RatQTests

open Cslib

-- Unreduced arithmetic preserves exact denominators while `mkRed` and `reduce` divide out `gcd`.
example :
    (RatQ.add ⟨1, 2, by decide⟩ ⟨1, 4, by decide⟩) = ⟨6, 8, by decide⟩ ∧
    (RatQ.mkRed (-6) 4 (by decide)) = ⟨-3, 2, by decide⟩ ∧
    (RatQ.mkRed 0 5 (by decide)) = ⟨0, 1, by decide⟩ ∧
    (RatQ.reduce ⟨6, 8, by decide⟩) = ⟨3, 4, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Decidable cross-multiplied relations and `invPos` / `divNat` evaluation.
example :
    RatQ.eqv (RatQ.add ⟨1, 2, by decide⟩ ⟨1, 3, by decide⟩) ⟨5, 6, by decide⟩ ∧
    RatQ.eqv (RatQ.mul ⟨3, 5, by decide⟩ (RatQ.invPos ⟨3, 5, by decide⟩ (by decide))) RatQ.one ∧
    RatQ.eqv (RatQ.divNat ⟨6, 5, by decide⟩ 3 (by decide)) ⟨2, 5, by decide⟩ ∧
    RatQ.le (RatQ.abs (RatQ.add ⟨-1, 2, by decide⟩ ⟨1, 3, by decide⟩))
      (RatQ.add (RatQ.abs ⟨-1, 2, by decide⟩) (RatQ.abs ⟨1, 3, by decide⟩)) ∧
    RatQ.lt (RatQ.ofNatDiv 2 3 (by decide)) (RatQ.ofNatDiv 3 4 (by decide)) := by
  decide

example :
    (RatQ.mkRed (-6) 4 (by decide)).toRat = (-3 : ℚ) / 2 ∧
    (RatQ.reduce ⟨6, 8, by decide⟩).toRat = (3 : ℚ) / 4 ∧
    (RatQ.mkRed (-6) 4 (by decide)).num.natAbs.Coprime (RatQ.mkRed (-6) 4 (by decide)).den :=
  ⟨by simp; norm_num, by rw [RatQ.toRat_reduce]; simp [RatQ.toRat]; norm_num,
    RatQ.mkRed_coprime (-6) 4 (by decide)⟩

example :
    RatQ.eqv (RatQ.finSum 3 (fun i => RatQ.ofNatDiv (i.val + 1) 6 (by decide))) RatQ.one ∧
    RatQ.eqv (RatQ.listSum (fun n : ℕ => RatQ.ofNatDiv n 6 (by decide)) [1, 2, 3]) RatQ.one := by
  decide

end CslibFrontierTests.Foundations.Data.RatQTests
