/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.Matrix.DenseTable)

import CslibFrontier.Foundations.Data.Matrix.DenseTable

set_option linter.privateModule false

/-!
# Strict-module client tests for `Cslib.DenseTable`

Exercises the public API of `Cslib.DenseTable` under ordinary `import` (without `import all`):
1. Concrete `2 × 3`, `0 × 3`, and `2 × 0` tables, well-formedness decidability (positive and
   negative witnesses), and out-of-bounds zero-defaulting `entry` lookups.
2. Functorial `map`, `tabulate`, and `ofMatrix` / `toMatrix` round-trip identities.
3. Standard-axiom guards (`#print axioms`).
-/

namespace CslibFrontierTests.Foundations.Data.Matrix.DenseTableTests

open Cslib

private def sample2x3 : DenseTable ℤ :=
  ⟨2, 3, [[1, -2, 3], [4, 0, -6]]⟩

private def emptyRows0x3 : DenseTable ℤ :=
  ⟨0, 3, []⟩

private def emptyCols2x0 : DenseTable ℤ :=
  ⟨2, 0, [[], []]⟩

-- Concrete 2×3 table: well-formedness, in-bounds and out-of-bounds lookups, tabulate, and map.
example :
    sample2x3.WellFormed ∧
    sample2x3.entry 0 0 = 1 ∧
    sample2x3.entry 0 1 = -2 ∧
    sample2x3.entry 1 2 = -6 ∧
    sample2x3.entry 2 0 = 0 ∧
    sample2x3.entry 0 3 = 0 ∧
    sample2x3.entry 5 7 = 0 := by
  decide

example :
    DenseTable.tabulate 2 3 sample2x3.entry = sample2x3 ∧
    sample2x3.map (2 * ·) = ⟨2, 3, [[2, -4, 6], [8, 0, -12]]⟩ :=
  ⟨rfl, rfl⟩

-- Boundary shapes `0 × n` and `m × 0`: well-formedness, tabulation, out-of-bounds zero, and
-- round-trip through `toMatrix` / `ofMatrix`.
example :
    emptyRows0x3.WellFormed ∧
    emptyCols2x0.WellFormed ∧
    emptyRows0x3.entry 0 0 = 0 ∧
    emptyCols2x0.entry 0 0 = 0 ∧
    emptyCols2x0.entry 1 0 = 0 := by
  decide

example :
    DenseTable.tabulate 0 3 (fun i j => ((i + j : ℕ) : ℤ)) = emptyRows0x3 ∧
    DenseTable.tabulate 2 0 (fun i j => ((i + j : ℕ) : ℤ)) = emptyCols2x0 ∧
    DenseTable.ofMatrix emptyRows0x3.toMatrix = emptyRows0x3 ∧
    DenseTable.ofMatrix emptyCols2x0.toMatrix = emptyCols2x0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Negative `WellFormed` witnesses: wrong row count and ragged inner row.
example :
    ¬ (⟨2, 3, [[(1 : ℤ), 2, 3]]⟩ : DenseTable ℤ).WellFormed ∧
    ¬ (⟨2, 3, [[(1 : ℤ), 2, 3], [4, 5]]⟩ : DenseTable ℤ).WellFormed := by
  decide

-- Round-trip and map commutation on `2 × 3`, `0 × 3`, and `2 × 0` tables.
example :
    DenseTable.ofMatrix sample2x3.toMatrix = sample2x3 ∧
    (sample2x3.map (2 * ·)).WellFormed ∧
    (sample2x3.map (2 * ·)).toMatrix = sample2x3.toMatrix.map (2 * ·) ∧
    DenseTable.ofMatrix emptyRows0x3.toMatrix = emptyRows0x3 ∧
    DenseTable.ofMatrix emptyCols2x0.toMatrix = emptyCols2x0 := by
  have h23 : sample2x3.WellFormed := by decide
  have h03 : emptyRows0x3.WellFormed := by decide
  have h20 : emptyCols2x0.WellFormed := by decide
  exact ⟨DenseTable.ofMatrix_toMatrix h23, h23.map _,
    DenseTable.toMatrix_map (2 * ·) (by decide) sample2x3,
    DenseTable.ofMatrix_toMatrix h03, DenseTable.ofMatrix_toMatrix h20⟩

-- Parametric `ofMatrix` / `toMatrix` / `tabulate` / `eq_of_wellFormed_of_entry_eq` API checks.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (DenseTable.ofMatrix A).numRows = m ∧
    (DenseTable.ofMatrix A).numCols = n ∧
    (DenseTable.ofMatrix A).WellFormed ∧
    (DenseTable.ofMatrix A).toMatrix = A ∧
    ((DenseTable.ofMatrix A).map (3 * ·)).toMatrix = A.map (3 * ·) :=
  ⟨DenseTable.numRows_ofMatrix A, DenseTable.numCols_ofMatrix A,
    DenseTable.wellFormed_ofMatrix A, DenseTable.toMatrix_ofMatrix A,
    (DenseTable.toMatrix_map (3 * ·) (by decide) _).trans
      (congrArg (·.map (3 * ·)) (DenseTable.toMatrix_ofMatrix A))⟩

example {m n : ℕ} (g : ℕ → ℕ → ℤ) :
    (DenseTable.tabulate m n g).WellFormed ∧
    (DenseTable.tabulate m n g).toMatrix = Matrix.of fun i j => g i.val j.val :=
  ⟨DenseTable.wellFormed_tabulate m n g, DenseTable.toMatrix_tabulate m n g⟩

example {A B : DenseTable ℤ} (hA : A.WellFormed) (hB : B.WellFormed)
    (hr : A.numRows = B.numRows) (hc : A.numCols = B.numCols)
    (h : ∀ i < A.numRows, ∀ j < A.numCols, A.entry i j = B.entry i j) :
    A = B :=
  DenseTable.eq_of_wellFormed_of_entry_eq hA hB hr hc h

/--
info: 'Cslib.DenseTable.eq_of_wellFormed_of_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DenseTable.eq_of_wellFormed_of_entry_eq

/--
info: 'Cslib.DenseTable.ofMatrix_toMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DenseTable.ofMatrix_toMatrix

/--
info: 'Cslib.DenseTable.toMatrix_ofMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DenseTable.toMatrix_ofMatrix

/--
info: 'Cslib.DenseTable.toMatrix_tabulate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DenseTable.toMatrix_tabulate

/--
info: 'Cslib.DenseTable.toMatrix_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DenseTable.toMatrix_map

end CslibFrontierTests.Foundations.Data.Matrix.DenseTableTests
