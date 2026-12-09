/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic

/-!
# Dense row-major matrix tables

A finite, explicitly dimensioned row-major table `Cslib.DenseTable α` storing its declared row
count `numRows`, declared column count `numCols`, and row list `rows : List (List α)`, together
with its rectangular shape invariant, computable operations, and round-trip bridges to
`Matrix (Fin m) (Fin n) α`.

## Main definitions

* `Cslib.DenseTable`: row-major table record `(numRows, numCols, rows)`.
* `Cslib.DenseTable.WellFormed`: rectangularity predicate requiring `rows.length = numRows` and
  every row to have length `numCols`, with computable `Decidable` instance
  `Cslib.DenseTable.instDecidableWellFormed`.
* `Cslib.DenseTable.map`: entrywise functorial map preserving declared dimensions.
* `Cslib.DenseTable.tabulate`: construct an `m × n` table from an index function `ℕ → ℕ → α`.
* `Cslib.DenseTable.ofMatrix`: encode a `Matrix (Fin m) (Fin n) α` as a `DenseTable α`.
* `Cslib.DenseTable.entry`: total `(i, j)` lookup defaulting to `0` out of bounds.
* `Cslib.DenseTable.toMatrix`: interpret a table as a `Matrix (Fin T.numRows) (Fin T.numCols) α`.

## Main results

* `Cslib.DenseTable.eq_of_wellFormed_of_entry_eq`: two well-formed tables with the same declared
  dimensions and in-bounds entries are equal.
* `Cslib.DenseTable.toMatrix_ofMatrix` and `Cslib.DenseTable.ofMatrix_toMatrix`: round-trip
  correspondence between matrices and well-formed tables.
* `Cslib.DenseTable.toMatrix_tabulate` and `Cslib.DenseTable.toMatrix_map`: compatibility of
  `toMatrix` with `tabulate` and zero-preserving `map`.
-/

public section

namespace Cslib

/-- A finite, explicitly dimensioned row-major table storing `numRows`, `numCols`, and a list of
rows `rows`. -/
@[ext]
structure DenseTable (α : Type*) where
  /-- Declared number of rows. -/
  numRows : ℕ
  /-- Declared number of columns. -/
  numCols : ℕ
  /-- Row-major list of rows. -/
  rows : List (List α)
  deriving Repr, DecidableEq

namespace DenseTable

section Basic

variable {α β : Type*}

/-- A `DenseTable` is well-formed when `rows` has length `numRows` and every row has length
`numCols`. -/
@[expose] def WellFormed (T : DenseTable α) : Prop :=
  T.rows.length = T.numRows ∧ ∀ r ∈ T.rows, r.length = T.numCols

/-- Computable decision procedure for `DenseTable.WellFormed`. -/
instance instDecidableWellFormed (T : DenseTable α) : Decidable T.WellFormed :=
  inferInstanceAs (Decidable (T.rows.length = T.numRows ∧ ∀ r ∈ T.rows, r.length = T.numCols))

/-- Apply `f` entrywise to every stored element of `T`, leaving `numRows` and `numCols`
unchanged. -/
@[expose] def map (f : α → β) (T : DenseTable α) : DenseTable β :=
  ⟨T.numRows, T.numCols, T.rows.map (List.map f)⟩

/-- Entrywise mapping preserves well-formedness. -/
theorem WellFormed.map {T : DenseTable α} (hT : T.WellFormed) (f : α → β) :
    (T.map f).WellFormed := by
  refine ⟨by simpa [DenseTable.map] using hT.1, fun r hr => ?_⟩
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  simpa [DenseTable.map] using hT.2 r' hr'

/-- Construct an `m × n` table whose `(i, j)` entry is `g i j`. -/
@[expose] def tabulate (m n : ℕ) (g : ℕ → ℕ → α) : DenseTable α :=
  ⟨m, n, (List.range m).map fun i => (List.range n).map fun j => g i j⟩

/-- Every tabulated table is well-formed. -/
theorem wellFormed_tabulate (m n : ℕ) (g : ℕ → ℕ → α) : (tabulate m n g).WellFormed := by
  refine ⟨by simp [tabulate], fun r hr => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simp [tabulate]

/-- Encode an `m × n` matrix as a well-formed `DenseTable`. -/
@[expose] def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) : DenseTable α :=
  ⟨m, n, List.ofFn fun i => List.ofFn fun j => A i j⟩

/-- The declared row count of `ofMatrix A` is `m`. -/
@[simp] theorem numRows_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) :
    (ofMatrix A).numRows = m :=
  rfl

/-- The declared column count of `ofMatrix A` is `n`. -/
@[simp] theorem numCols_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) :
    (ofMatrix A).numCols = n :=
  rfl

/-- Every table constructed via `ofMatrix` is well-formed. -/
theorem wellFormed_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) :
    (ofMatrix A).WellFormed := by
  refine ⟨by simp [ofMatrix], fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  simp [ofMatrix]

end Basic

section Zero

variable {α β : Type*} [Zero α]

/-- Total `(i, j)`-th entry lookup on `T.rows`, returning `0` when out of bounds. -/
@[expose] def entry (T : DenseTable α) (i j : ℕ) : α :=
  (T.rows.getD i []).getD j 0

/-- Interpret `T` as a `T.numRows × T.numCols` matrix via `entry`. -/
@[expose] def toMatrix (T : DenseTable α) : Matrix (Fin T.numRows) (Fin T.numCols) α :=
  Matrix.of fun i j => T.entry i.val j.val

/-- Evaluating `T.toMatrix` at `(i, j)` yields `T.entry i.val j.val`. -/
@[simp] theorem toMatrix_apply (T : DenseTable α) (i : Fin T.numRows) (j : Fin T.numCols) :
    T.toMatrix i j = T.entry i.val j.val :=
  rfl

/-- In-bounds entry lookup in `tabulate m n g` recovers `g i j`. -/
@[simp] theorem entry_tabulate_of_lt {m n : ℕ} (g : ℕ → ℕ → α) {i j : ℕ}
    (hi : i < m) (hj : j < n) :
    (tabulate m n g).entry i j = g i j := by
  simp [entry, tabulate, hi, hj]

/-- Matrix interpretation of `tabulate m n g`. -/
@[simp] theorem toMatrix_tabulate (m n : ℕ) (g : ℕ → ℕ → α) :
    (tabulate m n g).toMatrix = Matrix.of fun i j => g i.val j.val := by
  ext i j
  exact entry_tabulate_of_lt g i.isLt j.isLt

/-- In-bounds entry lookup in `ofMatrix A` recovers `A ⟨i, hi⟩ ⟨j, hj⟩`. -/
@[simp] theorem entry_ofMatrix_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) {i j : ℕ}
    (hi : i < m) (hj : j < n) :
    (ofMatrix A).entry i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [entry, ofMatrix, hi, hj]

/-- Round-tripping a matrix through `ofMatrix` and `toMatrix` is the identity. -/
@[simp] theorem toMatrix_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) :
    (ofMatrix A).toMatrix = A := by
  ext i j
  exact entry_ofMatrix_of_lt A i.isLt j.isLt

/-- Two well-formed tables with equal declared dimensions and identical in-bounds entries are
equal. -/
theorem eq_of_wellFormed_of_entry_eq {A B : DenseTable α}
    (hA : A.WellFormed) (hB : B.WellFormed)
    (hr : A.numRows = B.numRows) (hc : A.numCols = B.numCols)
    (h : ∀ i < A.numRows, ∀ j < A.numCols, A.entry i j = B.entry i j) :
    A = B := by
  apply DenseTable.ext hr hc
  refine List.ext_getElem (hA.1.trans (hr.trans hB.1.symm)) fun i hiA hiB => ?_
  have hAi : A.rows[i].length = A.numCols := hA.2 _ (List.getElem_mem hiA)
  have hBi : B.rows[i].length = B.numCols := hB.2 _ (List.getElem_mem hiB)
  refine List.ext_getElem (hAi.trans (hc.trans hBi.symm)) fun j hjA hjB => ?_
  have hij := h i (hA.1 ▸ hiA) j (hAi ▸ hjA)
  simpa [entry, hiA, hiB, hjA, hjB] using hij

/-- Round-tripping a well-formed table through `toMatrix` and `ofMatrix` recovers the table. -/
theorem ofMatrix_toMatrix {T : DenseTable α} (hT : T.WellFormed) :
    ofMatrix T.toMatrix = T :=
  eq_of_wellFormed_of_entry_eq (wellFormed_ofMatrix T.toMatrix) hT rfl rfl fun _ hi _ hj =>
    entry_ofMatrix_of_lt T.toMatrix hi hj

/-- Entry lookup commutes with `map f` whenever `f 0 = 0`. -/
@[simp] theorem entry_map [Zero β] (f : α → β) (hf : f 0 = 0) (T : DenseTable α) (i j : ℕ) :
    (T.map f).entry i j = f (T.entry i j) := by
  simp only [entry, map, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T.rows[i]? with
  | none => simp [hf]
  | some r =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases r[j]? <;> simp [hf]

/-- Matrix interpretation commutes with `map f` whenever `f 0 = 0`. -/
@[simp] theorem toMatrix_map [Zero β] (f : α → β) (hf : f 0 = 0) (T : DenseTable α) :
    (T.map f).toMatrix = T.toMatrix.map f := by
  ext i j
  exact entry_map f hf T i.val j.val

end Zero

end DenseTable

end Cslib
