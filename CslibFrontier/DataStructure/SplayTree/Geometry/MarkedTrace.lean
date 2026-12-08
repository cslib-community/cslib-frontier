/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid

/-!
# Marked row traces and batch column-height updates

This module provides generic geometric trace structures for BST executions:

1. `colHeightBelow_add_visit`: adding a batch row at time `t` updates the
   column height below `t + 1` to `t` on touched columns and leaves untouched
   columns unchanged.
2. `MarkedRow`, `MarkedRow.history`, and `MarkedRow.height_before`: recorded
   per-step mark/charge sets and accumulated history invariant below `t`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow`: one recorded operation
  together with the marks eligible to pay for tied visits.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.history`: accumulated trace
  history from a list of marked rows.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.colHeightBelow_add_visit`:
  single-row column-height update identity.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.height_before`: future rows
  added at or after `t` do not alter column heights strictly below `t`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Column-height update on batch row insertion -/

/-- Recording one batch row at time `t` sets each visited column's height below
`t + 1` to `t` and preserves every other column's height. -/
theorem colHeightBelow_add_visit {n : ℕ} {past : History n} {t : ℕ}
    (hb : HistoryBelow past t) (marks : Finset (Fin n)) (x : Fin n) :
    colHeightBelow (addRow past marks t) x (t + 1 : ℕ) =
      if x ∈ marks then (t : ℤ) else colHeightBelow past x t := by
  split_ifs with hx
  · apply le_antisymm
    · unfold colHeightBelow
      rw [Finset.fold_max_le]
      exact ⟨Int.natCast_nonneg _, fun d hd => by
        change d ≤ t
        have := (mem_colRowsBelow.mp hd).2
        omega⟩
    · exact le_colHeightBelow_of_mem (mem_addRow.mpr (.inr ⟨hx, rfl⟩)) (by omega)
  · unfold colHeightBelow
    congr 1
    ext d
    simp only [mem_colRowsBelow, mem_addRow, hx, false_and, or_false]
    constructor
    · exact fun ⟨hp, _⟩ => ⟨hp, hb _ hp⟩
    · exact fun ⟨hp, _⟩ => ⟨hp, by omega⟩

/-! ### Certified marked-row traces -/

/-- A recorded operation together with the keys eligible to pay for a tied visit
on this row. -/
structure MarkedRow (n : ℕ) where
  /-- Key accessed on this row. -/
  request : Fin n
  /-- All columns touched on this row. -/
  marks : Finset (Fin n)
  /-- Subset of columns paying for tied non-representative visits. -/
  charged : Finset (Fin n)

namespace MarkedRow

variable {n : ℕ}

/-- Accumulated 2D grid history produced by a list of marked rows starting from
`past` at row `t`. -/
@[expose] def history (past : History n) (t : ℕ) (rows : List (MarkedRow n)) :
    History n :=
  historyFromTrace past t (rows.map marks)

private theorem mem_historyFromTrace_iff_of_lt (past : History n) (t : ℕ)
    (trace : List (Finset (Fin n))) {p : Point n} (hlt : p.2 < (t : ℤ)) :
    p ∈ historyFromTrace past t trace ↔ p ∈ past := by
  rw [mem_historyFromTrace]
  constructor
  · rintro (hp | ⟨_, _, _, hrow⟩)
    · exact hp
    · omega
  · exact .inl

/-- Future rows added at or after `t` do not affect column heights strictly below `t`. -/
theorem height_before (past : History n) (t : ℕ) (rows : List (MarkedRow n))
    (x : Fin n) :
    colHeightBelow (history past t rows) x t = colHeightBelow past x t := by
  unfold colHeightBelow
  congr 1
  ext d
  rw [mem_colRowsBelow, mem_colRowsBelow]
  constructor <;> rintro ⟨h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mp h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mpr h, hlt⟩

end MarkedRow

end Cslib.DataStructure.SplayTree.Geometry
