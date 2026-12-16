/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarRows
public import CslibFrontier.Computability.WordRAM.SelectedFieldColumns

/-!
# Scalar counter addresses from the raw payload of an admitted six-party entry

Admission (`NativeAdmission`) checks the descriptor of a six-party local map at party `v` and
leaves the numeric selector of every copy in a buffer. One fixed native program then computes,
for every copy, the address of the scalar counter that the exponent check increments. It is the
two-pass program `NativeScalarRows.scatterCode` with nine columns. The first pass scans the
columns into a scratch rectangle: the eight supply columns, in the order
`NativeAdmission.supplyOrder`, read the selected slices of the source payloads through the
descriptor's width table, an unused supply reads a width-zero field, and the ninth column reads
the padded target. The second pass reads each row of the rectangle as a dense key and looks up
its counter address in a read-only table. The descriptor and both tables are only read, so the
program writes nothing outside the rectangle and the address tape. This file supplies the nine
columns and shows that the scanned rows are the dense keys of the entries that `readEntries`
reads.

## Main definitions

* `NativeLocalEntries.Layout` locates the descriptor, the target, the lookup table and the two
  writable banks. `Layout.scatter` and `Layout.lookup` are its views for the two passes, and
  `Layout.Valid` collects the separation and word-size bounds.
* `NativeLocalEntries.code`, `NativeLocalEntries.initial` and `NativeLocalEntries.ticks` are the
  program, its start state and its instruction budget.

## Main results

* `NativeLocalEntries.exec_selected`: within `ticks` instructions the program writes the counter
  address of the entry `readEntries` reads for every copy, and leaves every address outside the
  rectangle and the address tape unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalEntries

open Cslib.WordRAM

/-- All sources and destinations for the local scalar tape. -/
structure Layout (v : Party) where
  /-- The same physical descriptor and numeric selector tape used by admission. -/
  admission : NativeAdmission.Layout v
  /-- The zero width literal for unused slots. -/
  zeroWidth : ℕ
  /-- The width literal for the padded target field. -/
  targetWidthCell : ℕ
  /-- The start of the padded target field. -/
  targetBits : ℕ
  /-- The writable rectangular coordinate buffer. -/
  rows : ℕ
  /-- The fixed scalar lookup table. -/
  table : ℕ
  /-- The writable local scalar-address tape. -/
  entries : ℕ
  /-- First address of the exponent counters. -/
  counters : ℕ

/-- The nine columns of the first pass. Column `j < 8` reads supply `NativeAdmission.supplyOrder j`
from its payload after the `u * s` selector bits, with widths from column `j` of the width table;
a supply not incident to `v` reads the zero width at stride zero. Column 8 reads the padded
target at its constant width. -/
def Layout.scatter {v : Party} (L : Layout v) (u s : ℕ) :
    SelectedFieldColumns.Layout 9 where
  selectors := L.admission.numbers
  rows := L.rows
  columns := fun col => Fin.addCases (m := 8) (n := 1)
    (fun j =>
      let e := NativeAdmission.supplyOrder j
      if h : supplySrc e = v ∨ supplyTgt e = v then
        ⟨L.admission.header ⟨e, h⟩ + u * s, L.admission.table + j.val, 8⟩
      else ⟨0, L.zeroWidth, 0⟩)
    (fun _ => ⟨L.targetBits, L.targetWidthCell, 0⟩) col

/-- The second pass reads the selectors and the rectangle and writes the address tape. -/
def Layout.lookup {v : Party} (L : Layout v) : NativeScalarRows.Layout :=
  ⟨L.admission.numbers, L.rows, L.entries, L.table, L.counters⟩

/-- Separation and word-size bounds: every input lies below the rectangle, the rectangle lies
below the address tape with nine cells to spare, and every address written fits a word.
`B` is the common bit budget of a coordinate and `outWidth` the width of the padded target. -/
structure Layout.Valid {v : Party} (L : Layout v) (w N u s B k : ℕ)
    (payload : Supply → ℕ) (outWidth : ℕ) : Prop where
  /-- Every source bit is outside both writable banks. -/
  source_before : ∀ e, L.admission.header e + u * s + payload e.val ≤ L.rows
  /-- The source width table is outside both writable banks. -/
  widths_before : L.admission.table + 8 * N ≤ L.rows
  /-- The literal zero width survives all output writes. -/
  zero_before : L.zeroWidth < L.rows
  /-- The literal target width survives all output writes. -/
  target_width_before : L.targetWidthCell < L.rows
  /-- The padded exterior bits are read-only. -/
  target_before : L.targetBits + u * outWidth ≤ L.rows
  /-- The previously admitted selector tape remains intact. -/
  numbers_before : L.admission.numbers + u ≤ L.rows
  /-- Write only within the coordinate buffer before the scalar-address tape. -/
  rows_before : L.rows + 9 + u * 9 ≤ L.entries
  /-- The scalar lookup table is read-only through both passes. -/
  table_before : L.table + NativeScalar.slots N B ≤ L.rows
  /-- Scalar-address writing and cursor increments fit. -/
  entries_fit : Fits w (L.entries + u)
  /-- Every possible counter address fits. -/
  counters_fit : Fits w (L.counters + k)
  /-- Every coordinate width fits the word size. -/
  width_fit : B ≤ w

/-- `NativeScalarRows.scatterCode 9` at its literal register count `9 * 21 + 26 = 215`, which the
register banks of callers are laid out against. -/
def code : Code .exact 215 := NativeScalarRows.scatterCode 9

/-- The start state: the column scans read `scatter` and the row pass reads `lookup` with the
selector scale 6 and the offset of party `v`. The registers depend only on the layout and the
lengths, not on memory. -/
@[expose] def initial {v : Party} (L : Layout v) (u s B : ℕ) (mem : ℕ → ℕ) : Data 215 :=
  NativeScalarRows.scatterInitial (L.scatter u s) L.lookup u (2 ^ B) 6
    (NativeScalar.partyOrder.symm v).val mem

/-- The instruction budget of both passes, including zero copies. -/
@[expose] def ticks (u B : ℕ) : ℕ := 9 * (u * (11 * B + 22) + 2) + (92 * u + 2)

variable {N u s k w : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ} {v : Party}

private theorem put_width_address (base : ℕ) (i : Fin N) (j : Fin 8) :
    base + j.val + i.val * 8 = base + 8 * i.val + j.val := by
  ac_rfl

private theorem source_image (L : Layout v) (S : NativeScalar.Shape width target)
    (payload : Supply → ℕ) (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (hPayload : payloadWidth width selector = payload)
    (bits : (e : Incident v) → BitString (payload e.val)) (mem : ℕ → ℕ)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.admission.header e + u * s + j.val) = (bits e j).toNat)
    (j : Fin 8) (h : supplySrc (NativeAdmission.supplyOrder j) = v ∨
      supplyTgt (NativeAdmission.supplyOrder j) = v) :
    let e : Incident v := ⟨NativeAdmission.supplyOrder j, h⟩
    ∃ A : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector (Fin.castAdd 1 j),
      ∀ i, (BitString.equivFin _ (A.fields i)).val =
        (BitString.equivFin _ (sliceAtWidth (fun l => width (selector l) e.val)
          (congrFun hPayload e.val) (bits e) i)).val := by
  intro e
  let sizes := fun l : Fin u => width (selector l) e.val
  have layout : (L.scatter u s).columns (Fin.castAdd 1 j) =
      ⟨L.admission.header e + u * s, L.admission.table + j.val, 8⟩ := by
    simp only [Layout.scatter, Fin.addCases_left, dite_eq_left h, e]
  refine ⟨⟨fun i => width i e.val, sliceAtWidth sizes (congrFun hPayload e.val) (bits e),
    fun i => S.source_fits (selector i) e.val, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    rw [layout, put_width_address]
    change L.admission.table + 8 * i.val + j.val < L.rows
    have hi := i.isLt
    have hj := j.isLt
    have ht := valid.widths_before
    omega
  · rw [layout, SelectedFieldScatter.offset_end]
    change L.admission.header e + u * s + payloadWidth width selector e.val ≤ L.rows
    rw [hPayload]
    exact valid.source_before e
  · intro i
    rw [layout, put_width_address]
    exact hWidths i j
  · intro i l
    have hTotal : (∑ i, sizes i) = payload e.val := congrFun hPayload e.val
    change mem _ = (sliceAtWidth sizes hTotal (bits e) i l).toNat
    have off := Packing.val_pack_apply (v := sizes) (key := id) (Set.injOn_id _) ⟨i, l⟩
    rw [Packing.pack_id_eq_finSigmaFinEquiv, finSigmaFinEquiv_apply] at off
    rw [layout, SelectedFieldScatter.offset_eq, sliceAtWidth_apply, Nat.add_assoc]
    exact (congrArg (fun n => mem (L.admission.header e + u * s + n)) off).trans
      (hBits e ⟨_, (Nat.add_lt_add_left l.isLt _).trans_le
        ((Packing.offset_add_le_sum sizes id i).trans_eq hTotal)⟩)

/-- Each column of the first pass reads, for every copy, the digit that `NativeScalar.digits`
assigns to that column of the entry the copy reads. A supply column not incident to `v` and the
target column have fields of one width. -/
private theorem column_image (L : Layout v) (S : NativeScalar.Shape width target)
    (payload : Supply → ℕ) (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (hPayload : payloadWidth width selector = payload)
    (bits : (e : Incident v) → BitString (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.admission.header e + u * s + j.val) = (bits e j).toNat)
    (hZero : mem L.zeroWidth = 0) (hWidth : mem L.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (col : Fin 9) :
    ∃ C : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector col,
      ∀ i, (BitString.equivFin _ (C.fields i)).val = (NativeScalar.digits S
        (readEntries width target v selector payload hPayload bits output i) col).val := by
  let labels := readEntries width target v selector payload hPayload bits output
  refine Fin.addCases (m := 8) (n := 1) (fun j => ?_) (fun col => ?_) col
  · by_cases h : supplySrc (NativeAdmission.supplyOrder j) = v ∨
      supplyTgt (NativeAdmission.supplyOrder j) = v
    · obtain ⟨C, hC⟩ := source_image L S payload valid selector hPayload bits mem
        hWidths hBits j h
      refine ⟨C, fun i => (hC i).trans ?_⟩
      have he : NativeAdmission.supplyOrder.symm (NativeAdmission.supplyOrder j) = j :=
        NativeAdmission.supplyOrder.symm_apply_apply j
      exact (NativeScalar.sourceDigit S (labels i) ⟨_, h⟩).symm.trans
        (congrArg (fun c => (NativeScalar.digits S (labels i) (Fin.castAdd 1 c)).val) he)
    · have hCol : (L.scatter u s).columns (Fin.castAdd 1 j) = ⟨0, L.zeroWidth, 0⟩ := by
        simp only [Layout.scatter, Fin.addCases_left, dite_eq_right h]
      refine ⟨.ofConstant hCol (fun _ q => q.elim0) (Nat.zero_le _) valid.zero_before
        (by simp) hZero (fun _ q => q.elim0), fun i => ?_⟩
      rw [NativeScalar.unusedDigit S (labels i) j h]
      exact Nat.lt_one_iff.mp (BitString.equivFin 0 _).isLt
  · obtain rfl : col = 0 := Fin.eq_zero col
    have hCol : (L.scatter u s).columns (Fin.natAdd 8 (0 : Fin 1)) =
        ⟨L.targetBits, L.targetWidthCell, 0⟩ := by
      simp only [Layout.scatter, Fin.addCases_right]
    exact ⟨.ofConstant hCol output (S.target_fits v) valid.target_width_before
      valid.target_before hWidth hTarget, fun i => (NativeScalar.targetDigit S (labels i)).symm⟩

/-- Read the bit payloads of an admitted local entry and write the scalar counter address of
every copy to the address tape, in copy order. Only the coordinate rectangle and the address tape
are written. -/
theorem exec_selected (L : Layout v) (S : NativeScalar.Shape width target)
    (number : EntryIndex width target → Fin k) (payload : Supply → ℕ)
    (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (hPayload : payloadWidth width selector = payload)
    (bits : (e : Incident v) → BitString (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hNumbers : ∀ i : Fin u, mem (L.admission.numbers + i.val) = (selector i).val)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.admission.header e + u * s + j.val) = (bits e j).toNat)
    (hZero : mem L.zeroWidth = 0) (hWidth : mem L.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ slot : Fin (NativeScalar.slots N S.bits),
      mem (L.table + slot.val) = NativeScalar.tableWord S number slot) :
    let labels := readEntries width target v selector payload hPayload bits output
    ∃ y, ExecWithin w code (initial L u s S.bits mem) y (ticks u S.bits) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (number (labels i)).val) ∧
      ∀ a, (a < L.rows ∨ L.rows + u * 9 ≤ a) →
        (a < L.entries ∨ L.entries + u ≤ a) → y.mem a = mem a := by
  intro labels
  have hImg := column_image L S payload valid selector hPayload bits output mem hWidths hBits
    hZero hWidth hTarget
  have hLarge := valid.rows_before
  have hFit : Fits w (L.rows + 9 + u * 9) :=
    valid.entries_fit.of_le (hLarge.trans (Nat.le_add_right ..))
  exact NativeScalarRows.exec_scatter (L.scatter u s) L.lookup rfl rfl 6
    (NativeScalar.partyOrder.symm v).val selector
    (fun i => finProdFinEquiv ((labels i).selector, NativeScalar.partyOrder.symm (labels i).party))
    (fun i => NativeScalar.digits S (labels i)) (fun i => number (labels i)) mem
    (fun col => Classical.choose (hImg col)) (fun i col => Classical.choose_spec (hImg col) i)
    (fun _ => Nat.add_comm ..) valid.width_fit (valid.entries_fit.of_le (by omega)) hFit
    valid.numbers_before valid.table_before (by omega : L.rows + u * 9 ≤ L.entries)
    valid.entries_fit valid.counters_fit hNumbers
    (fun i => (hTable _).trans (NativeScalar.tableWord_key S number (labels i)))

end Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalEntries
end
