/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Padded fields from two bit tapes

A field reference selects an in-range slice of the exterior tape or the hidden tape.
`readCut_rawCut` proves that the list reader returns exactly those bits followed by
the requested number of zeros. For raw records beyond the tape, `List.take` truncates
the field before the reader adds the explicit padding.
-/

public section

namespace Cslib.BitString.TapeField

/-- A contiguous ordered slice with its declared length verified. -/
structure Slice (extent size : ℕ) where
  /-- The field's local offset in the appropriate bit tape. -/
  start : ℕ
  /-- The complete field is within the selected tape. -/
  endpoint : start + size ≤ extent

/-- A field is addressed in one of the two actual bit tapes. -/
inductive FieldRef (outside hidden size : ℕ) where
  /-- A field supplied by the public history and final arguments. -/
  | exterior (slice : Slice outside size)
  /-- A field shared via the private hidden-bit identifiers. -/
  | internal (slice : Slice hidden size)

/-- Read literal bits with no independent guess at a referenced use. -/
@[expose] def FieldRef.read {outside hidden size : ℕ} (exterior : BitString outside)
    (guess : BitString hidden) : FieldRef outside hidden size → BitString size
  | .exterior f => sliceBits exterior f.start size
  | .internal f => sliceBits guess f.start size

/-- The serialized metadata for one padded physical field. -/
structure RawCut where
  /-- Select the private guess tape, or the exterior tape when false. -/
  hidden : Bool
  /-- Number of preceding bits on the selected tape. -/
  start : ℕ
  /-- Number of literal bits to read. -/
  length : ℕ
  /-- Number of zero bits after the literal bits. -/
  padding : ℕ

/-- Read the field from the selected tape, then append the recorded padding. -/
@[expose] def readCut (cut : RawCut) (exterior guess : List Bool) : List Bool :=
  let tape := if cut.hidden then guess else exterior
  ((tape.drop cut.start).take cut.length) ++ List.replicate cut.padding false

/-- Compile a verified field reference to its compact binary record. -/
@[expose] def FieldRef.rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (padding : ℕ) : RawCut :=
  match f with
  | .exterior s => ⟨false, s.start, size, padding⟩
  | .internal s => ⟨true, s.start, size, padding⟩

/-- The physical cut reads the exact original field, then writes only the requested padding. -/
theorem readCut_rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (exterior : BitString outside) (guess : BitString hidden) (padding : ℕ) :
    readCut (f.rawCut padding) (List.ofFn exterior) (List.ofFn guess) =
      List.ofFn (FieldRef.read exterior guess f) ++ List.replicate padding false := by
  cases f with
  | exterior s =>
    simp [FieldRef.rawCut, readCut, FieldRef.read, ofFn_sliceBits_of_le exterior s.endpoint]
  | internal s =>
    simp [FieldRef.rawCut, readCut, FieldRef.read, ofFn_sliceBits_of_le guess s.endpoint]

-- The hidden slice ends at the tape boundary. The empty slice emits only padding.
private example :
    let last : FieldRef 2 2 1 := .internal ⟨1, by decide⟩
    let empty : FieldRef 2 2 0 := .exterior ⟨2, by decide⟩
    readCut (last.rawCut 1) [true, false] [false, true] = [true, false] ∧
      readCut (empty.rawCut 2) [true, false] [false, true] = [false, false] := by
  decide

end Cslib.BitString.TapeField

end
