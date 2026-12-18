/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Init

/-!
# One private compressor motif from exterior and hidden field slices

Each local field selects an ordered slice of the public exterior word or the
single private word of hidden fields. Two references to the same hidden field
always select the same guessed bits. The list representation reads
the same bits by dropping the prefix and taking exactly the declared field length.
`readCut_rawCut` verifies this expansion including the trailing zero padding.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- A contiguous ordered slice with its declared length verified. -/
structure Slice (extent size : ℕ) where
  /-- The field's local offset in the appropriate bit tape. -/
  start : ℕ
  /-- The complete field is within the selected tape. -/
  endpoint : start + size ≤ extent

/-- Read a slice in literal order. -/
@[expose] def Slice.read {extent size : ℕ} (S : Slice extent size)
    (tape : BitString extent) : BitString size :=
  fun i => tape ⟨S.start + i.val, by have := S.endpoint; have := i.isLt; omega⟩

/-- A field is addressed in one of the two actual bit tapes. -/
inductive FieldRef (outside hidden size : ℕ) where
  /-- A field supplied by the public history and final arguments. -/
  | exterior (slice : Slice outside size)
  /-- A field shared via the private hidden-bit identifiers. -/
  | internal (slice : Slice hidden size)

/-- Read literal bits with no independent guess at a referenced use. -/
@[expose] def FieldRef.read {outside hidden size : ℕ} (exterior : BitString outside)
    (guess : BitString hidden) : FieldRef outside hidden size → BitString size
  | .exterior f => f.read exterior
  | .internal f => f.read guess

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

/-- The runtime field record paired with the two unchanged literal tapes. -/
abbrev CutInput := RawCut × (List Bool × List Bool)

/-- Expand the actual padded field, preserving the order in the selected bit word. -/
@[expose] def readCut (a : CutInput) : List Bool :=
  let ⟨cut, exterior, guess⟩ := a
  let tape := if cut.hidden then guess else exterior
  ((tape.drop cut.start).take cut.length) ++ List.replicate cut.padding false

private theorem list_read_slice {extent n : ℕ} (s : Slice extent n) (tape : BitString extent) :
    ((List.ofFn tape).drop s.start).take n = List.ofFn (s.read tape) := by
  have hlen : ((List.ofFn tape).drop s.start).length ≥ n := by
    have := s.endpoint
    simp only [List.length_drop, List.length_ofFn]
    omega
  apply List.ext_getElem
  · simp only [List.length_take, Nat.min_eq_left hlen, List.length_ofFn]
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Slice.read]

/-- Compile a verified field reference to its compact binary record. -/
@[expose] def FieldRef.rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (padding : ℕ) : RawCut :=
  match f with
  | .exterior s => ⟨false, s.start, size, padding⟩
  | .internal s => ⟨true, s.start, size, padding⟩

/-- The physical cut reads the exact original field, then writes only the requested padding. -/
theorem readCut_rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (exterior : BitString outside) (guess : BitString hidden) (padding : ℕ) :
    readCut (f.rawCut padding, (List.ofFn exterior, List.ofFn guess)) =
      List.ofFn (FieldRef.read exterior guess f) ++ List.replicate padding false := by
  cases f with
  | exterior s => exact congrArg (· ++ List.replicate padding false) (list_read_slice s exterior)
  | internal s => exact congrArg (· ++ List.replicate padding false) (list_read_slice s guess)

-- The hidden slice ends at the tape boundary. The empty slice emits only padding.
private example :
    let last : FieldRef 2 2 1 := .internal ⟨1, by decide⟩
    let empty : FieldRef 2 2 0 := .exterior ⟨2, by decide⟩
    let tapes := ([true, false], [false, true])
    readCut (last.rawCut 1, tapes) = [true, false] ∧
      readCut (empty.rawCut 2, tapes) = [false, false] := by
  decide

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
