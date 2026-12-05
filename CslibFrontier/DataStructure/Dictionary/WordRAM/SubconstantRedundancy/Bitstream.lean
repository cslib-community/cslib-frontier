/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
import CslibFrontier.Tactic.Realize

/-!
# Arbitrary-Bit-Offset Bitstream Access on the Word RAM

This module builds arbitrary-bit-offset bitstream reads and writes (`readBitsAt`, `writeBitsAt`)
over `BitPackedArray.readBitSlice` and `BitPackedArray.writeBitSlice`, together with parameter-free
(`¬ReadsWidth`) `Memory.Prog` primitives (`readBitsAtGenProg`, `writeBitsAtGenProg`), their
`Memory.FramedTriple` specifications, and `Realizes .exact` certificates toward `#5349`
([LiLiangYuZhou2024], Sections 3.4 and 5.2, intermediate step). The bitstream-level `Memory.Prog`
wrappers and pure bit-interval frame lemmas are original formalization infrastructure over
`BitPackedArray`.

## Main definitions

* `readBitsAt`, `writeBitsAt`: pure `k`-bit read and write at global bit offset `bitPos` inside a
  `packedWords totalBits 1 w`-word bitstream.
* `BitAccess`, `BitAccessPre`, `readBitsAtGenProg`, `writeBitsAtGenProg`: register record, safety
  domain, and parameter-free `Memory.Prog` bitstream operations.

## Main results

* `readBitsAt_writeBitsAt_of_disjoint`, `writeBitsAt_outside`: pure bitstream
  disjoint-preservation and frame laws.
* `readBitsAtGenProg_framedTriple`, `writeBitsAtGenProg_framedTriple`: `Memory.FramedTriple`
  specifications of `readBitsAtGenProg` and `writeBitsAtGenProg`.
* `realizes_readBitsAtGen`, `realizes_writeBitsAtGen`: uniform parameter-free `Realizes .exact`
  certificates with zero residual local work.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

private theorem div_add_one_lt_packedWords_one {totalBits w bitPos : ℕ} (hw : 0 < w)
    (hpos : bitPos < totalBits) :
    bitPos / w + 1 < packedWords totalBits 1 w := by
  have h := wordOffset_add_one_lt_packedWords (k := 1) hw hpos
  rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at h

/-- Read a `k`-bit field at global bit offset `bitPos` of the bitstream at `base`. -/
@[expose] def readBitsAt (base bitPos k w : ℕ) (mem : ℕ → ℕ) : ℕ :=
  readBitSlice base (bitPos / w) (bitPos % w) k w mem

/-- Write `val < 2 ^ k` at global bit offset `bitPos` of the bitstream at `base`. -/
@[expose] def writeBitsAt (base bitPos k w : ℕ) (mem : ℕ → ℕ) (val : ℕ) : ℕ → ℕ :=
  writeBitSlice base (bitPos / w) (bitPos % w) k w mem val

/-- Every value returned by `readBitsAt base bitPos k w mem` fits in `k` bits. -/
theorem readBitsAt_lt (base bitPos k w : ℕ) (mem : ℕ → ℕ) :
    readBitsAt base bitPos k w mem < 2 ^ k :=
  readBitSlice_lt _ _ _ _ _ _

/-- Reading back `k` bits immediately after writing `val < 2 ^ k` at the same offset gives `val`. -/
theorem readBitsAt_writeBitsAt_self (base bitPos k w : ℕ) (mem : ℕ → ℕ) {val : ℕ}
    (hval : val < 2 ^ k) :
    readBitsAt base bitPos k w (writeBitsAt base bitPos k w mem val) = val :=
  readBitSlice_writeBitSlice_self _ _ _ _ _ _ hval

/-- Writing `[bitPos, bitPos + k)` preserves reads from any disjoint bit interval
`[bitPos', bitPos' + k')`. -/
theorem readBitsAt_writeBitsAt_of_disjoint {base bitPos k bitPos' k' w : ℕ}
    (hw : 0 < w) (hdisj : bitPos + k ≤ bitPos' ∨ bitPos' + k' ≤ bitPos)
    (mem : ℕ → ℕ) (val : ℕ) :
    readBitsAt base bitPos' k' w (writeBitsAt base bitPos k w mem val) =
      readBitsAt base bitPos' k' w mem := by
  refine readBitSlice_writeBitSlice_of_disjoint (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) ?_ mem val
  have h1 : bitPos / w * w + bitPos % w = bitPos := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : bitPos' / w * w + bitPos' % w = bitPos' := by rw [Nat.mul_comm, Nat.div_add_mod]
  rwa [h1, h2]

/-- Writing at `bitPos < totalBits` leaves all words outside
`[base, base + packedWords totalBits 1 w)` unchanged. -/
theorem writeBitsAt_outside {base totalBits bitPos k w : ℕ} (hw : 0 < w)
    (hpos : bitPos < totalBits) (mem : ℕ → ℕ) (val : ℕ) {addr : ℕ}
    (haddr : ¬(base ≤ addr ∧ addr < base + packedWords totalBits 1 w)) :
    writeBitsAt base bitPos k w mem val addr = mem addr := by
  have hlt := div_add_one_lt_packedWords_one hw hpos
  unfold writeBitsAt writeBitSlice
  generalize bitPos / w = wOff at hlt ⊢
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- `writeBitsAt` preserves word-boundedness (`< 2 ^ w`) at every address whenever `k ≤ w`. -/
theorem writeBitsAt_lt_two_pow {base bitPos k w : ℕ} (hkw : k ≤ w) {mem : ℕ → ℕ}
    (hmem : ∀ addr, mem addr < 2 ^ w) (val addr : ℕ) :
    writeBitsAt base bitPos k w mem val addr < 2 ^ w :=
  writeBitSlice_lt_two_pow hkw hmem val addr

/-- Register argument record `(base, bitPos, width, wordBits)` for bitstream reads and writes. -/
structure BitAccess where
  /-- Base word address of the bitstream. -/
  base : ℕ
  /-- Global bit offset from `base`. -/
  bitPos : ℕ
  /-- Field bit-width `k`. -/
  width : ℕ
  /-- Machine word width `w`. -/
  wordBits : ℕ
  deriving DecidableEq

/-- Faithful four-word encoding of `BitAccess`. -/
@[expose] def encBitAccess : BitAccess ↪ (Fin 4 → ℕ) where
  toFun a
    | ⟨0, _⟩ => a.base
    | ⟨1, _⟩ => a.bitPos
    | ⟨2, _⟩ => a.width
    | ⟨3, _⟩ => a.wordBits
  inj' a b h := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    have h0 : a0 = b0 := congrFun h ⟨0, by decide⟩
    have h1 : a1 = b1 := congrFun h ⟨1, by decide⟩
    have h2 : a2 = b2 := congrFun h ⟨2, by decide⟩
    have h3 : a3 = b3 := congrFun h ⟨3, by decide⟩
    subst h0 h1 h2 h3; rfl

instance : WordEncoding BitAccess := ⟨4, encBitAccess⟩

/-- Safety domain for `readBitsAtGenProg` and `writeBitsAtGenProg`. -/
@[expose] def BitAccessPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits,
    a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ a.bitPos < totalBits ∧
    a.base + packedWords totalBits 1 w ≤ s.frontier

/-- Parameter-free `Memory.Prog` reading `a.width` bits at `a.bitPos` of the bitstream at `a.base`.
-/
def readBitsAtGenProg (a : BitAccess) : Memory.Prog ℕ :=
  readBitSliceGenProg ((a.base, (a.bitPos / a.wordBits, a.bitPos % a.wordBits)),
    (a.width, a.wordBits))

/-- Parameter-free `Memory.Prog` writing `val` into `a.width` bits at `a.bitPos` of `a.base`. -/
def writeBitsAtGenProg : BitAccess × ℕ → Memory.Prog Unit
  | (a, val) =>
    writeBitSliceGenProg (((a.base, (a.bitPos / a.wordBits, a.bitPos % a.wordBits)),
      (a.width, a.wordBits)), val)

/-- `readBitsAtGenProg` returns `readBitsAt a.base a.bitPos a.width a.wordBits s.mem`. -/
@[simp] theorem clientResult_readBitsAtGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readBitsAtGenProg a) =
      readBitsAt a.base a.bitPos a.width a.wordBits s.mem :=
  clientResult_readBitSliceGenProg a.base (a.bitPos / a.wordBits) (a.bitPos % a.wordBits)
    a.width a.wordBits s

/-- `readBitsAtGenProg` issues exactly `2` memory operations. -/
@[simp] theorem memoryCost_readBitsAtGenProg (a : BitAccess) (s : Memory.State) :
    memoryCost (readBitsAtGenProg a) s = 2 :=
  memoryCost_readBitSliceGenProg _ s

/-- `writeBitsAtGenProg` updates memory via `writeBitsAt` while preserving `s.frontier`. -/
theorem clientState_writeBitsAtGenProg (a : BitAccess) (val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writeBitsAtGenProg (a, val)) =
      { mem := writeBitsAt a.base a.bitPos a.width a.wordBits s.mem val,
        frontier := s.frontier } :=
  clientState_writeBitSliceGenProg a.base (a.bitPos / a.wordBits) (a.bitPos % a.wordBits)
    a.width a.wordBits val s

/-- `writeBitsAtGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_writeBitsAtGenProg (a : BitAccess) (val : ℕ) (s : Memory.State) :
    memoryCost (writeBitsAtGenProg (a, val)) s = 4 :=
  memoryCost_writeBitSliceGenProg _ s

/-- `Memory.FramedTriple` specification for `readBitsAtGenProg` with empty modifies-set. -/
theorem readBitsAtGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess} {s : Memory.State}
    (hw_eq : a.wordBits = w) (hw : 0 < w) (hpos : a.bitPos < totalBits)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readBitsAtGenProg a) 2 ∅ fun r t =>
      r = readBitsAt a.base a.bitPos a.width w s.mem ∧ t = s := by
  subst hw_eq
  have hlt := div_add_one_lt_packedWords_one hw hpos
  refine Memory.FramedTriple.of_readOnly ?_ (clientState_readBitSliceGenProg _ s)
    (clientResult_readBitsAtGenProg a s) (by simp)
  exact validHistory_readBitSliceGen (by omega)

/-- `Memory.FramedTriple` specification for `writeBitsAtGenProg` confined to
`packedWords totalBits 1 w`. -/
theorem writeBitsAtGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess} {val : ℕ}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hkw : a.width ≤ w)
    (hpos : a.bitPos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (a, val)) 4
      (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ t =>
      t = { mem := writeBitsAt a.base a.bitPos a.width w s.mem val, frontier := s.frontier } := by
  subst hw_eq
  have hw : 0 < a.wordBits := Nat.pos_of_ne_zero fun h0 => by
    have hsf : s.frontier < 2 ^ a.wordBits := hwf.frontier_fits
    have h2 : 2 ≤ packedWords totalBits 1 a.wordBits := Nat.le_add_left 2 _
    rw [h0, pow_zero] at hsf
    omega
  have hlt := div_add_one_lt_packedWords_one hw hpos
  rw [framedTriple_iff_realization]
  have hst : (Memory.spec 0).clientState s (writeBitsAtGenProg (a, val)) =
      { mem := writeBitsAt a.base a.bitPos a.width a.wordBits s.mem val, frontier := s.frontier } :=
    clientState_writeBitsAtGenProg a val s
  refine ⟨validHistory_writeBitSliceGen hwf ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by omega⟩, by simp,
    ⟨by rw [hst], fun addr _ hnot => by
      rw [hst]
      exact writeBitsAt_outside hw hpos s.mem val (by simpa only [Set.mem_Ico] using hnot)⟩, hst⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `readBitsAtGenProg`. -/
theorem realizes_readBitsAtGen :
    Realizes .exact readBitsAtGenProg WordEncoding.encode WordEncoding.encode
      BitAccessPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitSliceGen.toRealizes]
  all_goals (
    obtain ⟨totalBits, hw_eq, hw, hkw, hpos, hfr⟩ := h
    rw [hw_eq] at *
    have hlt := div_add_one_lt_packedWords_one hw hpos)
  all_goals first
    | exact hw.ne'
    | exact ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by omega⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `writeBitsAtGenProg`. -/
theorem realizes_writeBitsAtGen :
    Realizes .exact writeBitsAtGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => BitAccessPre w a s) (fun _ _ => 0) := by
  realize [realizesBounded_writeBitSliceGen.toRealizes]
  all_goals (
    rcases d with ⟨a, val⟩
    obtain ⟨totalBits, hw_eq, hw, hkw, hpos, hfr⟩ := h
    rw [hw_eq] at *
    have hlt := div_add_one_lt_packedWords_one hw hpos)
  all_goals first
    | exact hw.ne'
    | exact ⟨hw, rfl, hkw, Nat.mod_lt _ hw, by dsimp only; omega⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

end
