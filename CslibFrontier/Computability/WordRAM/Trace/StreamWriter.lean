/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.Kraft
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
-- The length-header proof unfolds the recursive definition of bitsOfNat.
import all CslibFrontier.Algorithms.Lean.Huffman.Kraft

/-!
# Native online job stream writes

Three fixed exact-basis word-RAM routines open a record, append a bit and fill the
pending length header. The open routine chooses the chunk from the largest permitted
record. The close routine writes from the end backward to reproduce the public
most-significant-bit-first record encoding.

Appending stores the supplied word verbatim. The caller supplies a binary payload and checks
record length and chunk capacity before each append. The closing header represents the length
modulo `2 ^ width`, and represents the actual length when `len < 2 ^ width`. Rejecting malformed
job sequences and zero-padding unused chunk space are duties of the surrounding dispatcher
in #8623.

* `beginCode_exec`: a record starts in the current or the next chunk in eight ticks.
* `appendCode_exec`: one payload bit is written in three ticks.
* `closeCode_exec` and `closeData_mem`: the length header takes six ticks per bit plus
  four setup and stop ticks, with all memory outside the header preserved.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  writing the job stream][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-- Writer registers: next cell, chunk end, chunk width, largest record, header width,
current payload length, header address, payload bit, scratch, one, header pointer and digit. -/
abbrev Reg := Fin 12

namespace Reg

/-- Next payload address or first free address between records. -/
abbrev cursor : Reg := 0
/-- Exclusive end address of the current chunk. -/
abbrev limit : Reg := 1
/-- Capacity of each chunk, in bits. -/
abbrev chunk : Reg := 2
/-- Length of the largest allowed complete job record. -/
abbrev largest : Reg := 3
/-- Width of the length header. -/
abbrev width : Reg := 4
/-- Number of payload bits appended to the current record. -/
abbrev len : Reg := 5
/-- First address of the current length header. -/
abbrev header : Reg := 6
/-- Bit supplied to the append routine. -/
abbrev payload : Reg := 7
/-- Temporary arithmetic word. -/
abbrev scratch : Reg := 8
/-- The constant one, initialized by the caller. -/
abbrev one : Reg := 9
/-- Address immediately past the next header digit to write. -/
abbrev ptr : Reg := 10
/-- Header digit being written. -/
abbrev digit : Reg := 11

end Reg

open Reg

private def nextChunk : Code .exact 12 :=
  .seq (.op (.copy cursor limit)) (.op (.exactBin .add limit limit chunk))

private def markRecord : Code .exact 12 :=
  .seq (.op (.store cursor one)) <|
    .seq (.op (.exactBin .add header cursor one)) <|
      .seq (.op (.exactBin .add cursor header width)) (.op (.const len 0))

/-- Begin a record. Move to the next chunk only if the largest legal record would cross
this chunk's end. Write its live tag and reserve the length header. -/
def beginCode : Code .exact 12 :=
  .seq (.op (.exactBin .add scratch cursor largest)) <|
    .seq (.branch (.lt limit scratch) nextChunk (.op (.copy cursor cursor))) markRecord

/-- The physical start cell used by the next job record. -/
def beginAddress (x : Data 12) : ℕ :=
  if x.regs limit < x.regs cursor + x.regs largest then x.regs limit else x.regs cursor

/-- The native state after opening a chunk record. -/
def beginData (x : Data 12) : Data 12 :=
  let addr := beginAddress x
  let tmp := x.set scratch (x.regs cursor + x.regs largest)
  let positioned := if x.regs limit < x.regs cursor + x.regs largest then
      (tmp.set cursor (x.regs limit)).set limit (x.regs limit + x.regs chunk)
    else tmp
  ((((positioned.write addr 1).set header (addr + 1)).set cursor
    (addr + 1 + x.regs width)).set len 0)

/-- Beginning a record costs eight exact native instructions and writes its tag at the
correct cell, with enough address range to advance to a new chunk. -/
theorem beginCode_exec (w : ℕ) (x : Data 12) (hcursor : x.regs cursor ≤ x.regs limit)
    (hmark : 1 + x.regs width ≤ x.regs largest) (hchunk : x.regs largest ≤ x.regs chunk)
    (hfit : Fits w (x.regs limit + x.regs chunk)) (hone : x.regs one = 1) :
    Exec w beginCode x (beginData x) 8 := by
  have hscratch := hfit.of_le (show x.regs cursor + x.regs largest ≤
    x.regs limit + x.regs chunk by omega)
  have hst₁ := hfit.of_le (show x.regs cursor + 1 ≤ x.regs limit + x.regs chunk by omega)
  have hst₂ := hfit.of_le (show x.regs limit + 1 ≤ x.regs limit + x.regs chunk by omega)
  have hdata₁ := hfit.of_le (show x.regs cursor + 1 + x.regs width ≤
    x.regs limit + x.regs chunk by omega)
  have hdata₂ := hfit.of_le (show x.regs limit + 1 + x.regs width ≤
    x.regs limit + x.regs chunk by omega)
  refine WP.Exact.exec ?_
  wram_exec [beginCode, nextChunk, markRecord, hone, hfit, hscratch, hst₁, hst₂, hdata₁, hdata₂]
  · simp [beginData, beginAddress, hc]
  · let y := x.set scratch (x.regs cursor + x.regs largest)
    have hy : y.regs cursor = x.regs cursor := by wram_simp [y]
    have he : y.set cursor (x.regs cursor) = y := by rw [← hy, Data.set_eq_self]
    simpa only [beginData, beginAddress, hc, ite_false] using congrArg
      (fun z : Data 12 => (((z.write (x.regs cursor) 1).set header
        (x.regs cursor + 1)).set cursor (x.regs cursor + 1 + x.regs width)).set len 0) he

/-- Write one payload bit and advance both the destination pointer and length. -/
def appendCode : Code .exact 12 :=
  .seq (.op (.store cursor payload)) <|
    .seq (.op (.exactBin .add cursor cursor one)) (.op (.exactBin .add len len one))

/-- The native state after storing one payload symbol in the next reserved cell. -/
def appendData (x : Data 12) : Data 12 :=
  let stored := x.write (x.regs cursor) (x.regs payload)
  (stored.set cursor (x.regs cursor + 1)).set len (x.regs len + 1)

/-- An append takes three native instructions and changes only its destination cell and the
two counters. The word is copied verbatim. The caller checks that it is binary and fits the
record and chunk budgets. -/
theorem appendCode_exec (w : ℕ) (x : Data 12) (hone : x.regs one = 1)
    (hcursor : Fits w (x.regs cursor + 1)) (hlen : Fits w (x.regs len + 1)) :
    Exec w appendCode x (appendData x) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [appendCode, hone, hcursor, hlen]
  rfl

private def writeDigit : Code .exact 12 :=
  .seq (.op (.exactBin .sub ptr ptr one)) <|
    .seq (.op (.exactBin .and digit scratch one)) <|
      .seq (.op (.store ptr digit)) (.op (.exactBin .shiftRight scratch scratch one))

private def digitData (x : Data 12) : Data 12 :=
  let addr := x.regs ptr - 1
  let value := x.regs scratch % 2
  (((x.set ptr addr).set digit value).write addr value).set scratch (x.regs scratch / 2)

private theorem writeDigit_exec (w : ℕ) (x : Data 12) (hone : x.regs one = 1)
    (hp : 1 ≤ x.regs ptr) (hptr : Fits w (x.regs ptr)) (hq : Fits w (x.regs scratch)) :
    Exec w writeDigit x (digitData x) 4 := by
  have hptr' := hptr.of_le (Nat.sub_le (x.regs ptr) 1)
  have hmod := hq.of_le (Nat.mod_le (x.regs scratch) 2)
  have hdiv := hq.of_le (Nat.div_le_self (x.regs scratch) 2)
  refine WP.Exact.exec ?_
  wram_exec [writeDigit, digitData, hone, hp, hptr', hmod, hdiv,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, pow_one]
  rfl

private def closeLoop : Code .exact 12 := .loop (.lt header ptr) writeDigit

private def writeLength : ℕ → Data 12 → Data 12
  | 0, x => x
  | k + 1, x => writeLength k (digitData x)

private theorem closeLoop_exec (w k : ℕ) (x : Data 12) (hone : x.regs one = 1)
    (hlen : x.regs ptr = x.regs header + k)
    (hptr : Fits w (x.regs ptr)) (hq : Fits w (x.regs scratch)) :
    Exec w closeLoop x (writeLength k x) (6 * k + 2) := by
  induction k generalizing x with
  | zero =>
    exact .loop_exit (by simp [Cond.Holds, hlen])
  | succ k ih =>
    let y := digitData x
    have hone' : y.regs one = 1 := by wram_simp [y, digitData, hone]
    have hlen' : y.regs ptr = y.regs header + k := by
      wram_simp [y, digitData, hlen]
      omega
    have hptr' : Fits w (y.regs ptr) := by
      wram_simp [y, digitData, hptr.of_le (Nat.sub_le (x.regs ptr) 1)]
    have hq' : Fits w (y.regs scratch) := by
      wram_simp [y, digitData, hq.of_le (Nat.div_le_self (x.regs scratch) 2)]
    have hh : (Cond.lt (r := 12) header ptr).Holds x := by simp [Cond.Holds, hlen]
    have hr := Exec.loop_iter hh (writeDigit_exec w x hone (by omega) hptr hq)
      (ih y hone' hlen' hptr' hq')
    rw [← show 4 + (6 * k + 2) + 2 = 6 * (k + 1) + 2 by omega]
    exact hr

private def closeSetup : Code .exact 12 :=
  .seq (.op (.copy scratch len)) (.op (.exactBin .add ptr header width))

/-- Finish the current job by writing its length from the last length cell to the first. -/
def closeCode : Code .exact 12 := .seq closeSetup closeLoop

private def closeSetupData (x : Data 12) : Data 12 :=
  (x.set scratch (x.regs len)).set ptr (x.regs header + x.regs width)

/-- The native state after writing the length. -/
def closeData (x : Data 12) : Data 12 := writeLength (x.regs width) (closeSetupData x)

/-- Closing a job costs six native instructions per header bit and four setup and stop steps. -/
theorem closeCode_exec (w : ℕ) (x : Data 12) (hone : x.regs one = 1)
    (hfit : Fits w (x.regs header + x.regs width)) (hq : Fits w (x.regs len)) :
    Exec w closeCode x (closeData x) (6 * x.regs width + 4) := by
  have hs : Exec w closeSetup x (closeSetupData x) 2 := by
    refine WP.Exact.exec ?_
    wram_exec [closeSetup, hfit]
    rfl
  have hloop := closeLoop_exec w (x.regs width) (closeSetupData x)
    (by wram_simp [closeSetupData, hone]) (by wram_simp [closeSetupData])
    (by wram_simp [closeSetupData, hfit]) (by wram_simp [closeSetupData, hq])
  rw [← show 2 + (6 * x.regs width + 2) = 6 * x.regs width + 4 by omega]
  exact hs.seq hloop

open Algorithms.Lean.Huffman

/-- Write a literal consecutive bit string, preserving memory outside the written range. -/
def putBits (address : ℕ) (bits : List Bool) (memory : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < address then memory a else (bits[a - address]?.map Bool.toNat).getD (memory a)

private theorem putBits_snoc (a : ℕ) (bs : List Bool) (b : Bool) (m : ℕ → ℕ) :
    putBits a (bs ++ [b]) m = putBits a bs (Function.update m (a + bs.length) b.toNat) := by
  funext i
  by_cases hi : i < a
  · have hne : i ≠ a + bs.length := by omega
    simp [putBits, hi, Function.update_of_ne hne]
  · by_cases h : i - a < bs.length
    · have ht : bs[i - a]? = some bs[i - a] := List.getElem?_eq_getElem h
      simp [putBits, hi, List.getElem?_append_left h, ht]
    · have hlen : bs.length ≤ i - a := by omega
      simp only [putBits, hi, ite_false, List.getElem?_append_right hlen,
        List.getElem?_eq_none hlen, Option.map_none, Option.getD_none]
      by_cases he : i = a + bs.length
      · simp [he]
      · have hpos : 1 ≤ i - a - bs.length := by omega
        have hn : ([b] : List Bool).length ≤ i - a - bs.length := hpos
        simp [List.getElem?_eq_none hn, Function.update_of_ne he]

private theorem value_length_digit (q : ℕ) : (decide (q % 2 = 1)).toNat = q % 2 := by
  have hlt := Nat.mod_lt q (by decide : 0 < 2)
  by_cases h : q % 2 = 1
  · simp [h]
  · have hzero : q % 2 = 0 := by omega
    simp [hzero]

private theorem writeLength_mem (k : ℕ) (x : Data 12)
    (hptr : x.regs ptr = x.regs header + k) :
    (writeLength k x).mem = putBits (x.regs header) (bitsOfNat k (x.regs scratch)) x.mem := by
  induction k generalizing x with
  | zero =>
    funext i
    by_cases h : i < x.regs header <;> simp [writeLength, bitsOfNat, putBits, h]
  | succ k ih =>
    have hp : (digitData x).regs ptr = (digitData x).regs header + k := by
      wram_simp [digitData, hptr]
      omega
    rw [writeLength, ih (digitData x) hp, bitsOfNat, putBits_snoc, length_bitsOfNat,
      value_length_digit]
    have ha : x.regs ptr - 1 = x.regs header + k := by omega
    wram_simp [digitData, ha]

/-- The record's length cells hold the most-significant-bit-first encoding of the length
modulo `2 ^ width`. Every other memory cell retains its previous value. -/
theorem closeData_mem (x : Data 12) :
    (closeData x).mem = putBits (x.regs header) (bitsOfNat (x.regs width) (x.regs len)) x.mem := by
  unfold closeData
  rw [writeLength_mem _ _ (by wram_simp [closeSetupData])]
  wram_simp [closeSetupData]

/-- If the length fits the header width, the written bits decode to the original length. -/
theorem closeData_header_of_lt (x : Data 12) (h : x.regs len < 2 ^ x.regs width) :
    ∃ bits : List Bool, bits.length = x.regs width ∧ natOfBits bits = x.regs len ∧
      (closeData x).mem = putBits (x.regs header) bits x.mem :=
  ⟨bitsOfNat (x.regs width) (x.regs len), length_bitsOfNat _ _, natOfBits_bitsOfNat h,
    closeData_mem x⟩

/-- Opening a record writes its one bit, advances the payload address past the header and
clears the length register. -/
theorem beginData_fields (x : Data 12) :
    (beginData x).mem = Function.update x.mem (beginAddress x) 1 ∧
    (beginData x).regs header = beginAddress x + 1 ∧
    (beginData x).regs cursor = beginAddress x + 1 + x.regs width ∧
    (beginData x).regs len = 0 ∧
    (beginData x).regs limit = if x.regs limit < x.regs cursor + x.regs largest then
      x.regs limit + x.regs chunk else x.regs limit := by
  by_cases h : x.regs limit < x.regs cursor + x.regs largest <;>
    wram_simp [beginData, beginAddress, h]

/-- Appending stores the supplied bit and increments exactly the payload pointer and length. -/
theorem appendData_fields (x : Data 12) :
    (appendData x).mem = Function.update x.mem (x.regs cursor) (x.regs payload) ∧
    (appendData x).regs cursor = x.regs cursor + 1 ∧
    (appendData x).regs len = x.regs len + 1 := by
  wram_simp [appendData]

private theorem writeLength_reg (k : ℕ) (x : Data 12) (r : Reg) (hp : r ≠ ptr)
    (hd : r ≠ digit) (hq : r ≠ scratch) : (writeLength k x).regs r = x.regs r := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [writeLength, ih]
    simp [digitData, Function.update_of_ne, hp, hd, hq]

/-- Writing the header only uses the scratch registers. -/
theorem closeData_reg (x : Data 12) (r : Reg) (hp : r ≠ ptr) (hd : r ≠ digit)
    (hq : r ≠ scratch) : (closeData x).regs r = x.regs r := by
  unfold closeData
  rw [writeLength_reg _ _ r hp hd hq]
  simp [closeSetupData, Function.update_of_ne, hp, hq]

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
