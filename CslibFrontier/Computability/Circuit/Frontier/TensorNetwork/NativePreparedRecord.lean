/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Write a prepared source record and its selected word

The native writer reads the selected width from column five of the six-word
slot row. The two tape pointers use the same prefix offset. The input bit
word sits beyond the copied field and the new descriptor. The slot row is
preserved at addresses outside both writes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRecord

open WordRAM WordRAM.ArrayCopy

private abbrev bank : Fin 7 → Fin 14 := Fin.castAdd 7
private abbrev pointer : Fin 14 := bank addr
private abbrev word : Fin 14 := bank value
private abbrev unit : Fin 14 := bank one
private abbrev widthReg : Fin 14 := bank len
private abbrev target : Fin 14 := bank dst
private abbrev slot : Fin 14 := 7
private abbrev slots : Fin 14 := 8
private abbrev record : Fin 14 := 9
private abbrev records : Fin 14 := 10
private abbrev offset : Fin 14 := 11
private abbrev extent : Fin 14 := 12
private abbrev row : Fin 14 := 13

private def prepare : Code .exact 14 :=
  ram_exact[unit ← #1; word ← #6; pointer ← slot * word;
    pointer ← slots + pointer; word ← #5; pointer ← pointer + word;
    widthReg ← *pointer; word ← #3; row ← record * word;
    target ← records * word; target ← target + offset; *row ← target;
    row ← row + unit; word ← target + extent; *row ← word;
    row ← row + unit; *row ← widthReg]

/-- Assemble one gather descriptor and copy its input bits into the source tape. -/
def code : Code .exact 14 := .seq prepare (ArrayCopy.exactProgram.rename bank)

/-- Install the scratch ordinal, source-record ordinal and physical tape placement. -/
@[expose] def initial (slotId slotBase recordId count start size input : ℕ)
    (mem : ℕ → ℕ) : Data 14 :=
  ⟨![input, 0, 0, 0, 0, 0, 0, slotId, slotBase, recordId, count, start, size, 0], mem⟩

private def opened (mem : ℕ → ℕ) (row source destination size : ℕ) : ℕ → ℕ :=
  Function.update
    (Function.update (Function.update mem row source) (row + 1) destination) (row + 2) size

private theorem prepare_exec {w slotId slotBase recordId count start size input width : ℕ}
    (mem : ℕ → ℕ) (widthAt : mem (slotBase + slotId * 6 + 5) = width)
    (scratchFit : Fits w (slotBase + slotId * 6 + 5))
    (rowFit : Fits w (3 * recordId + 2)) (oneSix : Fits w 6)
    (outputFit : Fits w (3 * count + start + size)) :
    ∃ y, ExecWithin w prepare (initial slotId slotBase recordId count start size input mem) y 17 ∧
      (y.comap bank).regs src = input ∧ (y.comap bank).regs dst = 3 * count + start ∧
      (y.comap bank).regs len = width ∧
      y.mem = opened mem (3 * recordId) (3 * count + start) (3 * count + start + size) width := by
  have slotOffset := scratchFit.of_le (show slotId * 6 ≤ slotBase + slotId * 6 + 5 by omega)
  have slotRow := scratchFit.of_le (show slotBase + slotId * 6 ≤ slotBase + slotId * 6 + 5 by omega)
  have rowStart := rowFit.of_le (show recordId * 3 ≤ 3 * recordId + 2 by omega)
  have rowNext := rowFit.of_le (show recordId * 3 + 1 ≤ 3 * recordId + 2 by omega)
  have rowEnd : Fits w (recordId * 3 + 1 + 1) := rowFit.of_le (by omega)
  have tableFit := outputFit.of_le (show count * 3 ≤ 3 * count + start + size by omega)
  have sourceFit := outputFit.of_le (show count * 3 + start ≤ 3 * count + start + size by omega)
  have outputFit' : Fits w (count * 3 + start + size) := outputFit.of_le (by omega)
  have one := oneSix.of_le (by decide : 1 ≤ 6)
  have three := oneSix.of_le (by decide : 3 ≤ 6)
  have five := oneSix.of_le (by decide : 5 ≤ 6)
  let x := initial slotId slotBase recordId count start size input mem
  have ix : x.regs slot = slotId := rfl
  have slotPtr : x.regs slots = slotBase := rfl
  have ri : x.regs record = recordId := rfl
  have rc : x.regs records = count := rfl
  have off : x.regs offset = start := rfl
  have ex : x.regs extent = size := rfl
  have read : x.mem (slotBase + slotId * 6 + 5) = width := widthAt
  change ∃ y, ExecWithin w prepare x y 17 ∧ _
  apply WP.exists_execWithin
  wram_exec [prepare, ix, slotPtr, ri, rc, off, ex, read, one, three, five, oneSix,
    slotOffset, slotRow, scratchFit, rowStart, rowNext, rowEnd, tableFit, sourceFit, outputFit']
  rw [show recordId * 3 = 3 * recordId by omega, show count * 3 = 3 * count by omega]
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [opened, Data.write_mem, Data.set_mem, Nat.add_assoc, Nat.reduceAdd]
  rfl

/-- Exact record words, bit copy, memory frame and native clock with a dirty exterior. -/
theorem exec {w slotId slotBase count start size input width : ℕ} (i : Fin count)
    (mem : ℕ → ℕ) (widthAt : mem (slotBase + slotId * 6 + 5) = width)
    (scratchFit : Fits w (slotBase + slotId * 6 + 5))
    (outputFit : Fits w (3 * count + start + size)) (inputFit : Fits w (input + width))
    (before : 3 * count + start + width ≤ input) :
    let rowStart := 3 * i.val
    let source := 3 * count + start
    ∃ y, ExecWithin w code (initial slotId slotBase i.val count start size input mem) y
      (7 * width + 21) ∧
      y.mem rowStart = source ∧ y.mem (rowStart + 1) = source + size ∧
      y.mem (rowStart + 2) = width ∧
      (∀ j : Fin width, y.mem (source + j.val) = mem (input + j.val)) ∧
      ∀ a, (a < rowStart ∨ rowStart + 3 ≤ a) → (a < source ∨ source + width ≤ a) →
        y.mem a = mem a := by
  intro rowStart source
  have six : Fits w 6 := (show Fits 3 6 by decide).mono
    (scratchFit.lt_of_pow_le (k := 2) (by omega))
  have early : rowStart + 3 ≤ source := by
    have hi := i.isLt
    dsimp only [rowStart, source]
    omega
  have fitRow : Fits w (rowStart + 2) := outputFit.of_le (by
    change rowStart + 2 ≤ source + size
    omega)
  have fitDest : Fits w (source + width) := inputFit.of_le (by unfold source; omega)
  obtain ⟨pre, emit, hs, hd, hw, hp⟩ :=
    prepare_exec (input := input) mem widthAt scratchFit fitRow six outputFit
  let inp := pre.comap bank
  obtain ⟨a, copied, hm, _⟩ := ArrayCopy.exec_exact_with_registers inp
    (six.of_le (by decide : 1 ≤ 6))
    (by simpa only [inp, hs, hw] using inputFit)
    (by simpa only [inp, hd, hw] using fitDest)
    (Or.inr (Or.inl (by simpa only [inp, hs, hd, hw] using before)))
  let y := a.extend bank pre
  have run : ExecWithin w (ArrayCopy.exactProgram.rename bank) pre y (7 * width + 4) := by
    simpa only [inp, hw] using ExecWithin.rename (Fin.castAdd_injective 7 7) copied
  have image : y.mem = copyPrefix (opened mem rowStart source (source + size) width)
      input source width := by
    change a.mem = _
    simpa only [inp, Data.comap_mem, hp, hs, hd, hw] using hm
  have outsideRow (j : ℕ) (outside : j < rowStart ∨ rowStart + 3 ≤ j) :
      opened mem rowStart source (source + size) width j = mem j := by
    rw [opened, Function.update_of_ne (show j ≠ rowStart + 2 by omega),
      Function.update_of_ne (show j ≠ rowStart + 1 by omega),
      Function.update_of_ne (show j ≠ rowStart by omega)]
  refine ⟨y, (emit.seq run).mono (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [image, copyPrefix_outside (by omega : ¬(source ≤ rowStart ∧ rowStart < source + width))]
    simp [opened]
  · rw [image, copyPrefix_outside
      (by omega : ¬(source ≤ rowStart + 1 ∧ rowStart + 1 < source + width))]
    simp [opened]
  · rw [image, copyPrefix_outside
      (by omega : ¬(source ≤ rowStart + 2 ∧ rowStart + 2 < source + width))]
    simp [opened]
  · intro j
    rw [image, copyPrefix_read j.isLt]
    exact outsideRow _ (Or.inr (by omega))
  · intro q rowOutside fieldOutside
    rw [image, copyPrefix_outside (by omega : ¬(source ≤ q ∧ q < source + width))]
    exact outsideRow _ rowOutside

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRecord
