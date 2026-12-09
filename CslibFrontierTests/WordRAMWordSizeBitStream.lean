/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Boundary and non-vacuity witnesses for `Cslib.WordRAM.WordSize.BitStream`

Exercises tight bit-stream boundaries without unfolding opaque programs: exact end-of-word and
end-of-address-space slices (`bOff + k = w₂` with `base + packedWords S w₁ w₂ = 2 ^ w₂`),
non-aligned multi-word crossings (including odd physical width `w₂ = 3`), multi-limb `read`/`write`
with `limbCount C = 3 * C`, resizable `growWordCode` / `shrinkWordCode` frontier transitions, and
basis transport along `Basis.Simulates.exactStandard`.
-/

namespace CslibFrontierTests.WordRAMWordSizeBitStream

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Multiword Cslib.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM

-- Tight ceiling word counts carry zero trailing slack words.
example : packedWords 4 3 4 = 3 ∧ packedWords 2 2 4 = 1 ∧ packedWords 1 5 3 = 2 := by decide

-- Exact address-space boundary `bOff + k = w₂` and `base + wOff + 1 = 2 ^ w₂ = 16`:
-- `readSliceCode` succeeds under tight frontier `16` without overflowing or touching address `16`.
example :
    let x : Data 10 := ⟨![15, 0, 0, 15, 0, 2, 0, 0, 0, 2], fun a => if a = 15 then 0b1101 else 0⟩
    ∃ y, ExecBounded 4 16 (readSliceCode.mapSimulates Basis.Simulates.exactStandard) x y 30 ∧
      y.regs 2 = BitPackedArray.readBitSlice 15 0 2 2 4 x.mem := by
  intro x
  obtain ⟨y, hy, _, _, _, _, _, hy2⟩ := readSliceCode_execBounded
    (base := 15) (wOff := 0) (bOff := 2) (k := 2) (w₂ := 4) (L := 16) (x := x)
    (by decide) (by decide)
    ⟨fun i => by fin_cases i <;> decide, fun a => by dsimp only [x]; split_ifs <;> decide⟩
    rfl rfl rfl (fun _ => ⟨by decide, by decide, fun h => absurd h (by decide)⟩)
  exact ⟨y, hy.mapSimulates Basis.Simulates.exactStandard, hy2⟩

-- Non-aligned crossing in `readWordSingleCode` / `writeWordSingleCode`: `S = 4`, `w₁ = 3`, `w₂ = 4`
-- occupies exactly `3` physical words `[2, 5)`, and entry `1` spans bits `[3, 6)` in words `2, 3`.
example (src mem : ℕ → ℕ) (hpack : PackedMem 2 4 3 4 src mem)
    (hmem : ∀ a, mem a < 16) :
    let x : Data 10 := ⟨![2, 1, 5, 0, 0, 0, 0, 0, 0, 3], mem⟩
    ∃ y, ExecBounded 4 5 writeWordSingleCode x y 53 ∧
      PackedMem 2 4 3 4 (Function.update src 1 5) y.mem ∧
      y.mem 5 = mem 5 := by
  intro x
  obtain ⟨y, hy, hym, _⟩ := writeWordSingleCode_execBounded
    (base := 2) (S := 4) (w₁ := 3) (w₂ := 4) (idx := 1) (val := 5) (x := x)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by dsimp only [x]; fin_cases i <;> decide, hmem⟩ rfl rfl rfl rfl
  exact ⟨y, hy, hym ▸ hpack.write (by decide) (by decide) (by decide),
    hym ▸ writeWord_outside (S := 4) (by decide) mem (by decide) 5 (Or.inr (by decide))⟩

-- Odd physical width `w₂ = 3` (`radix 3 = 2`), logical width `w₁ = 5 ≤ 2 * 3`, `limbCount 2 = 6`:
-- entry `1` occupies bits `[5, 10)` crossing words `1, 2, 3` under tight frontier `4`.
example (mem : ℕ → ℕ) (hmem : ∀ a, mem a < 8) :
    let d := limbCount 2
    let x : Data (14 + d) :=
      ⟨fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 10 then 5 else 0, mem⟩
    ∃ y, ExecBounded 3 4 (readWordLimbsCode d) x y (51 * d + 18) ∧
      Bounded (radix 3) y (limbRegs d) ∧
      value (radix 3) y (limbRegs d) = readWord 0 5 3 mem 1 := by
  intro d x
  obtain ⟨y, hy, _, _, _, _, hbd, hval⟩ := readWordLimbsCode_execBounded
    (d := d) (base := 0) (S := 2) (w₁ := 5) (w₂ := 3) (idx := 1) (x := x)
    (by decide) (width_le_limbCount_mul_half (C := 2) (by decide) (by decide))
    (by decide) (by decide)
    ⟨fun i => by dsimp only [x]; split_ifs <;> decide, hmem⟩ rfl rfl rfl
  exact ⟨y, hy, hbd, hval⟩

-- Multi-limb round-trip witness with `writeWordLimbsCode` + `readWord_writeWord_self`.
example :
    let d := limbCount 2
    let x : Data (14 + d) :=
      ⟨fun i => if i.val = 1 then 1 else if i.val = 10 then 5 else if i.val = 14 then 1
        else if i.val = 16 then 1 else 0, fun _ => 0⟩
    ∃ y, ExecBounded 3 4 (writeWordLimbsCode d) x y (61 * d + 18) ∧
      readWord 0 5 3 y.mem 1 = value (radix 3) x (limbRegs d) ∧
      y.mem 4 = 0 := by
  intro d x
  have hval : value (radix 3) x (limbRegs d) < 2 ^ 5 := by decide
  obtain ⟨y, hy, hym, _⟩ := writeWordLimbsCode_execBounded
    (d := d) (base := 0) (S := 2) (w₁ := 5) (w₂ := 3) (idx := 1) (x := x)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by dsimp only [x]; split_ifs <;> decide, fun _ => by dsimp only [x]; decide⟩
    (fun g hg => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg; fin_cases i <;> decide)
    rfl rfl rfl
  exact ⟨y, hy, hym ▸ readWord_writeWord_self (by decide) _ 1 hval,
    hym ▸ writeWord_outside (S := 2) (by decide) _ (by decide) _ (Or.inr (by decide))⟩

-- Resizable grow/shrink boundary witness (`w₁ = 3`, `w₂ = 4`, `S = 1 → 2 → 1`), including transport
-- to `Basis.standard`, moving the tight frontier `1 → 2 → 1` with zero slack words.
example :
    let x : RData 12 := ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0], fun _ => 0, 1⟩
    RDemonicExec 4 2 (growWordCode.mapSimulates Basis.Simulates.exactStandard) x 59 fun y =>
      y.frontier = 2 ∧ ∃ v < 8, PackedMem 0 2 3 4 (Function.update (fun _ => 0) 1 v) y.mem := by
  intro x
  have hgrow := growWordCode_exec (base := 0) (S := 1) (w₁ := 3) (w₂ := 4)
    (src := fun _ => 0) (x := x) (by decide)
    ⟨⟨fun i => by
        dsimp [x]
        fin_cases i <;> decide,
      fun _ => Nat.two_pow_pos 4⟩,
      by decide, fun _ _ => rfl⟩
    rfl rfl rfl rfl (packedMem_zero (by decide) fun _ _ _ => rfl) (by decide) (by decide)
  exact (hgrow.mapSimulates Basis.Simulates.exactStandard).mono (by decide) fun y hy =>
    ⟨hy.2.1, hy.2.2.2.2.2.1⟩

example (src mem : ℕ → ℕ) (hpack : PackedMem 0 2 3 4 src mem)
    (hmem : ∀ a, mem a < 16) (hzero : ∀ a, 2 ≤ a → mem a = 0) :
    let x : RData 12 := ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0], mem, 2⟩
    RDemonicExec 4 2 shrinkWordCode x 59 fun y =>
      y.frontier = 1 ∧ PackedMem 0 1 3 4 src y.mem ∧ readBit 0 4 y.mem 3 = false := by
  intro x
  have hsh := shrinkWordCode_exec (base := 0) (S := 1) (w₁ := 3) (w₂ := 4) (src := src) (x := x)
    (by decide)
    ⟨⟨fun i => by
        dsimp [x]
        fin_cases i <;> decide, hmem⟩,
      by
        dsimp only [x]
        decide,
      hzero⟩
    rfl rfl rfl rfl hpack
  exact hsh.mono (by decide) fun y hy =>
    ⟨hy.2.1, hy.2.2.2.2.2.1, hy.2.2.2.2.2.1.trailing 3 (by decide) (by decide)⟩

end CslibFrontierTests.WordRAMWordSizeBitStream
