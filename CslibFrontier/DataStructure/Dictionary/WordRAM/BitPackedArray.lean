/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ExactLog
public import CslibFrontier.DataStructure.Memory.BitSlice
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Interval.Set.Basic
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Overflow-free bit-packed arrays on the `w`-bit Word RAM

This file re-exports the pure bit-slice and bit-packed array primitives from
`CslibFrontier.DataStructure.Memory.BitSlice` (`packedWords`, `wordOffset`, `bitOffset`,
`lowWidth`, `highWidth`, `readBitSlice`, `writeBitSlice`, `readPacked`, `writePacked`) and
implements `O(1)`-step structured Word-RAM read and write programs over `Basis.exact`.

Unlike `QuotientFilter`'s single-word `extractPacked`/`writePackedMem` (which packs `⌊w / k⌋`
entries per word without crossing word boundaries and wastes up to half of each word when
`k > w / 2`), allowing entries to straddle adjacent words achieves the tight `⌈N * k / w⌉ + 2`
word bound needed for succinctness. Unlike `Cslib.BitString.readPackedField`, which is a pure
bit-level specification over a tuple of words with no Word-RAM machine code or memory layout, this
module provides `O(1)`-step Word-RAM read and write programs over `ℕ → ℕ`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.offsetSetupCode`, `maskSetupCode`,
  `addrSetupCode`: `O(1)`-step overflow-free address and bit-mask setup subprograms.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPackedCode`, `writePackedCode`:
  `O(1)`-step structured Word-RAM programs over `Basis.exact` implementing `readPacked` and
  `writePacked`.

## Main results

* `offsetSetupCode_execWithin`, `addrSetupCode_execWithin`: execution certificates for the
  overflow-free address and bit-mask setup subprograms.
* `readPackedCode_execBounded`, `writePackedCode_execBounded`:
  `O(1)`-step execution certificates for `readPackedCode` and `writePackedCode`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Structured Word-RAM programs (`readPackedCode` and `writePackedCode`) -/

open Cslib.WordRAM Cslib.WordRAM.ExactLog

/-- First half of `addrSetupCode`: given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, and
`reg 9 = k`, computes `addr₀` (`reg 3`), `addr₁` (`reg 4`), and `bOff` (`reg 5`) in `10`
deterministic instructions while preserving `reg 0, 1, 2, 8, 9`. -/
@[expose] def offsetSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .div 3 1 8))
  (.seq (.op (.exactBin .mul 3 3 9))
  (.seq (.op (.exactBin .mod 5 1 8))
  (.seq (.op (.exactBin .mul 5 5 9))
  (.seq (.op (.exactBin .div 4 5 8))
  (.seq (.op (.exactBin .add 3 3 4))
  (.seq (.op (.exactBin .mod 5 5 8))
  (.seq (.op (.exactBin .add 3 0 3))
  (.seq (.op (.const 4 1))
        (.op (.exactBin .add 4 3 4))))))))))

/-- Second half of `addrSetupCode`: given `reg 5 = bOff`, `reg 8 = w`, and `reg 9 = k`, computes
`k₀` (`reg 6`), `mask₀ = 2 ^ k₀ - 1` (`reg 7`), and `mask₁ = 2 ^ k₁ - 1` (`reg 8`) in at most
`15` deterministic instructions without overflowing `< 2 ^ w` even when `k₀ = w`. -/
@[expose] def maskSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .sub 6 8 5))
  (.seq (.branch (.lt 9 6) (.op (.copy 6 9)) (.op (.copy 6 6)))
  (.seq (.op (.exactBin .sub 8 9 6))
  (.seq (.op (.const 9 1))
  (.seq (.op (.exactBin .shiftLeft 8 9 8))
  (.seq (.op (.exactBin .sub 8 8 9))
  (.seq (.op (.const 7 0))
        (.branch (.eq 6 7)
          (.op (.copy 7 7))
          (.seq (.op (.exactBin .sub 7 6 9))
          (.seq (.op (.exactBin .shiftLeft 7 9 7))
          (.seq (.op (.exactBin .sub 9 7 9))
                (.op (.exactBin .add 7 7 9))))))))))))

/-- Parameter-free address and bit-mask setup subprogram on `Data 10`:
Given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, and `reg 9 = k` (preserving
`reg 0, 1, 2`), computes:
* `reg 3 = base + offset + wordOffset k w idx`,
* `reg 4 = base + offset + wordOffset k w idx + 1`,
* `reg 5 = bitOffset k w idx`,
* `reg 6 = lowWidth k w idx`,
* `reg 7 = 2 ^ lowWidth k w idx - 1`,
* `reg 8 = 2 ^ highWidth k w idx - 1`. -/
@[expose] def addrSetupCode : Code .exact 10 :=
  .seq offsetSetupCode maskSetupCode

/-- Read suffix on `Data 10` after `addrSetupCode`: loads the two words at `reg 3` and `reg 4`,
extracts and combines the low and high bit slices into `reg 2`. -/
@[expose] def readPackedFinishCode : Code .exact 10 :=
  .seq (.op (.load 9 3))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 7))
  (.seq (.op (.load 2 4))
  (.seq (.op (.const 7 0))
  (.seq (.op (.exactBin .shiftRight 2 2 7))
  (.seq (.op (.exactBin .and 2 2 8))
  (.seq (.op (.exactBin .shiftLeft 2 2 6))
        (.op (.exactBin .xor 2 9 2)))))))))

/-- Parameter-free structured Word-RAM program on `Data 10` that reads
`readPacked (base + offset) k w mem idx` into `reg 2`, given `reg 0 = base + offset`, `reg 1 = idx`,
`reg 8 = w`, and `reg 9 = k`, preserving `reg 0`, `reg 1`, and `mem`. -/
@[expose] def readPackedCode : Code .exact 10 :=
  .seq addrSetupCode readPackedFinishCode

/-- Write suffix on `Data 10` after `addrSetupCode`: updates the low bit slice at `reg 3` and the
high bit slice at `reg 4` from `reg 2 = val`, preserving `reg 0, 1, 2`. -/
@[expose] def writePackedFinishCode : Code .exact 10 :=
  .seq (.op (.load 9 3))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 7))
  (.seq (.op (.exactBin .and 7 2 7))
  (.seq (.op (.exactBin .xor 9 9 7))
  (.seq (.op (.exactBin .shiftLeft 9 9 5))
  (.seq (.op (.load 7 3))
  (.seq (.op (.exactBin .xor 9 7 9))
  (.seq (.op (.store 3 9))
  (.seq (.op (.const 5 0))
  (.seq (.op (.load 9 4))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 8))
  (.seq (.op (.exactBin .shiftRight 7 2 6))
  (.seq (.op (.exactBin .and 7 7 8))
  (.seq (.op (.exactBin .xor 9 9 7))
  (.seq (.op (.exactBin .shiftLeft 9 9 5))
  (.seq (.op (.load 7 4))
  (.seq (.op (.exactBin .xor 9 7 9))
        (.op (.store 4 9))))))))))))))))))))

/-- Parameter-free structured Word-RAM program on `Data 10` that writes `val` (`reg 2`) at `idx`
(`reg 1`) of the bit-packed array at `base + offset` (`reg 0 = base + offset`, `reg 8 = w`,
`reg 9 = k`), preserving `reg 0, 1, 2`. -/
@[expose] def writePackedCode : Code .exact 10 :=
  .seq addrSetupCode writePackedFinishCode

/-- `offsetSetupCode` executes deterministically in `10` instructions. -/
theorem offsetSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      Exec w offsetSetupCode x x₁ 10 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 8 = w ∧
      x₁.regs 9 = k := by
  have hlt1 := wordOffset_add_one_lt_packedWords (N := N) (k := k) hw hidx
  have hfit_div_mul : Fits w ((idx / w) * k) := by
    have : (idx / w) * k ≤ wordOffset k w idx := Nat.le_add_right _ _
    fits
  have hfit_mod_mul : Fits w ((idx % w) * k) := mod_mul_lt_two_pow hw hkw idx
  have hbOff_lt := bitOffset_lt (k := k) (idx := idx) hw
  have hwo : (idx / w) * k + ((idx % w) * k) / w = wordOffset k w idx := rfl
  have hbo : ((idx % w) * k) % w = bitOffset k w idx := rfl
  wram_exec * [offsetSetupCode, hwo, hbo]
  wram_simp [hbase, hr1, hr8, hr9]

/-- `addrSetupCode` executes deterministically in at most `25` instructions. -/
theorem addrSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      ExecWithin w addrSetupCode x x₁ 25 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 6 = lowWidth k w idx ∧
      x₁.regs 7 = 2 ^ lowWidth k w idx - 1 ∧
      x₁.regs 8 = 2 ^ highWidth k w idx - 1 := by
  have hbOff_lt : bitOffset k w idx < w := bitOffset_lt hw
  have hk0_le_k : lowWidth k w idx ≤ k := Nat.min_le_left _ _
  have hk1_lt_w : highWidth k w idx < w := highWidth_lt hw hkw
  have hk1 : k - lowWidth k w idx = highWidth k w idx := rfl
  have hsum : ¬lowWidth k w idx = 0 →
      2 ^ (lowWidth k w idx - 1) + (2 ^ (lowWidth k w idx - 1) - 1) = 2 ^ lowWidth k w idx - 1 := by
    intro h
    have : 2 ^ lowWidth k w idx = 2 ^ (lowWidth k w idx - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    have := @Nat.one_le_two_pow (lowWidth k w idx - 1)
    omega
  refine WP.exists_execWithin ?_
  unfold addrSetupCode maskSetupCode
  wram_call ((offsetSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 hfit_idx hfit_end).imp
      fun _ h => ⟨h.1.within, h.2⟩)
    with s14 ⟨hmem14, hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hs14_8, hs14_9⟩
  wram_exec * -split
  refine WP.cut (fun y t => t ≤ 3 ∧
    y = (s14.set 6 (w - bitOffset k w idx)).set 6 (lowWidth k w idx)) ?_ ?_
  · wram_exec *
    · rw [lowWidth, Nat.min_eq_left hc.le]
    · rw [lowWidth, Nat.min_eq_right (by omega)]
  · rintro y t ⟨ht, rfl⟩
    wram_exec * [hk1, hsum, Nat.one_shiftLeft, Nat.one_le_two_pow]
    all_goals wram_simp [hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hmem14, hc, pow_zero]

private def codeAddrIn {B : Basis} {r : ℕ} (P : Fin r → Prop) : Code B r → Prop
  | .op (.load _ a) | .op (.store a _) => P a
  | .op _ | .skip => True
  | .seq c₁ c₂ => codeAddrIn P c₁ ∧ codeAddrIn P c₂
  | .branch _ pos neg => codeAddrIn P pos ∧ codeAddrIn P neg
  | .loop _ body | .loopUntil _ body => codeAddrIn P body
  | .rand _ _ => False

private instance decidableCodeAddrIn {B : Basis} {r : ℕ} (P : Fin r → Prop) [DecidablePred P] :
    (c : Code B r) → Decidable (codeAddrIn P c)
  | .op (.load _ a) | .op (.store a _) => inferInstanceAs (Decidable (P a))
  | .op (.const _ _) | .op (.copy _ _) | .op (.alu _ _ _) | .skip => isTrue trivial
  | .seq c₁ c₂ =>
    have := decidableCodeAddrIn P c₁
    have := decidableCodeAddrIn P c₂
    inferInstanceAs (Decidable (_ ∧ _))
  | .branch _ pos neg =>
    have := decidableCodeAddrIn P pos
    have := decidableCodeAddrIn P neg
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => decidableCodeAddrIn P body
  | .rand _ _ => isFalse id

private theorem execBounded_of_exec {B : Basis} {r w L n : ℕ} {P : Fin r → Prop}
    {c : Code B r} {x y : Data r} (h : Exec w c x y n)
    (haddr : codeAddrIn P c) (hpres : ∀ a, P a → Code.Preserves a c)
    (hbound : ∀ a, P a → x.regs a < L) :
    ExecBoundedExact w L c x y n := by
  induction h with
  | skip => exact .skip
  | op ho =>
    rename_i o _ _
    cases o with
    | const | copy | alu => exact .op trivial ho
    | load _ a | store a _ => exact .op (hbound a haddr) ho
  | seq h₁ _ ih₁ ih₂ =>
    exact .seq (ih₁ haddr.1 (fun a ha => (hpres a ha).1) hbound)
      (ih₂ haddr.2 (fun a ha => (hpres a ha).2) fun a ha =>
        (h₁.regs_eq (hpres a ha).1).symm ▸ hbound a ha)
  | branch_pos hc _ ih =>
    exact .branch_pos hc (ih haddr.1 (fun a ha => (hpres a ha).1) hbound)
  | branch_neg hc _ ih =>
    exact .branch_neg hc (ih haddr.2 (fun a ha => (hpres a ha).2) hbound)
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc hb _ ihb ihl =>
    exact .loop_iter hc (ihb haddr hpres hbound)
      (ihl haddr hpres fun a ha => (hb.regs_eq (hpres a ha)).symm ▸ hbound a ha)
  | loopUntil_exit hc => exact .loopUntil_exit hc
  | loopUntil_iter hc hb _ ihb ihl =>
    exact .loopUntil_iter hc (ihb haddr hpres hbound)
      (ihl haddr hpres fun a ha => (hb.regs_eq (hpres a ha)).symm ▸ hbound a ha)

private theorem execBounded_of_execWithin {B : Basis} {r w L T : ℕ} {P : Fin r → Prop}
    {c : Code B r} {x y : Data r} (h : ExecWithin w c x y T)
    (haddr : codeAddrIn P c) (hpres : ∀ a, P a → Code.Preserves a c)
    (hbound : ∀ a, P a → x.regs a < L) :
    ExecBounded w L c x y T :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn, execBounded_of_exec he haddr hpres hbound⟩

/-- `readPackedCode` executes deterministically in at most `34` instructions with every memory load
strictly below frontier `L`, placing `readPacked (base + offset) k w x.mem idx` into `reg 2` while
preserving `reg 0`, `reg 1`, and `x.mem`. -/
theorem readPackedCode_execBounded {base offset N k w idx L : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w))
    (hbound₁ : base + offset + wordOffset k w idx + 1 < L) :
    ∃ x₂ : Data 10,
      ExecBounded w L readPackedCode x x₂ 34 ∧
      x₂.mem = x.mem ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = readPacked (base + offset) k w x.mem idx := by
  obtain ⟨x₁, hex₁, hmem₁, hr0, hr1', _, hr3, hr4, hr5, hr6, hr7, hr8'⟩ :=
    addrSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 (hr1 ▸ hx.1 1) hfit_end
  have hsum := lowWidth_add_highWidth k w idx
  have hreg_addr : IsRegOnlyCode addrSetupCode := by
    simp [addrSetupCode, offsetSetupCode, maskSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
  obtain ⟨x₂, hex₂, hmem₂, hr0₂, hr1₂, hr2₂⟩ : ∃ x₂ : Data 10,
      ExecWithin w readPackedFinishCode x₁ x₂ 9 ∧
      x₂.mem = x.mem ∧ x₂.regs 0 = base + offset ∧ x₂.regs 1 = idx ∧
      x₂.regs 2 = readPacked (base + offset) k w x.mem idx := by
    refine WP.exists_execWithin ?_
    unfold readPackedFinishCode
    wram_exec * [hmem₁]
    wram_simp [hr0, hr1', hmem₁, readPacked, readBitSlice]
    rfl
  refine ⟨x₂, (ExecBounded.of_execWithin_regOnly hreg_addr hex₁).seq
    (execBounded_of_execWithin (P := fun a : Fin 10 => a = 3 ∨ a = 4) hex₂
      (by decide) (fun a ha => by rcases ha with rfl | rfl <;> decide)
      (fun a ha => by
        rcases ha with rfl | rfl
        · exact hr3 ▸ by omega
        · exact hr4 ▸ hbound₁)),
    hmem₂, hr0₂, hr1₂, hr2₂⟩

/-- `writePackedCode` runs in `≤ 45` instructions with all loads/stores `< L`, updating `x.mem` to
`writePacked (base + offset) k w x.mem idx val` and preserving `reg 0, 1, 2`. -/
theorem writePackedCode_execBounded {base offset N k w idx val L : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx) (hr2 : x.regs 2 = val)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w))
    (hbound₁ : base + offset + wordOffset k w idx + 1 < L) :
    ∃ x₂ : Data 10,
      ExecBounded w L writePackedCode x x₂ 45 ∧
      x₂.mem = writePacked (base + offset) k w x.mem idx val ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = val := by
  obtain ⟨x₁, hex₁, hmem₁, hr0, hr1', hr2', hr3, hr4, hr5, hr6, hr7, hr8'⟩ :=
    addrSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 (hr1 ▸ hx.1 1) hfit_end
  have hsum := lowWidth_add_highWidth k w idx
  have hbo := bitOffset_add_lowWidth_le (k := k) (idx := idx) hw
  have hne : base + offset + wordOffset k w idx + 1 ≠ base + offset + wordOffset k w idx := by omega
  have hreg_addr : IsRegOnlyCode addrSetupCode := by
    simp [addrSetupCode, offsetSetupCode, maskSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
  obtain ⟨x₂, hex₂, hmem₂, hr0₂, hr1₂, hr2₂⟩ : ∃ x₂ : Data 10,
      ExecWithin w writePackedFinishCode x₁ x₂ 20 ∧
      x₂.mem = writePacked (base + offset) k w x.mem idx val ∧
      x₂.regs 0 = base + offset ∧ x₂.regs 1 = idx ∧ x₂.regs 2 = val := by
    refine WP.exists_execWithin ?_
    unfold writePackedFinishCode
    wram_exec * [hr2'.trans hr2, hmem₁]
    refine ⟨?_, by wram_simp [hr0, hr1', hr2'.trans hr2]⟩
    simp only [Data.write_mem, Data.set_mem, hmem₁, writePacked, writeBitSlice,
      Function.update_of_ne hne]
    rfl
  refine ⟨x₂, (ExecBounded.of_execWithin_regOnly hreg_addr hex₁).seq
    (execBounded_of_execWithin (P := fun a : Fin 10 => a = 3 ∨ a = 4) hex₂
      (by decide) (fun a ha => by rcases ha with rfl | rfl <;> decide)
      (fun a ha => by
        rcases ha with rfl | rfl
        · exact hr3 ▸ by omega
        · exact hr4 ▸ hbound₁)),
    hmem₂, hr0₂, hr1₂, hr2₂⟩

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
