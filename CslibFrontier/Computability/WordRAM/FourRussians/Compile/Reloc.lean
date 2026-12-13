/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Emitter
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Unshifted
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Relocated Four-Russians Lowering (`compileCodeReloc`, `compileRCodeReloc`)

Defines the relocated memory embedding `relocEmb` and compilers `compileCodeReloc` /
`compileRCodeReloc`, removing table write-avoidance obligations in both deterministic and
randomized fixed-capacity Word RAM execution.

## Main definitions

* `Cslib.WordRAM.FourRussians.compileCodeReloc`,
  `Cslib.WordRAM.FourRussians.compileRCodeReloc`,
  `Cslib.WordRAM.FourRussians.relocEmb`: relocated lowering compilers and machine-state embedding.

## Main results

* `Cslib.WordRAM.FourRussians.relocEmb_regs_natAdd`: public `Fin.natAdd` register characterization
  for `relocEmb`.
* `Cslib.WordRAM.FourRussians.compileCodeReloc_execBounded`,
  `Cslib.WordRAM.FourRussians.compileCodeReloc_execRandBounded`: deterministic and randomized
  relocated compilation without table write-avoidance obligations.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Probability
open scoped ENNReal

/-! ## §4. Relocated Lowering (`compileCodeReloc`, `compileRCodeReloc`) -/

/-- Relocated read-only environment: `bank.env` followed by `[base, len]`. -/
@[expose] def TableBank.relocEnv {S : StorageBackend} {q : ℕ} (B : TableBank S q) (base len : ℕ) :
    Fin (4 * q + 3) → ℕ :=
  Fin.append (m := 4 * q + 1) (n := 2) B.env ![base, len]

private theorem TableBank.relocEnv_bounded {S : StorageBackend} {q w : ℕ} {B : TableBank S q}
    (hok : B.Ok w) {base len : ℕ} (hb : Fits w base) (hl : Fits w len)
    (u : Fin (4 * q + 3)) : Fits w ((B.relocEnv base len) u) := by
  refine Fin.addCases (m := 4 * q + 1) (n := 2)
    (fun v => by simpa [TableBank.relocEnv, Fin.append_left] using B.env_bounded hok v)
    (fun j => by fin_cases j <;> simp [TableBank.relocEnv, Fin.append_right, hb, hl]) u

/-- 3-step address relocation gadget: `dst := if aReg < rBase then aReg else aReg + rLen`. -/
private def shiftAddrCode {r : ℕ} (aReg rBase rLen dst : Fin r) : Code .standard r :=
  .branch (.lt aReg rBase) (.op (.copy dst aReg)) (.op (Op.bin .add dst aReg rLen))

private theorem shiftAddrCode_not_readsWidth {r : ℕ} (aReg rBase rLen dst : Fin r) :
    ¬(shiftAddrCode aReg rBase rLen dst).ReadsWidth := by
  intro h
  simp only [shiftAddrCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at h
  rcases h with h | h <;> cases h

private theorem shiftAddrCode_execBounded {r w L : ℕ} (aReg rBase rLen dst : Fin r) (d : Data r)
    (base len : ℕ) (hb : d.regs rBase = base) (hl : d.regs rLen = len)
    (hfit : Fits w (shiftAddr base len (d.regs aReg))) :
    ExecBounded w L (shiftAddrCode aReg rBase rLen dst) d
      (d.set dst (shiftAddr base len (d.regs aReg))) 3 := by
  by_cases ha : d.regs aReg < base
  · have hcond : (Cond.lt aReg rBase).Holds d := by simpa [Cond.Holds, hb] using ha
    have hst : ExecBounded w L (.op (.copy (B := .standard) dst aReg)) d
        (d.set dst (shiftAddr base len (d.regs aReg))) 1 := by
      rw [shiftAddr_lt ha]
      exact ExecBounded.copy
    exact (ExecBounded.branch_pos hcond hst).mono (by omega)
  · have hcond : ¬(Cond.lt aReg rBase).Holds d := by simpa [Cond.Holds, hb] using ha
    have hadd : ExecBounded w L (Code.op (B := .standard) (Op.bin .add dst aReg rLen)) d
        (d.set dst (shiftAddr base len (d.regs aReg))) 1 := by
      rw [shiftAddr_ge (Nat.not_lt.mp ha)]
      simpa [BinOp.eval, hl] using ExecBounded.bin (w := w) (L := L)
        (f := .add) (d := dst) (i := aReg) (j := rLen) (x := d)
        (by simpa [BinOp.eval, hl, shiftAddr_ge (Nat.not_lt.mp ha)] using hfit)
    exact (ExecBounded.branch_neg hcond hadd).mono (by omega)

/-- Single-instruction relocated compilation for `extendBitOps`. -/
def compileCustomOpReloc {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) r → Code .standard (r + (4 * q + 3 + max 1 E.nScr))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let rBase : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    .seq (shiftAddrCode (lift a) rBase rLen s0)
      (.seq (.op (.load (lift d) s0)) (.op (.const s0 0)))
  | .store a s =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let rBase : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    .seq (shiftAddrCode (lift a) rBase rLen s0)
      (.seq (.op (.store s0 (lift s))) (.op (.const s0 0)))
  | .alu (Sum.inl f) d args => .op (.alu f (Fin.castAdd _ d) (Fin.castAdd _ ∘ args))
  | .alu (Sum.inr i) d args =>
    let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
    let lay (u : Fin 4) : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 3 ⟨4 * i.val + u.val, by
        have hi : i.val < q := i.isLt
        have hu : u.val < 4 := u.isLt
        omega⟩))
    let fr : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.castAdd (max 1 E.nScr) ⟨4 * q, by omega⟩)
    let scr (j : Fin E.nScr) : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
      Fin.natAdd r (Fin.natAdd (4 * q + 3) ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    .seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r (4 * q + 3) (max 1 E.nScr))

/-- Compile an `extendBitOps`-extended `Code` with address relocation around
`[base, base + len)`, removing table write-avoidance obligations. -/
def compileCodeReloc {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) :
    Code .standard (r + (4 * q + 3 + max 1 E.nScr)) :=
  expandCode (compileCustomOpReloc E q) (Fin.castAdd (4 * q + 3 + max 1 E.nScr)) c

/-- Resizable counterpart to `compileCodeReloc`, adjusting `grow` outputs back by `- len`. -/
@[expose] def compileRCodeReloc {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : RCode (extendBitOps .standard ops caps?) r) :
    RCode .standard (r + (4 * q + 3 + max 1 E.nScr)) :=
  let lift := Fin.castAdd (4 * q + 3 + max 1 E.nScr)
  let rLen : Fin (r + (4 * q + 3 + max 1 E.nScr)) :=
    Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
  expandRCodeWithGrow (fun o => RCode.ofCode (compileCustomOpReloc E q o))
    (fun d => .seq (.grow (lift d)) (.op (Op.bin .sub (lift d) (lift d) rLen))) lift c

private theorem compileCustomOpReloc_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    (q : ℕ) {r : ℕ} {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (o : Op (extendBitOps .standard ops caps?) r) (ho : ¬o.ReadsWidth) :
    ¬(compileCustomOpReloc E q o).ReadsWidth := by
  cases o with
  | const | copy => exact id
  | load _ _ | store _ _ =>
    intro h
    rcases h with h | (h | h)
    · exact shiftAddrCode_not_readsWidth _ _ _ _ h
    · cases h
    · cases h
  | alu f _ _ =>
    cases f with
    | inl g =>
      dsimp only [compileCustomOpReloc, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
        Basis.ReadsWidth] at ho ⊢
      exact ho
    | inr i =>
      exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearScratchCode_not_readsWidth _ _ _⟩

theorem compileCodeReloc_not_readsWidth {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) (hc : ¬c.ReadsWidth) :
    ¬(compileCodeReloc E q c).ReadsWidth :=
  expandCode_not_readsWidth (compileCustomOpReloc_not_readsWidth E q) hc

theorem compileRCodeReloc_not_readsWidth {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : RCode (extendBitOps .standard ops caps?) r) (hc : ¬c.ReadsWidth) :
    ¬(compileRCodeReloc E q c).ReadsWidth :=
  expandRCodeWithGrow_not_readsWidth
    (fun o ho => (RCode.readsWidth_ofCode _).not.mpr (compileCustomOpReloc_not_readsWidth E q o ho))
    (fun _ => not_or.mpr ⟨id, Op.readsWidth_bin _ _ _ _⟩) hc

/-- Relocated machine-state embedding inserting read-only table memory at `[base, base + len)`
and storing `bank.relocEnv base len` in fresh registers. -/
@[expose] def relocEmb {S : StorageBackend} {q r : ℕ} (E : LookupEmitter S)
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) :
    Data (r + (4 * q + 3 + max 1 E.nScr)) :=
  { embedData (Fin.append (bank.relocEnv base len) (fun _ => 0)) x with
    mem := memInsert base len tabMem x.mem }

/-- `relocEmb` preserves original client registers at `Fin.castAdd`. -/
@[simp] theorem relocEmb_regs_castAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) :
    (relocEmb E bank base len tabMem x).regs (Fin.castAdd (4 * q + 3 + max 1 E.nScr) i) =
      x.regs i := by
  simp [relocEmb, embedData]

/-- `relocEmb` stores `bank.env`, `[base, len]`, and zeroed scratch at `Fin.natAdd`. -/
@[simp] theorem relocEmb_regs_natAdd {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r)
    (u : Fin (4 * q + 3 + max 1 E.nScr)) :
    (relocEmb E bank base len tabMem x).regs (Fin.natAdd r u) =
      Fin.append (Fin.append bank.env ![base, len]) (fun _ => 0) u := by
  simp [relocEmb, TableBank.relocEnv]

/-- `relocEmb` inserts `tabMem` over `[base, base + len)` into memory. -/
@[simp] theorem relocEmb_mem {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) :
    (relocEmb E bank base len tabMem x).mem = memInsert base len tabMem x.mem := by
  simp [relocEmb]

/-- Updating client register `d` via `Fin.castAdd` commutes with `relocEmb`. -/
theorem relocEmb_set {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (z : Data r) (d : Fin r) (v : ℕ) :
    (relocEmb E bank base len tabMem z).set (Fin.castAdd (4 * q + 3 + max 1 E.nScr) d) v =
      relocEmb E bank base len tabMem (z.set d v) :=
  Data.ext (by
    have h := congrArg Data.regs
      (embedData_set
        (Fin.append (bank.relocEnv base len) (fun _ : Fin (max 1 E.nScr) => 0)) z d v).symm
    simpa [relocEmb, Data.set] using h) rfl

private theorem relocEmb_holds {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (t : Cond r) (z : Data r) :
    (t.rename (Fin.castAdd (4 * q + 3 + max 1 E.nScr))).Holds
      (relocEmb E bank base len tabMem z) ↔ t.Holds z := by
  cases t <;> simp [Cond.Holds, Cond.rename, relocEmb, embedData]

private theorem relocEmb_reset_s0 {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (addr : ℕ) :
    ((relocEmb E bank base len tabMem x).set
      (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) addr).set
      (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0 =
      relocEmb E bank base len tabMem x := by
  let s0 : Fin (r + (4 * q + 3 + max 1 E.nScr)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
  change ((relocEmb E bank base len tabMem x).set s0 addr).set s0 0 =
    relocEmb E bank base len tabMem x
  have hs0 : (relocEmb E bank base len tabMem x).regs s0 = 0 :=
    (relocEmb_regs_natAdd E bank base len tabMem x _).trans (Fin.append_right _ _ _)
  rw [Data.set_set, ← hs0, Data.set_eq_self]

private theorem reloc_shift_seq_const {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x y : Data r) (aReg : Fin r)
    (mid : Code .standard (r + (4 * q + 3 + max 1 E.nScr)))
    {z : Data (r + (4 * q + 3 + max 1 E.nScr))}
    (hfit : Fits w (shiftAddr base len (x.regs aReg)))
    (hmid : ExecBounded w L' mid
      ((relocEmb E bank base len tabMem x).set
        (Fin.natAdd r (Fin.natAdd (4 * q + 3)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩))
        (shiftAddr base len (x.regs aReg))) z 1)
    (heq : z.set (Fin.natAdd r (Fin.natAdd (4 * q + 3)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0 =
      relocEmb E bank base len tabMem y) :
    ExecBounded w L'
      (.seq (shiftAddrCode (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg)
          (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2))))
          (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2))))
          (Fin.natAdd r (Fin.natAdd (4 * q + 3)
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)))
        (.seq mid (.op (.const (Fin.natAdd r (Fin.natAdd (4 * q + 3)
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)) 0))))
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y) 5 := by
  have hxa : (relocEmb E bank base len tabMem x).regs
      (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg) = x.regs aReg :=
    relocEmb_regs_castAdd E bank base len tabMem x aReg
  have hs := shiftAddrCode_execBounded (L := L')
    (Fin.castAdd (4 * q + 3 + max 1 E.nScr) aReg)
    (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2))))
    (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2))))
    (Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩))
    (relocEmb E bank base len tabMem x) base len (by simp) (by simp) (by simpa [hxa] using hfit)
  exact heq ▸ (hxa ▸ hs).seq (hmid.seq (ExecBounded.const (fits_zero w)))

private theorem reloc_load_step {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (aReg d : Fin r)
    (ha_lt : shiftAddr base len (x.regs aReg) < L')
    (hfit : Fits w (shiftAddr base len (x.regs aReg))) :
    let nExtra := max 1 E.nScr
    let lift := Fin.castAdd (4 * q + 3 + nExtra)
    let rBase : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + nExtra)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    ExecBounded w L' (.seq (shiftAddrCode (lift aReg) rBase rLen s0)
        (.seq (.op (.load (lift d) s0)) (.op (.const s0 0))))
      (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem (x.set d (x.mem (x.regs aReg)))) 5 := by
  intro nExtra lift rBase rLen s0
  let x1 := (relocEmb E bank base len tabMem x).set s0 (shiftAddr base len (x.regs aReg))
  refine reloc_shift_seq_const E bank base len tabMem x _ aReg (.op (.load (lift d) s0))
    (z := x1.set (lift d) (x.mem (x.regs aReg))) hfit ?_ ?_
  · have hmem : x1.mem (x1.regs s0) = x.mem (x.regs aReg) := by
      simp only [x1, Data.set_mem, Data.set_regs, Function.update_self, relocEmb_mem,
        memInsert_shiftAddr]
    exact hmem ▸ ExecBounded.load (B := .standard) (w := w) (L := L') (d := lift d) (a := s0)
      (x := x1) (by simpa only [x1, Data.set_regs, Function.update_self] using ha_lt)
  · have hcomm : (x1.set (lift d) (x.mem (x.regs aReg))).set s0 0 =
        (x1.set s0 0).set (lift d) (x.mem (x.regs aReg)) :=
      Data.ext (Function.update_comm (Fin.castAdd_ne_natAdd d _) _ _ _) rfl
    rw [hcomm, relocEmb_reset_s0 E bank base len tabMem x, relocEmb_set]

private theorem reloc_store_step {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (aReg s : Fin r)
    (ha_lt : shiftAddr base len (x.regs aReg) < L')
    (hfit : Fits w (shiftAddr base len (x.regs aReg))) :
    let nExtra := max 1 E.nScr
    let lift := Fin.castAdd (4 * q + 3 + nExtra)
    let rBase : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (0 : Fin 2)))
    let rLen : Fin (r + (4 * q + 3 + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra (Fin.natAdd (4 * q + 1) (1 : Fin 2)))
    let s0 : Fin (r + (4 * q + 3 + nExtra)) := Fin.natAdd r (Fin.natAdd (4 * q + 3)
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩)
    ExecBounded w L' (.seq (shiftAddrCode (lift aReg) rBase rLen s0)
        (.seq (.op (.store s0 (lift s))) (.op (.const s0 0))))
      (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem (x.write (x.regs aReg) (x.regs s))) 5 := by
  intro nExtra lift rBase rLen s0
  let x1 := (relocEmb E bank base len tabMem x).set s0 (shiftAddr base len (x.regs aReg))
  let x2 := x1.write (x1.regs s0) (x1.regs (lift s))
  refine reloc_shift_seq_const E bank base len tabMem x _ aReg (.op (.store s0 (lift s)))
    hfit (ExecBounded.store (B := .standard) (w := w) (L := L') (a := s0) (s := lift s)
      (x := x1) (by simpa only [x1, Data.set_regs, Function.update_self] using ha_lt)) ?_
  have hmem :
      x2.mem = (relocEmb E bank base len tabMem (x.write (x.regs aReg) (x.regs s))).mem := by
    dsimp only [x2, x1, Data.write_mem, Data.set_regs]
    rw [Function.update_self, Function.update_of_ne (Fin.castAdd_ne_natAdd s _),
      relocEmb_regs_castAdd]
    exact memInsert_update_shiftAddr base len tabMem x.mem (x.regs aReg) (x.regs s)
  exact Data.ext (by
      dsimp only [x2, x1, Data.set_regs, Data.write_regs]
      exact congrArg Data.regs (relocEmb_reset_s0 E bank base len tabMem x _))
    hmem

private theorem reloc_shiftAddr_bounds {w L L' base len : ℕ} {x_a : ℕ}
    (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len)) (hx : Fits w x_a) (hb : x_a < L) :
    shiftAddr base len x_a < L' ∧ Fits w (shiftAddr base len x_a) := by
  by_cases ha : x_a < base
  · rw [shiftAddr_lt ha]
    exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hb (Nat.le_add_right _ _)) hL_le, hx⟩
  · rw [shiftAddr_ge (Nat.not_lt.mp ha)]
    exact ⟨(Nat.add_lt_add_right hb len).trans_le hL_le, (Nat.add_lt_add_right hb len).trans hL_fit⟩

private theorem relocEmb_tab_rep {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ)
    (hrep : bank.Rep tabMem) (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (x : Data r) : bank.Rep (relocEmb E bank base len tabMem x).mem := fun i₀ k x₀ hk => by
  dsimp only [relocEmb]
  rw [S.read_congr (hok.2 i₀).2.1.1
    ((prefixIndex_lt hk x₀.isLt).trans_eq (hok.2 i₀).2.2.1.symm) fun a ha =>
    memInsert_tab (len := len) tabMem x.mem (hreg a (Set.mem_iUnion.mpr ⟨i₀, ha⟩)).1
      (hreg a (Set.mem_iUnion.mpr ⟨i₀, ha⟩)).2]
  exact hrep i₀ k x₀ hk

private theorem relocEmb_mem_bounded {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) {base len : ℕ} (tabMem : ℕ → ℕ)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    {x : Data r} (hx : x.Bounded w) (a : ℕ) :
    Fits w ((relocEmb E bank base len tabMem x).mem a) := by
  dsimp only [relocEmb]
  unfold memInsert
  split_ifs with h1 h2
  · exact hx.2 a
  · exact htab_bd a (Nat.not_lt.mp h1) h2
  · exact hx.2 (a - len)

private theorem relocEnv_env_layout {S : StorageBackend} {q : ℕ} (bank : TableBank S q)
    (base len : ℕ) (i : Fin q) (j : Fin 4) :
    (bank.relocEnv base len) ⟨4 * i.val + j.val, by omega⟩ =
      tableLayoutWords (bank.layouts i) j := by
  rw [show (⟨4 * i.val + j.val, by omega⟩ : Fin (4 * q + 3)) =
      Fin.castAdd 2 (Fin.castAdd 1 ⟨4 * i.val + j.val, by omega⟩) from rfl,
    TableBank.relocEnv, Fin.append_left]
  exact bank.env_layout i j

private theorem relocEnv_env_end {S : StorageBackend} {q : ℕ} (bank : TableBank S q)
    (base len : ℕ) :
    (bank.relocEnv base len) ⟨4 * q, by omega⟩ = bank.tableEnd := by
  rw [show (⟨4 * q, by omega⟩ : Fin (4 * q + 3)) =
      Fin.castAdd 2 (Fin.natAdd (4 * q) 0) from rfl,
    TableBank.relocEnv, Fin.append_left]
  exact bank.env_end

private theorem reloc_aluInr_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hfl : Fits w len)
    {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (Sum.inr i)) → Fin r}
    {x y : Data r} (hx : x.Bounded w)
    (ho : Op.eval w (Op.alu (.inr i) d args : Op (extendBitOps .standard ops caps?) r) x =
      some y) :
    ExecBounded w L' (compileCustomOpReloc E q (Op.alu (.inr i) d args))
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y)
      (max 5 (E.cost + max 1 E.nScr)) := by
  have hym := customOp_eval_mem_eq ho
  have halu := compileAluLookup_execBounded E bank hops hcaps hok (bank.relocEnv base len)
    (bank.relocEnv_bounded hok hfb hfl) (by omega)
    (relocEnv_env_layout bank base len) (relocEnv_env_end bank base len)
    (le_max_right 1 E.nScr) (relocEmb_tab_rep E bank hok tabMem hrep hreg x)
    (relocEmb_mem_bounded E bank tabMem htab_bd hx) hx ho
  have heq : { embedData (Fin.append (bank.relocEnv base len) fun _ => 0) y with
      mem := (relocEmb E bank base len tabMem x).mem } = relocEmb E bank base len tabMem y :=
    Data.ext rfl (by simp [relocEmb, hym])
  exact heq ▸ (halu.mono_bound hle).mono (le_max_right 5 _)

/-- Bounded relocated execution of a single `extendBitOps` instruction under `relocEmb`. -/
theorem reloc_op_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hfl : Fits w len) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {o : Op (extendBitOps .standard ops caps?) r} {x y : Data r}
    (hx : x.Bounded w) (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    y.Bounded w ∧ ExecBounded w L' (compileCustomOpReloc E q o)
      (relocEmb E bank base len tabMem x) (relocEmb E bank base len tabMem y)
      (max 5 (E.cost + max 1 E.nScr)) := by
  refine ⟨(Exec.op ho).bounded hx, ?_⟩
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at ho
    split_ifs at ho with hv
    obtain rfl := Option.some.inj ho
    exact (relocEmb_set E bank base len tabMem x d v) ▸ (ExecBounded.const hv).mono (by omega)
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    have hxs := relocEmb_regs_castAdd E bank base len tabMem x s
    rw [← relocEmb_set E bank base len tabMem x d (x.regs s), ← hxs]
    exact ExecBounded.copy.mono (by omega)
  | load d a =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    obtain ⟨hsh_lt, hfit_a⟩ := reloc_shiftAddr_bounds (base := base) hL_le hL_fit (hx.1 a) hb
    exact (reloc_load_step E bank base len tabMem x a d hsh_lt hfit_a).mono (by omega)
  | store a s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    obtain ⟨hsh_lt, hfit_a⟩ := reloc_shiftAddr_bounds (base := base) hL_le hL_fit (hx.1 a) hb
    exact (reloc_store_step E bank base len tabMem x a s hsh_lt hfit_a).mono (by omega)
  | alu f d args =>
    cases f with
    | inl g =>
      have ho' := lift_stdAlu_eval (B := .standard) (Fin.castAdd (4 * q + 3 + max 1 E.nScr))
        (relocEmb E bank base len tabMem) (relocEmb_set E bank base len tabMem x)
        (show (Op.alu g d args : Op .standard r).eval w x = some y from ho)
      exact (ExecBounded.op (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) ho').mono
        (Nat.le_trans (by decide) (le_max_left 5 _))
    | inr i =>
      exact reloc_aluInr_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg hfb hfl
        hx ho

/-- Cast the relocated single-step cost upper bound `max 5 (E.cost + max 1 E.nScr)` into `ℝ≥0∞`. -/
theorem reloc_cost_cast {S : StorageBackend} (E : LookupEmitter S) :
    ((max 5 (E.cost + max 1 E.nScr) : ℕ) : ℝ≥0∞) =
      max (5 : ℝ≥0∞) ((E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞)) := by
  rcases le_total 5 (E.cost + max 1 E.nScr) with h | h
  · have h' : (5 : ℝ≥0∞) ≤ (E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h
    simp [h, h']
  · have h' : (E.cost : ℝ≥0∞) + ((max 1 E.nScr : ℕ) : ℝ≥0∞) ≤ 5 := by exact_mod_cast h
    simp [h, h']

theorem compileCodeReloc_execBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hx : x.Bounded w) (h : ExecBounded w L c x y T) :
    ExecBounded w L' (compileCodeReloc E q c) (relocEmb E bank base len tabMem x)
      (relocEmb E bank base len tabMem y) (max 5 (E.cost + max 1 E.nScr) * T) := by
  have hfl : Fits w len := (Nat.le_add_left len L).trans_lt hL_fit
  exact (expandCode_execBounded_inv (relocEmb E bank base len tabMem)
    (fun z => z.Bounded w) (fun _ => True) (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun t z => relocEmb_holds E bank base len tabMem t z)
    (fun o z u _ hb hz ho =>
      let ⟨hu, hstep⟩ := reloc_op_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg
        hfb hfl hL_le hL_fit hz hb ho
      ⟨hstep, hu⟩)
    (Code.allOps_true c) hx h).1

theorem compileCodeReloc_execRandBounded {S : StorageBackend} (E : LookupEmitter S) {q r w L L' : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {base len : ℕ} (tabMem : ℕ → ℕ) (hrep : bank.Rep tabMem)
    (htab_bd : ∀ a, base ≤ a → a < base + len → Fits w (tabMem a))
    (hle : bank.tableEnd ≤ L') (hreg : ∀ a ∈ bank.region, base ≤ a ∧ a < base + len)
    (hfb : Fits w base) (hL_le : L + len ≤ L') (hL_fit : Fits w (L + len))
    {c : Code (extendBitOps .standard ops caps?) r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (hx : x.Bounded w) (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded w L' (compileCodeReloc E q c) (relocEmb E bank base len tabMem x) m' ∧
      (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map (relocEmb E bank base len tabMem) ∧
      (ProbComp.expect m' fun z => (z.2 : ℝ≥0∞)) ≤
        (max 5 (E.cost + max 1 E.nScr) : ℝ≥0∞) *
          (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) := by
  have hfl : Fits w len := (Nat.le_add_left len L).trans_lt hL_fit
  obtain ⟨m', hm', hev, hexp, _⟩ := expandCode_execRandBounded_inv (relocEmb E bank base len tabMem)
    (fun z => z.Bounded w) (fun _ => True)
    (Nat.le_trans (by decide) (le_max_left 5 _))
    (fun z i v => (relocEmb_set E bank base len tabMem z i v).symm)
    (fun z dst src v hz hv => hz.set (lt_of_le_of_lt hv (hz.1 src)))
    (fun o z u _ hb hz ho =>
      let ⟨hu, hstep⟩ := reloc_op_execBounded E bank hops hcaps hok tabMem hrep htab_bd hle hreg
        hfb hfl hL_le hL_fit hz hb ho
      ⟨hstep, hu⟩)
    (Code.allOps_true c) hx h
  exact ⟨m', hm', hev, (reloc_cost_cast E).symm ▸ hexp⟩

end Cslib.WordRAM.FourRussians
