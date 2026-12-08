/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Frames
public import CslibFrontier.Computability.WordRAM.Procedure.Syntax

/-!
# Compiling recursive procedures to structured RAM code

The program counter in the dispatcher is one plus the table index. Zero signals a root return.
A tail call merely writes the entry label. A call writes a frame before argument preparation,
and a nonroot return restores its saved label and selected registers. The dispatcher compares
labels with a static chain of register tests. At most three instructions per table entry suffice
to enter the selected block.

## Main definitions

* `Block.emit` translates one block. `dispatch` selects a block by its one-based phase.
* `Body.loop` runs the dispatcher until a root return sets the phase to zero.

## Main results

* `execWithin_dispatch` extends an execution of the selected block to the whole dispatcher.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {k r w : ℕ}

/-- Emit the code for one block, using physical phase zero as the root-exit sentinel. -/
@[expose] def Block.emit (saved : Fin k ↪ Fin r) : Block r → Code .standard (r + 8)
  | .ret => .branch (.eq topReg zeroReg) (.op (.const phaseReg 0)) (popFrame saved)
  | .tail => .op (.const phaseReg 1)
  | .exec code next => .seq (code.rename userReg) (next.emit saved)
  | .branch test yes no => .branch (test.rename userReg) (yes.emit saved) (no.emit saved)
  | .call prepare label => .seq (pushFrame saved (label + 1))
      (.seq (prepare.rename userReg) (.op (.const phaseReg 1)))

/-- Test the labels in a table starting at the physical phase `start`. -/
@[expose] def dispatchFrom (saved : Fin k ↪ Fin r) (start : ℕ) :
    List (Block r) → Code .standard (r + 8)
  | [] => .skip
  | b :: bs => .seq (.op (.const testReg start)) (.branch (.eq phaseReg testReg)
      (b.emit saved) (dispatchFrom saved (start + 1) bs))

/-- Dispatch on a one-based runtime phase. -/
abbrev dispatch (saved : Fin k ↪ Fin r) := dispatchFrom saved 1

/-- Fixed procedure controller, independent of the input, word width and available depth. -/
@[expose] def Body.loop (saved : Fin k ↪ Fin r) (root : Body r) : Code .standard (r + 8) :=
  .loop (.lt zeroReg phaseReg) (dispatch saved root.blocks)

private theorem execWithin_dispatchFrom (saved : Fin k ↪ Fin r) (start : ℕ)
    {table : List (Block r)} {i : ℕ} {b : Block r} {u z : Data (r + 8)} {T : ℕ}
    (idx : table[i]? = some b) (phase : u.regs phaseReg = start + i)
    (fit : Fits w (start + i))
    (run : ExecWithin w (b.emit saved) (u.set testReg (start + i)) z T) :
    ExecWithin w (dispatchFrom saved start table) u z (3 * i + 2 + T) := by
  induction table generalizing i start u with
  | nil => simp at idx
  | cons head rest ih =>
    have write : ExecWithin (B := .standard) w (.op (.const testReg start)) u
        (u.set testReg start) 1 := .const (fit.of_le (by lia))
    have hp : (u.set testReg start).regs phaseReg = start + i :=
      (Data.set_regs_of_ne (by simp [Fin.ext_iff]) _).trans phase
    have ht : (u.set testReg start).regs testReg = start := Data.set_regs_self _ _ _
    cases i with
    | zero =>
      obtain rfl : head = b := Option.some.inj idx
      have hc : (Cond.eq phaseReg testReg).Holds (u.set testReg start) := hp.trans ht.symm
      exact (write.seq (ExecWithin.branch_pos hc run)).mono (by simp; lia)
    | succ i =>
      have hc : ¬(Cond.eq phaseReg testReg).Holds (u.set testReg start) := by
        change (u.set testReg start).regs phaseReg ≠ (u.set testReg start).regs testReg
        lia
      have offset : start + 1 + i = start + (i + 1) := by lia
      have step := ih (u := u.set testReg start) (start + 1) idx (hp.trans offset.symm)
        (offset ▸ fit) (by simpa only [offset, Data.set_set] using run)
      exact (write.seq (ExecWithin.branch_neg hc step)).mono (by lia)

/-- An execution of the selected block after installing its test label extends to a dispatcher
execution, paying three instructions per skipped entry and two for the match. -/
theorem execWithin_dispatch {saved : Fin k ↪ Fin r} {table : List (Block r)}
    {i : ℕ} {b : Block r} {u z : Data (r + 8)} {T : ℕ}
    (idx : table[i]? = some b) (phase : u.regs phaseReg = i + 1)
    (fit : Fits w (i + 1))
    (run : ExecWithin w (b.emit saved) (u.set testReg (i + 1)) z T) :
    ExecWithin w (dispatch saved table) u z (3 * i + 2 + T) := by
  apply execWithin_dispatchFrom saved 1 idx
  · simpa [Nat.add_comm] using phase
  · simpa [Nat.add_comm] using fit
  · simpa [Nat.add_comm] using run

end Cslib.WordRAM.Procedure
