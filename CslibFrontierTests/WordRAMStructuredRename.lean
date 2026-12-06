/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

import CslibFrontier.Computability.WordRAM.Structured.FastEval

/-! # Register renaming on generic Word-RAM programs -/

namespace CslibFrontierTests.WordRAMStructuredRename

open Cslib.WordRAM

-- Existing Word-RAM programs can use the constructor arguments by name.
example {B : Basis} {r : ℕ} (a b : Code B r) (t : Cond r) :
    Code.branch (c := t) (pos := Code.seq (c₁ := a) (c₂ := b)) (neg := Code.loop (c := t) b) =
      Cslib.Program.Code.branch t (.seq a b) (.loop t b) := rfl

private def copyUntilEqual : Cslib.Program.Code (GenericOp .standard 2) (Cond 2) :=
  .loopUntil (.eq 0 1) (.op (.inl (.copy 0 1)))

/-- A two-register routine run on registers 1 and 2, starting with distinct values, executes
one iteration and the exit test. Its caller retains the other registers and memory. -/
example (x : Data 3) (hdiff : x.regs 1 ≠ x.regs 2) :
    Cslib.Program.Exec (instructionSet 8 .standard 3)
      (copyUntilEqual.map (GenericOp.rename Fin.succ) (Cond.rename Fin.succ))
      x (((x.comap Fin.succ).set 0 (x.regs 2)).extend Fin.succ x) 4 :=
  Exec.rename (Fin.succ_injective 2) <| .loopUntil_iter hdiff (.op rfl) (.loopUntil_exit rfl)

/-- A shared program renames the destination and bound register of a random draw. -/
example : ((Code.rand 0 1 : Code .standard 2).map
    (GenericOp.rename Fin.succ) (Cond.rename Fin.succ)) = .op (.inr (1, 2)) := rfl

-- Compiled evaluation uses the array-backed interpreter. The initially false until test needs
-- one iteration of fuel, and the zero-cost empty statement leaves the total at four.
private def dirty : Data 2 := ⟨fun i => i.val, fun _ => 17⟩

private def copyAndSkip : Code .standard 2 := .seq copyUntilEqual .skip

set_option linter.hashCommand false

#guard (copyAndSkip.eval 8 0 dirty).isNone
#guard (copyAndSkip.eval 8 1 dirty).map (fun (x, t) => (x.regs 0, x.mem 0, t)) == some (1, 17, 4)
#guard ((Code.rand 0 1 : Code .standard 2).eval 8 1 dirty).isNone

end CslibFrontierTests.WordRAMStructuredRename
