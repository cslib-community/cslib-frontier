/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Access
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Actual guarded CountPrime residue reads

Both native coordinate comparisons run before a real row-major source read. A padded cell
uses the runtime modulus as an out-of-range key, causing the subsequent actual coefficient
loop to write zeros. BC transposition is part of the real address computation.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM

/-- Execute both real padding guards and the admitted source read, or select the padding
sentinel. Even invalid coordinates never cause an unchecked source-memory access. -/
theorem exec_matrixResidue {w : ℕ} (transpose : Bool) (x : Data 128)
    (hw : Fits w (x.regs Reg.residueSource + x.regs Reg.side * x.regs Reg.side +
      x.regs Reg.modulus)) :
    ∃ y, ExecWithin w (matrixResidue transpose) x y 8 ∧ y.mem = x.mem ∧
      y.regs Reg.residue =
        (if x.regs Reg.row < x.regs Reg.side ∧ x.regs Reg.column < x.regs Reg.side then
          x.mem (x.regs Reg.residueSource +
            if transpose then x.regs Reg.column * x.regs Reg.side + x.regs Reg.row
            else x.regs Reg.row * x.regs Reg.side + x.regs Reg.column)
        else x.regs Reg.modulus) ∧
      ∀ i, i ≠ Reg.address → i ≠ Reg.temporary → i ≠ Reg.residue → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold matrixResidue
  wram_exec
  · wram_call (exec_readResidue transpose x ‹x.regs Reg.row < x.regs Reg.side› hc (by fits))
      with y ⟨hm, hv, hregs⟩
    exact ⟨by omega, hm,
      by simpa only [‹x.regs Reg.row < x.regs Reg.side›, hc, and_self, ite_true] using hv, hregs⟩
  · exact ⟨rfl, by wram_simp [hc, and_false, ite_false],
      fun _ _ _ hi => Function.update_of_ne hi _ _⟩
  · exact ⟨rfl, by wram_simp [hc, false_and, ite_false],
      fun _ _ _ hi => Function.update_of_ne hi _ _⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
