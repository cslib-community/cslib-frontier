/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.BoundedWordScan

/-!
The scans start with arbitrary scratch registers. Two 2-bit words meet the individual limit
but exceed both the total budget and the word width, and a trailing zero preserves rejection.
-/

open Cslib.WordRAM Cslib.WordRAM.BoundedWordScan
open Cslib.WordRAM.BoundedWordScan.Reg

example :
    let x : Data 8 := ⟨![0, 3, 3, 3, 3, 3, 3, 0], fun addr => if addr < 2 then 3 else 0⟩
    ((boundCode.eval 2 4 x).map fun (y, ticks) =>
      (y.regs src, y.regs len, y.regs cap, y.regs verdict, ticks)) = some (0, 3, 3, 1, 26) ∧
      ((sumCode.eval 2 4 x).map fun (y, ticks) =>
        (y.regs verdict, y.regs cap, y.mem 0, y.mem 1, ticks)) = some (0, 0, 3, 3, 29) := by
  decide

example : (initial 2 2 0 (fun _ => 0)).Bounded 2 ∧ ¬ Fits 2 (2 + 2) :=
  ⟨initial_bounded _ (by decide) (by decide) (by decide) (fun _ => fits_zero 2), by decide⟩
