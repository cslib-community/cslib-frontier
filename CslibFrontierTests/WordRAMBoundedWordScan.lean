/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.BoundedWordScan

/-! Two 2-bit words each meet the limit 3, but their sum exceeds the budget and the word width. -/

open Cslib.WordRAM Cslib.WordRAM.BoundedWordScan
open Cslib.WordRAM.BoundedWordScan.Reg

example :
    let x := initial 0 2 3 fun addr => if addr < 2 then 3 else 0
    ((boundCode.eval 2 3 x).map fun (y, _) => y.regs verdict) = some 1 ∧
      ((sumCode.eval 2 3 x).map fun (y, ticks) =>
        (y.regs verdict, y.regs cap, y.mem 0, y.mem 1, decide (ticks ≤ 23))) =
          some (0, 0, 3, 3, true) := by
  decide
