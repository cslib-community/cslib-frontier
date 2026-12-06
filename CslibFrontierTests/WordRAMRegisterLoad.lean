/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.RegisterLoad

/-! Load two words into nonconsecutive destinations and preserve an unrelated register. -/

open Cslib.WordRAM

example :
    let x : Data 5 := ⟨![1, 1, 0, 7, 0], fun a => if a = 1 then 4 else 6⟩
    ((RegisterLoad.code (0 : Fin 5) 1 ![4, 2]).eval 3 0 x).map
      (fun (y, ticks) => (y.regs 0, y.regs 4, y.regs 2, y.regs 3, y.mem 1, ticks)) =
        some (3, 4, 6, 7, 4, 5) := by
  decide
