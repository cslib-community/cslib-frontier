/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.RecordTally

/-!
Tally a repeated address below the stream and an address above it whose counter only has room
for its single increment. The stream itself is preserved.
-/

open Cslib.WordRAM

example :
    let mem (a : ℕ) := if a = 0 then 2 else if a = 4 ∨ a = 6 then 6 else 0
    (RecordTally.code.eval 3 4 (RecordTally.initial 2 3 mem)).map
      (fun (y, ticks) => (y.mem 0, y.mem 2, y.mem 3, y.mem 4, y.mem 6, ticks)) =
        some (4, 0, 0, 6, 7, 26) := by
  decide
