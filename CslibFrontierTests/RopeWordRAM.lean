/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Rope.WordRAM.Get

/-!
# Rope lookup on the word RAM

`getCode` runs on a height-two rope stored at concrete addresses. A successful lookup that turns
right at every node takes exactly the proved bound `14 * height + 14`. An index past the end and
the empty rope report a miss. A stale cached length is followed, as `Rope.get?` follows it.
-/

set_option linter.hashCommand false

namespace CslibFrontierTests.RopeWordRAM

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Rope.WordRAM

private def sample : Rope ℕ :=
  .node 5 2 (.leaf [10, 11]) (.node 3 1 (.leaf [12]) (.leaf [13, 14]))

/-- `sample` with the root at `0`, its leaves at `5` and `14`, `17`, and the inner node at `9`. -/
private def sampleMem : List ℕ :=
  [2, 5, 2, 5, 9, 1, 2, 10, 11, 2, 3, 1, 14, 17, 1, 1, 12, 1, 2, 13, 14]

private def start (mem : List ℕ) (i : ℕ) : Data 10 :=
  ⟨![0, i, 0, 0, 0, 0, 0, 0, 0, 0], fun a => mem.getD a 0⟩

example : Encodes 21 (fun a => sampleMem.getD a 0) 0 sample := by
  simp only [sample, Encodes, sampleMem]; decide

-- Index 4 turns right twice and is found: exactly `14 * 2 + 14` instructions.
#guard match getCode.eval 8 4 (start sampleMem 4) with
  | some (y, t) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 14 && t == 42
  | none => false

-- Index 0 turns left once and stops at the first leaf.
#guard match getCode.eval 8 4 (start sampleMem 0) with
  | some (y, t) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 10 && t == 24
  | none => false

-- Index 7 is past the end: a miss, with `rVal` left at `0`.
#guard match getCode.eval 8 4 (start sampleMem 7) with
  | some (y, t) => y.regs GetReg.rFound == 0 && y.regs GetReg.rVal == 0 && t == 40
  | none => false

-- The empty rope is a miss after the initialization and the loop exit.
#guard match getCode.eval 8 4 (start [0, 0] 0) with
  | some (y, t) => y.regs GetReg.rFound == 0 && t == 9
  | none => false

/-- The left child caches length `1` but holds two elements. -/
private def stale : Rope ℕ := .node 3 2 (.node 1 1 (.leaf [10]) (.leaf [11])) (.leaf [12])

private def staleMem : List ℕ :=
  [2, 3, 2, 5, 16, 2, 1, 1, 10, 13, 1, 1, 10, 1, 1, 11, 1, 1, 12]

example : Encodes 19 (fun a => staleMem.getD a 0) 0 stale := by
  simp only [stale, Encodes, staleMem]; decide

example : stale.get? 1 = some 12 ∧ stale.toList[1]? = some 11 := by decide

-- The program follows the cached length, as `Rope.get?` does.
#guard match getCode.eval 8 4 (start staleMem 1) with
  | some (y, _) => y.regs GetReg.rFound == 1 && y.regs GetReg.rVal == 12
  | none => false

end CslibFrontierTests.RopeWordRAM
