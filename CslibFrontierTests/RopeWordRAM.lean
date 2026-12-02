/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Rope.WordRAM.Get
import CslibFrontier.DataStructure.Rope.WordRAM.OfList
import CslibFrontier.DataStructure.Rope.WordRAM.ToList

/-!
# Rope lookup, traversal and construction on the word RAM

`getCode` runs on a height-two rope stored at concrete addresses. A successful lookup that turns
right at every node takes exactly the proved bound `14 * height + 14`. An index past the end and
the empty rope report a miss. A stale cached length is followed, as `Rope.get?` follows it.

`toListCode` writes the same rope's elements in order, with a stack of three words, and stays
within `21 * records + 7 * length + 10`. A stale cached length does not affect the traversal.

`ofListCode` builds ropes from input blocks within `7 * n + 113 * k + 17` instructions, and
`toListCode` reads the elements back. The records end at `A + n + 7 * k - 5`, the input is
unchanged, and both stacks stay within `2 * ⌈log₂ k⌉ + 1` entries.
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

/-! ### Traversal -/

private def traversal (mem : List ℕ) : Data 14 :=
  ⟨![0, 40, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], fun a => mem.getD a 0⟩

-- Five records and five elements: `141` instructions against the bound `21 * 5 + 7 * 5 + 10`.
#guard match toListCode.eval 8 20 (traversal sampleMem) with
  | some (y, t) => (List.range 5).map (fun q => y.mem (40 + q)) == sample.toList &&
      y.regs ToListReg.rOut == 45 && t == 141 && records sample = 5
  | none => false

-- The stack stays within `structuralHeight + 1 = 3` words below the output.
#guard match toListCode.eval 8 20 (traversal sampleMem) with
  | some (y, _) => y.mem 32 == 0 && (List.range 30).all fun b => y.mem b == sampleMem.getD b 0
  | none => false

-- The stale length cache is not read: all three elements are written in order.
#guard match toListCode.eval 8 20 (traversal staleMem) with
  | some (y, _) => (List.range 3).map (fun q => y.mem (40 + q)) == stale.toList
  | none => false

-- The empty rope writes nothing.
#guard match toListCode.eval 8 20 (traversal [0, 0]) with
  | some (y, t) => y.regs ToListReg.rOut == 40 && t == 22
  | none => false

/-! ### Construction -/

/-- The input `xs` at address `0`, records from `A`, the task stack at `T` and the subtree stack
at `V`. -/
private def construction (xs : List ℕ) (B A T V : ℕ) : Data 29 :=
  ⟨fun i => [0, xs.length, B, A, T, V].getD i.val 0, fun a => xs.getD a 0⟩

/-- Traverse the rope at `rRoot` with the stack at `S` and the output at `O`. -/
private def readback (y : Data 29) (S O : ℕ) : Data 14 :=
  ⟨fun i => [y.regs OfListReg.rRoot, O, S].getD i.val 0, y.mem⟩

private def roundTrip (xs : List ℕ) (y : Data 29) (S O : ℕ) : Bool :=
  match toListCode.eval 16 200 (readback y S O) with
  | some (z, _) => (List.range xs.length).map (fun q => z.mem (O + q)) == xs
  | none => false

-- Five elements in three chunks: `308` instructions against `7 * 5 + 113 * 3 + 17 = 391`. The
-- records end at `10 + 5 + 7 * 3 - 5`, and the elements read back in order.
#guard match ofListCode.eval 16 100 (construction [10, 11, 12, 13, 14] 2 10 60 80) with
  | some (y, t) => t == 308 && y.regs OfListReg.rF == 31 && y.mem (y.regs OfListReg.rRoot) == 2 &&
      y.mem (y.regs OfListReg.rRoot + 1) == 5 && roundTrip [10, 11, 12, 13, 14] y 32 40 &&
      (List.range 10).all (fun b => y.mem b == [10, 11, 12, 13, 14].getD b 0)
  | none => false

-- The stacks stay within `2 * ⌈log₂ 3⌉ + 1 = 5` entries: ten words of tasks and five of subtrees.
#guard match ofListCode.eval 16 100 (construction [10, 11, 12, 13, 14] 2 10 60 80) with
  | some (y, _) => (List.range 10).all fun b => y.mem (70 + b) == 0 && y.mem (85 + b) == 0
  | none => false

-- Seventeen chunks of one element, with `2 * ⌈log₂ 17⌉ + 1 = 11` stack entries.
#guard match ofListCode.eval 16 200 (construction ((List.range 17).map (· + 100)) 1 20 200 300) with
  | some (y, t) => t ≤ 7 * 17 + 113 * 17 + 17 && y.regs OfListReg.rF == 20 + 17 + 7 * 17 - 5 &&
      roundTrip ((List.range 17).map (· + 100)) y 400 420 &&
      (List.range 50).all fun b => y.mem (222 + b) == 0 && y.mem (311 + b) == 0
  | none => false

-- The empty input is one empty record at `10`, in `17` instructions.
#guard match ofListCode.eval 16 100 (construction [] 3 10 60 80) with
  | some (y, t) => t == 17 && y.regs OfListReg.rRoot == 10 && y.regs OfListReg.rF == 12 &&
      y.mem 10 == 0 && y.mem 11 == 0
  | none => false

end CslibFrontierTests.RopeWordRAM
