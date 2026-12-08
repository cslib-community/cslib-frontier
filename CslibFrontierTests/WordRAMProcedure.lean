/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.Recursive.Fibonacci
import CslibFrontier.Algorithms.WordRAM.Recursive.Reverse
import CslibFrontier.Computability.WordRAM.Procedure.Compile
import CslibFrontier.Computability.WordRAM.Procedure.Notation

/-!
# Saved registers and shared memory across recursive calls

Compute inclusive prefix sums during return from a recursive descent. Memory address zero
holds the input length. Array cells start at one. The frame stack begins immediately after
the array and can start dirty. A non-tail caller must recover its index and see its child's
updates. This exercises the interaction between effects and nested returns.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMProcedure

open Cslib.WordRAM Cslib.WordRAM.Procedure

private abbrev idx : Fin 5 := 0
private abbrev sum : Fin 5 := 1
private abbrev tmp : Fin 5 := 2
private abbrev one : Fin 5 := 3
private abbrev stackBase : Fin 5 := 4

private def prefixSums : Body 5 := proc[
  if idx < one then [ return ] else [
    call [ idx ← idx - one ];
    tmp ← *idx; sum ← sum + tmp; *idx ← sum; return ] ]

private def prefixCode : Code .standard 13 :=
  let init : Code .standard 5 := ram[
    idx ← #0; idx ← *idx; sum ← #0; one ← #1; stackBase ← idx + one ]
  .seq (init.rename userReg) (prefixSums.compile (Fin.castAddEmb 4) stackBase)

/-- Execute the assembled code, observing the total and the halt-inclusive clock. -/
private def runPrefix (w : ℕ) (input : List ℕ) :=
  run w (prefixCode.program (userReg sum)) 256 (.init input)

example : (runPrefix 4 [1, 1, 1]).map Prod.fst = some 3 := by decide +kernel
example : runPrefix 3 [1, 1, 1] = none := by decide +kernel

private def dirtyInput : Data 13 where
  regs _ := 15
  mem a := if a < 4 then (Data.init (r := 13) [2, 3, 5]).mem a else 15

example : ((prefixCode.eval 4 20 dirtyInput).map fun (z, _) =>
    ([z.mem 1, z.mem 2, z.mem 3], z.regs topReg, z.mem 10)) = some ([2, 5, 10], 0, 15) := by
  decide +kernel

open Cslib.Algorithms.WordRAM

-- The same input and clock succeed with three bits. With two bits, the frame reaches address 4.
example : run 3 RecursiveFibonacci.program 100 (.init [2]) = some (1, 93) := by decide +kernel
example : run 2 RecursiveFibonacci.program 100 (.init [2]) = none := by decide +kernel

-- An empty array returns its original header without entering the swap code.
example : run 4 RecursiveReverse.program 21 (.init []) = some (0, 21) := by decide +kernel

end CslibFrontierTests.WordRAMProcedure
