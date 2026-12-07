/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

import CslibFrontier.Algorithms.WordRAM.BinarySearch

/-!
# Self-tail calls in WordRAM bisection

The procedure emits the original instruction tree for every probe. Concrete runs exercise
both recursive branches at an interval whose endpoints fit but whose sum overflows.
-/

namespace CslibFrontierTests.WordRAMTailProcedure

open Cslib.WordRAM Cslib.Algorithms.WordRAM.BinarySearch

-- Opening procedure notation must leave ordinary identifiers available.
example (constants into compiling_to : ℕ) : constants + into + compiling_to =
    constants + into + compiling_to := rfl

example {r : ℕ} (lo hi mid res zero one : Fin r) (probe : Code .standard r) :
    bisectCode lo hi mid res zero one probe = ram[
      while lo < hi do [
        mid ← hi - lo; mid ← mid >>> one; mid ← lo + mid; ⟪probe⟫;
        if zero < res then [ lo ← mid + one ] else [ hi ← mid ] ] ] := rfl

private abbrev mid : Fin 7 := 2
private abbrev res : Fin 7 := 3
private abbrev cutoff : Fin 7 := 6

private def probe : Code .standard 7 :=
  ram[ if mid < cutoff then [ res ← #1 ] else [ res ← #0 ] ]

private def search (lo hi k : ℕ) :=
  (Code.eval 4 5 (bisectCode 0 1 mid res 4 5 probe)
    ⟨![lo, hi, 11, 12, 0, 1, k], fun _ => 13⟩).map fun (s, n) => (s.regs 0, n)

example : (search 8 15 11).map Prod.fst = some 11 := by decide +kernel
example : bisect (· < 11) 8 15 = 11 := by decide +kernel
example : search 15 8 11 = some (15, 2) := by decide +kernel
example : search 15 15 11 = some (15, 2) := by decide +kernel

/-- error: only one argument may change at a tail call -/
#guard_msgs in
wordProcedure swap(x, y) with test(tmp) into res constants zero, one compiling_to swapCode where
  if x ≥ y then return x
  return swap(y, x)
termination_by y - x

end CslibFrontierTests.WordRAMTailProcedure
