/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.LinearSieve
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Realize
meta import CslibFrontier.Algorithms.WordRAM.LinearSieve
meta import CslibFrontier.DataStructure.Memory.Spec

/-!
# Client tests for `CslibFrontier.Algorithms.WordRAM.LinearSieve`

Runs `linearSieve` on an empty memory (`#guard`, compiled evaluation): the boundary cases
`n = 0, 1, 2`; `n = 12` against literal tables; and `n = 1000`, at the least word size that holds
its arrays, with the table compared with `Nat.minFac` and the list with `Nat.Prime`. Then certifies
with `realize` a client that reads the least prime factor of `n` from the sieve.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false
-- The concrete runs are `#guard` checks.
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.WordRAM.LinearSieve

open Cslib.Algorithms.WordRAM.LinearSieve
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- The empty memory with nothing allocated. -/
private def empty : Memory.State := ⟨fun _ => 0, 0⟩

/-! ## 1. Concrete runs -/

#guard (Memory.spec 8).ValidHistory empty ((Memory.spec 8).clientHistory empty (linearSieve 12))

#guard ((Memory.spec 8).clientResult empty (linearSieve 12)).primeCount == 5

#guard (List.range 13).map ((Memory.spec 8).clientState empty (linearSieve 12)).mem ==
  [0, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2]

#guard (List.range 5).map (fun j => ((Memory.spec 8).clientState empty (linearSieve 12)).mem
  (13 + j)) == [2, 3, 5, 7, 11]

#guard (List.range 3).map
    (fun n => ((Memory.spec 3).clientResult empty (linearSieve n)).primeCount) == [0, 0, 1]

#guard ((Memory.spec 3).clientState empty (linearSieve 2)).mem 2 == 2

/-- The sieve up to 1000 at word size 11, the least that holds its `2002` cells. -/
private def run1000 : Memory.State := (Memory.spec 11).clientState empty (linearSieve 1000)

#guard (Memory.spec 11).ValidHistory empty
  ((Memory.spec 11).clientHistory empty (linearSieve 1000))

#guard ((Memory.spec 11).clientResult empty (linearSieve 1000)).primeCount == 168

#guard (List.range 1001).all fun c => run1000.mem c == if 2 ≤ c then c.minFac else 0

#guard (List.range 168).map (fun j => run1000.mem (1001 + j)) ==
  (List.range 1001).filter Nat.Prime

/-! ## 2. A client certified with `realize` -/

/-- The least prime factor of `n ≥ 2` (and `0` for `n < 2`), read from the sieve up to `n`. -/
private def minFacProg (n : ℕ) : Memory.Prog ℕ := do
  let r ← linearSieve n
  Memory.read (r.lpf.base + n)

example : Realizes .exact minFacProg WordEncoding.encode WordEncoding.encode
    (fun w n s => Fits w (s.frontier + 2 * (n + 1))) (fun _ _ => 0) := by
  unfold minFacProg
  realize [realizes_linearSieve]
  all_goals
    obtain ⟨-, -, -, hr, -⟩ := framedTriple_iff_realization.mp (linearSieve_spec hmem h)
    first
    | exact h
    | (rw [hr]; exact h.of_le (by dsimp only; omega))

end CslibFrontierTests.Algorithms.WordRAM.LinearSieve
