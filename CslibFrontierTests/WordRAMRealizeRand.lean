/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeRand

/-! `realize` on memory clients with private coins. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMRealizeRand

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- A coin over a live word. -/
example : RealizesRand .exact (fun n : ℕ => coinWord n) WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1) := by
  realize

/-- A coin, then a read at a computed address: the continuation is needed at every `i ≤ n`. -/
example : RealizesRand .exact
    (fun d : ℕ × ℕ => do
      let i ← coinWord d.2
      OracleComp.liftRight (Memory.read (d.1 + i)))
    WordEncoding.encode WordEncoding.encode
    (fun _ d s => d.1 + d.2 < s.frontier) (fun _ _ => 1) (fun _ _ => 1) := by
  realize with history
  · have _ := history
    intro i hi
    exact hmem.fits_of_lt_frontier (by omega)
  · simp

end CslibFrontierTests.WordRAMRealizeRand
