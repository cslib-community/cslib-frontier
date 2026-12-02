/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Augment

/-!
# Applying a computed exchange path in memory

The first candidate is the middle edge of a three-edge bipartite path. Its two adjacent edges
share different endpoints with it and together form a larger matching.
-/

namespace CslibFrontierTests.MatroidIntersectionAugment

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def run (p : List ℕ) : Option (List ℕ) :=
  let initial : Data 6 := ⟨![4, 0, p.length, 1, 0, 0], fun a =>
    if a < 3 then p.getD a 0 else if a = 3 then 7 else if a = 4 then 1 else 0⟩
  (augment.eval 4 p.length initial).map fun (d, t) =>
    [t, d.regs 1, d.mem 3, d.mem 4, d.mem 5, d.mem 6]

/-- The exchange search supplies three vertices. The RAM removes the middle edge, adds the
two outside edges, advances the cursor, and preserves the adjacent sentinel. -/
example :
    (match exchSearch [0, 1, 2] (exchTables (α := Fin 3)
        (fun S => decide (¬(0 ∈ S ∧ 2 ∈ S))) (fun S => decide (¬(0 ∈ S ∧ 1 ∈ S)))
        [0, 1, 2] {0}) with
      | .inl p => run (p.map Fin.val)
      | .inr _ => none) = some [26, 3, 7, 0, 1, 1] := by decide

/-- The empty path does not write any membership word. -/
example : run [] = some [2, 0, 7, 1, 0, 0] := by decide

/-- Visiting the same vertex twice cancels both toggles. This distinguishes the hardware
operation from symmetric difference with the set of a walk that has repeated vertices. -/
example : run [1, 1] = some [18, 2, 7, 1, 0, 0] := by decide

end CslibFrontierTests.MatroidIntersectionAugment
