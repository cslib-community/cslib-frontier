/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Separator

/-!
# Returning the rank-separator bitmap

For two original vertices the virtual network has four vertices. Its sink distance lives
immediately before the two candidate distances. The sentinels on either side let the evaluator
distinguish in-place conversion from an out-of-range write.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionSeparator

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def result (sink : ℕ) (dist : List ℕ) : Option (ℕ × List ℕ) :=
  let data : Data 5 := ⟨![2, 2 + dist.length, 2 + dist.length, 1, 0], fun j =>
    if j = 0 then 9 else if j = 1 then sink else dist.getD (j - 2) 7⟩
  (finishSearch.eval 4 dist.length data).map fun (z, t) =>
    (t, z.regs 4 :: (List.range (dist.length + 3)).map z.mem)

/-- Vertex zero is the only source, vertex one is the only target, and no exchange pairs
exist at the empty set. The search returns exactly the reachable original vertex. The RAM
selects its stopping branch and writes the complement next to the virtual sink distance. -/
example : exchSearch (List.finRange 2) (exchTables (α := Fin 2)
      (fun S => decide (1 ∉ S)) (fun S => decide (0 ∉ S)) (List.finRange 2) ∅) = .inr [0] ∧
    result 4 [1, 4] = some (19, [0, 9, 4, 0, 1, 7]) := by decide

/-- Finite sink distance leaves even the non-Boolean distance words untouched and returns one. -/
example : result 3 [1, 2] = some (4, [1, 9, 3, 1, 2, 7]) := by decide

/-- A graph with only the virtual endpoints takes the stopping branch and writes no bitmap cell. -/
example : result 2 [] = some (7, [0, 9, 2, 7]) := by decide

end CslibFrontierTests.MatroidIntersectionSeparator
