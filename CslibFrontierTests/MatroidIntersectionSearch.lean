/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.TracebackPath
import CslibFrontier.Algorithms.Lean.MaxFlow.LevelGraph

/-!
# Dense exchange-graph search

The first two matrix rows and columns belong to the virtual endpoints. Inside the original
graph a second-matroid arc reverses its stored pair. A source that is already a target
needs no internal arc.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionSearch

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection
open Cslib.Algorithms.Lean.MaxFlow

private def table : ExchTables (Fin 3) := ⟨[2], [0], [(1, 0)], [(1, 2)]⟩

/-- Source → 2 → 1 → 0 → sink. Reversing the second-matroid pair creates the arc 2 → 1. -/
example : let A := (searchNetwork table).cap
    [A 0 4, A 4 3, A 3 2, A 2 1, A 3 4, A 1 2, A 4 0] = [1, 1, 1, 1, 0, 0, 0] := by decide

example : (Network.Flow.zero (searchNetwork table)).resDist (searchNetwork table).t < 5 :=
  (searchNetwork_dist_lt_iff table).mpr (by decide)

/-- Removing the only arc into the target disconnects the sink. -/
example : let T := { table with arcs₁ := [] }
    ¬(Network.Flow.zero (searchNetwork T)).resDist (searchNetwork T).t < 5 := by
  intro T
  exact fun h => (by decide : ¬(exchSearch (List.finRange 3) T).isLeft)
    ((searchNetwork_dist_lt_iff T).mp h)

/-- One vertex accepted by both tests gives a path of two virtual edges. -/
example : let T : ExchTables (Fin 1) := ⟨[0], [0], [], []⟩
    (searchNetwork T).cap 0 2 = 1 ∧ (searchNetwork T).cap 2 1 = 1 := by decide

private def tied : ExchTables (Fin 2) := ⟨[0, 1], [0, 1], [], []⟩

private def predMem (a : ℕ) : ℕ := if a = 8 then 77 else if a = 9 then 3 else 0

/-- Either candidate is a one-vertex shortest walk. The physical predecessor of the sink at
address nine is the second candidate, and the pure search chooses the first. The source
predecessor at address eight holds an arbitrary word. -/
example : ∃ p, Cslib.Reachability.IsShortestSrcTgtWalk (List.finRange 2) tied.arc tied.src
    tied.tgt p ∧ exchSearch (List.finRange 2) tied ≠ .inl p := by
  obtain ⟨p, hp, -, hc⟩ := exists_shortestWalk_of_predecessors tied predMem 8
    (by rw [← Network.Flow.bfsDist_eq_resDist]; decide)
    (by simp only [← Network.Flow.bfsDist_eq_resDist]; decide)
  refine ⟨p, hp, fun he => ?_⟩
  have hp₀ : exchSearch (List.finRange 2) tied = .inl [0] := by decide
  obtain rfl : p = [0] := Sum.inl.inj (he.symm.trans hp₀)
  exact (by decide : ¬[1, 2, 0].IsChain (fun a b => predMem (8 + a) = b)) hc

end CslibFrontierTests.MatroidIntersectionSearch
