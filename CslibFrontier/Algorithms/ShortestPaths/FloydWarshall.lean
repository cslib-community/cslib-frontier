/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Power

/-!
# Correctness of Floyd–Warshall

Specializes the generic idempotent-semiring Floyd–Warshall correctness theorem
(`Cslib.Algorithms.ShortestPaths.foldl_fwStep_apply_eq_simpleWalkSum`) to `MinTropical R`. One
round with pivot `k` (`fwStep D k i j = D i j + D i k * D k j`) replaces `D i j` by
`min (D i j) (D i k + D k j)`. Starting from `withOneDiag W` and running a round for every vertex
yields the shortest-distance matrix, for any order of the pivots and whenever `W` has no negative
cycles.

## Main results

* `Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep`: correctness of
  Floyd–Warshall for every pivot list containing all vertices.

## References

* [Floyd, *Algorithm 97: Shortest path*][Floyd1962].
* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Section 25.2.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type*}
  {W : Matrix V V (MinTropical R)}

/-- **Correctness of Floyd–Warshall.** If `W` has no negative cycles and the pivot list `ks`
contains every vertex, then running Floyd–Warshall from `withOneDiag W` with the pivots `ks`
yields the shortest-distance matrix. -/
theorem isShortestDistances_foldl_fwStep [DecidableEq V] (hW : NoNegCycle W) {ks : List V}
    (hks : ∀ v, v ∈ ks) :
    IsShortestDistances W (ks.foldl fwStep (withOneDiag W)) := by
  let : Fintype V := ⟨ks.toFinset, fun x => List.mem_toFinset.mpr (hks x)⟩
  have heq : ks.foldl fwStep (withOneDiag W) = simpleWalkSum W := Matrix.ext fun i j =>
    foldl_fwStep_apply_eq_simpleWalkSum (cycleAbsorbed_iff_noNegCycle.mpr hW) hks i j
  rw [heq]
  exact isShortestDistances_simpleWalkSum hW

end Cslib.Algorithms.ShortestPaths
