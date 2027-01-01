/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SetCover.NPComplete
import CslibFrontier.Computability.Complexity.Problems.SetPacking
import CslibFrontier.Init

/-!
# Set Packing and Karp-form Set Cover concrete witnesses

Concrete checks of the packing test `SetPacking.isPacking`, a Set Packing yes-instance, the
reduction `IndependentSet.toSetPacking`, the Karp-form test `SetSystem.groundIsUnionBool`, and both branches of the reduction
`HittingSet.toUnionSetCover`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Problems.SetSystems

open Cslib.Complexity

/-- `[1, 2]` and `[4]` are disjoint, while `[1, 2]` and `[2, 3]` share `2`. -/
example : SetPacking.isPacking [[1, 2], [2, 3], [4]] [0, 2] = true ∧
    SetPacking.isPacking [[1, 2], [2, 3], [4]] [0, 1] = false := by
  decide

/-- Two copies of the empty set occupy two positions and are disjoint. -/
example : SetPacking.isPacking [[], []] [0, 1] = true := by decide

/-- The sets at positions `0` and `2` of `[[1, 2], [2, 3], [4]]` form a packing of size `2`. -/
example : (⟨[[1, 2], [2, 3], [4]], 2⟩ : SetPackingInstance) ∈ SetPacking :=
  ⟨{0, 2}, by decide, by decide, by decide⟩

/-- On the path `0 - 1 - 2`, vertex `v` gets the positions of the edges at `v`: the end vertices
`0` and `2` get the disjoint sets `[0]` and `[1]`, matching the independent set `{0, 2}`. -/
example : (IndependentSet.toSetPacking ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 2⟩).sets =
    [[0], [0, 1], [1]] := by
  rfl

/-- A vertex declared twice gets one set, so an isolated vertex contributes one empty set, not
two disjoint ones. -/
example : (IndependentSet.toSetPacking ⟨⟨[0, 0], []⟩, 2⟩).sets = [[]] := by
  rfl

/-- The ground list `[1, 2, 3]` is the union of `[1, 2]` and `[2, 3]`. It is not in Karp's form
when it omits `3`, which a listed set contains, or lists `3`, which no listed set contains. -/
example : SetSystem.groundIsUnionBool ⟨[1, 2, 3], [[1, 2], [2, 3]]⟩ = true ∧
    SetSystem.groundIsUnionBool ⟨[1, 2], [[1, 2], [2, 3]]⟩ = false ∧
    SetSystem.groundIsUnionBool ⟨[1, 2, 3], [[1, 2]]⟩ = false := by
  decide

/-- Every listed subset meets the ground list `[1, 2]`, so the reduction returns the incidence
dual: the elements to cover are the positions `0, 1`, and ground element `v` gives the positions
of the subsets containing `v`. -/
example : HittingSet.toUnionSetCover ⟨⟨[1, 2], [[1], [1, 2]]⟩, 1⟩ =
    ⟨⟨[0, 1], [[0, 1], [1]]⟩, 1⟩ := by
  rfl

/-- The subset `[2]` meets no ground element, so no hitting set exists, and the reduction returns
the fixed instance without a cover. -/
example : HittingSet.toUnionSetCover ⟨⟨[1], [[1], [2]]⟩, 1⟩ = ⟨⟨[0], [[0]]⟩, 0⟩ := by
  rfl

end CslibFrontierTests.Computability.Complexity.Problems.SetSystems
