/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SteinerTree.NPComplete
import CslibFrontier.Init

/-!
# Steiner tree concrete witnesses

Concrete checks of the reachability passes `SteinerTree.reachable`, of the reduction
`SteinerTree.ofSetCover` on a one-set instance, and of an instance with negative weights whose
edges of total weight at most the bound form no tree, so that it is not in `SteinerTree`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Problems.SteinerTree

open Cslib.Complexity SimpleGraph

/-- From `0`, the pairs `(0, 1)`, `(1, 2)` and `(5, 6)` reach `1` and `2` but not `5`. -/
example : 2 ∈ SteinerTree.reachable ([(0, 1), (1, 2), (5, 6)], 0) ∧
    5 ∉ SteinerTree.reachable ([(0, 1), (1, 2), (5, 6)], 0) := by
  decide

/-- The set cover instance with the single set `[7]` over the ground list `[7]` and budget `1`
becomes the path `0 - 1 - 2`: the root, the set vertex and the element vertex, with unit weights,
the root and the element vertex as terminals, and bound `1 + 1`. -/
example : SteinerTree.ofSetCover ⟨⟨[7], [[7]]⟩, 1⟩ =
    ⟨⟨[0, 1, 2], [⟨0, 1, 1⟩, ⟨1, 2, 1⟩]⟩, [0, 2], 2⟩ := by
  rfl

/-- The triangle on `0, 1, 2` with all weights `-1`. -/
private def triangle : WeightedGraph := ⟨[0, 1, 2], [⟨0, 1, -1⟩, ⟨1, 2, -1⟩, ⟨0, 2, -1⟩]⟩

private theorem symWeight_triangle {e : Sym2 ℕ}
    (he : e ∈ triangle.toGraph.toSimpleGraph.edgeSet) : triangle.symWeight e = -1 := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨-, h | h⟩ := Graph.toSimpleGraph_adj.1 ((mem_edgeSet _).1 he) <;>
      simp only [triangle, List.map, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [WeightedGraph.symWeight_mk] <;>
      decide

/-- **A subtree, not any set of edges**: the three edges of the triangle weigh `-3`, but a tree on
at most three vertices has at most two edges, so no subtree containing `0` and `1` weighs at most
`-3`. -/
example : (⟨triangle, [0, 1], -3⟩ : SteinerTreeInstance) ∉ SteinerTree := by
  rintro ⟨U, E, hdecl, hsub, hT, -, hw⟩
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    triangle.toGraph.toSimpleGraph.not_isDiag_of_mem_edgeSet (hsub he)
  obtain ⟨-, -, -, hc⟩ := (SteinerTree.isTreeOn_iff hdiag).1 hT
  have hU : U.card ≤ 3 := by
    have hsubU : U ⊆ {0, 1, 2} := fun v hv => by
      have := hdecl v hv
      simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    simpa using Finset.card_le_card hsubU
  have hsum : ∑ e ∈ E, triangle.symWeight e = -(E.card : ℤ) := by
    rw [Finset.sum_congr rfl fun e he => symWeight_triangle (hsub he)]
    simp
  change ∑ e ∈ E, triangle.symWeight e ≤ -3 at hw
  omega

end CslibFrontierTests.Computability.Complexity.Problems.SteinerTree
