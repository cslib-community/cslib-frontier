/-
Copyright (c) 2027 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GeneralizedGeography

/-!
# Restricted Generalized Geography

An independent formulation of the restricted instances of Generalized Geography, with
[LichtensteinSipser1980] and [Galliot2025] as background: an instance `(graph, start)` is
*restricted* (`Cslib.Complexity.GeneralizedGeographyInstance.IsRestricted`) when its arcs join
declared vertices and join the two classes of a colouring of the vertices; the start has no arc in
and one arc out; and every other declared vertex has one arc in and one out, two in and one out, or
one in and two out. As in the game, the graph is the set of its arcs: an arc listed twice is one
arc, and degrees count distinct neighbours. The colouring excludes loops, so the graph is a simple
bipartite digraph.

These are conditions (a), (c) and (d) of [Galliot2025], Theorem 2.6; its condition (b), no cycle
of length less than 6, is not included. [LichtensteinSipser1980], Corollary, p. 396, states
hardness on planar bipartite graphs of maximum degree 3; planarity is not included, and the degree
pattern and the condition on the start are Galliot's.

In Lichtenstein and Sipser and in Galliot, one player places the token on the start and the other
moves first; the question is whether the player who placed the token wins, that is, the second
player of `Cslib.Complexity.GeneralizedGeography`. Both winner conventions are stated:
`Cslib.Complexity.RestrictedGeography` is the set of restricted instances won by the first player
and `Cslib.Complexity.RestrictedGeographySecond` the set of those won by the second player.

Boundary cases: the start is declared, so the first move is along its one arc; every other vertex
has an arc out, so a player loses exactly when every successor is visited. The instances
`Cslib.Complexity.GeneralizedGeographyInstance.firstWinsInstance` and
`Cslib.Complexity.GeneralizedGeographyInstance.secondWinsInstance` are restricted and won by the
first and the second player, so neither set is empty.

## Main definitions

* `Cslib.Complexity.GeneralizedGeographyInstance.inDeg`,
  `Cslib.Complexity.GeneralizedGeographyInstance.outDeg`: the numbers of arcs into and out of a
  vertex.
* `Cslib.Complexity.GeneralizedGeographyInstance.IsRestricted`: the restrictions.
* `Cslib.Complexity.RestrictedGeography`, `Cslib.Complexity.RestrictedGeographySecond`: the
  restricted instances won by the first player, and by the second player.
* `Cslib.Complexity.GeneralizedGeographyInstance.firstWinsInstance`,
  `Cslib.Complexity.GeneralizedGeographyInstance.secondWinsInstance`: small restricted instances.

## Main results

* `Cslib.Complexity.GeneralizedGeographyInstance.firstWinsInstance_mem`,
  `Cslib.Complexity.GeneralizedGeographyInstance.secondWinsInstance_mem`: they are won by the first
  and the second player.

## References

* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
* [F. Galliot, *4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete*][Galliot2025]
-/

public section

namespace Cslib.Complexity

namespace GeneralizedGeographyInstance

/-- The number of arcs out of `v`: the number of distinct vertices with an arc from `v`. -/
@[expose] def outDeg (x : GeneralizedGeographyInstance) (v : ℕ) : ℕ :=
  ((x.graph.edges.filter fun e => e.1 = v).map Prod.snd).toFinset.card

/-- The number of arcs into `v`: the number of distinct vertices with an arc to `v`. -/
@[expose] def inDeg (x : GeneralizedGeographyInstance) (v : ℕ) : ℕ :=
  ((x.graph.edges.filter fun e => e.2 = v).map Prod.fst).toFinset.card

/-- **A restricted instance**, with conditions (a), (c) and (d) of [Galliot2025], Theorem 2.6: the
arcs join declared vertices and join the two classes of a colouring; the start is declared, with no
arc in and one arc out; every other declared vertex has (in, out) degrees `(1, 1)`, `(2, 1)` or
`(1, 2)`. -/
structure IsRestricted (x : GeneralizedGeographyInstance) : Prop where
  /-- The arcs join declared vertices. -/
  mem_vertices : ∀ e ∈ x.graph.edges, e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices
  /-- The arcs join the two classes of a colouring. -/
  bipartite : ∃ c : ℕ → Bool, ∀ e ∈ x.graph.edges, c e.1 ≠ c e.2
  /-- The start is declared. -/
  start_mem : x.start ∈ x.graph.vertices
  /-- The start has no arc in and one arc out. -/
  start_deg : x.inDeg x.start = 0 ∧ x.outDeg x.start = 1
  /-- Every other declared vertex has (in, out) degrees `(1, 1)`, `(2, 1)` or `(1, 2)`. -/
  deg : ∀ v ∈ x.graph.vertices, v ≠ x.start →
    (x.inDeg v, x.outDeg v) ∈ [(1, 1), (2, 1), (1, 2)]

end GeneralizedGeographyInstance

/-- **Restricted Generalized Geography**: the restricted instances won by the first player. -/
@[expose] def RestrictedGeography : Set GeneralizedGeographyInstance :=
  {x | x ∈ GeneralizedGeography ∧ x.IsRestricted}

/-- **Restricted Generalized Geography, second player**: the restricted instances won by the second
player, the player who places the token in [LichtensteinSipser1980] and [Galliot2025]. -/
@[expose] def RestrictedGeographySecond : Set GeneralizedGeographyInstance :=
  {x | x ∉ GeneralizedGeography ∧ x.IsRestricted}

namespace GeneralizedGeographyInstance

/-- A restricted instance won by the first player: after `0 → 1 → 2 → 3` the second player cannot
return to `2`. -/
@[expose] def firstWinsInstance : GeneralizedGeographyInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 2)]⟩, 0⟩

/-- A restricted instance won by the second player: after `0 → 1 → 2` the first player cannot
return to `1`. -/
@[expose] def secondWinsInstance : GeneralizedGeographyInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 1)]⟩, 0⟩

theorem firstWinsInstance_mem : firstWinsInstance ∈ RestrictedGeography := by
  refine ⟨?_, ⟨by decide, ⟨fun v => v % 2 == 0, by decide⟩, by decide, by decide, by decide⟩⟩
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  refine ⟨1, by decide, by decide, by decide, ?_⟩
  rw [Graph.not_geographyWins_iff]
  intro w hw _ _
  obtain rfl : w = 2 := by simpa [firstWinsInstance] using hw
  rw [Graph.geographyWins_iff]
  refine ⟨3, by decide, by decide, by decide, ?_⟩
  rw [Graph.geographyWins_iff]
  simp [firstWinsInstance]

theorem secondWinsInstance_mem : secondWinsInstance ∈ RestrictedGeographySecond := by
  refine ⟨?_, ⟨by decide, ⟨fun v => v % 2 == 0, by decide⟩, by decide, by decide, by decide⟩⟩
  rw [mem_GeneralizedGeography, Graph.not_geographyWins_iff]
  intro w hw _ _
  obtain rfl : w = 1 := by simpa [secondWinsInstance] using hw
  rw [Graph.geographyWins_iff]
  refine ⟨2, by decide, by decide, by decide, ?_⟩
  rw [Graph.geographyWins_iff]
  simp [secondWinsInstance]

end GeneralizedGeographyInstance

end Cslib.Complexity
