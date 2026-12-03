/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Chordal.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Chordal graphs

A graph is *chordal* if every cycle of length at least four has a chord [Golumbic2004].
This is expressed using the existing Mathlib walk predicates `SimpleGraph.Walk.IsCycle` and
`SimpleGraph.Walk.IsChordless`. The definition applies to finite and infinite graphs.

## Main definitions

* `SimpleGraph.IsChordal`: no cycle of length at least four is chordless.

## Main results

* `SimpleGraph.IsChordal.of_embedding`: chordality descends along induced graph embeddings.
* `SimpleGraph.IsChordal.induce`: induced subgraphs of chordal graphs are chordal.
* `SimpleGraph.Iso.isChordal_iff`: chordality is invariant under graph isomorphism.

## References

* [M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*][Golumbic2004]
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is *chordal* if every cycle of length at least four has a chord. -/
@[expose]
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → 4 ≤ p.length → ¬p.IsChordless

/-- A graph that embeds as an induced subgraph into a chordal graph is chordal. -/
theorem IsChordal.of_embedding (hG : G.IsChordal) (f : H ↪g G) : H.IsChordal := by
  intro v p hp hlen hc
  exact hG (p.map f.toHom) (hp.map f.injective)
    (by simpa only [Walk.length_map] using hlen) (Walk.IsChordless.map f hc)

/-- Induced subgraphs of chordal graphs are chordal. -/
theorem IsChordal.induce (hG : G.IsChordal) (s : Set V) : (G.induce s).IsChordal :=
  hG.of_embedding (Embedding.induce s)

/-- Chordality is invariant under graph isomorphism. -/
theorem Iso.isChordal_iff (e : G ≃g H) : G.IsChordal ↔ H.IsChordal :=
  ⟨fun h => h.of_embedding e.symm.toEmbedding, fun h => h.of_embedding e.toEmbedding⟩

end SimpleGraph
