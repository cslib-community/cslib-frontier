/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! # Multigraphs and expanders

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset _root_.Matrix

open Classical in
/-- A graph with vertices `V` and edges `E`, which may have loops and parallel edges. The two ends
of an edge are listed in
some order, which matters only where the graph is regarded as directed. Forgetting the order gives
Mathlib's `Graph`: see
`Multigraph.toGraph`. -/
@[ext] structure Multigraph (V E : Type*) where
  /-- One end of the edge. -/
  tail : E → V
  /-- The other end of the edge. -/
  head : E → V

namespace Multigraph
variable {V E : Type*} (G : Multigraph V E)

open Classical in
/-- The two ends of `e`, without their order. -/
def ends (e : E) : Sym2 V := s(G.tail e, G.head e)

open Classical in
/-- The simple graph that remains when loops are deleted and parallel edges merged. It has the same
components and distances. -/
def toSimpleGraph : SimpleGraph V := .fromEdgeSet (Set.range G.ends)

open Classical in
instance : DecidableRel G.toSimpleGraph.Adj := Classical.decRel _

variable [Fintype E]

open Classical in
/-- The edges with exactly one end in `S`. -/
def cut (S : Finset V) : Finset E := {e | G.tail e ∈ S ↔ G.head e ∉ S}

open Classical in
/-- The edges with both ends in `S`. -/
def edgesWithin (S : Finset V) : Finset E := {e | G.tail e ∈ S ∧ G.head e ∈ S}

open Classical in
/-- The number of edges between each two vertices. A loop counts twice, so the sums of the rows are
the degrees. -/
def adjMatrix (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun v w => (#{e | G.tail e = v ∧ G.head e = w} + #{e | G.tail e = w ∧ G.head e = v} : ℕ)

variable [Fintype V]

end Multigraph

/-! A bipartite graph is given by the neighbors `N i` of each left vertex `i`. The same data
describe a hypergraph with edges
`N i`, or a system of constraints in which the constraint `i` has the variables `N i`. -/
namespace Bipartite
variable {L R : Type*} (N : L → Finset R)

open Classical in
/-- The right vertices with a neighbor in `S`. -/
def neighbors (S : Finset L) : Finset R := S.biUnion N

open Classical in
/-- The right vertices with exactly one neighbor in `S`, also called the boundary of `S`. -/
def uniqueNeighbors (S : Finset L) : Finset R := {v ∈ neighbors N S | ∃! i, i ∈ S ∧ v ∈ N i}

end Bipartite

end Cslib.CryptoNotes
