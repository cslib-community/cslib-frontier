/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset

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
/-- No edge joins a vertex to itself. -/
def IsLoopless : Prop := ∀ e, G.tail e ≠ G.head e

open Classical in
/-- There are no loops and no parallel edges. -/
def IsSimple : Prop := G.IsLoopless ∧ G.ends.Injective

open Classical in
/-- The simple graph that remains when loops are deleted and parallel edges merged. It has the same
components and distances. -/
def toSimpleGraph : SimpleGraph V := .fromEdgeSet (Set.range G.ends)

open Classical in
instance : DecidableRel G.toSimpleGraph.Adj := Classical.decRel _

open Classical in
/-- The subgraph with all the vertices and only the edges in `F`. -/
def restrict (F : Set E) : Multigraph V F := ⟨fun e => G.tail e, fun e => G.head e⟩

open Classical in
/-- There is a cycle through `k` distinct vertices and `k` distinct edges. A loop is a cycle of
length one, and two parallel
edges form a cycle of length two. -/
def HasCycleOfLength (k : ℕ) : Prop :=
  0 < k ∧ ∃ (v : ZMod k ↪ V) (e : ZMod k ↪ E), ∀ i, G.ends (e i) = s(v i, v (i + 1))

open Classical in
/-- The graph is a forest: it has no cycle, and in particular no loops or parallel edges. -/
def IsAcyclic : Prop := ∀ k, ¬G.HasCycleOfLength k

variable [Fintype E]

open Classical in
/-- The number of ends of edges at `v`. A loop counts twice. -/
def degree (v : V) : ℕ := #{e | G.tail e = v} + #{e | G.head e = v}

open Classical in
/-- Every vertex has degree `d`. -/
def IsRegularOfDegree (d : ℕ) : Prop := ∀ v, G.degree v = d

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

open Classical in
/-- Edge expansion at least `h`: at least `h |S|` edges leave every set `S` of at most half of the
vertices. -/
def IsEdgeExpander (h : ℝ) : Prop := ∀ S : Finset V, 2 * #S ≤ Fintype.card V → h * #S ≤ #(G.cut S)

open Classical in
/-- The second smallest eigenvalue of the Laplacian is at least `γ`. For a `d`-regular graph, this
says that the second largest
eigenvalue of the adjacency matrix is at most `d - γ`. -/
def HasSpectralGap (γ : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → γ * (x ⬝ᵥ x) ≤ ∑ e, (x (G.tail e) - x (G.head e)) ^ 2

open Classical in
/-- The graph is `d`-regular, and on the vectors orthogonal to the constants all eigenvalues of its
adjacency matrix have
absolute value at most `μ`. The matrix is not normalized, so the random walk has the bound `μ / d`.
The bound is two-sided,
so a bipartite graph needs `μ ≥ d`; for a bound on one side, see `HasSpectralGap`. Since a loop
counts twice, an odd `d`
requires an even number of vertices. -/
structure IsSpectralExpander (d : ℕ) (μ : ℝ) : Prop where
  regular : G.IsRegularOfDegree d
  bound : ∀ x : V → ℝ, ∑ v, x v = 0 → |x ⬝ᵥ G.adjMatrix ℝ *ᵥ x| ≤ μ * (x ⬝ᵥ x)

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

open Classical in
/-- Every set `S` of at most `r` left vertices has at least `c |S|` neighbors. -/
def IsExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(neighbors N S)

open Classical in
/-- Every set `S` of at most `r` left vertices has at least `c |S|` unique neighbors. -/
def IsBoundaryExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(uniqueNeighbors N S)

end Bipartite

end Cslib.CryptoNotes
