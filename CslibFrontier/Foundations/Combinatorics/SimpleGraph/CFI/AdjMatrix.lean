/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/CFI/AdjMatrix.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Foundations.Data.Finset.Involution

/-!
# The system `A x = 1` over `𝔽₂` on Cai–Fürer–Immerman graphs

Let `A` be the adjacency matrix over `𝔽₂ = ZMod 2` of the Cai–Fürer–Immerman graph
`SimpleGraph.cfiGraphOn B f` of a base graph `B` on `V` with twist `f : V → ZMod 2`. The system
`A x = 1`, with every right-hand side equal to one, detects the parity of the twist over suitable
base graphs, for example over complete bipartite graphs with two equal sides.

* A solution exists only if `∑ v, f v = |V|` in `𝔽₂`. Write `x (e, b)` for the value of `x` at the
  edge vertex `(e, b)`. The equation at the apex of `e` says `x (e, 0) + x (e, 1) = 1`, so
  `x (e, b) = x (e, 0) + b`. The equation at a gadget vertex over `v` then says that the values
  `x (e, 0)` on the edges `e` at `v` sum to `1 + f v`. In the sum over all `v` each edge counts
  twice, which leaves `0 = |V| + ∑ v, f v`.
* For the twist `0` there is a solution whenever `B` has a proper `2`-coloring and a set of edges
  that meets every vertex an odd number of times, for example a perfect matching. A proper
  `2`-coloring of `B` is necessary for every twist, by the equations at the two edge vertices and
  the apex of each edge, so over a complete graph on at least three vertices no twist has a
  solution.

## Main results

* `Cslib.ForMathlib.SimpleGraph.sum_eq_card_of_adjMatrix_cfiGraphOn_mulVec_eq_one`: a solution of
  `A x = 1` forces the twist to have the parity of the number of base vertices.
* `Cslib.ForMathlib.SimpleGraph.exists_adjMatrix_cfiGraphOn_zero_mulVec_eq_one`: a solution for the
  twist `0` over a `2`-colored base graph with an odd edge set at every vertex.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6, for the construction. The graphs here are a
  variant: each base edge has one pair of vertices, joined to each other and to an apex, where the
  source has a pair at each end. On the graphs of the source (without the optional vertices `c_i`)
  the system `A x = 1` does not detect the twist in general: if every base vertex has odd degree,
  the vector that is one on the pairs and zero elsewhere is a solution for every twist.
-/

public section

open _root_.SimpleGraph Matrix

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
  {f : V → ZMod 2}

private theorem sum_neighborFinset_apex {M : Type*} [AddCommMonoid M]
    (x : CFIVertexOn B f → M) (e : Sym2 V) (he : e ∈ B.edgeSet) :
    ∑ d ∈ (cfiGraphOn B f).neighborFinset (.apex e he), x d =
      x (.edge e he 0) + x (.edge e he 1) := by
  have h : (cfiGraphOn B f).neighborFinset (.apex e he) = {.edge e he 0, .edge e he 1} := by
    ext d
    cases d with
    | edge e' he' b =>
      have hb : b = 0 ∨ b = 1 := by revert b; decide
      simp only [mem_neighborFinset, cfiGraphOn_adj_apex_edge, Finset.mem_insert,
        Finset.mem_singleton, CFIVertexOn.edge.injEq, ← and_or_left, hb, and_true, eq_comm]
    | _ => simp
  rw [h, Finset.sum_pair (by simp)]

private theorem sum_neighborFinset_gadget {M : Type*} [AddCommMonoid M]
    (x : CFIVertexOn B f → M) (v : V)
    (α : {w : V // B.Adj v w} → ZMod 2) (hα : ∑ w, α w = f v) :
    ∑ d ∈ (cfiGraphOn B f).neighborFinset (.gadget v α hα), x d =
      ∑ w : {w : V // B.Adj v w}, x (.edge s(v, w.val) (B.mem_edgeSet.2 w.property) (α w)) := by
  symm
  refine Finset.sum_bij (fun w _ => .edge s(v, w.val) (B.mem_edgeSet.2 w.property) (α w))
    (fun w _ => (mem_neighborFinset ..).2 ((cfiGraphOn_adj_gadget_edge ..).2 ⟨w, rfl, rfl⟩))
    (fun w₁ _ w₂ _ h => Subtype.ext (Sym2.congr_right.1 (CFIVertexOn.edge.inj h).1))
    (fun d hd => ?_) (fun _ _ => rfl)
  rw [mem_neighborFinset] at hd
  cases d with
  | edge e he b =>
    obtain ⟨w, rfl, rfl⟩ := (cfiGraphOn_adj_gadget_edge ..).1 hd
    exact ⟨w, Finset.mem_univ w, rfl⟩
  | _ => simp at hd

/-- If `A x = 1` has a solution over `𝔽₂`, where `A` is the adjacency matrix of the
Cai–Fürer–Immerman graph over `B` with twist `f`, then `f` sums to the number of base vertices
modulo two. The base graph is arbitrary, and isolated vertices are allowed. -/
theorem sum_eq_card_of_adjMatrix_cfiGraphOn_mulVec_eq_one {x : CFIVertexOn B f → ZMod 2}
    (hx : (cfiGraphOn B f).adjMatrix (ZMod 2) *ᵥ x = 1) : ∑ v, f v = Fintype.card V := by
  have hrow (c) : ∑ d ∈ (cfiGraphOn B f).neighborFinset c, x d = 1 := by
    rw [← adjMatrix_mulVec_apply, hx, Pi.one_apply]
  have hedge (e : Sym2 V) (he : e ∈ B.edgeSet) (b : ZMod 2) :
      x (.edge e he b) = x (.edge e he 0) + b := by
    have h := (sum_neighborFinset_apex x e he).symm.trans (hrow _)
    obtain rfl | rfl := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
    · rw [add_zero]
    · exact (by decide : ∀ p q : ZMod 2, p + q = 1 → q = p + 1) _ _ h
  let y (e : Sym2 V) : ZMod 2 := if he : e ∈ B.edgeSet then x (.edge e he 0) else 0
  have hv (v : V) : ∑ w, y s(v, w) + f v = 1 := by
    have hy : ∑ w, y s(v, w) =
        ∑ w : {w : V // B.Adj v w}, x (.edge s(v, w.val) (B.mem_edgeSet.2 w.property) 0) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w => B.Adj v w) fun w => y s(v, w),
        Fintype.sum_eq_zero _ fun w : {w // ¬B.Adj v w} => dite_eq_right w.property, add_zero]
      exact Fintype.sum_congr _ _ fun w => dite_eq_left w.property
    rw [hy]
    by_cases hα : ∃ α : {w : V // B.Adj v w} → ZMod 2, ∑ w, α w = f v
    · obtain ⟨α, hα⟩ := hα
      have h := hrow (.gadget v α hα)
      rwa [sum_neighborFinset_gadget, Fintype.sum_congr _ _ fun w => hedge _ _ (α w),
        Finset.sum_add_distrib, hα] at h
    · have : IsEmpty {w : V // B.Adj v w} :=
        ⟨fun w => hα ⟨Pi.single w (f v), Fintype.sum_pi_single' _ _⟩⟩
      rw [Fintype.sum_empty, zero_add]
      exact Fin.eq_one_of_ne_zero _ fun h => hα ⟨0, Finset.sum_const_zero.trans h.symm⟩
  have hdouble : ∑ v, ∑ w, y s(v, w) = 0 :=
    Finset.sum_sum_eq_zero_of_add_swap
      (fun v _ w _ => by rw [Sym2.eq_swap, CharTwo.add_self_eq_zero])
      fun v _ => dite_eq_right (B.loopless.irrefl v)
  have hsum := Fintype.sum_congr _ _ hv
  rw [Finset.sum_add_distrib, hdouble, zero_add] at hsum
  simpa using hsum

/-- Let `c` be a proper coloring of `B` by `𝔽₂`, and let `y` mark a set of edges that meets every
vertex an odd number of times. Then `A x = 1` has a solution over `𝔽₂`, where `A` is the adjacency
matrix of the Cai–Fürer–Immerman graph over `B` with twist `0`. -/
theorem exists_adjMatrix_cfiGraphOn_zero_mulVec_eq_one (c : B.Coloring (ZMod 2))
    {y : Sym2 V → ZMod 2} (hy : ∀ v, ∑ w ∈ B.neighborFinset v, y s(v, w) = 1) :
    ∃ x, (cfiGraphOn B 0).adjMatrix (ZMod 2) *ᵥ x = 1 := by
  let x : CFIVertexOn B (0 : V → ZMod 2) → ZMod 2
    | .gadget v α _ => if α = 0 then c v else 0
    | .edge e _ b => b + y e
    | .apex e _ => 1 + y e
  refine ⟨x, funext fun d => ?_⟩
  rw [adjMatrix_mulVec_apply, Pi.one_apply]
  rcases d with ⟨v, α, hα⟩ | ⟨e, he, b⟩ | ⟨e, he⟩
  · rw [sum_neighborFinset_gadget]
    change ∑ w, (α w + y s(v, w.val)) = 1
    rw [Finset.sum_add_distrib, hα, Pi.zero_apply, zero_add, ← hy v]
    exact (Finset.sum_subtype _ (by simp) fun w => y s(v, w)).symm
  · induction e with | _ u w =>
    have huw : B.Adj u w := he
    have hc : c u + c w = 1 := (by decide : ∀ p q : ZMod 2, p ≠ q → p + q = 1) _ _ (c.valid huw)
    let g (v : V) : CFIVertexOn B (0 : V → ZMod 2) := .gadget v 0 (by simp)
    have hN (d) (hd : d ∈ (cfiGraphOn B 0).neighborFinset (.edge s(u, w) he b)) (hxd : x d ≠ 0) :
        d = .edge s(u, w) he (b + 1) ∨ d = .apex s(u, w) he ∨ b = 0 ∧ (d = g u ∨ d = g w) := by
      rw [mem_neighborFinset] at hd
      cases d with
      | gadget v α hα =>
        obtain ⟨z, hz, rfl⟩ := (cfiGraphOn_adj_edge_gadget ..).1 hd
        obtain rfl : α = 0 := by_contra fun h => hxd (ite_eq_right h)
        rcases Sym2.eq_iff.1 hz with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp [g]
      | edge e b' =>
        obtain ⟨rfl, hb⟩ := (cfiGraphOn_adj_edge_edge ..).1 hd
        obtain rfl := (by decide : ∀ b b' : ZMod 2, b ≠ b' → b' = b + 1) _ _ hb
        exact .inl rfl
      | apex e =>
        obtain rfl := (cfiGraphOn_adj_edge_apex ..).1 hd
        exact .inr (.inl rfl)
    obtain rfl | rfl := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b
    · rw [← Finset.sum_subset (s₁ := {.edge s(u, w) he 1, .apex s(u, w) he, g u, g w})
        (fun d hd => ?_) fun d hd hd' => by_contra fun h => hd' (by simpa using hN d hd h)]
      · rw [Finset.sum_insert (by simp [g]), Finset.sum_insert (by simp [g]),
          Finset.sum_pair (by simp [g, huw.ne])]
        simp only [x, g, ite_true, hc]
        exact (by decide : ∀ z : ZMod 2, 1 + z + (1 + z + 1) = 1) _
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [mem_neighborFinset]
        rcases hd with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (cfiGraphOn_adj_edge_gadget ..).2 ⟨⟨w, huw⟩, rfl, rfl⟩
        · exact (cfiGraphOn_adj_edge_gadget ..).2 ⟨⟨u, huw.symm⟩, Sym2.eq_swap, rfl⟩
    · rw [← Finset.sum_subset (s₁ := {.edge s(u, w) he (1 + 1), .apex s(u, w) he})
        (fun d hd => ?_) fun d hd hd' => by_contra fun h => hd' (by simpa using hN d hd h)]
      · rw [Finset.sum_pair (by simp)]
        exact (by decide : ∀ z : ZMod 2, 1 + 1 + z + (1 + z) = 1) _
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [mem_neighborFinset]
        rcases hd with rfl | rfl <;> simp
  · rw [sum_neighborFinset_apex]
    exact (by decide : ∀ z : ZMod 2, (0 + z) + (1 + z) = 1) _

end Cslib.ForMathlib.SimpleGraph
