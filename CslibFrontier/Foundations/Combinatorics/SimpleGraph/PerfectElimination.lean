/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/PerfectElimination.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Perfect elimination orders

A perfect elimination order lists distinct vertices so that each vertex's later neighbors form a
clique. The full-vertex version is the definition on p. 29 of [BrandstadtDraganNicolai1997]. Here
lists may omit vertices: they describe elimination orders of the induced subgraph on the listed
vertices. `IsPerfectEliminationOrder.isChordal_induce` proves that this subgraph is chordal.

The predicate `IsChordal` retains its walk definition. The characterization
`isChordal_iff_not_cycleGraph_isIndContained` connects it to excluded induced cycle graphs. An
induced cycle cannot lie in an elimination order: its first-listed vertex has two later cycle
neighbors which are not adjacent.

Induced paths use Mathlib’s `Walk.IsPath` and `Walk.IsChordless` together.
Closing such a path in a chordal graph forces a chord to an interior vertex.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsChordal`: no cycle of length at least four is chordless
  [Golumbic2004].
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder`: perfect elimination orders of a vertex
  list.

## Main results

* `Cslib.ForMathlib.SimpleGraph.IsChordal.of_embedding`,
  `Cslib.ForMathlib.SimpleGraph.IsChordal.induce`,
  `Cslib.ForMathlib.SimpleGraph.Iso.isChordal_iff`: chordality under induced embeddings and
  isomorphisms.
* `SimpleGraph.cycleGraph_adj_iff_val`: adjacency in a cycle graph via consecutive indices and
  wraparound.
* `SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained`: the excluded-cycle characterization.
* `SimpleGraph.isPerfectEliminationOrder_iff_fin`: a decidable form of the order predicate.
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.of_cons`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.adj_of_cons`: elimination of the first
  vertex.
* `Cslib.ForMathlib.SimpleGraph.IsChordal.exists_adj_of_isPath_induce`: closing an induced path
  forces an interior chord.
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.isChordal_induce`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.isChordal`: elimination orders imply
  chordality.

## References

* [A. Brandstädt, F. F. Dragan and F. Nicolai, *LexBFS-orderings and powers of chordal
  graphs*][BrandstadtDraganNicolai1997], p. 29 (perfect elimination orders).
* [M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*][Golumbic2004]
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Chordal graphs -/

/-- A graph is *chordal* if every cycle of length at least four has a chord. -/
@[expose]
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → 4 ≤ p.length → ¬p.IsChordless

/-- A graph that embeds as an induced subgraph into a chordal graph is chordal. -/
theorem IsChordal.of_embedding (hG : IsChordal G) (f : H ↪g G) : IsChordal H := by
  intro v p hp hlen hc
  exact hG (p.map f.toHom) (hp.map f.injective)
    (by simpa only [Walk.length_map] using hlen) (Walk.IsChordless.map f hc)

/-- Induced subgraphs of chordal graphs are chordal. -/
theorem IsChordal.induce (hG : IsChordal G) (s : Set V) : IsChordal (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- Chordality is invariant under graph isomorphism. -/
theorem Iso.isChordal_iff (e : G ≃g H) : IsChordal G ↔ IsChordal H :=
  ⟨fun h => h.of_embedding e.symm.toEmbedding, fun h => h.of_embedding e.toEmbedding⟩

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Cycle graphs -/

/-- Adjacency in a cycle graph expressed by consecutive positions and wraparound. -/
theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
        (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj']
  grind [Fin.coe_int_sub_eq_ite]

/-- Every vertex of a cycle of length at least four has two distinct neighbors that are not
adjacent. -/
private theorem cycleGraph_exists_not_adj {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∃ a b : Fin n, (cycleGraph n).Adj i a ∧ (cycleGraph n).Adj i b ∧ a ≠ b ∧
      ¬(cycleGraph n).Adj a b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  obtain rfl : n = k + 2 := by omega
  have hone : (1 : Fin (k + 2)).val = 1 := by simp
  have hpred := Fin.intCast_val_sub_eq_sub_add_ite i (1 : Fin (k + 2))
  have hsucc := Fin.val_add_eq_ite i (1 : Fin (k + 2))
  simp only [Fin.le_iff_val_le_val, hone] at hpred hsucc
  have hi := i.isLt
  refine ⟨i - 1, i + 1, ?_, ?_, ?_, ?_⟩
  · change i - 1 ∈ (cycleGraph (k + 2)).neighborSet i
    rw [cycleGraph_neighborSet]
    simp
  · change i + 1 ∈ (cycleGraph (k + 2)).neighborSet i
    rw [cycleGraph_neighborSet]
    simp
  · simp only [ne_eq, Fin.ext_iff]
    split_ifs at hpred hsucc <;> omega
  · rw [cycleGraph_adj_iff_val (by omega)]
    split_ifs at hpred hsucc <;> omega

/-! ### Chordal graphs -/

/-- The canonical walk around a cycle graph has no chord. -/
private theorem cycleGraph_isChordless_cycle (n : ℕ) : (cycleGraph.cycle n).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b _ _ hab
  have step {a b : Fin (n + 3)} (h : a.val + 1 = b.val) :
      s(a, b) ∈ (cycleGraph.cycle n).edges := by
    refine (cycleGraph.cycle n).mk_mem_edges_iff_exists.mpr
      ⟨n + 3 - b.val, by rw [cycleGraph.length_cycle]; omega, ?_⟩
    have hb : (cycleGraph.cycle n).getVert (n + 3 - b.val) = b := by
      rw [cycleGraph.getVert_cycle (by omega)]
      apply Fin.ext
      simp only [Nat.sub_sub_self (by omega : b.val ≤ n + 3), Nat.mod_eq_of_lt b.isLt]
    have ha : (cycleGraph.cycle n).getVert (n + 3 - b.val + 1) = a := by
      rw [cycleGraph.getVert_cycle (by omega)]
      apply Fin.ext
      simp only [show n + 3 - (n + 3 - b.val + 1) = a.val by omega,
        Nat.mod_eq_of_lt a.isLt]
    rw [hb, ha, Sym2.eq_swap]
  have wrap {a b : Fin (n + 3)} (ha : a.val = 0) (hb : b.val + 1 = n + 3) :
      s(a, b) ∈ (cycleGraph.cycle n).edges := by
    refine (cycleGraph.cycle n).mk_mem_edges_iff_exists.mpr ⟨0, by simp, ?_⟩
    rw [Walk.getVert_zero, cycleGraph.getVert_cycle (by omega)]
    apply congrArg₂ Sym2.mk
    · exact Fin.ext ha.symm
    · apply Fin.ext
      change (n + 3 - (0 + 1)) % (n + 3) = b.val
      rw [show n + 3 - (0 + 1) = n + 2 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases (cycleGraph_adj_iff_val (by omega)).mp hab with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact step h
  · simpa only [Sym2.eq_swap] using step h
  · exact wrap ha hb
  · simpa only [Sym2.eq_swap] using wrap hb ha

/-- A chordless simple cycle gives an induced embedding of its cycle graph. -/
private theorem exists_embedding_of_isCycle {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (hc : p.IsChordless) : Nonempty (cycleGraph p.length ↪g G) := by
  have hi {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
      (h : p.getVert i = p.getVert j) : i = j := hp.getVert_injOn' hi hj h
  have key {i j : Fin p.length} (h : i.val + 1 = j.val) :
      G.Adj (p.getVert i) (p.getVert j) := by
    simpa only [h] using p.adj_getVert_succ (i := i.val) i.isLt
  refine ⟨{ toFun := fun i => p.getVert i
            inj' := fun i j h => Fin.ext (hi i.isLt j.isLt h)
            map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j
  rw [cycleGraph_adj_iff_val (by have := hp.three_le_length; omega)]
  constructor
  · intro hadj
    have he := hc.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj
    obtain ⟨k, hk, he⟩ := p.mk_mem_edges_iff_exists.mp he
    rw [Sym2.eq_iff] at he
    by_cases hkl : k + 1 < p.length
    · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := hi hk i.isLt ha
        have := hi hkl j.isLt hb
        omega
      · have := hi hk j.isLt ha
        have := hi hkl i.isLt hb
        omega
    · have hlast : k + 1 = p.length := by omega
      rw [hlast, Walk.getVert_length] at he
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := hi hk i.isLt ha
        have := hi (by have := hp.three_le_length; omega) j.isLt (p.getVert_zero.trans hb)
        omega
      · have := hi hk j.isLt ha
        have := hi (by have := hp.three_le_length; omega) i.isLt (p.getVert_zero.trans hb)
        omega
  · rintro (h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩)
    · exact key h
    · exact (key h).symm
    · simpa only [hi, show j.val = p.length - 1 by omega, Walk.getVert_zero,
        Walk.penultimate] using (p.adj_penultimate hp.not_nil).symm
    · simpa only [hj, show i.val = p.length - 1 by omega, Walk.getVert_zero,
        Walk.penultimate] using p.adj_penultimate hp.not_nil

/-- Chordality is equivalent to excluding induced cycle graphs of length at least four.
This relates the walk definition to the representation used by elimination-order arguments. -/
theorem isChordal_iff_not_cycleGraph_isIndContained :
    IsChordal G ↔ ∀ n, 4 ≤ n → ¬cycleGraph n ⊴ G := by
  constructor
  · intro hG n hn he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    obtain rfl : n = k + 3 := by omega
    obtain ⟨f⟩ := he
    exact hG ((cycleGraph.cycle k).map f.toHom)
      (cycleGraph.isCycle_cycle.map f.injective) (by simp; omega)
      (Walk.IsChordless.map f (cycleGraph_isChordless_cycle k))
  · intro hG v p hp hlen hc
    exact hG p.length hlen (exists_embedding_of_isCycle hp hc)

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Closing induced paths -/

/-- Closing a chordless path of at least two edges in a chordal induced subgraph forces the
closing vertex to have a neighbor in the interior of the path. Induced paths use Mathlib's
`Walk.IsPath` and `Walk.IsChordless` together. -/
theorem IsChordal.exists_adj_of_isPath_induce {s : Set V} (hG : IsChordal (G.induce s))
    {x y w : V} {p : G.Walk x y} (hp : p.IsPath) (hc : p.IsChordless) (hlen : 2 ≤ p.length)
    (hps : ∀ v ∈ p.support, v ∈ s) (hws : w ∈ s) (hw : w ∉ p.support)
    (hx : G.Adj w x) (hy : G.Adj w y) :
    ∃ v ∈ p.support, v ≠ x ∧ v ≠ y ∧ G.Adj w v := by
  by_contra hcon
  have hno (v : V) (hv : v ∈ p.support) (hadj : G.Adj w v) : v = x ∨ v = y := by
    by_contra hne
    exact hcon ⟨v, hv, by tauto, by tauto, hadj⟩
  have hxy : x ≠ y := by
    intro h
    have := hp.getVert_injOn (by simp : 0 ≤ p.length) (le_refl p.length)
      (by simpa only [Walk.getVert_zero, Walk.getVert_length] using h)
    omega
  let q : G.Walk w w := (p.concat hy.symm).cons hx
  have hqcycle : q.IsCycle := by
    apply (p.concat hy.symm).cons_isCycle_iff hx |>.mpr
    refine ⟨hp.concat hw hy.symm, ?_⟩
    simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (he | he)
    · exact hw (p.fst_mem_support_of_mem_edges he)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨hwy, _⟩ | ⟨_, hxy'⟩
      · exact hw (hwy ▸ p.end_mem_support)
      · exact hxy hxy'
  have hqchordless : q.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hab
    have hmem {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support)
        (hadj : G.Adj a b) := hc.mem_edges ha hb hadj
    simp only [q, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at ha hb
    simp only [q, Walk.edges_cons, Walk.edges_concat, List.mem_cons, List.concat_eq_append,
      List.mem_append]
    grind [Sym2.eq_swap, G.adj_comm]
  have hqs : ∀ v ∈ q.support, v ∈ s := by
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact hws
    · exact hps v hv
    · exact hws
  apply hG (q.induce s hqs) (Walk.isCycle_induce.mpr hqcycle)
    (by simp only [Walk.length_induce, q, Walk.length_cons, Walk.length_concat]; omega)
  apply Walk.IsChordless.of_map (f := (Embedding.induce s).toCopy)
  simpa using hqchordless

/-! ### Perfect elimination orders -/

/-- A *perfect elimination order* lists distinct vertices of `G` so that the neighbors of each
listed vertex that are listed after it are pairwise adjacent: for `i < j`, `i < k` and `j ≠ k`, if
`σ[i]` is adjacent to `σ[j]` and to `σ[k]` then `σ[j]` is adjacent to `σ[k]`. Equivalently, every
listed vertex is simplicial in the subgraph induced by itself and the vertices after it.

The definition constrains only the listed vertices: `σ` is a perfect elimination order of the
subgraph of `G` induced by them, and of `G` itself when it lists every vertex. -/
structure IsPerfectEliminationOrder (G : SimpleGraph V) (σ : List V) : Prop where
  /-- Every vertex is listed at most once. -/
  nodup : σ.Nodup
  /-- Each vertex's later neighbors form a clique, using Mathlib's `IsClique`. -/
  clique (i : Fin σ.length) :
    G.IsClique {v | ∃ j : Fin σ.length, i < j ∧ σ[j] = v ∧ G.Adj σ[i] v}

/-- Two distinct later neighbors of a vertex in a perfect elimination order are adjacent. -/
theorem IsPerfectEliminationOrder.adj {σ : List V} (h : IsPerfectEliminationOrder G σ)
    (i j k : ℕ) (hj : j < σ.length) (hk : k < σ.length) (hij : i < j) (hik : i < k)
    (hjk : j ≠ k) (hij' : G.Adj (σ[i]'(hij.trans hj)) σ[j])
    (hik' : G.Adj (σ[i]'(hij.trans hj)) σ[k]) : G.Adj σ[j] σ[k] :=
  h.clique ⟨i, hij.trans hj⟩ ⟨⟨j, hj⟩, hij, rfl, hij'⟩ ⟨⟨k, hk⟩, hik, rfl, hik'⟩
    (fun he => hjk (h.nodup.getElem_inj_iff.mp he))

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Perfect elimination orders with positions in `Fin σ.length`; with decidable vertex equality
and decidable adjacency, this is a decidable proposition. -/
theorem isPerfectEliminationOrder_iff_fin {σ : List V} :
    IsPerfectEliminationOrder G σ ↔ σ.Nodup ∧ ∀ i j k : Fin σ.length, i < j → i < k → j ≠ k →
      G.Adj σ[i] σ[j] → G.Adj σ[i] σ[k] → G.Adj σ[j] σ[k] := by
  constructor
  · intro h
    exact ⟨h.nodup, fun i j k hij hik hjk => h.adj i j k j.isLt k.isLt hij hik
      (Fin.val_ne_of_ne hjk)⟩
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun i a ha b hb hab => ?_⟩
    obtain ⟨j, hij, rfl, hija⟩ := ha
    obtain ⟨k, hik, rfl, hikb⟩ := hb
    exact h i j k hij hik (fun he => hab (congrArg (fun t : Fin σ.length => σ[t]) he)) hija hikb

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Dropping the first vertex of a perfect elimination order leaves a perfect elimination order. -/
theorem IsPerfectEliminationOrder.of_cons {v : V} {σ : List V}
    (h : IsPerfectEliminationOrder G (v :: σ)) : IsPerfectEliminationOrder G σ := by
  apply isPerfectEliminationOrder_iff_fin.mpr
  refine ⟨(List.nodup_cons.mp h.nodup).2, fun i j k hij hik hjk => ?_⟩
  exact h.adj (i.val + 1) (j.val + 1) (k.val + 1) (Nat.succ_lt_succ j.isLt)
    (Nat.succ_lt_succ k.isLt) (by omega) (by omega)
    (by have := Fin.val_ne_of_ne hjk; omega)

/-- The later listed neighbors of the first vertex of a perfect elimination order are pairwise
adjacent. -/
theorem IsPerfectEliminationOrder.adj_of_cons {v : V} {σ : List V}
    (h : IsPerfectEliminationOrder G (v :: σ)) {a b : V} (ha : a ∈ σ) (hb : b ∈ σ) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) : G.Adj a b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have hjk : j + 1 ≠ k + 1 := by
    rintro h'
    obtain rfl : j = k := by omega
    exact hab rfl
  exact h.adj 0 (j + 1) (k + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hk) (by omega)
    (by omega) hjk hva hvb

/-- No induced cycle of length at least four lies within the vertices of a perfect elimination
order: the vertex of the cycle listed first has two nonadjacent neighbors on the cycle, both
listed after it. -/
private theorem IsPerfectEliminationOrder.not_embedding {σ : List V}
    (h : IsPerfectEliminationOrder G σ) {n : ℕ} (hn : 4 ≤ n) (f : cycleGraph n ↪g G)
    (hf : ∀ x, f x ∈ σ) : False := by
  classical
  let p : Fin n → ℕ := fun x => σ.idxOf (f x)
  have hp (x : Fin n) : p x < σ.length := List.idxOf_lt_length_of_mem (hf x)
  have hσ (x : Fin n) : σ[p x]'(hp x) = f x := List.getElem_idxOf (hp x)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, b, hia, hib, hab, hnot⟩ := cycleGraph_exists_not_adj hn i
  have hne {x y : Fin n} (hxy : x ≠ y) : p x ≠ p y := fun heq =>
    hxy (f.injective (by rw [← hσ x, ← hσ y]; simp only [heq]))
  have hlt (c : Fin n) (hc : (cycleGraph n).Adj i c) : p i < p c :=
    lt_of_le_of_ne (hi c (Finset.mem_univ _)) (hne ((cycleGraph n).ne_of_adj hc))
  have key := h.adj (p i) (p a) (p b) (hp a) (hp b) (hlt a hia) (hlt b hib) (hne hab)
  simp only [hσ] at key
  exact hnot (f.map_adj_iff.mp (key (f.map_adj_iff.mpr hia) (f.map_adj_iff.mpr hib)))

/-- **A perfect elimination order induces a chordal graph.** -/
theorem IsPerfectEliminationOrder.isChordal_induce {σ : List V}
    (h : IsPerfectEliminationOrder G σ) : IsChordal (G.induce {v | v ∈ σ}) :=
  isChordal_iff_not_cycleGraph_isIndContained.mpr fun _ hn ⟨f⟩ =>
    h.not_embedding hn (f.trans (Embedding.induce _)) fun x => (f x).property

/-- **Graphs with a perfect elimination order are chordal.** -/
theorem IsPerfectEliminationOrder.isChordal {σ : List V} (h : IsPerfectEliminationOrder G σ)
    (hσ : ∀ v, v ∈ σ) : IsChordal G :=
  isChordal_iff_not_cycleGraph_isIndContained.mpr fun _ hn ⟨f⟩ =>
    h.not_embedding hn f fun x => hσ (f x)

end Cslib.ForMathlib.SimpleGraph
