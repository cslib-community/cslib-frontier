/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalAC0
public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.SmallThreshold
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.GetD

/-!
# `k`-Vertex-Cover in a local AC⁰ class

This module proves the \[OS18\] `k`-Vertex-Cover bullet of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63], the circuit behind the
magnification theorem of [Oliveira and Santhanam, Theorem 33][OliveiraSanthanam2018]: for
`k = (log n) ^ C`, `k`-Vertex-Cover on `n`-vertex graphs, given by their `m = n.choose 2` edge
bits, is in `[1, (log n) ^ (4 C), 1]–AC⁰_d[m ^ (1 + ε_d)]` with `ε_d → 0`. Here one depth
`d = 48 C + 21` serves every `ε`: the number of gates is at most `m ^ (1 + ε)` for all large `m`.

For `C ≥ 1` and `n ≥ 8` the circuit computes Buss's kernel
(`Cslib.Complexity.VertexCover.bussKernel`) with
target `κ = min ((log₂ n) ^ C) n`, in three layers: the vertices of degree greater than `κ`, the
remaining non-isolated vertices, and for each such vertex its rank among them, all by
`Cslib.Circuits.Boolean.Unbounded.smallThreshold`. It then rejects if there are more than `κ`
vertices of high degree or more than `κ (κ + 1)` remaining ones, and otherwise asks a single oracle
gate about the kernel on `κ (κ + 1)` vertices and the remaining target in unary. The oracle answers
whether such a kernel has a vertex cover of the target size. Smaller graphs are decided by brute
force without oracle gates. At `C = 0`, where `k = 1` and the bullet's locality bound is one, the
circuit has no oracle gate: it tests whether some vertex lies on every edge. Lengths that are not
of the form `n.choose 2` are rejected.

Compared with the source: the logarithm is `Nat.log 2`; the locality bound at length
`m = n.choose 2` is `(log₂ n) ^ (4 C)`, where `n` is recovered from `m` as `√(2 m) + 1`; and the
depth counts every gate, negations included. The size is the number of gates, the measure of
[Oliveira and Santhanam, Section 2][OliveiraSanthanam2018]; no bound on the number of wires is
claimed, and the hash family used here is too large for a near-linear one. The circuits are
nonuniform, and no complexity bound on the oracle is claimed.

Source locators: ECCC TR19-168, Appendix A.2, Proposition 63, fourth bullet (p. 52); ECCC
TR18-139, Section 4.1, Theorem 33 and its proof (pp. 23–25).

## Main definitions

* `Cslib.Complexity.VertexCover.edgeWords`: `k`-Vertex-Cover on edge words.

## Main results

* `Cslib.Complexity.VertexCover.ofFn_mem_edgeWords_iff`: membership of an edge word.
* `Cslib.Complexity.VertexCover.localAC0Class_edgeWords`: `(log₂ n) ^ C`-Vertex-Cover is in
  `[1, (log₂ n) ^ (4 C), 1]–AC⁰_{48 C + 21}[m ^ (1 + o(1))]`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Complexity.VertexCover

open Filter Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
  Cslib.BitString.Graph

/-- **`k`-Vertex-Cover on edge words** [Oliveira and Santhanam, Definition 32]
[OliveiraSanthanam2018]: the words listing the edge bits of a graph on some number `n` of vertices
(`Cslib.BitString.Graph.graph`) that has a vertex cover of at most `k n` vertices. -/
def edgeWords (k : ℕ → ℕ) : Language Bool :=
  ({w | ∃ (n : ℕ) (x : BitString (edgeCount n)), List.ofFn x = w ∧
    ∃ S : Finset (Fin n), S.card ≤ k n ∧ (BitString.Graph.graph x).IsVertexCover S} :
      Set (List Bool))

private theorem eq_or_le_one_of_edgeCount_eq {n m : ℕ} (h : edgeCount n = edgeCount m) :
    n = m ∨ n ≤ 1 ∧ m ≤ 1 := by
  have hlt (a b : ℕ) (hab : a < b) (hb : 2 ≤ b) : edgeCount a < edgeCount b := by
    simp only [edgeCount_eq_choose]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.choose_pos hb
    · refine lt_of_lt_of_le ?_ (Nat.choose_le_choose 2 hab)
      rw [Nat.succ_eq_add_one, Nat.choose_succ_succ' a 1, Nat.choose_one_right]
      change a.choose 2 < a + a.choose 2
      omega
  rcases lt_trichotomy n m with hnm | rfl | hnm
  · by_cases hm : 2 ≤ m
    · exact absurd h (hlt n m hnm hm).ne
    · omega
  · exact Or.inl rfl
  · by_cases hn : 2 ≤ n
    · exact absurd h (hlt m n hnm hn).ne'
    · omega

private theorem isVertexCover_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (G : SimpleGraph (Fin n)) :
    G.IsVertexCover (∅ : Finset (Fin n)) :=
  have := Fin.subsingleton_iff_le_one.2 hn
  fun u v h => absurd (Subsingleton.elim u v) h.ne

/-- The word of a graph on `n` vertices is in `k`-Vertex-Cover exactly when the graph has a vertex
cover of at most `k n` vertices. -/
theorem ofFn_mem_edgeWords_iff (k : ℕ → ℕ) {n : ℕ} (x : BitString (edgeCount n)) :
    List.ofFn x ∈ edgeWords k ↔
      ∃ S : Finset (Fin n), S.card ≤ k n ∧ (BitString.Graph.graph x).IsVertexCover S := by
  refine ⟨fun ⟨m, y, h, S, hS, hc⟩ => ?_, fun h => ⟨n, x, rfl, h⟩⟩
  have hlen : edgeCount m = edgeCount n := by simpa using congrArg List.length h
  rcases eq_or_le_one_of_edgeCount_eq hlen with rfl | ⟨-, hn⟩
  · obtain rfl := List.ofFn_injective h
    exact ⟨S, hS, hc⟩
  · exact ⟨∅, Nat.zero_le _, isVertexCover_empty_of_le_one hn _⟩

/-! ### The kernel in a simple graph -/

section Kernel

variable {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℕ)

open scoped Classical in
/-- The vertices of degree greater than `κ`. -/
private noncomputable def highSet : Finset (Fin n) := {v | κ < #{u | G.Adj v u}}

open scoped Classical in
/-- The vertices of degree at most `κ` with a neighbour of degree at most `κ`. -/
private noncomputable def activeSet : Finset (Fin n) :=
  {v | v ∉ highSet G κ ∧ ∃ u, u ∉ highSet G κ ∧ G.Adj u v}

/-- The number of active vertices before `v`. -/
private noncomputable def rank (v : Fin n) : ℕ := #{u ∈ activeSet G κ | u < v}

/-- Positions `i` and `j` of the kernel are joined when the active vertices of ranks `i` and `j`
are. -/
private def kernelRel (s : ℕ) (i j : Fin s) : Prop :=
  ∃ a ∈ activeSet G κ, ∃ b ∈ activeSet G κ, rank G κ a = i ∧ rank G κ b = j ∧ G.Adj a b

private theorem kernelRel_comm {s : ℕ} (i j : Fin s) : kernelRel G κ s i j ↔ kernelRel G κ s j i :=
  ⟨fun ⟨a, ha, b, hb, hi, hj, h⟩ => ⟨b, hb, a, ha, hj, hi, h.symm⟩,
    fun ⟨a, ha, b, hb, hj, hi, h⟩ => ⟨b, hb, a, ha, hi, hj, h.symm⟩⟩

/-- The kernel graph on `s` vertices. -/
private def kernelGraph (s : ℕ) : SimpleGraph (Fin s) := SimpleGraph.fromRel (kernelRel G κ s)

private theorem kernelGraph_adj {s : ℕ} {i j : Fin s} :
    (kernelGraph G κ s).Adj i j ↔ i ≠ j ∧ kernelRel G κ s i j := by
  rw [kernelGraph, SimpleGraph.fromRel_adj, kernelRel_comm G κ j i, or_self]

private theorem rank_lt {a : Fin n} (ha : a ∈ activeSet G κ) : rank G κ a < #(activeSet G κ) :=
  card_lt_card (filter_ssubset.2 ⟨a, ha, lt_irrefl a⟩)

open scoped Classical in
/-- `G` as a graph with a vertex list and an edge list, for Buss's kernel. -/
private noncomputable def listGraph : Complexity.Graph :=
  ⟨List.range n,
    ({q | G.Adj q.fst q.snd} : Finset (Fin n × Fin n)).toList.map fun q => (q.fst.val, q.snd.val)⟩

private theorem mem_edges_listGraph {u v : ℕ} :
    (u, v) ∈ (listGraph G).edges ↔ ∃ a b : Fin n, a.val = u ∧ b.val = v ∧ G.Adj a b := by
  simp only [listGraph, List.mem_map, mem_toList, mem_filter, mem_univ, true_and, Prod.exists,
    Prod.mk.injEq]
  exact exists₂_congr fun _ _ => by tauto

private theorem adj_listGraph (a b : Fin n) :
    (listGraph G).toSimpleGraph.Adj a.val b.val ↔ G.Adj a b := by
  rw [Graph.toSimpleGraph_adj, mem_edges_listGraph, mem_edges_listGraph]
  constructor
  · rintro ⟨-, ⟨a', b', ha, hb, h⟩ | ⟨b', a', hb, ha, h⟩⟩
    · rwa [Fin.val_inj.1 ha, Fin.val_inj.1 hb] at h
    · rw [Fin.val_inj.1 ha, Fin.val_inj.1 hb] at h
      exact h.symm
  · exact fun h => ⟨fun e => h.ne (Fin.ext e), Or.inl ⟨a, b, rfl, rfl, h⟩⟩

private theorem distinctVertices_listGraph : (listGraph G).distinctVertices = List.range n := by
  rw [Graph.distinctVertices, selectDistinct_replicate_eq_eraseDups]
  exact List.eraseDups_eq_self.2 List.nodup_range

private theorem length_filter_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = #{u : Fin n | p u.val = true} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p), List.toFinset_filter,
    List.toFinset_range, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

private theorem getElem?_filter_range_eq_some_iff (p : ℕ → Bool) (n i v : ℕ) :
    ((List.range n).filter p)[i]? = some v ↔
      v < n ∧ p v = true ∧ ((List.range v).filter p).length = i := by
  have key (h : v < n) (hp : p v = true) :
      ((List.range n).filter p)[((List.range v).filter p).length]? = some v := by
    obtain ⟨m, rfl⟩ : ∃ m, n = v + (m + 1) := ⟨n - v - 1, by omega⟩
    rw [List.range_add, List.filter_append, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simpa using hp)]
    rfl
  constructor
  · intro h
    have hm := List.mem_of_getElem? h
    rw [List.mem_filter, List.mem_range] at hm
    have hk := key hm.left hm.right
    exact ⟨hm.left, hm.right, (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hk).choose
      (List.nodup_range.filter p)).1 (hk.trans h.symm)⟩
  · rintro ⟨h, hp, rfl⟩
    exact key h hp

variable (hκ : κ ≤ n)
include hκ

private theorem cap_listGraph : cap ⟨listGraph G, κ⟩ = κ := by
  rw [cap_eq]
  simpa [listGraph, List.toFinset_range] using hκ

private theorem isHigh_listGraph (a : Fin n) :
    Buss.isHigh ⟨listGraph G, κ⟩ a.val = true ↔ a ∈ highSet G κ := by
  classical
  have hdeg : Buss.degree (listGraph G) a.val = #{u | G.Adj a u} := by
    rw [Buss.degree, distinctVertices_listGraph, List.countP_eq_length_filter, length_filter_range]
    exact congrArg card (filter_congr fun u _ => by
      rw [Graph.adjBool_eq_true_iff, adj_listGraph])
  simp only [Buss.isHigh, cap_listGraph G κ hκ, hdeg, decide_eq_true_eq, highSet, mem_filter,
    mem_univ, true_and]

private theorem length_high_listGraph :
    (Buss.high ⟨listGraph G, κ⟩).length = #(highSet G κ) := by
  rw [Buss.high, distinctVertices_listGraph, length_filter_range]
  exact congrArg card (by ext a; simp [isHigh_listGraph G κ hκ])

omit hκ in
private theorem active_listGraph :
    Buss.active ⟨listGraph G, κ⟩ = (List.range n).filter fun v =>
      Buss.isActive ⟨listGraph G, κ⟩ v && !Buss.isHigh ⟨listGraph G, κ⟩ v := by
  rw [Buss.active, Buss.low, distinctVertices_listGraph, List.filter_filter]

private theorem isActive_listGraph (a : Fin n) :
    (Buss.isActive ⟨listGraph G, κ⟩ a.val && !Buss.isHigh ⟨listGraph G, κ⟩ a.val) = true ↔
      a ∈ activeSet G κ := by
  classical
  have h : Buss.isActive ⟨listGraph G, κ⟩ a.val = true ↔
      ∃ b, b ∉ highSet G κ ∧ G.Adj b a := by
    simp only [Buss.isActive, Buss.low, distinctVertices_listGraph, List.any_eq_true,
      List.mem_filter, List.mem_range, Bool.not_eq_true', Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨u, ⟨hu, hlow⟩, hadj⟩
      refine ⟨⟨u, hu⟩, fun h => ?_, ((adj_listGraph G a ⟨u, hu⟩).1 hadj).symm⟩
      rw [(isHigh_listGraph G κ hκ ⟨u, hu⟩).2 h] at hlow
      exact Bool.noConfusion hlow
    · rintro ⟨b, hb, hadj⟩
      exact ⟨b.val, ⟨b.isLt, Bool.eq_false_iff.2 fun h => hb ((isHigh_listGraph G κ hκ b).1 h)⟩,
        (adj_listGraph G a b).2 hadj.symm⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h, isHigh_listGraph G κ hκ,
    and_comm]
  simp only [activeSet, mem_filter, mem_univ, true_and]

private theorem length_active_listGraph :
    (Buss.active ⟨listGraph G, κ⟩).length = #(activeSet G κ) := by
  rw [active_listGraph G κ, length_filter_range]
  exact congrArg card (by ext a; simp only [mem_filter, mem_univ, true_and,
    isActive_listGraph G κ hκ])

private theorem getElem?_active_listGraph (a : Fin n) (i : ℕ) :
    (Buss.active ⟨listGraph G, κ⟩)[i]? = some a.val ↔ a ∈ activeSet G κ ∧ rank G κ a = i := by
  rw [active_listGraph G κ, getElem?_filter_range_eq_some_iff, and_iff_right a.isLt,
    isActive_listGraph G κ hκ]
  refine and_congr_right fun _ => Eq.to_iff (congrArg (· = i) ?_)
  rw [length_filter_range, rank, ← card_map (Fin.castLEEmb a.isLt.le)]
  refine congrArg card (Finset.ext fun u => ?_)
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(isActive_listGraph G κ hκ (v.castLE a.isLt.le)).1 hv, v.isLt⟩
  · rintro ⟨hu, hlt⟩
    exact ⟨⟨u.val, hlt⟩, (isActive_listGraph G κ hκ u).2 hu, rfl⟩

private theorem mem_edges_buss (i j : ℕ) :
    (i, j) ∈ Buss.edges ⟨listGraph G, κ⟩ ↔
      ∃ a ∈ activeSet G κ, ∃ b ∈ activeSet G κ, rank G κ a = i ∧ rank G κ b = j ∧ G.Adj a b := by
  set l := Buss.active ⟨listGraph G, κ⟩ with hl
  have h : (i, j) ∈ Buss.edges ⟨listGraph G, κ⟩ ↔ ∃ u v, l[i]? = some u ∧ l[j]? = some v ∧
      (listGraph G).toSimpleGraph.Adj u v := by
    simp only [Buss.edges, ← hl, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Prod.mk.injEq, Graph.adjBool_eq_true_iff, List.getElem?_eq_some_iff]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hadj⟩, rfl, rfl⟩
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hadj
      exact ⟨_, _, ⟨hi, rfl⟩, ⟨hj, rfl⟩, hadj⟩
    · rintro ⟨_, _, ⟨hi, rfl⟩, ⟨hj, rfl⟩, hadj⟩
      refine ⟨i, hi, j, ⟨hj, ?_⟩, rfl, rfl⟩
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have hlt {u k : ℕ} (hu : l[k]? = some u) : u < n := by
    rw [hl, active_listGraph G κ] at hu
    exact ((getElem?_filter_range_eq_some_iff _ _ _ _).1 hu).left
  rw [h]
  constructor
  · rintro ⟨u, v, hu, hv, hadj⟩
    have ha := (getElem?_active_listGraph G κ hκ ⟨u, hlt hu⟩ i).1 hu
    have hb := (getElem?_active_listGraph G κ hκ ⟨v, hlt hv⟩ j).1 hv
    exact ⟨_, ha.left, _, hb.left, ha.right, hb.right,
      (adj_listGraph G ⟨u, hlt hu⟩ ⟨v, hlt hv⟩).1 hadj⟩
  · rintro ⟨a, ha, b, hb, hi, hj, hab⟩
    exact ⟨_, _, (getElem?_active_listGraph G κ hκ a i).2 ⟨ha, hi⟩,
      (getElem?_active_listGraph G κ hκ b j).2 ⟨hb, hj⟩, (adj_listGraph G a b).2 hab⟩

private theorem adj_bussGraph (i j : ℕ) :
    (Buss.graph ⟨listGraph G, κ⟩).toSimpleGraph.Adj i j ↔ i ≠ j ∧
      ∃ a ∈ activeSet G κ, ∃ b ∈ activeSet G κ, rank G κ a = i ∧ rank G κ b = j ∧ G.Adj a b := by
  rw [Graph.toSimpleGraph_adj]
  change _ ∧ ((i, j) ∈ Buss.edges _ ∨ (j, i) ∈ Buss.edges _) ↔ _
  rw [mem_edges_buss G κ hκ, mem_edges_buss G κ hκ]
  refine and_congr_right fun _ => or_iff_left_of_imp fun ⟨a, ha, b, hb, hj, hi, h⟩ => ?_
  exact ⟨b, hb, a, ha, hi, hj, h.symm⟩

private theorem mem_vertexCover_bussGraph_iff (hh : #(highSet G κ) ≤ κ)
    (ha : #(activeSet G κ) ≤ κ * (κ + 1)) :
    (⟨Buss.graph ⟨listGraph G, κ⟩, Buss.param ⟨listGraph G, κ⟩⟩ : VertexCoverInstance) ∈
        VertexCover ↔
      ∃ S : Finset (Fin (κ * (κ + 1))),
        S.card ≤ κ - #(highSet G κ) ∧ (kernelGraph G κ (κ * (κ + 1))).IsVertexCover S := by
  set x : VertexCoverInstance := ⟨listGraph G, κ⟩ with hx
  have hp : Buss.param x = κ - #(highSet G κ) := by
    rw [Buss.param, hx, cap_listGraph G κ hκ, length_high_listGraph G κ hκ]
  have hnum : Buss.param x ≤ Buss.numVertices x ∧ #(activeSet G κ) ≤ Buss.numVertices x := by
    have hlow : (Buss.high x).length + (Buss.low x).length = n := by
      rw [Buss.high, Buss.low, ← List.length_eq_length_filter_add, hx, distinctVertices_listGraph,
        List.length_range]
    have hact : (Buss.active x).length ≤ (Buss.low x).length := List.length_filter_le _ _
    rw [length_active_listGraph G κ hκ] at hact
    rw [length_high_listGraph G κ hκ] at hlow
    rw [Buss.numVertices, le_min_iff, le_min_iff, length_active_listGraph G κ hκ]
    omega
  have hadj (i j : Fin (κ * (κ + 1))) : (kernelGraph G κ (κ * (κ + 1))).Adj i j ↔
      (Buss.graph x).toSimpleGraph.Adj i.val j.val := by
    rw [kernelGraph_adj, adj_bussGraph G κ hκ, Ne, Ne, Fin.val_inj]
    rfl
  have hbound (u v : ℕ) (h : (Buss.graph x).toSimpleGraph.Adj u v) :
      u < #(activeSet G κ) ∧ v < #(activeSet G κ) := by
    obtain ⟨-, a, ha, b, hb, rfl, rfl, -⟩ := (adj_bussGraph G κ hκ u v).1 h
    exact ⟨rank_lt G κ ha, rank_lt G κ hb⟩
  rw [mem_VertexCover_iff_exists_card_le]
  change Buss.param x ≤ (List.range (Buss.numVertices x)).toFinset.card ∧ (∃ S : Finset ℕ,
    (∀ v ∈ S, v ∈ List.range (Buss.numVertices x)) ∧ (∀ u ∈ List.range (Buss.numVertices x),
      ∀ v ∈ List.range (Buss.numVertices x), (Buss.graph x).toSimpleGraph.Adj u v →
        u ∈ S ∨ v ∈ S) ∧ S.card ≤ Buss.param x) ↔ _
  rw [List.toFinset_range, card_range, and_iff_right hnum.left, hp]
  constructor
  · rintro ⟨S, -, hS, hc⟩
    refine ⟨univ.filter fun i : Fin (κ * (κ + 1)) => i.val ∈ S,
      (card_le_card_of_injOn Fin.val (fun i hi => (mem_filter.1 hi).right)
        Fin.val_injective.injOn).trans hc, fun i j hij => ?_⟩
    have h := (hadj i j).1 hij
    have hb := hbound _ _ h
    simpa using hS i.val (List.mem_range.2 (hb.left.trans_le hnum.right)) j.val
      (List.mem_range.2 (hb.right.trans_le hnum.right)) h
  · rintro ⟨S, hc, hS⟩
    refine ⟨{v ∈ S.map Fin.valEmbedding | v < Buss.numVertices x},
      fun v hv => List.mem_range.2 (mem_filter.1 hv).right, fun u hu v hv huv => ?_,
      (card_filter_le _ _).trans ((card_map _).trans_le hc)⟩
    have hb := hbound _ _ huv
    have h := hS ((hadj ⟨u, hb.left.trans_le ha⟩ ⟨v, hb.right.trans_le ha⟩).2 huv)
    exact h.imp (fun h => mem_filter.2 ⟨mem_map.2 ⟨_, h, rfl⟩, List.mem_range.1 hu⟩)
      fun h => mem_filter.2 ⟨mem_map.2 ⟨_, h, rfl⟩, List.mem_range.1 hv⟩

/-- Buss's reduction in the graph: a cover of at most `κ` vertices exists exactly when few
vertices have high degree, few remaining ones are non-isolated, and the kernel has a cover of the
remaining target. -/
private theorem exists_isVertexCover_iff_kernel :
    (∃ S : Finset (Fin n), S.card ≤ κ ∧ G.IsVertexCover S) ↔
      #(highSet G κ) ≤ κ ∧ #(activeSet G κ) ≤ κ * (κ + 1) ∧
        ∃ S : Finset (Fin (κ * (κ + 1))),
          S.card ≤ κ - #(highSet G κ) ∧ (kernelGraph G κ (κ * (κ + 1))).IsVertexCover S := by
  have hmem : (⟨listGraph G, κ⟩ : VertexCoverInstance) ∈ VertexCover ↔
      ∃ S : Finset (Fin n), S.card ≤ κ ∧ G.IsVertexCover S := by
    have hv : (listGraph G).vertices.toFinset.card = n := by simp [listGraph, List.toFinset_range]
    rw [mem_VertexCover_iff_exists_card_le]
    dsimp only
    rw [hv, and_iff_right hκ]
    constructor
    · rintro ⟨S, -, hS, hc⟩
      refine ⟨univ.filter fun a : Fin n => a.val ∈ S,
        (card_le_card_of_injOn Fin.val (fun a ha => (mem_filter.1 ha).right)
          Fin.val_injective.injOn).trans hc, fun a b hab => ?_⟩
      simpa using hS a.val (List.mem_range.2 a.isLt) b.val (List.mem_range.2 b.isLt)
        ((adj_listGraph G a b).2 hab)
    · rintro ⟨S, hc, hS⟩
      refine ⟨S.map Fin.valEmbedding, fun v hv => ?_, fun u hu v hv huv => ?_,
        (card_map _).trans_le hc⟩
      · obtain ⟨a, -, rfl⟩ := mem_map.1 hv
        exact List.mem_range.2 a.isLt
      · have hadj := (adj_listGraph G ⟨u, List.mem_range.1 hu⟩ ⟨v, List.mem_range.1 hv⟩).1 huv
        exact (hS hadj).imp (mem_map_of_mem Fin.valEmbedding) (mem_map_of_mem Fin.valEmbedding)
  have haccept : Buss.accept ⟨listGraph G, κ⟩ = true ↔
      #(highSet G κ) ≤ κ ∧ #(activeSet G κ) ≤ κ * (κ + 1) := by
    simp only [Buss.accept, Bool.and_eq_true, decide_eq_true_eq, cap_listGraph G κ hκ,
      length_high_listGraph G κ hκ, length_active_listGraph G κ hκ, true_and]
  rw [← hmem, ← bussKernel_mem_iff, bussKernel]
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := haccept.1 h
    rw [mem_vertexCover_bussGraph_iff G κ hκ h₁ h₂, and_iff_right h₁, and_iff_right h₂]
  · exact iff_of_false Buss.noInstance_notMem fun ⟨h₁, h₂, _⟩ => h (haccept.2 ⟨h₁, h₂⟩)

end Kernel

/-! ### The oracle -/

/-- The number `k ≤ κ` in unary on `κ` bits. -/
private def unaryBits (κ k : ℕ) : List Bool := List.ofFn fun r : Fin κ => decide (r.val < k)

/-- The oracle: the edge bits of a graph on `κ (κ + 1)` vertices followed by a target `k ≤ κ` in
unary on `κ` bits, for the graphs with a vertex cover of at most `k` vertices. -/
private def kernelOracle : Language Bool :=
  ({w | ∃ (κ k : ℕ) (y : BitString (edgeCount (κ * (κ + 1)))), k ≤ κ ∧
    w = List.ofFn y ++ unaryBits κ k ∧
      ∃ S : Finset (Fin (κ * (κ + 1))), S.card ≤ k ∧ (BitString.Graph.graph y).IsVertexCover S} :
    Set (List Bool))

private theorem mem_kernelOracle_iff {κ k : ℕ} (hk : k ≤ κ)
    (y : BitString (edgeCount (κ * (κ + 1)))) :
    List.ofFn y ++ unaryBits κ k ∈ kernelOracle ↔
      ∃ S : Finset (Fin (κ * (κ + 1))), S.card ≤ k ∧ (BitString.Graph.graph y).IsVertexCover S := by
  refine ⟨fun ⟨κ', k', y', hk', h, hS⟩ => ?_, fun h => ⟨κ, k, y, hk, rfl, h⟩⟩
  have hmono : StrictMono fun κ => edgeCount (κ * (κ + 1)) + κ := fun a b hab => by
    refine add_lt_add_of_le_of_lt ?_ hab
    simp only [edgeCount_eq_choose]
    exact Nat.choose_le_choose 2 (Nat.mul_le_mul hab.le (by omega))
  obtain rfl : κ = κ' := hmono.injective (by simpa [unaryBits] using congrArg List.length h)
  obtain ⟨hy, hu⟩ := List.append_inj h (by simp)
  obtain rfl := List.ofFn_injective hy
  obtain rfl : k = k' := by
    have hbit (r : ℕ) (hr : r < κ) : r < k ↔ r < k' :=
      decide_eq_decide.1 (congrFun (List.ofFn_injective hu) ⟨r, hr⟩)
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd ((hbit k (h.trans_le hk')).2 h) (lt_irrefl _)
    · exact h
    · exact absurd ((hbit k' (h.trans_le hk)).1 h) (lt_irrefl _)
  exact hS

/-! ### The circuit -/

/-- The input carrying the edge between two distinct vertices. -/
private noncomputable def edgeWire {n : ℕ} {u v : Fin n} (h : u ≠ v) : Fin (edgeCount n) :=
  edgeEquiv n (BitString.Graph.edge h)

private theorem adj_iff_edgeWire {n : ℕ} (x : BitString (edgeCount n)) {u v : Fin n} (h : u ≠ v) :
    (BitString.Graph.graph x).Adj u v ↔ x (edgeWire h) = true :=
  graph_adj h

section Formulas

variable {n N : ℕ} (κ g L : ℕ) (e : ∀ u v : Fin n, u ≠ v → Fin N) (α γ : Fin n → Fin N)

/-- Whether `v` has degree greater than `κ`. -/
private noncomputable def highF (v : Fin n) : Formula Unbounded.signature N :=
  smallThreshold (κ + 1) g L fun u : {u : Fin n // u ≠ v} => e v u.val u.property.symm

/-- Whether `v` has degree at most `κ` and a neighbour of degree at most `κ`. -/
private noncomputable def activeF (v : Fin n) : Formula Unbounded.signature N :=
  .gate (.and 2) ![.gate .not ![.input (α v)],
    orOver univ fun u : {u : Fin n // u ≠ v} =>
      .gate (.and 2) ![.gate .not ![.input (α u.val)], .input (e u.val v u.property)]]

/-- Whether `v` is active with exactly `i` active vertices before it. -/
private noncomputable def selF (v : Fin n) (i : ℕ) : Formula Unbounded.signature N :=
  .gate (.and 3) ![.input (γ v), smallThreshold i g L fun u : {u : Fin n // u < v} => γ u.val,
    .gate .not ![smallThreshold (i + 1) g L fun u : {u : Fin n // u < v} => γ u.val]]

/-- Whether the active vertices of ranks `p.fst` and `p.snd` are joined. -/
private noncomputable def bitF {s : ℕ} (sel : Fin n → Fin s → Fin N) (p : Fin s × Fin s) :
    Formula Unbounded.signature N :=
  orOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd} => .gate (.and 3)
    ![.input (sel q.val.fst p.fst), .input (sel q.val.snd p.snd),
      .input (e q.val.fst q.val.snd q.property)]

/-- Whether the remaining target `κ - #high` exceeds `r`. -/
private noncomputable def paramF (r : ℕ) : Formula Unbounded.signature N :=
  .gate .not ![smallThreshold (κ - r) g L α]

/-- The output: the two rejection tests and one oracle gate on the kernel and its target. -/
private noncomputable def outputF (sel : Fin n → Fin (κ * (κ + 1)) → Fin N) :
    Formula Unbounded.extSignature N :=
  .gate (.ac (.and 3)) ![
    .gate (.ac .not) ![(smallThreshold (κ + 1) g L α).mapOp toExt],
    .gate (.ac .not) ![(smallThreshold (κ * (κ + 1) + 1) g L γ).mapOp toExt],
    .gate (.gate (edgeCount (κ * (κ + 1)) + κ)) (Fin.append
      (fun i => (bitF e sel (Quot.out ((edgeEquiv _).symm i).val)).mapOp toExt)
      fun r : Fin κ => (paramF κ g L α r.val).mapOp toExt)]

end Formulas

/-- The inputs followed by the values of the formulas `f`. -/
private noncomputable def layer {m p : ℕ} (f : Fin p → Formula Unbounded.signature m) :
    Circuit Unbounded.signature m (m + p) :=
  (Circuit.wiring _ id).append (Circuit.pi fun j => (f j).toCircuit)

private theorem eval_layer {m p : ℕ} (f : Fin p → Formula Unbounded.signature m)
    (x : Fin m → Bool) : (layer f).eval Unbounded.interpretation x =
      Fin.append x fun j => (f j).eval Unbounded.interpretation x := by
  simp [layer]

private theorem size_layer {m p : ℕ} (f : Fin p → Formula Unbounded.signature m) :
    (layer f).size = ∑ j, (f j).size := by
  simp [layer]

private theorem depth_layer_le {m p D : ℕ} (f : Fin p → Formula Unbounded.signature m)
    (h : ∀ j, (f j).depth ≤ D) : (layer f).depth ≤ D :=
  (Circuit.depth_append_le _ _).trans (max_le (by simp)
    (Circuit.depth_pi_le _ fun j => (Formula.depth_toCircuit_le _).trans (h j)))

/-- The three layers: high degrees, active vertices, and ranks. -/
private noncomputable def prefixCircuit (n κ g L : ℕ) : Circuit Unbounded.signature (edgeCount n)
    (edgeCount n + n + n + n * (κ * (κ + 1))) :=
  (layer fun k : Fin (n * (κ * (κ + 1))) => selF g L (Fin.natAdd (edgeCount n + n))
      (finProdFinEquiv.symm k).fst (finProdFinEquiv.symm k).snd.val).comp
    ((layer fun v => activeF (fun _ _ h => Fin.castAdd n (edgeWire h))
        (Fin.natAdd (edgeCount n)) v).comp
      (layer fun v => highF κ g L (fun _ _ h => edgeWire h) v))

/-- The kernelization circuit with its single oracle gate. -/
private noncomputable def kernelCircuit (n κ g L : ℕ) :
    Circuit Unbounded.extSignature (edgeCount n) 1 :=
  (outputF κ g L (fun _ _ h => Fin.castAdd _ (Fin.castAdd n (Fin.castAdd n (edgeWire h))))
    (fun v => Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v)))
    (fun v => Fin.castAdd _ (Fin.natAdd (edgeCount n + n) v))
    fun v i => Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i))).toCircuit.comp
    ((prefixCircuit n κ g L).mapOp toExt)

/-! ### What the circuit computes -/

section Semantics

variable {n N κ g L : ℕ} {x : BitString (edgeCount n)} {y : Fin N → Bool}
  {e : ∀ u v : Fin n, u ≠ v → Fin N} {α γ : Fin n → Fin N}

private theorem eval_highF (hg : 2 * (κ + 1) ^ 2 + 2 ≤ g ^ L)
    (he : ∀ u v h, y (e u v h) = x (edgeWire h)) (v : Fin n) :
    (highF κ g L e v).eval Unbounded.interpretation y = true ↔
      v ∈ highSet (BitString.Graph.graph x) κ := by
  classical
  rw [highF, eval_smallThreshold_eq_true_iff hg, highSet, mem_filter, and_iff_right (mem_univ _),
    ← Nat.succ_le_iff, ← card_map (Function.Embedding.subtype _)]
  refine Eq.to_iff (congrArg (fun s => κ + 1 ≤ #s) (Finset.ext fun u => ?_))
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
    he]
  constructor
  · rintro ⟨⟨u, hu⟩, h, rfl⟩
    exact (adj_iff_edgeWire x hu.symm).2 h
  · exact fun h => ⟨⟨u, h.ne'⟩, (adj_iff_edgeWire x h.ne).1 h, rfl⟩

private theorem eval_activeF (he : ∀ u v h, y (e u v h) = x (edgeWire h))
    (hα : ∀ v, y (α v) = true ↔ v ∈ highSet (BitString.Graph.graph x) κ) (v : Fin n) :
    (activeF e α v).eval Unbounded.interpretation y = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ := by
  classical
  have hnot (u : Fin n) : (!y (α u)) = true ↔ u ∉ highSet (BitString.Graph.graph x) κ := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hα]
  simp only [activeF, Formula.eval_gate, interpretation_and, interpretation_not, decide_eq_true_eq,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_input, hnot,
    eval_orOver_eq_true_iff, mem_univ, true_and, activeSet, mem_filter]
  refine and_congr_right fun _ => ⟨fun ⟨⟨u, hu⟩, h, hx⟩ => ?_, fun ⟨u, h, hadj⟩ => ?_⟩
  · exact ⟨u, h, (adj_iff_edgeWire x hu).2 (he u v hu ▸ hx)⟩
  · exact ⟨⟨u, hadj.ne⟩, h, (he u v hadj.ne).trans ((adj_iff_edgeWire x hadj.ne).1 hadj)⟩

private theorem eval_selF {i : ℕ} (hg : 2 * (i + 1) ^ 2 + 2 ≤ g ^ L)
    (hγ : ∀ v, y (γ v) = true ↔ v ∈ activeSet (BitString.Graph.graph x) κ) (v : Fin n) :
    (selF g L γ v i).eval Unbounded.interpretation y = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ ∧ rank (BitString.Graph.graph x) κ v = i := by
  have hcount : #{u : {u : Fin n // u < v} | y (γ u.val) = true} =
      rank (BitString.Graph.graph x) κ v := by
    rw [rank, ← card_map (Function.Embedding.subtype _)]
    refine congrArg card (Finset.ext fun u => ?_)
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      hγ]
    exact ⟨fun ⟨⟨u, hu⟩, h, e⟩ => e ▸ ⟨h, hu⟩, fun ⟨h, hu⟩ => ⟨⟨u, hu⟩, h, rfl⟩⟩
  have hi : 2 * i ^ 2 + 2 ≤ g ^ L :=
    le_trans (by have := Nat.pow_le_pow_left (show i ≤ i + 1 by omega) 2; omega) hg
  simp only [selF, Formula.eval_gate, interpretation_and, interpretation_not, decide_eq_true_eq,
    Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Formula.eval_input,
    IsEmpty.forall_iff, and_true, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_smallThreshold_eq_true_iff hi, eval_smallThreshold_eq_true_iff hg, hcount]
  rw [hγ]
  exact and_congr_right fun _ => by omega

private theorem eval_bitF {s : ℕ} {sel : Fin n → Fin s → Fin N}
    (he : ∀ u v h, y (e u v h) = x (edgeWire h))
    (hsel : ∀ v i, y (sel v i) = true ↔ v ∈ activeSet (BitString.Graph.graph x) κ ∧
      rank (BitString.Graph.graph x) κ v = i.val) (p : Fin s × Fin s) :
    (bitF e sel p).eval Unbounded.interpretation y = true ↔
      kernelRel (BitString.Graph.graph x) κ s p.fst p.snd := by
  simp only [bitF, eval_orOver_eq_true_iff, mem_univ, true_and, Formula.eval_gate,
    interpretation_and, decide_eq_true_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Formula.eval_input, IsEmpty.forall_iff, and_true, hsel, he]
  constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨ha, hi⟩, ⟨hb, hj⟩, hx⟩
    exact ⟨a, ha, b, hb, hi, hj, (adj_iff_edgeWire x h).2 hx⟩
  · rintro ⟨a, ha, b, hb, hi, hj, hab⟩
    exact ⟨⟨(a, b), hab.ne⟩, ⟨ha, hi⟩, ⟨hb, hj⟩, (adj_iff_edgeWire x hab.ne).1 hab⟩

private theorem graph_eq_kernelGraph {s : ℕ} (K : BitString (edgeCount s))
    (hK : ∀ i, K i = true ↔ kernelRel (BitString.Graph.graph x) κ s
      (Quot.out ((edgeEquiv s).symm i).val).fst (Quot.out ((edgeEquiv s).symm i).val).snd) :
    BitString.Graph.graph K = kernelGraph (BitString.Graph.graph x) κ s := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [graph_adj h, hK, kernelGraph_adj, and_iff_right h, Equiv.symm_apply_apply]
  have hout : s((Quot.out (BitString.Graph.edge h).val).fst,
      (Quot.out (BitString.Graph.edge h).val).snd) = s(i, j) :=
    Quot.out_eq (BitString.Graph.edge h).val
  rcases Sym2.eq_iff.1 hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, kernelRel_comm]

private theorem eval_mapOp_toExt (f : ∀ m, BooleanFunction m)
    (F : Formula Unbounded.signature N) :
    (F.mapOp toExt).eval (extInterpretation f) y = F.eval Unbounded.interpretation y :=
  Formula.eval_mapOp F y

/-- The three layers hold the edge bits, the high degrees, the active vertices and their
ranks. -/
private theorem eval_prefixCircuit (hthr : ∀ t ≤ κ * (κ + 1) + 1, 2 * t ^ 2 + 2 ≤ g ^ L) :
    let y := (prefixCircuit n κ g L).eval Unbounded.interpretation x
    (∀ (u v : Fin n) (h : u ≠ v),
      y (Fin.castAdd _ (Fin.castAdd n (Fin.castAdd n (edgeWire h)))) = x (edgeWire h)) ∧
    (∀ v, y (Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v))) = true ↔
      v ∈ highSet (BitString.Graph.graph x) κ) ∧
    (∀ v, y (Fin.castAdd _ (Fin.natAdd (edgeCount n + n) v)) = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ) ∧
    ∀ (v : Fin n) (i : Fin (κ * (κ + 1))),
      y (Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i))) = true ↔
        v ∈ activeSet (BitString.Graph.graph x) κ ∧
          rank (BitString.Graph.graph x) κ v = i.val := by
  intro y
  have hκs : κ ≤ κ * (κ + 1) := Nat.le_mul_of_pos_right κ (Nat.succ_pos κ)
  have hy : y = (prefixCircuit n κ g L).eval Unbounded.interpretation x := rfl
  rw [prefixCircuit, Circuit.eval_comp, Circuit.eval_comp, eval_layer, eval_layer,
    eval_layer] at hy
  refine ⟨fun u v h => ?_, fun v => ?_, fun v => ?_, fun v i => ?_⟩
  · simp only [hy, Fin.append_left]
  · simp only [hy, Fin.append_left, Fin.append_right]
    exact eval_highF (hthr _ (by omega)) (fun _ _ _ => rfl) v
  · simp only [hy, Fin.append_left, Fin.append_right]
    refine eval_activeF (fun _ _ _ => Fin.append_left _ _ _) (fun u => ?_) v
    rw [Fin.append_right]
    exact eval_highF (hthr _ (by omega)) (fun _ _ _ => rfl) u
  · simp only [hy, Fin.append_right, Equiv.symm_apply_apply]
    refine eval_selF (hthr _ (by omega)) (fun u => ?_) v
    rw [Fin.append_right]
    refine eval_activeF (fun _ _ _ => Fin.append_left _ _ _) (fun w => ?_) u
    rw [Fin.append_right]
    exact eval_highF (hthr _ (by omega)) (fun _ _ _ => rfl) w

private theorem eval_kernelCircuit (hκ : κ ≤ n)
    (hg : 2 * (κ * (κ + 1) + 1) ^ 2 + 2 ≤ g ^ L) :
    (kernelCircuit n κ g L).eval (extInterpretation kernelOracle.slice) x 0 = true ↔
      ∃ S : Finset (Fin n), S.card ≤ κ ∧ (BitString.Graph.graph x).IsVertexCover S := by
  have hthr (t : ℕ) (ht : t ≤ κ * (κ + 1) + 1) : 2 * t ^ 2 + 2 ≤ g ^ L :=
    le_trans (by have := Nat.pow_le_pow_left ht 2; omega) hg
  have hκs : κ ≤ κ * (κ + 1) := Nat.le_mul_of_pos_right κ (Nat.succ_pos κ)
  rw [kernelCircuit, Circuit.eval_comp, Formula.eval_toCircuit,
    Circuit.eval_mapOp (I := Unbounded.interpretation)
      (J := extInterpretation kernelOracle.slice), exists_isVertexCover_iff_kernel _ _ hκ]
  obtain ⟨he, hα, hγ, hsel⟩ := eval_prefixCircuit (x := x) hthr
  set y := (prefixCircuit n κ g L).eval Unbounded.interpretation x
  have hcount {W : Fin n → Fin (edgeCount n + n + n + n * (κ * (κ + 1)))} {A : Finset (Fin n)}
      (h : ∀ v, y (W v) = true ↔ v ∈ A) {t : ℕ} (ht : t ≤ κ * (κ + 1) + 1) :
      (smallThreshold t g L W).eval Unbounded.interpretation y = true ↔ t ≤ #A := by
    rw [eval_smallThreshold_eq_true_iff (hthr t ht)]
    exact Eq.to_iff (congrArg (fun s => t ≤ #s) (Finset.ext fun v => by simp [h]))
  have hnot {W : Fin n → Fin (edgeCount n + n + n + n * (κ * (κ + 1)))} {A : Finset (Fin n)}
      (h : ∀ v, y (W v) = true ↔ v ∈ A) {t : ℕ} (ht : t ≤ κ * (κ + 1) + 1) :
      (!(smallThreshold t g L W).eval Unbounded.interpretation y) = true ↔ #A < t := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hcount h ht, not_le]
  simp only [outputF, Formula.eval_gate, extInterpretation_ac, extInterpretation_gate,
    interpretation_and, interpretation_not, decide_eq_true_eq, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, eval_mapOp_toExt,
    hnot hα (show κ + 1 ≤ κ * (κ + 1) + 1 by omega), hnot hγ le_rfl, Nat.lt_succ_iff,
    Language.slice_eq_true_iff]
  refine and_congr_right fun hh => and_congr_right fun _ => ?_
  set K : BitString (edgeCount (κ * (κ + 1))) := fun i =>
    (bitF (fun _ _ h => Fin.castAdd (n * (κ * (κ + 1)))
        (Fin.castAdd n (Fin.castAdd n (edgeWire h))))
      (fun v i => Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i)))
      (Quot.out ((edgeEquiv _).symm i).val)).eval Unbounded.interpretation y with hK
  have hword : (List.ofFn fun i => (Fin.append
      (fun i => (bitF (fun _ _ h => Fin.castAdd _ (Fin.castAdd n (Fin.castAdd n (edgeWire h))))
        (fun v i => Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i)))
        (Quot.out ((edgeEquiv _).symm i).val)).mapOp toExt)
      (fun r : Fin κ => (paramF κ g L
        (fun v => Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v))) r.val).mapOp toExt)
      i).eval (extInterpretation kernelOracle.slice) y) =
      List.ofFn K ++ unaryBits κ (κ - #(highSet (BitString.Graph.graph x) κ)) := by
    rw [unaryBits, ← List.ofFn_fin_append]
    refine congrArg List.ofFn (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left, eval_mapOp_toExt, hK]
    | right r =>
      simp only [Fin.append_right, eval_mapOp_toExt, paramF, Formula.eval_gate,
        interpretation_not, Matrix.cons_val_zero]
      rw [Bool.eq_iff_iff, hnot hα (by omega), decide_eq_true_eq]
      omega
  rw [hword, mem_kernelOracle_iff (Nat.sub_le _ _),
    graph_eq_kernelGraph K fun i => eval_bitF he hsel _]

end Semantics

/-! ### The resources of the circuit -/

private theorem depth_gate_le {σ : Signature} {N D : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ N) (h : ∀ j, (args j).depth ≤ D) :
    (Formula.gate op args).depth ≤ D + 1 :=
  Nat.add_le_add_right (Finset.sup_le fun j _ => h j) 1

private theorem depth_not_le {N D : ℕ} {F : Formula Unbounded.signature N} (h : F.depth ≤ D) :
    (Formula.gate (σ := Unbounded.signature) .not ![F]).depth ≤ D + 1 :=
  depth_gate_le _ _ (Fin.forall_fin_one.2 h)

private theorem depth_mapOp_toExt {N : ℕ} (F : Formula Unbounded.signature N) :
    (F.mapOp toExt).depth = F.depth := by
  rw [← Formula.depthWith_one, Formula.depthWith_mapOp,
    show (1 : Unbounded.ExtOp → ℕ) ∘ toExt = 1 from rfl, Formula.depthWith_one]

private theorem cost_mapOp_toExt {N : ℕ} (w : Unbounded.ExtOp → ℕ) (hw : ∀ op, w (.ac op) = 0)
    (F : Formula Unbounded.signature N) : (F.mapOp toExt).cost w = 0 := by
  induction F with
  | input => rfl
  | gate op _ ih =>
    rw [Formula.mapOp_gate, Formula.cost_gate]
    exact Nat.add_eq_zero_iff.2 ⟨sum_eq_zero fun _ _ => ih _, hw op⟩

private theorem depthWith_mapOp_toExt {N : ℕ} (w : Unbounded.ExtOp → ℕ)
    (hw : ∀ op, w (.ac op) = 0) (F : Formula Unbounded.signature N) :
    (F.mapOp toExt).depthWith w = 0 := by
  induction F with
  | input => rfl
  | gate op _ ih =>
    rw [Formula.mapOp_gate, Formula.depthWith_gate]
    exact Nat.add_eq_zero_iff.2 ⟨Nat.le_zero.1 (Finset.sup_le fun _ _ => (ih _).le), hw op⟩

private theorem gateArity_le_of_cost_eq_zero {m ℓ : ℕ} {c : Circuit Unbounded.extSignature m 1}
    (h : c.program.cost (fun op => if op.gateArity ≤ ℓ then 0 else 1) = 0) (k : Fin c.size) :
    (c.program.lines k).op.gateArity ≤ ℓ := by
  rw [Program.cost_eq_sum, sum_eq_zero_iff] at h
  by_contra hk
  simpa [hk] using h k (mem_univ _)

private theorem cost_kernelCircuit (n κ g L : ℕ) (w : Unbounded.ExtOp → ℕ)
    (hw : ∀ op, w (.ac op) = 0) :
    (kernelCircuit n κ g L).program.cost w = w (.gate (edgeCount (κ * (κ + 1)) + κ)) := by
  have h₀ : ((prefixCircuit n κ g L).mapOp toExt).program.cost w = 0 :=
    (Program.cost_mapOp _ _).trans <|
      (congrArg _ (funext hw)).trans <| (Program.cost_const _ _).trans (Nat.zero_mul _)
  rw [kernelCircuit, Circuit.cost_program_comp, h₀, zero_add, Formula.cost_toCircuit, outputF,
    Formula.cost_gate, hw, add_zero, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Formula.cost_gate, Fin.sum_univ_one, cost_mapOp_toExt w hw, hw, add_zero,
    zero_add]
  refine add_eq_right.2 (sum_eq_zero fun i _ => ?_)
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, cost_mapOp_toExt w hw]
  | right r => rw [Fin.append_right, cost_mapOp_toExt w hw]

private theorem depthWith_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).depthWith Unbounded.ExtOp.gateWeight ≤ 1 := by
  have hw : ∀ op, Unbounded.ExtOp.gateWeight (.ac op) = 0 := fun _ => rfl
  have h₀ : ((prefixCircuit n κ g L).mapOp toExt).depthWith Unbounded.ExtOp.gateWeight = 0 := by
    rw [Circuit.depthWith_mapOp, show Unbounded.ExtOp.gateWeight ∘ toExt = 0 from funext hw,
      Circuit.depthWith_zero]
  refine (Circuit.depthWith_comp_le _ _ _).trans ?_
  rw [h₀, add_zero]
  refine (Formula.depthWith_toCircuit_le _ _).trans ?_
  rw [outputF, Formula.depthWith_gate, hw, add_zero]
  refine Finset.sup_le fun j _ => ?_
  fin_cases j
  · exact (Nat.add_eq_zero_iff.2 ⟨Nat.le_zero.1 (Finset.sup_le fun a _ => by
      fin_cases a; exact (depthWith_mapOp_toExt _ hw _).le), hw _⟩).trans_le (Nat.zero_le _)
  · exact (Nat.add_eq_zero_iff.2 ⟨Nat.le_zero.1 (Finset.sup_le fun a _ => by
      fin_cases a; exact (depthWith_mapOp_toExt _ hw _).le), hw _⟩).trans_le (Nat.zero_le _)
  · refine Nat.succ_le_succ (Finset.sup_le fun i _ => ?_)
    induction i using Fin.addCases with
    | left i =>
      exact (congrArg (Formula.depthWith _) (Fin.append_left _ _ i)).trans_le
        (depthWith_mapOp_toExt _ hw _).le
    | right r =>
      exact (congrArg (Formula.depthWith _) (Fin.append_right _ _ r)).trans_le
        (depthWith_mapOp_toExt _ hw _).le

private theorem depth_activeF_le {n N : ℕ} (e : ∀ u v : Fin n, u ≠ v → Fin N) (α : Fin n → Fin N)
    (v : Fin n) : (activeF e α v).depth ≤ 4 := by
  refine depth_gate_le _ _ (Fin.forall_fin_two.2 ⟨(depth_not_le (D := 0) le_rfl).trans (by omega),
    depth_orOver_le (D := 2) fun u _ => depth_gate_le _ _ (Fin.forall_fin_two.2
      ⟨depth_not_le (D := 0) le_rfl, Nat.zero_le _⟩)⟩)

private theorem depth_selF_le {n N : ℕ} (g L : ℕ) (γ : Fin n → Fin N) (v : Fin n) (i : ℕ) :
    (selF g L γ v i).depth ≤ 2 * L + 4 := by
  refine depth_gate_le _ _ (Fin.forall_fin_succ.2 ⟨Nat.zero_le _, Fin.forall_fin_two.2
    ⟨(depth_smallThreshold_le _ _ _ _).trans (by omega),
      depth_not_le (depth_smallThreshold_le _ _ _ _)⟩⟩)

private theorem depth_outputF_le {n N : ℕ} (κ g L : ℕ) (e : ∀ u v : Fin n, u ≠ v → Fin N)
    (α γ : Fin n → Fin N) (sel : Fin n → Fin (κ * (κ + 1)) → Fin N) :
    (outputF κ g L e α γ sel).depth ≤ 2 * L + 5 := by
  have htest {ι : Type} [Fintype ι] (t : ℕ) (W : ι → Fin N) :
      (Formula.gate (σ := Unbounded.extSignature) (.ac .not)
        ![(smallThreshold t g L W).mapOp toExt]).depth ≤ 2 * L + 3 :=
    depth_gate_le _ _ (Fin.forall_fin_one.2
      ((depth_mapOp_toExt _).trans_le (depth_smallThreshold_le _ _ _ _)))
  refine depth_gate_le _ _ (Fin.forall_fin_succ.2 ⟨(htest _ _).trans (by omega),
    Fin.forall_fin_two.2 ⟨(htest _ _).trans (by omega), depth_gate_le _ _ fun i => ?_⟩⟩)
  induction i using Fin.addCases with
  | left i =>
    refine (congrArg Formula.depth (Fin.append_left _ _ i)).trans_le ?_
    refine (depth_mapOp_toExt _).trans_le ((depth_orOver_le (D := 1) fun q _ => ?_).trans
      (show 1 + 1 ≤ 2 * L + 3 by omega))
    exact depth_gate_le (D := 0) _ _ (Fin.forall_fin_succ.2
      ⟨le_rfl, Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩⟩)
  | right r =>
    refine (congrArg Formula.depth (Fin.append_right _ _ r)).trans_le ?_
    exact (depth_mapOp_toExt _).trans_le (depth_not_le (depth_smallThreshold_le _ _ _ _))

private theorem depth_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).depth ≤ 6 * L + 15 := by
  have hprefix : (prefixCircuit n κ g L).depth ≤ 2 * L + 4 + (4 + (2 * L + 2)) :=
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add
      (depth_layer_le _ fun _ => depth_selF_le _ _ _ _ _)
      ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add
        (depth_layer_le _ fun _ => depth_activeF_le _ _ _)
        (depth_layer_le _ fun _ => depth_smallThreshold_le _ _ _ _))))
  refine (Circuit.depth_comp_le _ _).trans ((Nat.add_le_add
    ((Formula.depth_toCircuit_le _).trans (depth_outputF_le _ _ _ _ _ _ _))
    ((Circuit.depth_mapOp _).trans_le hprefix)).trans (by omega))

/-- The number of gates of a threshold of the circuit. -/
private theorem size_threshold_le {n N s g L t : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ n) (ht : t ≤ s + 1) (W : ι → Fin N) :
    (smallThreshold t g L W).size ≤
      (2 * (s + 1) ^ 2 + 2) * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L + 1 := by
  refine (size_smallThreshold_le t g L W).trans (Nat.add_le_add_right ?_ 1)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left ht 2)) 2) (Nat.add_le_add_right hι 1))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) g)) L)

private theorem sum_fin_le_mul {p c : ℕ} {f : Fin p → ℕ} (h : ∀ j, f j ≤ c) : ∑ j, f j ≤ p * c :=
  (sum_le_card_nsmul _ _ c fun j _ => h j).trans_eq (by simp)

private theorem size_prefixCircuit_le (n κ g L : ℕ) {T : ℕ}
    (hT : T = (2 * (κ * (κ + 1) + 1) ^ 2 + 2) * (n + 1) *
      ((κ * (κ + 1) + 2) ^ g * (g + 2)) ^ L + 1) :
    (prefixCircuit n κ g L).size ≤
      n * T + n * (2 * n + 3) + n * (κ * (κ + 1)) * (2 * T + 2) := by
  have hκs : κ ≤ κ * (κ + 1) := Nat.le_mul_of_pos_right κ (Nat.succ_pos κ)
  have hthr {N t : ℕ} (v : Fin n) (ht : t ≤ κ * (κ + 1) + 1) (W : {u : Fin n // u < v} → Fin N) :
      (smallThreshold t g L W).size ≤ T :=
    hT ▸ size_threshold_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) ht W
  have hhigh (v : Fin n) : (highF κ g L (fun _ _ h => edgeWire h) v).size ≤ T :=
    hT ▸ size_threshold_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
      (show κ + 1 ≤ κ * (κ + 1) + 1 by omega) _
  have hactive {N : ℕ} (e : ∀ u v : Fin n, u ≠ v → Fin N) (α : Fin n → Fin N) (v : Fin n) :
      (activeF e α v).size ≤ 2 * n + 3 := by
    have hcard : Fintype.card {u : Fin n // u ≠ v} ≤ n :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    simp [activeF, size_orOver, Fin.sum_univ_two]
    omega
  have hselect {N : ℕ} (γ : Fin n → Fin N) (v : Fin n) (i : Fin (κ * (κ + 1))) :
      (selF g L γ v i.val).size ≤ 2 * T + 2 := by
    have h₁ := hthr v (t := i.val) (by omega) fun u => γ u.val
    have h₂ := hthr v (t := i.val + 1) (by omega) fun u => γ u.val
    simp [selF, Fin.sum_univ_three]
    omega
  rw [prefixCircuit, Circuit.size_comp, Circuit.size_comp, size_layer, size_layer, size_layer]
  exact Nat.add_le_add (Nat.add_le_add (sum_fin_le_mul hhigh) (sum_fin_le_mul (hactive _ _)))
    (sum_fin_le_mul fun _ => hselect _ _ _)

private theorem size_outputF_le {n N : ℕ} (κ g L : ℕ) (e : ∀ u v : Fin n, u ≠ v → Fin N)
    (α γ : Fin n → Fin N) (sel : Fin n → Fin (κ * (κ + 1)) → Fin N) {T : ℕ}
    (hT : T = (2 * (κ * (κ + 1) + 1) ^ 2 + 2) * (n + 1) *
      ((κ * (κ + 1) + 2) ^ g * (g + 2)) ^ L + 1) :
    (outputF κ g L e α γ sel).size ≤ (T + 1) + (T + 1) +
      ((κ * (κ + 1)) ^ 2 * (n * n + 1) + κ * (κ + 1) * (T + 1) + 1) + 1 := by
  have hκs : κ ≤ κ * (κ + 1) := Nat.le_mul_of_pos_right κ (Nat.succ_pos κ)
  have hall {t : ℕ} (ht : t ≤ κ * (κ + 1) + 1) (W : Fin n → Fin N) :
      (smallThreshold t g L W).size ≤ T := hT ▸ size_threshold_le (Fintype.card_fin n).le ht W
  have hbit (p : Fin (κ * (κ + 1)) × Fin (κ * (κ + 1))) : (bitF e sel p).size ≤ n * n + 1 := by
    simp [bitF, size_orOver, Fin.sum_univ_three]
  have hbits : ∑ i : Fin (edgeCount (κ * (κ + 1))),
      (bitF e sel (Quot.out ((edgeEquiv _).symm i).val)).size ≤
        (κ * (κ + 1)) ^ 2 * (n * n + 1) :=
    (sum_fin_le_mul fun _ => hbit _).trans
      (Nat.mul_le_mul_right _ ((edgeCount_eq_choose _).trans_le (Nat.choose_le_pow _ _)))
  have hparams : ∑ r : Fin κ, (paramF κ g L α r.val).size ≤ κ * (κ + 1) * (T + 1) := by
    refine (sum_fin_le_mul (c := T + 1) fun r => ?_).trans (Nat.mul_le_mul_right _ hκs)
    have := hall (t := κ - r.val) (by omega) α
    simpa [paramF] using this
  have h₁ := hall (t := κ + 1) (by omega) α
  have h₂ := hall (t := κ * (κ + 1) + 1) le_rfl γ
  have hargs : ∑ i, ((Fin.append
      (fun i => (bitF e sel (Quot.out ((edgeEquiv (κ * (κ + 1))).symm i).val)).mapOp toExt)
      (fun r : Fin κ => (paramF κ g L α r.val).mapOp toExt)) i).size =
        ∑ i : Fin (edgeCount (κ * (κ + 1))),
          (bitF e sel (Quot.out ((edgeEquiv _).symm i).val)).size +
          ∑ r : Fin κ, (paramF κ g L α r.val).size := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Formula.size_mapOp]
  rw [outputF, Formula.size_gate, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Formula.size_gate, Fin.sum_univ_one, Formula.size_mapOp]
  rw [hargs]
  omega

private theorem size_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).size ≤ 28 * (κ * (κ + 1) + 1) ^ 3 * (n + 1) ^ 2 *
      ((κ * (κ + 1) + 2) ^ g * (g + 2)) ^ L := by
  set s := κ * (κ + 1) with hs
  set τ := ((s + 2) ^ g * (g + 2)) ^ L with hτ
  set T := (2 * (s + 1) ^ 2 + 2) * (n + 1) * τ + 1 with hT
  have hout : (kernelCircuit n κ g L).size ≤ n * T + n * (2 * n + 3) + n * s * (2 * T + 2) +
      ((T + 1) + (T + 1) + (s ^ 2 * (n * n + 1) + s * (T + 1) + 1) + 1) := by
    rw [kernelCircuit, Circuit.size_comp, Circuit.size_mapOp, Formula.size_toCircuit]
    exact Nat.add_le_add (size_prefixCircuit_le n κ g L hT) (size_outputF_le κ g L _ _ _ _ hT)
  have hτ₁ : 1 ≤ τ := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hX : 1 ≤ (s + 1) ^ 2 * (n + 1) * τ :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)) hτ₁
  have hTle : T ≤ 5 * ((s + 1) ^ 2 * (n + 1) * τ) := by
    have h : 2 * (s + 1) ^ 2 + 2 ≤ 4 * (s + 1) ^ 2 := by
      have := Nat.one_le_pow 2 (s + 1) (Nat.succ_pos _)
      omega
    have := Nat.mul_le_mul_right τ (Nat.mul_le_mul_right (n + 1) h)
    rw [show 4 * (s + 1) ^ 2 * (n + 1) * τ = 4 * ((s + 1) ^ 2 * (n + 1) * τ) by ring] at this
    omega
  have hmain : T * (n + 2 * n * s + 2 + s) ≤ 20 * ((s + 1) ^ 3 * (n + 1) ^ 2 * τ) :=
    (Nat.mul_le_mul hTle (show n + 2 * n * s + 2 + s ≤ 4 * ((s + 1) * (n + 1)) by
      nlinarith)).trans_eq (by ring)
  have hrest : n * (2 * n + 3) + 2 * n * s + 4 + s ^ 2 * (n * n + 1) + s ≤
      8 * ((s + 1) ^ 3 * (n + 1) ^ 2 * τ) := by
    have h : n * (2 * n + 3) + 2 * n * s + 4 + s ^ 2 * (n * n + 1) + s ≤
        8 * ((s + 1) ^ 2 * (n + 1) ^ 2) := by nlinarith
    refine h.trans (Nat.mul_le_mul_left 8 ?_)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))).trans
      (Nat.le_mul_of_pos_right _ hτ₁)
  refine hout.trans (le_of_eq_of_le (b := T * (n + 2 * n * s + 2 + s) +
    (n * (2 * n + 3) + 2 * n * s + 4 + s ^ 2 * (n * n + 1) + s)) (by ring) ?_)
  rw [show 28 * (s + 1) ^ 3 * (n + 1) ^ 2 * τ = 28 * ((s + 1) ^ 3 * (n + 1) ^ 2 * τ) by ring]
  omega

/-! ### Brute force on small graphs, and circuits from formulas -/

/-- Brute force over the vertex sets of size at most `κ`. -/
private noncomputable def bruteF (n κ : ℕ) : Formula Unbounded.signature (edgeCount n) :=
  orOver {S : Finset (Fin n) | S.card ≤ κ} fun S =>
    andOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} =>
      .gate .not ![.input (edgeWire q.property.left)]

private theorem eval_bruteF {n κ : ℕ} (x : BitString (edgeCount n)) :
    (bruteF n κ).eval Unbounded.interpretation x = true ↔
      ∃ S : Finset (Fin n), S.card ≤ κ ∧ (BitString.Graph.graph x).IsVertexCover S := by
  simp only [bruteF, eval_orOver_eq_true_iff, eval_andOver_eq_true_iff, mem_filter, mem_univ,
    true_and, true_implies, Formula.eval_gate, interpretation_not, Matrix.cons_val_zero,
    Formula.eval_input, Bool.not_eq_true']
  refine exists_congr fun S => and_congr_right fun _ => ⟨fun h a b hab => ?_, fun h q => ?_⟩
  · by_contra hn
    rw [not_or] at hn
    have := h ⟨(a, b), hab.ne, hn.left, hn.right⟩
    rw [(adj_iff_edgeWire x hab.ne).1 hab] at this
    exact Bool.noConfusion this
  · obtain ⟨⟨a, b⟩, hne, ha, hb⟩ := q
    refine Bool.eq_false_iff.2 fun hx => ?_
    exact (h ((adj_iff_edgeWire x hne).2 hx)).elim ha hb

private theorem size_bruteF_le {n : ℕ} (κ : ℕ) (hn : n < 8) : (bruteF n κ).size ≤ 6401 := by
  rw [bruteF, size_orOver]
  have h2 : 2 ^ n ≤ 128 := Nat.pow_le_pow_right two_pos (show n ≤ 7 by omega)
  have hS (S : Finset (Fin n)) : (andOver univ fun q : {q : Fin n × Fin n //
      q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} =>
        (.gate .not ![.input (edgeWire q.property.left)] :
          Formula Unbounded.signature (edgeCount n))).size ≤ 50 := by
    have hcard : Fintype.card {q : Fin n × Fin n // q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} ≤
        n * n := (Fintype.card_subtype_le _).trans_eq (by simp)
    have : n * n ≤ 7 * 7 := Nat.mul_le_mul (by omega) (by omega)
    rw [size_andOver]
    refine Nat.succ_le_succ ((sum_le_card_nsmul _ _ 1 fun _ _ => le_of_eq rfl).trans ?_)
    rw [card_univ, smul_eq_mul, mul_one]
    omega
  have hcount : #{S : Finset (Fin n) | S.card ≤ κ} ≤ 128 :=
    (card_le_univ _).trans (by simpa using h2)
  have := (sum_le_card_nsmul _ _ 50 fun S _ => hS S).trans (Nat.mul_le_mul_right 50 hcount)
  omega

private theorem depth_bruteF_le (n κ : ℕ) : (bruteF n κ).depth ≤ 3 :=
  depth_orOver_le (D := 2) fun _ _ => depth_andOver_le (D := 1) fun _ _ =>
    depth_not_le (D := 0) le_rfl

/-- Whether some edge avoids the vertex `v`: one disjunction of input bits. -/
private noncomputable def avoidF {n : ℕ} (v : Fin n) :
    Formula Unbounded.signature (edgeCount n) :=
  orOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd ∧ v ≠ q.fst ∧ v ≠ q.snd} =>
    .input (edgeWire q.property.left)

private theorem eval_avoidF_eq_false_iff {n : ℕ} (x : BitString (edgeCount n)) (v : Fin n) :
    (avoidF v).eval Unbounded.interpretation x = false ↔
      (BitString.Graph.graph x).IsVertexCover ({v} : Finset (Fin n)) := by
  rw [Bool.eq_false_iff, Ne, avoidF, eval_orOver_eq_true_iff]
  simp only [mem_univ, true_and, Formula.eval_input, coe_singleton]
  refine ⟨fun h a b hab => ?_, fun h ⟨⟨⟨a, b⟩, hne, ha, hb⟩, hx⟩ => ?_⟩
  · by_contra hn
    rw [not_or] at hn
    exact h ⟨⟨(a, b), hab.ne, Ne.symm hn.left, Ne.symm hn.right⟩,
      (adj_iff_edgeWire x hab.ne).1 hab⟩
  · exact (h ((adj_iff_edgeWire x hne).2 hx)).elim (fun e => ha e.symm) fun e => hb e.symm

/-- Whether some vertex lies on every edge: the circuit at `C = 0`, where `k = 1`. -/
private noncomputable def starF (n : ℕ) : Formula Unbounded.signature (edgeCount n) :=
  orOver univ fun v : Fin n => .gate .not ![avoidF v]

private theorem eval_starF {n : ℕ} (hn : n ≠ 0) (x : BitString (edgeCount n)) :
    (starF n).eval Unbounded.interpretation x = true ↔
      ∃ S : Finset (Fin n), S.card ≤ 1 ∧ (BitString.Graph.graph x).IsVertexCover S := by
  simp only [starF, eval_orOver_eq_true_iff, mem_univ, true_and, Formula.eval_gate,
    interpretation_not, Matrix.cons_val_zero, Bool.not_eq_true', eval_avoidF_eq_false_iff]
  refine ⟨fun ⟨v, hv⟩ => ⟨{v}, (card_singleton v).le, hv⟩, fun ⟨S, hS, hc⟩ => ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  obtain ⟨v, hv⟩ := card_le_one_iff_subset_singleton.1 hS
  exact ⟨v, fun a b hab => (hc hab).imp (fun h => hv h) fun h => hv h⟩

private theorem size_starF_le (n : ℕ) : (starF n).size ≤ (n + 1) ^ 2 := by
  have h (v : Fin n) : (.gate .not ![avoidF v] :
      Formula Unbounded.signature (edgeCount n)).size = 2 := by
    simp [avoidF, size_orOver]
  rw [starF, size_orOver, sum_congr rfl fun v _ => h v, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  nlinarith

private theorem depth_starF_le (n : ℕ) : (starF n).depth ≤ 3 :=
  depth_orOver_le (D := 2) fun _ _ =>
    depth_not_le (D := 1) (depth_orOver_le (D := 0) fun _ _ => le_rfl)

/-- A formula over the unbounded fan-in basis as a circuit with no oracle gate. -/
private theorem exists_device_of_formula {d m : ℕ} (F : Formula Unbounded.signature m)
    (hd : F.depth ≤ d) : ∃ E : (ac0Model d).Device m, (ac0Model d).size E = F.size ∧
      (ac0Model d).queryCount E = 0 ∧ (∀ ℓ, (ac0Model d).QueryArityAtMost E ℓ) ∧
      (ac0Model d).adaptivity E = 0 ∧
      ∀ O x, (ac0Model d).eval E O x = F.eval Unbounded.interpretation x := by
  have hcost (w : Unbounded.ExtOp → ℕ) (hw : ∀ op, w (.ac op) = 0) :
      (F.mapOp toExt).toCircuit.program.cost w = 0 := by
    rw [Formula.cost_toCircuit, cost_mapOp_toExt w hw]
  refine ⟨⟨(F.mapOp toExt).toCircuit, (Formula.depth_toCircuit_le _).trans
    ((depth_mapOp_toExt F).trans_le hd)⟩, ?_, hcost _ fun _ => rfl, fun ℓ => ?_, ?_, fun O x => ?_⟩
  · exact (Formula.size_toCircuit _).trans (Formula.size_mapOp _)
  · exact gateArity_le_of_cost_eq_zero (hcost _ fun _ => rfl)
  · exact Nat.le_zero.1 ((Formula.depthWith_toCircuit_le _ _).trans_eq
      (depthWith_mapOp_toExt _ (fun _ => rfl) F))
  · exact (Formula.eval_toCircuit _ _ _ _).trans (eval_mapOp_toExt _ _)

/-! ### The size bound -/

/-- The polylogarithmic factor of the size bound, in terms of `ℓ = log₂ n`. -/
private def polylogBound (C ℓ : ℕ) : ℕ :=
  28 * (2 * ℓ ^ (2 * C) + 1) ^ 3 *
    ((2 * ℓ ^ (2 * C) + 2) ^ (Nat.sqrt ℓ + 22) * (Nat.sqrt ℓ + 24)) ^ (8 * C + 1)

/-- The size bound of the circuit on `n`-vertex graphs. -/
private def sizeBound (C n : ℕ) : ℕ := polylogBound C (Nat.log 2 n) * (n + 1) ^ 2

private theorem exists_kernelDevice (C n : ℕ) (hC : 1 ≤ C) (hn : 8 ≤ n) :
    ∃ E : (ac0Model (48 * C + 21)).Device (edgeCount n),
      (ac0Model (48 * C + 21)).size E ≤ sizeBound C n ∧
      (ac0Model (48 * C + 21)).queryCount E ≤ 1 ∧
      (ac0Model (48 * C + 21)).QueryArityAtMost E (Nat.log 2 n ^ (4 * C)) ∧
      (ac0Model (48 * C + 21)).adaptivity E ≤ 1 ∧
      ∀ x, (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔
        ∃ S : Finset (Fin n), S.card ≤ Nat.log 2 n ^ C ∧
          (BitString.Graph.graph x).IsVertexCover S := by
  set ℓ := Nat.log 2 n with hℓ
  have hℓ3 : 3 ≤ ℓ := Nat.le_log_of_pow_le one_lt_two (by omega)
  set κ := min (ℓ ^ C) n with hκ
  have hκ3 : 3 ≤ κ := le_min (hℓ3.trans (Nat.le_self_pow (by omega) _)) (by omega)
  set s := κ * (κ + 1) with hs
  have hpow : ℓ ^ (2 * C) = ℓ ^ C * ℓ ^ C := by rw [two_mul, pow_add]
  have hs2 : s ≤ 2 * ℓ ^ (2 * C) := by
    have h : κ ≤ ℓ ^ C := min_le_left _ _
    have h1 : 1 ≤ ℓ ^ C := Nat.one_le_pow _ _ (by omega)
    rw [hpow, hs]
    exact (Nat.mul_le_mul h (Nat.add_le_add h h1)).trans_eq (by ring)
  have hg : 2 * (s + 1) ^ 2 + 2 ≤ (Nat.sqrt ℓ + 22) ^ (8 * C + 1) := by
    have h1 : 1 ≤ ℓ ^ (2 * C) := Nat.one_le_pow _ _ (by omega)
    have h2 : (s + 1) ^ 2 ≤ (3 * ℓ ^ (2 * C)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : ℓ ≤ (Nat.sqrt ℓ + 22) ^ 2 :=
      (Nat.lt_succ_sqrt' ℓ).le.trans (Nat.pow_le_pow_left (by omega) 2)
    have h4 : ℓ ^ (4 * C) ≤ (Nat.sqrt ℓ + 22) ^ (8 * C) := by
      rw [show 8 * C = 2 * (4 * C) by ring, pow_mul (Nat.sqrt ℓ + 22)]
      exact Nat.pow_le_pow_left h3 _
    have h5 : (3 * ℓ ^ (2 * C)) ^ 2 = 9 * ℓ ^ (4 * C) := by
      rw [mul_pow, ← pow_mul, show 2 * C * 2 = 4 * C by ring]
      rfl
    have h6 : 1 ≤ ℓ ^ (4 * C) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ (Nat.sqrt ℓ + 22)]
    exact le_trans (by omega) (Nat.mul_le_mul h4 (show 22 ≤ Nat.sqrt ℓ + 22 by omega))
  have harity : edgeCount s + κ ≤ ℓ ^ (4 * C) := by
    have h4 : κ ^ 4 ≤ ℓ ^ (4 * C) := by
      rw [show 4 * C = C * 4 by ring, pow_mul]
      exact Nat.pow_le_pow_left (min_le_left _ _) 4
    have hch : 2 * edgeCount s ≤ s * s := by
      rw [edgeCount_eq_choose, Nat.choose_two_right]
      exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h3 : 3 * κ ^ 3 ≤ κ ^ 4 := by
      rw [pow_succ κ 3, mul_comm (κ ^ 3)]
      exact Nat.mul_le_mul_right _ hκ3
    have h2 : 3 * κ ^ 2 ≤ κ ^ 3 := by
      rw [pow_succ κ 2, mul_comm (κ ^ 2)]
      exact Nat.mul_le_mul_right _ hκ3
    have h1 : 2 * κ ≤ 2 * κ ^ 2 := Nat.mul_le_mul_left 2 (Nat.le_self_pow two_ne_zero κ)
    have hss : s * s = κ ^ 4 + 2 * κ ^ 3 + κ ^ 2 := by rw [hs]; ring
    omega
  refine ⟨⟨kernelCircuit n κ (Nat.sqrt ℓ + 22) (8 * C + 1),
    (depth_kernelCircuit_le _ _ _ _).trans (by omega)⟩, ?_, ?_, ?_,
    depthWith_kernelCircuit_le _ _ _ _, fun x => ?_⟩
  · refine (size_kernelCircuit_le _ _ _ _).trans ?_
    rw [sizeBound, polylogBound, ← hℓ, ← hs, mul_right_comm]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 3)) (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) le_rfl) _))
  · exact (cost_kernelCircuit _ _ _ _ _ fun _ => rfl).trans_le le_rfl
  · refine gateArity_le_of_cost_eq_zero ((cost_kernelCircuit _ _ _ _ _ fun _ => rfl).trans ?_)
    exact ite_eq_left harity
  · change (kernelCircuit _ _ _ _).eval (extInterpretation kernelOracle.slice) x 0 = true ↔ _
    rw [eval_kernelCircuit (min_le_right _ _) hg]
    exact exists_congr fun S => and_congr_left fun _ =>
      ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (card_finset_fin_le S)⟩

private theorem polylogBound_le_pow (C : ℕ) {ℓ : ℕ} (hℓ : 100 ≤ ℓ) :
    polylogBound C ℓ ≤ ℓ ^ (((2 * C + 2) * (8 * C + 1) + 6 * C + 4) * (Nat.sqrt ℓ + 22)) := by
  set g := Nat.sqrt ℓ + 22 with hg
  have h1 : 1 ≤ ℓ ^ (2 * C) := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * ℓ ^ (2 * C) + 2 ≤ ℓ ^ (2 * C + 1) := by
    rw [pow_succ, mul_comm (ℓ ^ (2 * C))]
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hℓ)
  have h3 : Nat.sqrt ℓ + 24 ≤ ℓ := by
    have h10 : 10 ≤ Nat.sqrt ℓ := Nat.le_sqrt.2 (by omega)
    have := (Nat.mul_le_mul_right (Nat.sqrt ℓ) h10).trans (Nat.sqrt_le ℓ)
    omega
  have hP : polylogBound C ℓ ≤
      ℓ * (ℓ ^ (2 * C + 1)) ^ 3 * ((ℓ ^ (2 * C + 1)) ^ g * ℓ) ^ (8 * C + 1) := by
    rw [polylogBound, ← hg]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3))
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) h3) _)
  refine hP.trans ?_
  rw [← pow_mul ℓ (2 * C + 1) g, ← pow_succ, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hg1 : 1 ≤ g := by omega
  have := Nat.mul_le_mul_left ((8 * C + 1) + 6 * C + 4) hg1
  nlinarith

private theorem eventually_polylogBound_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ℓ : ℕ in atTop, (polylogBound C ℓ : ℝ) ≤ 2 ^ (δ * ℓ) := by
  set K := (2 * C + 2) * (8 * C + 1) + 6 * C + 4 with hK
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < δ * Real.log 2 / (2 * K) by have := Real.log_pos one_lt_two; positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 484]
    with ℓ hℓ h484
  have hsqrt : (Nat.sqrt ℓ + 22 : ℝ) ≤ 2 * √ℓ := by
    have h22 : 22 ≤ Nat.sqrt ℓ := Nat.le_sqrt.2 (by omega)
    have h1 : (Nat.sqrt ℓ : ℝ) ≤ √ℓ := Real.nat_sqrt_le_real_sqrt
    have h2 : (22 : ℝ) ≤ Nat.sqrt ℓ := by exact_mod_cast h22
    linarith
  have hlogℓ : Real.log ℓ ≤ δ * Real.log 2 / (2 * K) * √ℓ := by
    rwa [Real.norm_of_nonneg (Real.log_natCast_nonneg ℓ),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _), ← Real.sqrt_eq_rpow] at hℓ
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  calc (polylogBound C ℓ : ℝ) ≤ (ℓ : ℝ) ^ (K * (Nat.sqrt ℓ + 22)) := by
        exact_mod_cast polylogBound_le_pow C (show 100 ≤ ℓ by omega)
    _ = Real.exp (Real.log ℓ * (K * (Nat.sqrt ℓ + 22) : ℕ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos]
    _ ≤ Real.exp (Real.log 2 * (δ * ℓ)) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        calc Real.log ℓ * (K * (Nat.sqrt ℓ + 22))
            ≤ δ * Real.log 2 / (2 * K) * √ℓ * (K * (2 * √ℓ)) :=
              mul_le_mul hlogℓ (mul_le_mul_of_nonneg_left hsqrt hK0.le) (by positivity)
                (by have := Real.log_pos one_lt_two; positivity)
          _ = Real.log 2 * (δ * (√ℓ * √ℓ)) := by field_simp
          _ = Real.log 2 * (δ * ℓ) := by rw [Real.mul_self_sqrt hpos.le]
    _ = 2 ^ (δ * ℓ) := (Real.rpow_def_of_pos two_pos _).symm

private theorem eventually_sizeBound_le (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ((sizeBound C (Nat.sqrt (2 * m) + 1) + 6401 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 + ε) := by
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun _ h => Nat.le_log_of_pow_le one_lt_two h⟩
  have hvert : Tendsto (fun m => Nat.sqrt (2 * m) + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun m hm => by
      have : b ≤ Nat.sqrt (2 * m) := Nat.le_sqrt.2 (by omega)
      omega⟩
  have hbig : ∀ᶠ m : ℕ in atTop, (6410 : ℝ) ≤ (m : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [(hlog.comp hvert).eventually (eventually_polylogBound_le C (half_pos hε)), hbig,
    eventually_ge_atTop 8] with m h₁ h₂ h₃
  set n := Nat.sqrt (2 * m) + 1 with hn
  have hnm : n ≤ m := Nat.sqrt_lt.2 (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hP : (polylogBound C (Nat.log 2 n) : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
    refine h₁.trans ?_
    change (2 : ℝ) ^ (ε / 2 * (Nat.log 2 n : ℝ)) ≤ _
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    refine Real.rpow_le_rpow (by positivity) ?_ (half_pos hε).le
    exact_mod_cast (Nat.pow_log_le_self 2 (show n ≠ 0 by omega)).trans hnm
  have hsq : (n + 1) ^ 2 ≤ 9 * m := by
    have h4 : Nat.sqrt (2 * m) ≤ m := by omega
    have hsq := Nat.sqrt_le' (2 * m)
    have : (n + 1) ^ 2 = Nat.sqrt (2 * m) ^ 2 + 4 * Nat.sqrt (2 * m) + 4 := by rw [hn]; ring
    omega
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hone : 1 ≤ (m : ℝ) ^ (ε / 2) * m :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm (half_pos hε).le) hm
  have hsplit : (m : ℝ) ^ (1 + ε) = (m : ℝ) ^ (ε / 2) * ((m : ℝ) ^ (ε / 2) * m) := by
    rw [← mul_assoc, ← Real.rpow_add (by linarith), add_halves, add_comm 1,
      Real.rpow_add (by linarith), Real.rpow_one]
  have hsqR : ((n : ℝ) + 1) ^ 2 ≤ 9 * m := by exact_mod_cast hsq
  rw [hsplit, sizeBound]
  push_cast
  calc (polylogBound C (Nat.log 2 n) : ℝ) * ((n : ℝ) + 1) ^ 2 + 6401
      ≤ (m : ℝ) ^ (ε / 2) * (9 * m) + 6401 * ((m : ℝ) ^ (ε / 2) * m) :=
        add_le_add (mul_le_mul hP hsqR (by positivity) (by positivity)) (by linarith)
    _ = 6410 * ((m : ℝ) ^ (ε / 2) * m) := by ring
    _ ≤ (m : ℝ) ^ (ε / 2) * ((m : ℝ) ^ (ε / 2) * m) :=
        mul_le_mul_of_nonneg_right h₂ (by linarith)

/-! ### The bullet -/

private theorem succ_sq_le_sizeBound (C n : ℕ) : (n + 1) ^ 2 ≤ sizeBound C n :=
  Nat.le_mul_of_pos_left _ (by unfold polylogBound; positivity)

/-- The number of vertices is recovered from the number of edge bits. -/
private theorem sqrt_two_mul_edgeCount_add_one {n : ℕ} (hn : n ≠ 0) :
    Nat.sqrt (2 * edgeCount n) + 1 = n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : 2 * edgeCount (j + 1) = j * j + j := by
    rw [edgeCount_eq_choose, Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self j).two_dvd)]
    ring
  rw [Nat.succ_eq_add_one, h, Nat.sqrt_add_eq j (Nat.le_add_right j j)]

/-- The circuit on the graphs with `n ≠ 0` vertices: the test for a star at `C = 0`, and for `C ≥ 1`
brute force below eight vertices and the kernelization from there on. -/
private theorem exists_graphDevice (C n : ℕ) (hn0 : n ≠ 0) :
    ∃ E : (ac0Model (48 * C + 21)).Device (edgeCount n),
      (ac0Model (48 * C + 21)).size E ≤ sizeBound C n + 6401 ∧
      (ac0Model (48 * C + 21)).queryCount E ≤ 1 ∧
      (ac0Model (48 * C + 21)).QueryArityAtMost E (Nat.log 2 n ^ (4 * C)) ∧
      (ac0Model (48 * C + 21)).adaptivity E ≤ 1 ∧
      ∀ x, (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔
        ∃ S : Finset (Fin n), S.card ≤ Nat.log 2 n ^ C ∧
          (BitString.Graph.graph x).IsVertexCover S := by
  rcases Nat.eq_zero_or_pos C with hC | hC
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21) (starF n)
      ((depth_starF_le _).trans (by omega))
    refine ⟨E, hs.trans_le ((size_starF_le n).trans
      ((succ_sq_le_sizeBound C n).trans (Nat.le_add_right _ _))), by omega, hℓ _, by omega,
      fun x => ?_⟩
    rw [he, eval_starF hn0, show Nat.log 2 n ^ C = 1 by rw [hC, pow_zero]]
  by_cases hn : n < 8
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21)
      (bruteF n (Nat.log 2 n ^ C)) ((depth_bruteF_le _ _).trans (by omega))
    exact ⟨E, hs.trans_le ((size_bruteF_le _ hn).trans (Nat.le_add_left _ _)), by omega, hℓ _,
      by omega, fun x => by rw [he, eval_bruteF]⟩
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_kernelDevice C n hC (by omega)
    exact ⟨E, hs.trans (Nat.le_add_right _ _), hq, hℓ, ha, he⟩

/-- **The \[OS18\] `k`-Vertex-Cover bullet of [ChenHiraharaOliveiraPichRajgopalSanthanam2020,
Proposition 63]** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Appendix A.2, p. 52;
Section 2.5, Definition 11, p. 13]. For every `C`, `(log₂ n) ^ C`-Vertex-Cover on edge words is in
the local AC⁰ class of depth `48 C + 21` with, at input length `m = n.choose 2`,
- at most one oracle gate (quantity),
- of fan-in at most `(log₂ n) ^ (4 C)`, where `n = √(2 m) + 1` (locality),
- at most one oracle gate on any path (adaptivity),
- at most `S m` gates, where `S m ≤ m ^ (1 + ε)` for every `ε > 0` and all large `m`.

For `C ≥ 1` the circuit is Buss's kernelization followed by one query about the kernel
[Oliveira and Santhanam, Theorem 33][OliveiraSanthanam2018]. At `C = 0`, where `k = 1`, it has no
oracle gate and tests whether some vertex lies on every edge. The source's bound `m ^ (1 + ε_d)`
with `ε_d → 0` in the depth `d` holds here with one depth for every `ε`. The circuits are
nonuniform, and no complexity bound on the oracle is claimed. -/
theorem localAC0Class_edgeWords {C : ℕ} :
    ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (S m : ℝ) ≤ (m : ℝ) ^ (1 + ε)) ∧
      LocalAC0Class (48 * C + 21) (fun _ => 1)
        (fun m => Nat.log 2 (Nat.sqrt (2 * m) + 1) ^ (4 * C)) (fun _ => 1) S
        (edgeWords fun n => Nat.log 2 n ^ C) (edgeWords fun n => Nat.log 2 n ^ C)ᶜ := by
  refine ⟨fun m => sizeBound C (Nat.sqrt (2 * m) + 1) + 6401,
    fun ε hε => eventually_sizeBound_le C hε, kernelOracle, fun m => ?_⟩
  set k : ℕ → ℕ := fun n => Nat.log 2 n ^ C
  have hconst (F : Formula Unbounded.signature m) (hF : F.depth = 1 ∧ F.size = 1)
      (hyes : ∀ x : Fin m → Bool, List.ofFn x ∈ edgeWords k →
        F.eval Unbounded.interpretation x = true)
      (hno : ∀ x : Fin m → Bool, List.ofFn x ∉ edgeWords k →
        F.eval Unbounded.interpretation x = false) :
      ∃ E : (ac0Model (48 * C + 21)).Device m,
        (ac0Model (48 * C + 21)).size E ≤ sizeBound C (Nat.sqrt (2 * m) + 1) + 6401 ∧
        (ac0Model (48 * C + 21)).queryCount E ≤ 1 ∧
        (ac0Model (48 * C + 21)).QueryArityAtMost E
          (Nat.log 2 (Nat.sqrt (2 * m) + 1) ^ (4 * C)) ∧
        (ac0Model (48 * C + 21)).adaptivity E ≤ 1 ∧
        (∀ x, List.ofFn x ∈ edgeWords k → (ac0Model (48 * C + 21)).eval E kernelOracle x = true) ∧
        ∀ x, List.ofFn x ∈ (edgeWords k)ᶜ →
          (ac0Model (48 * C + 21)).eval E kernelOracle x = false := by
    obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21) F (by omega)
    exact ⟨E, by omega, by omega, hℓ _, by omega, fun x hx => (he _ x).trans (hyes x hx),
      fun x hx => (he _ x).trans (hno x hx)⟩
  rcases eq_or_ne m 0 with rfl | hm
  · refine hconst (.gate (.and 0) Fin.elim0) ⟨rfl, rfl⟩ (fun _ _ => rfl) fun x hx => (hx ?_).elim
    refine ⟨0, fun _ => false, ?_, ∅, Nat.zero_le _, isVertexCover_empty_of_le_one zero_le_one _⟩
    rw [List.eq_nil_of_length_eq_zero (l := List.ofFn x) (by simp),
      List.eq_nil_of_length_eq_zero (l := List.ofFn fun _ : Fin (edgeCount 0) => false)
        (by simp)]
  by_cases h : ∃ n, edgeCount n = m
  swap
  · refine hconst (.gate (.or 0) Fin.elim0) ⟨rfl, rfl⟩ (fun x ⟨n, y, hy, _⟩ => ?_) fun _ _ => rfl
    exact absurd ⟨n, by simpa using congrArg List.length hy⟩ h
  obtain ⟨n, rfl⟩ := h
  have hn2 : 2 ≤ n := by
    by_contra hn
    exact hm (by rw [edgeCount_eq_choose, Nat.choose_eq_zero_of_lt (by omega)])
  have hsqrt := sqrt_two_mul_edgeCount_add_one (show n ≠ 0 by omega)
  obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_graphDevice C n (by omega)
  have heval (x : BitString (edgeCount n)) :
      (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔ List.ofFn x ∈ edgeWords k :=
    (he x).trans (ofFn_mem_edgeWords_iff k x).symm
  refine ⟨E, ?_, hq, ?_, ha, fun x hx => (heval x).2 hx,
    fun x hx => Bool.eq_false_iff.2 fun h => hx ((heval x).1 h)⟩
  · dsimp only
    rwa [hsqrt]
  · dsimp only
    rwa [hsqrt]

end Cslib.Complexity.VertexCover
