/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching
public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raz–Wigderson linear monotone depth and exponential formula bounds for matching

**Raz and Wigderson** proved that monotone circuits deciding whether a graph has a perfect matching
require linear depth `Ω(n)` and monotone formulas require exponential size `2 ^ Ω(n)`
[RazWigderson1992], [KushilevitzNisan1997]. Building on the bipartite perfect matching monotone
Karchmer–Wigderson bound (`Cslib.Circuits.le_mul_ecomplexity_bipartitePerfectMatching_add` in
`CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching`), this module extends
Raz–Wigderson's theorem to **general undirected simple graphs**, to **`k`-matchings**, to
**monotone circuit depth** and **exponential monotone formula leaf and gate size**, and to an
unconditional language separation **`P ⊄ mNC`**.

## Overview

1. **General-graph and bipartite matching functions (`perfectMatching`, `kMatching`,
   `bipartiteKMatching`):**
   * `Cslib.Circuits.Matching.HasMatchingOfSize G k` asserts that a simple graph `G` has a
     matching subgraph (`SimpleGraph.Subgraph.IsMatching`) covering at least `2 * k` vertices,
     shown equivalent on finite vertex types to the existence of `k` pairwise vertex-disjoint edges
     (`Matching.hasMatchingOfSize_iff_exists_edgeFinset`) and, at `|V| = 2 * n`, to having a
     perfect matching (`Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching`).
   * `Cslib.Circuits.perfectMatching n` and `Cslib.Circuits.kMatching n k` encode general-graph
     perfect matching and `k`-matching on `BitString.Graph.graph x` (`n.choose 2` edge bits), and
     `Cslib.Circuits.bipartiteKMatching n k` encodes `k`-matching on `K_{n,n}` (`n * n` bits).
2. **Monotone projection, circuit-depth, and Spira-balancing bridges
   (`Monotone.eformulaDepth_le_of_projection`, `ecomplexity_kw_le_of_projection`,
   `Monotone.eformulaDepth_le_circuit_depthWith`, `Monotone.eformulaDepth_le_circuit_depth`,
   `Monotone.two_pow_lt_leafSize_of_eformulaDepth`):** substituting input coordinates and Boolean
   constants into a monotone formula or monotone Karchmer–Wigderson protocol preserves depth,
   circuit unfolding upper-bounds `eformulaDepth`, and monotone Spira balancing
   [Spira1971], [Wegener1983] lifts linear `eformulaDepth` lower bounds to exponential formula leaf
   and gate size. Embedding `K_{k,k}` on vertices `{0, …, 2 * k - 1}` of `Fin N` with all
   intra-part and unused edges fixed to `false` reduces `bipartitePerfectMatching k` to
   `kMatching N k` (for `2 * k ≤ N`) and in particular to `perfectMatching (2 * n)`.
3. **Linear monotone depth and `2 ^ Ω(n)` monotone formula size lower bounds:**
   * **General-graph perfect matching** (`perfectMatching (2 * n)` and `perfectMatching N` for
     `Even N`): `Ω(n)` monotone Karchmer–Wigderson communication
     (`le_mul_ecomplexity_perfectMatching_add`), `Ω(n)` monotone formula depth
     (`Monotone.le_mul_eformulaDepth_perfectMatching_add`,
     `Monotone.le_mul_eformulaDepth_perfectMatching_of_even`), `Ω(n)` monotone circuit depth
     (`Monotone.le_mul_depth_circuit_perfectMatching_add`), and `2 ^ Ω(n)` monotone formula leaf
     and gate size (`Monotone.two_pow_lt_leafSize_perfectMatching`,
     `Monotone.two_pow_le_size_perfectMatching`).
   * **General-graph `k`-matching** (`kMatching N k`, `2 * k ≤ N`, covering odd `N` as well):
     `Ω(k)` monotone KW, formula depth, and circuit depth, and `2 ^ Ω(k)` monotone formula leaf
     size.
   * **Bipartite perfect matching & `k`-matching** (`bipartitePerfectMatching n`,
     `bipartiteKMatching n k`, `k ≤ n`): lifts the existing `eformulaDepth` bound to `Ω(n)` /
     `Ω(k)` monotone circuit depth and `2 ^ Ω(n)` / `2 ^ Ω(k)` monotone formula leaf size.
4. **Unconditional separation `P ⊄ mNC` (`Complexity.exists_monotone_mem_P_notMem_MonotoneNCAll`):**
   combining `Complexity.BipartitePerfectMatching.mem_P` with the `Ω(n) = Ω(√(n * n))` monotone
   circuit depth lower bound proves `BipartitePerfectMatching ∉ MonotoneNCAll`, separating
   polynomial time from the entire non-uniform monotone polylogarithmic-depth hierarchy `mNC`.

## Main definitions

* `Cslib.Circuits.Matching.HasMatchingOfSize`: existence of a matching of at least `k` edges in a
  simple graph.
* `Cslib.Circuits.perfectMatching`: general-graph perfect matching on `n` vertices (`n.choose 2`
  edge bits).
* `Cslib.Circuits.kMatching`: general-graph `k`-matching on `n` vertices (`n.choose 2` edge bits).
* `Cslib.Circuits.bipartiteKMatching`: bipartite `k`-matching on `K_{n,n}` (`n * n` edge bits).

## Main results

* `Cslib.Circuits.Matching.hasMatchingOfSize_iff_exists_edgeFinset`,
  `Cslib.Circuits.Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching`: combinatorial
  characterizations of `HasMatchingOfSize`.
* `Cslib.Circuits.monotone_perfectMatching`, `Cslib.Circuits.monotone_kMatching`,
  `Cslib.Circuits.monotone_bipartiteKMatching`: monotonicity of matching functions.
* `Cslib.Circuits.Monotone.eformulaDepth_le_of_projection`,
  `Cslib.Circuits.ecomplexity_kw_le_of_projection`,
  `Cslib.Circuits.Monotone.eformulaDepth_le_circuit_depthWith`,
  `Cslib.Circuits.Monotone.eformulaDepth_le_circuit_depth`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_of_eformulaDepth`: monotone projection, circuit
  unfolding, and Spira-balancing bridges.
* `Cslib.Circuits.le_mul_ecomplexity_perfectMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_perfectMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_perfectMatching_of_even`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_perfectMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_perfectMatching`,
  `Cslib.Circuits.Monotone.two_pow_le_size_perfectMatching`: Raz–Wigderson `Ω(n)` monotone depth
  and `2 ^ Ω(n)` monotone formula size lower bounds for general-graph perfect matching.
* `Cslib.Circuits.le_mul_ecomplexity_kMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_kMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_kMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_kMatching`: `Ω(k)` monotone depth and `2 ^ Ω(k)`
  monotone formula leaf-size lower bounds for general-graph `k`-matching (`2 * k ≤ N`).
* `Cslib.Circuits.Monotone.le_mul_depth_circuit_bipartitePerfectMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_bipartitePerfectMatching`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_bipartiteKMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_bipartiteKMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_bipartiteKMatching`: monotone circuit depth and
  exponential formula leaf-size lower bounds for bipartite perfect matching and `k`-matching.
* `Cslib.Complexity.BipartitePerfectMatching.notMem_MonotoneNC`,
  `Cslib.Complexity.BipartitePerfectMatching.notMem_MonotoneNCAll`,
  `Cslib.Complexity.exists_monotone_mem_P_notMem_MonotoneNCAll`: unconditional separation
  `P ⊄ mNC`.

## References

* [R. Raz and A. Wigderson, *Monotone circuits for matching require linear
  depth*][RazWigderson1992]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [I. Wegener, *Relating monotone formula size and monotone depth of Boolean
  functions*][Wegener1983]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Circuits

open Cslib Cslib.BitString Cslib.BitString.Graph Cslib.Communication Finset

/-! ### General-graph and bipartite matching functions -/

namespace Matching

variable {V : Type*}

/-- A simple graph `G` has a matching of size at least `k` when some matching subgraph covers at
least `2 * k` vertices (equivalently, contains at least `k` pairwise vertex-disjoint edges). -/
@[expose] def HasMatchingOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard

/-- Adding edges preserves `HasMatchingOfSize`. -/
theorem HasMatchingOfSize.mono {G G' : SimpleGraph V} {k : ℕ} (h : HasMatchingOfSize G k)
    (hle : G ≤ G') : HasMatchingOfSize G' k := by
  obtain ⟨M, hM, hcard⟩ := h
  refine ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.map_ofLE hle, ?_⟩
  simpa [SimpleGraph.Subgraph.map_verts] using hcard

/-- Every graph has a matching of size `0` (the empty subgraph `⊥`). -/
theorem hasMatchingOfSize_zero (G : SimpleGraph V) : HasMatchingOfSize G 0 :=
  ⟨⊥, fun _ hv => False.elim hv, by simp⟩

/-- In a matching subgraph `M` on a finite vertex type, the number of matched vertices is twice the
number of edges of `M`. -/
private theorem ncard_verts_eq_two_mul_edgeSet_ncard [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : M.verts, M.coe.degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨w, hvw, huniq⟩ := hM v.property
    refine ⟨⟨w, M.edge_vert hvw.symm⟩, hvw, fun u hu => Subtype.ext (huniq u.val hu)⟩
  have hverts : M.verts.ncard = Fintype.card M.verts := by
    rw [Set.ncard_eq_toFinset_card' M.verts, Set.toFinset_card]
  have hedge : M.coe.edgeFinset.card = M.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card' M.edgeSet]
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Set.mem_toFinset]
      induction e using Sym2.ind with
      | _ u v => exact he
    · intro _ _ _ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, M.edge_vert he⟩, ⟨v, M.edge_vert he.symm⟩),
          SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
  rw [hverts]
  calc Fintype.card M.verts
      = ∑ v : M.verts, M.coe.degree v := by simp [hdeg]
    _ = 2 * M.coe.edgeFinset.card := by convert M.coe.sum_degrees_eq_twice_card_edges
    _ = 2 * M.edgeSet.ncard := by rw [hedge]

/-- On a finite vertex type, `HasMatchingOfSize G k` holds if and only if `G` contains a finset of
`k` pairwise vertex-disjoint edges. -/
theorem hasMatchingOfSize_iff_exists_edgeFinset [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    HasMatchingOfSize G k ↔
      ∃ E : Finset (Sym2 V), E.card = k ∧ (∀ e ∈ E, e ∈ G.edgeSet) ∧
        (E : Set (Sym2 V)).Pairwise fun e₁ e₂ => ∀ v, v ∈ e₁ → v ∉ e₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨M, hM, hcard⟩
    have htwo : M.verts.ncard = 2 * M.edgeSet.ncard := ncard_verts_eq_two_mul_edgeSet_ncard hM
    have hle : k ≤ M.edgeSet.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card' M.edgeSet]
      omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨E, hEcard, fun e he => M.edgeSet_subset (Set.mem_toFinset.mp (hEsub he)), ?_⟩
    intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    have he₁' : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp (hEsub he₁)
    have he₂' : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp (hEsub he₂)
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    exact hne (congrArg (s(v, ·)) (hM.eq_of_adj_left he₁' he₂'))
  · rintro ⟨E, hEcard, hEsub, hEdisj⟩
    let M : G.Subgraph :=
      { verts := {v | ∃ e ∈ E, v ∈ e}
        Adj := fun u v => s(u, v) ∈ E
        adj_sub := fun h => hEsub _ h
        edge_vert := fun h => ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
        symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩ }
    have hM : M.IsMatching := by
      rintro v ⟨e, he, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      refine ⟨w, he, fun u hu => ?_⟩
      by_contra hne
      have hse : s(v, u) ≠ s(v, w) := fun heq => by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
        · exact hne h
        · have hadj : G.Adj v u := hEsub s(v, u) hu
          exact G.loopless.irrefl v (h2 ▸ hadj)
      exact hEdisj hu he hse v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    refine ⟨M, hM, ?_⟩
    rw [ncard_verts_eq_two_mul_edgeSet_ncard hM]
    have hedge : M.edgeSet = (E : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v => rfl
    rw [hedge, Set.ncard_coe_finset, hEcard]

/-- On a vertex type of size `2 * n`, having a matching of size `n` is equivalent to having a
perfect matching. -/
theorem hasMatchingOfSize_half_iff_exists_isPerfectMatching [Fintype V] {n : ℕ}
    (hV : Fintype.card V = 2 * n) (G : SimpleGraph V) :
    HasMatchingOfSize G n ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨M, hM, hcard⟩
    have huniv : M.verts = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hV]
      exact hcard
    exact ⟨M, hM, fun v => huniv.symm ▸ Set.mem_univ v⟩
  · rintro ⟨M, hM, hspan⟩
    refine ⟨M, hM, ?_⟩
    rw [hspan.verts_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hV]

end Matching

private theorem monotone_of_eq_true {n : ℕ} {f : BooleanFunction n}
    (h : ∀ ⦃x y : BitString n⦄, x ≤ y → f x = true → f y = true) : Monotone f := by
  intro x y hxy
  cases hx : f x
  · exact Bool.false_le _
  · rw [h hxy hx]

/-- **General-graph perfect matching** on `n` labelled vertices: given `n.choose 2` edge bits,
returns `true` iff `BitString.Graph.graph x` has a perfect matching. -/
noncomputable def perfectMatching (n : ℕ) : BooleanFunction (edgeCount n) :=
  fun x => @decide (∃ M : (graph x).Subgraph, M.IsPerfectMatching) (Classical.propDecidable _)

/-- `perfectMatching n x = true` iff `graph x` has a perfect matching. -/
theorem perfectMatching_eq_true_iff {n : ℕ} (x : BitString (edgeCount n)) :
    perfectMatching n x = true ↔ ∃ M : (graph x).Subgraph, M.IsPerfectMatching := by
  simp [perfectMatching]

/-- General-graph perfect matching is monotone: adding edges keeps a perfect matching. -/
theorem monotone_perfectMatching (n : ℕ) : Monotone (perfectMatching n) :=
  monotone_of_eq_true fun x y hxy hx => by
    rw [perfectMatching_eq_true_iff] at hx ⊢
    obtain ⟨M, hM, hspan⟩ := hx
    have hle : graph x ≤ graph y := graph_mono fun i hi => Bool.eq_true_of_true_le (hi ▸ hxy i)
    refine ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.map_ofLE hle, fun v => ?_⟩
    simpa [SimpleGraph.Subgraph.map_verts] using hspan v

/-- No graph on an odd number of vertices has a perfect matching. -/
theorem perfectMatching_eq_false_of_odd {n : ℕ} (hn : Odd n) (x : BitString (edgeCount n)) :
    perfectMatching n x = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨M, hM⟩ := (perfectMatching_eq_true_iff x).mp h
  have heven : Even n := by simpa only [Fintype.card_fin] using hM.even_card
  exact Nat.not_even_iff_odd.mpr hn heven

/-- **General-graph `k`-matching** on `n` labelled vertices: given `n.choose 2` edge bits, returns
`true` iff `BitString.Graph.graph x` has a matching of at least `k` edges. -/
noncomputable def kMatching (n k : ℕ) : BooleanFunction (edgeCount n) :=
  fun x => @decide (Matching.HasMatchingOfSize (graph x) k) (Classical.propDecidable _)

/-- `kMatching n k x = true` iff `graph x` has a matching of at least `k` edges. -/
theorem kMatching_eq_true_iff {n k : ℕ} (x : BitString (edgeCount n)) :
    kMatching n k x = true ↔ Matching.HasMatchingOfSize (graph x) k := by
  simp [kMatching]

/-- General-graph `k`-matching is monotone. -/
theorem monotone_kMatching (n k : ℕ) : Monotone (kMatching n k) :=
  monotone_of_eq_true fun x y hxy hx => by
    rw [kMatching_eq_true_iff] at hx ⊢
    exact hx.mono (graph_mono fun i hi => Bool.eq_true_of_true_le (hi ▸ hxy i))

/-- On `2 * n` vertices, `n`-matching coincides with perfect matching. -/
theorem kMatching_two_mul_eq_perfectMatching (n : ℕ) :
    kMatching (2 * n) n = perfectMatching (2 * n) := by
  funext x
  rw [Bool.eq_iff_iff, kMatching_eq_true_iff, perfectMatching_eq_true_iff]
  exact Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching (Fintype.card_fin (2 * n)) _

/-- Every graph has a `0`-matching. -/
theorem kMatching_zero_eq_true (n : ℕ) (x : BitString (edgeCount n)) :
    kMatching n 0 x = true :=
  (kMatching_eq_true_iff x).mpr (Matching.hasMatchingOfSize_zero _)

/-- No `n`-vertex graph has a `k`-matching when `n < 2 * k`. -/
theorem kMatching_eq_false_of_lt {n k : ℕ} (h : n < 2 * k) (x : BitString (edgeCount n)) :
    kMatching n k x = false := by
  rw [Bool.eq_false_iff]
  intro hx
  obtain ⟨M, -, hcard⟩ := (kMatching_eq_true_iff x).mp hx
  have hle : M.verts.ncard ≤ n := by
    calc M.verts.ncard ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- **Bipartite `k`-matching** on `K_{n,n}`: given `n * n` edge bits, returns `true` iff the
bipartite graph contains a matching of `k` edges. -/
@[expose] def bipartiteKMatching (n k : ℕ) : BooleanFunction (n * n) :=
  fun x => decide (∃ E : Finset (Fin n × Fin n),
    E.card = k ∧ BipartiteMatching.IsMatching E ∧ BipartiteMatching.Contains x E)

/-- `bipartiteKMatching n k x = true` iff `x` contains a matching of `k` edges. -/
theorem bipartiteKMatching_eq_true_iff {n k : ℕ} (x : BitString (n * n)) :
    bipartiteKMatching n k x = true ↔
      ∃ E : Finset (Fin n × Fin n),
        E.card = k ∧ BipartiteMatching.IsMatching E ∧ BipartiteMatching.Contains x E := by
  simp [bipartiteKMatching]

/-- Bipartite `k`-matching is monotone. -/
theorem monotone_bipartiteKMatching (n k : ℕ) : Monotone (bipartiteKMatching n k) :=
  monotone_of_eq_true fun x y hxy hx => by
    rw [bipartiteKMatching_eq_true_iff] at hx ⊢
    obtain ⟨E, hcard, hmatch, hcont⟩ := hx
    exact ⟨E, hcard, hmatch, fun e he => Bool.eq_true_of_true_le (hcont e he ▸ hxy _)⟩

/-- On `K_{n,n}`, `n`-matching coincides with `bipartitePerfectMatching n`. -/
theorem bipartiteKMatching_self (n : ℕ) :
    bipartiteKMatching n n = bipartitePerfectMatching n := by
  funext x
  rw [Bool.eq_iff_iff, bipartiteKMatching_eq_true_iff, bipartitePerfectMatching, decide_eq_true_iff]
  constructor
  · rintro ⟨E, hcard, hmatch, hcont⟩
    have hfst_inj : Set.InjOn Prod.fst (E : Set (Fin n × Fin n)) :=
      fun e₁ he₁ e₂ he₂ heq => hmatch e₁ he₁ e₂ he₂ (Or.inl heq)
    have himg : E.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hfst_inj, hcard, Fintype.card_fin]
    have hex : ∀ u : Fin n, ∃ v : Fin n, (u, v) ∈ E := by
      intro u
      have hu : u ∈ E.image Prod.fst := himg.symm ▸ Finset.mem_univ u
      obtain ⟨⟨u', v⟩, huv, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨v, huv⟩
    choose f hf using hex
    have hfinj : Function.Injective f := fun u₁ u₂ heq =>
      (Prod.mk.inj (hmatch (u₁, f u₁) (hf u₁) (u₂, f u₂) (hf u₂) (Or.inr heq))).1
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
      fun u => hcont (u, f u) (hf u)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨Finset.univ.image fun u : Fin n => (u, σ u), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin]
    · intro e₁ he₁ e₂ he₂ h
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp he₂
      rcases h with h1 | h2
      · subst h1
        rfl
      · have hu := σ.injective h2
        subst hu
        rfl
    · intro e he
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he
      exact hσ u

/-! ### Monotone projection, circuit-depth, and Spira-balancing bridges -/

/-- Coordinate projection word: each output bit `j` reads either an input bit `x i` or a fixed
Boolean constant `b j`. -/
private def projWord {m N : ℕ} (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (x : BitString m) : BitString N :=
  fun j => match π j with
    | some i => x i
    | none => b j

/-- Substituting depth-zero formulas (input leaves and constants) does not increase weighted
depth. -/
private theorem depthWith_bind_le_of_eq_zero {σ : Signature} {m N : ℕ} {cost : σ.Op → ℕ}
    {s : Fin N → Formula σ m} (hs : ∀ j, (s j).depthWith cost = 0) (F : Formula σ N) :
    (F.bind s).depthWith cost ≤ F.depthWith cost := by
  induction F with
  | input j => simp [hs j]
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.depthWith_gate, Formula.depthWith_gate]
    exact Nat.add_le_add_right
      (Finset.sup_le fun a _ => (ih a).trans (Finset.le_sup (f := fun a => (args a).depthWith cost)
        (Finset.mem_univ a))) _

/-- Pulling a monotone Karchmer–Wigderson protocol back along a coordinate projection. -/
private def pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) : KWProtocol (Fin N) → KWProtocol (Fin m)
  | .output j => .output (match π j with | some i => i | none => 0)
  | .alice msg l r =>
    .alice (fun x => msg (projWord π b x)) (pullbackKWProtocol π b l) (pullbackKWProtocol π b r)
  | .bob msg l r =>
    .bob (fun y => msg (projWord π b y)) (pullbackKWProtocol π b l) (pullbackKWProtocol π b r)

private theorem depth_pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) (p : KWProtocol (Fin N)) :
    (pullbackKWProtocol π b p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ihl ihr => simp [pullbackKWProtocol, Protocol.depth, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [pullbackKWProtocol, Protocol.depth, ihl, ihr]

private theorem run_pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) (p : KWProtocol (Fin N)) (x y : BitString m) :
    (pullbackKWProtocol π b p).run x y =
      match π (p.run (projWord π b x) (projWord π b y)) with
      | some i => i
      | none => 0 := by
  induction p with
  | output _ => rfl
  | alice msg l r ihl ihr =>
    simp only [pullbackKWProtocol, Protocol.run]
    cases msg (projWord π b x) <;> [exact ihl; exact ihr]
  | bob msg l r ihl ihr =>
    simp only [pullbackKWProtocol, Protocol.run]
    cases msg (projWord π b y) <;> [exact ihl; exact ihr]

/-- **Monotone Karchmer–Wigderson projection transfer:** if `f` is obtained from `g` by fixing
some input coordinates to constants and renaming/duplicating the rest, then the monotone
Karchmer–Wigderson complexity of `f` is at most that of `g`. -/
theorem ecomplexity_kw_le_of_projection {m N : ℕ} [NeZero m]
    {f : BooleanFunction m} {g : BooleanFunction N}
    (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (hproj : ∀ x, g (fun j => match π j with | some i => x i | none => b j) = f x) :
    Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} ≤
      Protocol.ecomplexity ExceedsAt {x | g x = true} {y | g y = false} := by
  cases hc : Protocol.ecomplexity ExceedsAt {x | g x = true} {y | g y = false}
      using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    obtain ⟨p, hp, hpc⟩ := Protocol.ecomplexity_le_iff.mp hc.le
    refine (Protocol.ecomplexity_le_depth (p := pullbackKWProtocol π b p) ?_).trans ?_
    · intro x hx y hy
      have hx' : g (projWord π b x) = true := (hproj x).trans hx
      have hy' : g (projWord π b y) = false := (hproj y).trans hy
      have hrun := hp (projWord π b x) hx' (projWord π b y) hy'
      rw [run_pullbackKWProtocol]
      rcases hπ : π (p.run (projWord π b x) (projWord π b y)) with _ | i
      · rcases hrun with ⟨h1, h2⟩
        simp only [projWord, hπ] at h1 h2
        exact absurd (h1.symm.trans h2) (by decide)
      · rcases hrun with ⟨h1, h2⟩
        simp only [projWord, hπ] at h1 h2
        exact ⟨h1, h2⟩
    · rw [depth_pullbackKWProtocol]
      exact_mod_cast hpc

namespace Monotone

/-- **Monotone formula depth projection transfer:** if `f` is a monotone projection of `g`, then
`eformulaDepth f ≤ eformulaDepth g`. -/
theorem eformulaDepth_le_of_projection {m N : ℕ}
    {f : BooleanFunction m} {g : BooleanFunction N}
    (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (hproj : ∀ x, g (fun j => match π j with | some i => x i | none => b j) = f x) :
    eformulaDepth f ≤ eformulaDepth g := by
  rw [eformulaDepth, Formula.minDepthWith]
  refine le_iInf fun ⟨F, hFg⟩ => ?_
  let s : Fin N → Formula signature m := fun j =>
    match π j with
    | some i => .input i
    | none => Monotone.const (b j)
  have hcomp : (F.bind s).Computes interpretation f := by
    intro x
    rw [Formula.eval_bind]
    have harg : (fun j => (s j).eval interpretation x) =
        (fun j => match π j with | some i => x i | none => b j) := by
      funext j
      cases hπ : π j <;> simp [s, hπ]
    rw [harg, hFg]
    exact hproj x
  have hdepth : (F.bind s).depthWith binaryCost ≤ F.depthWith binaryCost :=
    depthWith_bind_le_of_eq_zero (fun j => by cases hπ : π j <;> simp [s, hπ]) F
  exact (Formula.minDepthWith_le hcomp).trans (by exact_mod_cast hdepth)

/-- Unfolding a monotone circuit `C` gives a monotone formula of at most `C.depthWith binaryCost`
levels. -/
theorem eformulaDepth_le_circuit_depthWith {n : ℕ} {f : BooleanFunction n}
    (C : Circuit signature n 1) (hC : C.Computes interpretation (single f)) :
    eformulaDepth f ≤ (C.depthWith binaryCost : ℕ∞) :=
  (Formula.minDepthWith_le (hC.toFormula 0)).trans
    (by exact_mod_cast C.depthWith_toFormula_le 0 binaryCost)

/-- Unfolding a monotone circuit `C` gives a monotone formula of at most `C.depth` levels. -/
theorem eformulaDepth_le_circuit_depth {n : ℕ} {f : BooleanFunction n}
    (C : Circuit signature n 1) (hC : C.Computes interpretation (single f)) :
    eformulaDepth f ≤ (C.depth : ℕ∞) := by
  refine (eformulaDepth_le_circuit_depthWith C hC).trans ?_
  have hcost : ∀ op : Op, binaryCost op ≤ 1 := fun op => by cases op <;> simp [binaryCost]
  exact_mod_cast Circuit.depthWith_le_depth hcost C

/-- Every monotone formula has at most `F.size + 1` input leaves (since binary AND/OR gates have
fan-in at most `2`). -/
theorem leafSize_le_size_add_one {n : ℕ} (F : Formula signature n) :
    F.leafSize ≤ F.size + 1 := by
  simpa using Formula.leafSize_le arity_le_two F

/-- Turning a linear monotone depth bound `(m : ℕ∞) ≤ a * eformulaDepth f + b` (with `b < m`) into
an exponential monotone formula leaf-size lower bound via monotone Spira balancing [Spira1971],
[Wegener1983] (`eformulaDepth_le_four_mul_clog`). -/
theorem two_pow_lt_leafSize_of_eformulaDepth {N m a b : ℕ} {f : BooleanFunction N}
    (hdepth : (m : ℕ∞) ≤ a * eformulaDepth f + b) (hm : b < m)
    {F : Formula signature N} (hF : F.Computes interpretation f) :
    2 ^ ((m - b - 1) / (4 * a)) < F.leafSize := by
  have h1 : (m : ℕ∞) ≤ a * ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) + b :=
    hdepth.trans (add_le_add (mul_le_mul_right (eformulaDepth_le_four_mul_clog hF) a) le_rfl)
  have hnat : m ≤ a * (4 * Nat.clog 2 F.leafSize) + b := by
    exact_mod_cast h1
  set t := (m - b - 1) / (4 * a)
  have hmul : 4 * a * t ≤ m - b - 1 := Nat.mul_div_le (m - b - 1) (4 * a)
  have ht : t < Nat.clog 2 F.leafSize := by
    by_contra hge
    have hle : Nat.clog 2 F.leafSize ≤ t := Nat.not_lt.mp hge
    have h4 : 4 * a * Nat.clog 2 F.leafSize ≤ 4 * a * t := Nat.mul_le_mul_left (4 * a) hle
    have hrew : a * (4 * Nat.clog 2 F.leafSize) = 4 * a * Nat.clog 2 F.leafSize := by ring
    omega
  by_contra hle
  have hc : Nat.clog 2 F.leafSize ≤ t :=
    (Nat.clog_mono_right 2 (Nat.not_lt.mp hle)).trans_eq (Nat.clog_pow 2 t (by decide))
  omega

end Monotone

/-! ### Embedding `K_{k,k}` into general graphs and larger bipartite graphs -/

/-- Coordinate map embedding `K_{k,k}` onto vertices `{0, …, k - 1}` (left) and
`{k, …, 2 * k - 1}` (right) of a general graph on `N` vertices (`2 * k ≤ N`). Intra-part edges and
edges incident to vertices `≥ 2 * k` map to `none` (filled with `false`). -/
private noncomputable def bipartiteEmbedMap (N k : ℕ) :
    Fin (edgeCount N) → Option (Fin (k * k)) := fun idx =>
  Sym2.lift
    ⟨fun u v : Fin N =>
      if h : u.val < k ∧ k ≤ v.val ∧ v.val < 2 * k then
        some (finProdFinEquiv (⟨u.val, h.1⟩, ⟨v.val - k, by omega⟩))
      else if h' : v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k then
        some (finProdFinEquiv (⟨v.val, h'.1⟩, ⟨u.val - k, by omega⟩))
      else none,
      fun u v => by
        by_cases h₁ : u.val < k ∧ k ≤ v.val ∧ v.val < 2 * k
        · have h₂ : ¬(v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k) := by omega
          simp [h₁, h₂]
        · by_cases h₂ : v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k
          · simp [h₁, h₂]
          · simp [h₁, h₂]⟩
    ((edgeEquiv N).symm idx).val

/-- Embedding of `x : BitString (k * k)` as a general simple graph on `N` vertices (`2 * k ≤ N`). -/
private noncomputable def bipartiteEmbedK (N k : ℕ)
    (x : BitString (k * k)) : BitString (edgeCount N) :=
  projWord (bipartiteEmbedMap N k) (fun _ => false) x

/-- Adjacency characterization of `graph (bipartiteEmbedK N k x)`. -/
private theorem graph_bipartiteEmbedK_adj {N k : ℕ}
    (x : BitString (k * k)) (u v : Fin N) :
    (graph (bipartiteEmbedK N k x)).Adj u v ↔
      (∃ (hu : u.val < k) (hv₁ : k ≤ v.val) (hv₂ : v.val < 2 * k),
        BipartiteMatching.graph x (⟨u.val, hu⟩, ⟨v.val - k, by omega⟩) = true) ∨
      (∃ (hv : v.val < k) (hu₁ : k ≤ u.val) (hu₂ : u.val < 2 * k),
        BipartiteMatching.graph x (⟨v.val, hv⟩, ⟨u.val - k, by omega⟩) = true) := by
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl, false_iff, not_or, not_exists]
    exact ⟨fun hu hv₁ _ _ => by omega, fun hv hu₁ _ _ => by omega⟩
  · rw [graph_adj huv]
    simp only [bipartiteEmbedK, projWord, bipartiteEmbedMap, Equiv.symm_apply_apply, edge,
      Sym2.lift_mk]
    by_cases h₁ : u.val < k ∧ k ≤ v.val ∧ v.val < 2 * k
    · rcases h₁ with ⟨hu, hv₁, hv₂⟩
      rw [dite_eq_left ⟨hu, hv₁, hv₂⟩]
      constructor
      · intro hx
        exact Or.inl ⟨hu, hv₁, hv₂, hx⟩
      · rintro (⟨_, _, _, hx⟩ | ⟨hv, hu₁, _, _⟩)
        · exact hx
        · omega
    · by_cases h₂ : v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k
      · rcases h₂ with ⟨hv, hu₁, hu₂⟩
        rw [dite_eq_right h₁, dite_eq_left ⟨hv, hu₁, hu₂⟩]
        constructor
        · intro hx
          exact Or.inr ⟨hv, hu₁, hu₂, hx⟩
        · rintro (⟨hu, hv₁, hv₂, _⟩ | ⟨_, _, _, hx⟩)
          · exact absurd ⟨hu, hv₁, hv₂⟩ h₁
          · exact hx
      · rw [dite_eq_right h₁, dite_eq_right h₂]
        simp only [Bool.false_eq_true, false_iff, not_or, not_exists]
        exact ⟨fun hu hv₁ hv₂ _ => h₁ ⟨hu, hv₁, hv₂⟩, fun hv hu₁ hu₂ _ => h₂ ⟨hv, hu₁, hu₂⟩⟩

private theorem ncard_lt_two_mul {N k : ℕ} (hk : 2 * k ≤ N) :
    ({v : Fin N | v.val < 2 * k} : Set (Fin N)).ncard = 2 * k := by
  rw [Set.ncard_eq_toFinset_card']
  have heq : ({v : Fin N | v.val < 2 * k} : Set (Fin N)).toFinset =
      (Finset.univ : Finset (Fin (2 * k))).map
        ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩ := by
    ext v
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hv => ⟨⟨v.val, hv⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem hasPerfectMatching_of_hasMatchingOfSize_bipartiteEmbedK {N k : ℕ} (hk : 2 * k ≤ N)
    {x : BitString (k * k)} (h : Matching.HasMatchingOfSize (graph (bipartiteEmbedK N k x)) k) :
    BipartiteMatching.HasPerfectMatching (BipartiteMatching.graph x) := by
  obtain ⟨M, hM, hcard⟩ := h
  let S : Set (Fin N) := {v : Fin N | v.val < 2 * k}
  have hsub : M.verts ⊆ S := by
    intro v hv
    obtain ⟨w, hvw, -⟩ := hM hv
    have hadj := (graph_bipartiteEmbedK_adj x v w).mp (M.adj_sub hvw)
    change v.val < 2 * k
    rcases hadj with ⟨hv', _, _, _⟩ | ⟨_, _, hv', _⟩ <;> omega
  have hverts : M.verts = S :=
    Set.eq_of_subset_of_ncard_le hsub ((ncard_lt_two_mul hk).symm ▸ hcard) (Set.toFinite _)
  have hex : ∀ i : Fin k, ∃ j : Fin k,
      M.Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ∧
      BipartiteMatching.graph x (i, j) = true := by
    intro i
    have hi : (⟨i.val, by omega⟩ : Fin N) ∈ M.verts := by
      rw [hverts]
      change i.val < 2 * k
      omega
    obtain ⟨w, hvw, -⟩ := hM hi
    have hadj := (graph_bipartiteEmbedK_adj x ⟨i.val, by omega⟩ w).mp (M.adj_sub hvw)
    rcases hadj with ⟨_, hw₁, hw₂, hx⟩ | ⟨_, hu₁, _, _⟩
    · refine ⟨⟨w.val - k, by omega⟩, ?_, hx⟩
      have hw : (⟨k + (w.val - k), by omega⟩ : Fin N) = w := Fin.ext (by dsimp only; omega)
      rwa [hw]
    · exact absurd hu₁ (not_le.mpr i.isLt)
  choose f hfM hfx using hex
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 : M.Adj ⟨i₁.val, by omega⟩ ⟨k + (f i₂).val, by omega⟩ := by
      simpa only [heq] using hfM i₁
    have hu := hM.eq_of_adj_right h1 (hfM i₂)
    exact Fin.ext (Fin.mk.inj hu)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => hfx i⟩

private theorem hasMatchingOfSize_bipartiteEmbedK_of_hasPerfectMatching {N k : ℕ} (hk : 2 * k ≤ N)
    {x : BitString (k * k)} (h : BipartiteMatching.HasPerfectMatching (BipartiteMatching.graph x)) :
    Matching.HasMatchingOfSize (graph (bipartiteEmbedK N k x)) k := by
  obtain ⟨σ, hσ⟩ := h
  let s : Set (Fin N) := {u : Fin N | u.val < k}
  let t : Set (Fin N) := {v : Fin N | k ≤ v.val ∧ v.val < 2 * k}
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun _ hu hv => by
    change _ < k at hu
    change k ≤ _ ∧ _ < 2 * k at hv
    omega
  let f : s ≃ t :=
    { toFun := fun u =>
        have hσlt : (σ ⟨u.val.val, u.property⟩).val < k := (σ ⟨u.val.val, u.property⟩).isLt
        ⟨⟨k + (σ ⟨u.val.val, u.property⟩).val, by omega⟩,
          ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      invFun := fun v =>
        have hv : k ≤ v.val.val ∧ v.val.val < 2 * k := v.property
        have hlt : (σ.symm ⟨v.val.val - k, by omega⟩).val < k :=
          (σ.symm ⟨v.val.val - k, by omega⟩).isLt
        ⟨⟨(σ.symm ⟨v.val.val - k, by omega⟩).val, by omega⟩, hlt⟩
      left_inv := fun u => by
        apply Subtype.ext
        apply Fin.ext
        simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      right_inv := fun v => by
        apply Subtype.ext
        apply Fin.ext
        have hv : k ≤ v.val.val ∧ v.val.val < 2 * k := v.property
        simp only [Fin.eta, Equiv.apply_symm_apply]
        omega }
  have hadj : ∀ u : s, (graph (bipartiteEmbedK N k x)).Adj u.val (f u).val := by
    intro u
    rw [graph_bipartiteEmbedK_adj x]
    obtain ⟨hfu1, hfu2⟩ := (f u).property
    refine Or.inl ⟨u.property, hfu1, hfu2, ?_⟩
    have hval : (⟨(f u).val.val - k, by omega⟩ : Fin k) = σ ⟨u.val.val, u.property⟩ :=
      Fin.ext (by simp [f])
    rw [hval]
    exact hσ ⟨u.val.val, u.property⟩
  obtain ⟨M, hMverts, hM⟩ :=
    SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj f hadj
  refine ⟨M, hM, ?_⟩
  have hunion : s ∪ t = {v : Fin N | v.val < 2 * k} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, s, t]
    omega
  rw [hMverts, hunion, ncard_lt_two_mul hk]

/-- The general-graph `k`-matching function on `bipartiteEmbedK N k x` equals
`bipartitePerfectMatching k x`. -/
private theorem kMatching_bipartiteEmbedK {N k : ℕ} (hk : 2 * k ≤ N)
    (x : BitString (k * k)) :
    kMatching N k (bipartiteEmbedK N k x) = bipartitePerfectMatching k x := by
  rw [Bool.eq_iff_iff, kMatching_eq_true_iff, bipartitePerfectMatching, decide_eq_true_iff]
  exact ⟨hasPerfectMatching_of_hasMatchingOfSize_bipartiteEmbedK hk,
    hasMatchingOfSize_bipartiteEmbedK_of_hasPerfectMatching hk⟩

/-- Coordinate map embedding `K_{k,k}` into the top-left `k × k` block of `K_{n,n}` (`k ≤ n`). -/
private def bipartiteEmbedSquareMap (n k : ℕ) :
    Fin (n * n) → Option (Fin (k * k)) := fun idx =>
  let p := finProdFinEquiv.symm idx
  if h : p.1.val < k ∧ p.2.val < k then
    some (finProdFinEquiv (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩))
  else none

private theorem bipartiteEmbedSquare_eq_true_iff {n k : ℕ} (x : BitString (k * k)) (u v : Fin n) :
    projWord (bipartiteEmbedSquareMap n k) (fun _ => false) x (finProdFinEquiv (u, v)) = true ↔
      ∃ (hu : u.val < k) (hv : v.val < k),
        BipartiteMatching.graph x (⟨u.val, hu⟩, ⟨v.val, hv⟩) = true := by
  simp only [projWord, bipartiteEmbedSquareMap, Equiv.symm_apply_apply, BipartiteMatching.graph]
  by_cases h : u.val < k ∧ v.val < k
  · simp [h]
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
    exact fun hu hv _ => h ⟨hu, hv⟩

private theorem hasPerfectMatching_of_bipartiteKMatching_embedSquare {n k : ℕ}
    {x : BitString (k * k)}
    (h : bipartiteKMatching n k (projWord (bipartiteEmbedSquareMap n k) (fun _ => false) x) =
      true) :
    bipartitePerfectMatching k x = true := by
  obtain ⟨E, hcard, hmatch, hcont⟩ := (bipartiteKMatching_eq_true_iff _).mp h
  have hlt : ∀ e ∈ E, e.1.val < k ∧ e.2.val < k := fun e he => by
    obtain ⟨hu, hv, _⟩ := (bipartiteEmbedSquare_eq_true_iff x e.1 e.2).mp (hcont e he)
    exact ⟨hu, hv⟩
  let E' : Finset (Fin k × Fin k) :=
    E.attach.image fun e =>
      let ⟨⟨u, v⟩, hmem⟩ := e
      (⟨u.val, (hlt (u, v) hmem).1⟩, ⟨v.val, (hlt (u, v) hmem).2⟩)
  have hcard' : E'.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_attach, hcard]
    rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    exact Subtype.ext (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have hmatch' : BipartiteMatching.IsMatching E' := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨⟨⟨u₁, v₁⟩, h₁⟩, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨⟨u₂, v₂⟩, h₂⟩, -, rfl⟩ := Finset.mem_image.mp he₂
    have hm : (u₁, v₁) = (u₂, v₂) := by
      rcases heq with hu | hv
      · exact hmatch (u₁, v₁) h₁ (u₂, v₂) h₂ (Or.inl (Fin.ext (Fin.mk.inj hu)))
      · exact hmatch (u₁, v₁) h₁ (u₂, v₂) h₂ (Or.inr (Fin.ext (Fin.mk.inj hv)))
    rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
    rfl
  have hcont' : BipartiteMatching.Contains x E' := by
    intro e he
    obtain ⟨⟨⟨u, v⟩, hmem⟩, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, _, hx⟩ := (bipartiteEmbedSquare_eq_true_iff x u v).mp (hcont (u, v) hmem)
    exact hx
  rw [← bipartiteKMatching_self k, bipartiteKMatching_eq_true_iff]
  exact ⟨E', hcard', hmatch', hcont'⟩

/-- The bipartite `k`-matching function on the top-left `k × k` embedding equals
`bipartitePerfectMatching k x`. -/
private theorem bipartiteKMatching_bipartiteEmbedSquare {n k : ℕ} (hk : k ≤ n)
    (x : BitString (k * k)) :
    bipartiteKMatching n k (projWord (bipartiteEmbedSquareMap n k) (fun _ => false) x) =
      bipartitePerfectMatching k x := by
  rw [Bool.eq_iff_iff]
  refine ⟨hasPerfectMatching_of_bipartiteKMatching_embedSquare, fun hx => ?_⟩
  rw [bipartitePerfectMatching, decide_eq_true_iff] at hx
  obtain ⟨σ, hσ⟩ := hx
  rw [bipartiteKMatching_eq_true_iff]
  refine ⟨Finset.univ.image fun i : Fin k => (⟨i.val, by omega⟩, ⟨(σ i).val, by omega⟩),
    ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)),
      Finset.card_univ, Fintype.card_fin]
  · intro e₁ he₁ e₂ he₂ h
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp he₂
    rcases h with h1 | h2
    · have hi : i₁ = i₂ := Fin.ext (Fin.mk.inj h1)
      subst hi
      rfl
    · have hs : σ i₁ = σ i₂ := Fin.ext (Fin.mk.inj h2)
      have hi := σ.injective hs
      subst hi
      rfl
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact (bipartiteEmbedSquare_eq_true_iff x _ _).mpr ⟨i.isLt, (σ i).isLt, hσ i⟩

/-! ### Raz–Wigderson lower bounds for general-graph `k`-matching and perfect matching -/

/-- **Raz–Wigderson monotone Karchmer–Wigderson lower bound for general-graph `k`-matching**
[RazWigderson1992]: on an `N`-vertex simple graph with `2 * k ≤ N`, the monotone Karchmer–Wigderson
game of `kMatching N k` needs at least `(k - 2 ^ 14) / 2 ^ 13` bits. -/
theorem le_mul_ecomplexity_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N) :
    (k : ℕ∞) ≤ 2 ^ 13 * Protocol.ecomplexity ExceedsAt {x | kMatching N k x = true}
      {y | kMatching N k y = false} + 2 ^ 14 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have : NeZero (k * k) := ⟨by positivity⟩
  refine (le_mul_ecomplexity_bipartitePerfectMatching_add k).trans ?_
  have hle := ecomplexity_kw_le_of_projection (bipartiteEmbedMap N k) (fun _ => false)
    (kMatching_bipartiteEmbedK hk)
  exact add_le_add (mul_le_mul_right hle (2 ^ 13)) le_rfl

/-- **Raz–Wigderson monotone Karchmer–Wigderson lower bound for general-graph perfect matching**
[RazWigderson1992]: on `2 * n` vertices, the monotone Karchmer–Wigderson game of
`perfectMatching (2 * n)` needs at least `(n - 2 ^ 14) / 2 ^ 13` bits. -/
theorem le_mul_ecomplexity_perfectMatching_add (n : ℕ) :
    (n : ℕ∞) ≤ 2 ^ 13 * Protocol.ecomplexity ExceedsAt {x | perfectMatching (2 * n) x = true}
      {y | perfectMatching (2 * n) y = false} + 2 ^ 14 := by
  simpa only [kMatching_two_mul_eq_perfectMatching] using
    le_mul_ecomplexity_kMatching_add (N := 2 * n) (k := n) le_rfl

namespace Monotone

/-- **Raz–Wigderson monotone formula depth lower bound for general-graph `k`-matching**
[RazWigderson1992]: for `2 * k ≤ N`, every monotone formula computing `kMatching N k` has AND/OR
depth at least `(k - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_eformulaDepth_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N) :
    (k : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (kMatching N k) + 2 ^ 14 := by
  refine (le_mul_eformulaDepth_bipartitePerfectMatching_add k).trans ?_
  have hle := eformulaDepth_le_of_projection (bipartiteEmbedMap N k) (fun _ => false)
    (kMatching_bipartiteEmbedK hk)
  exact add_le_add (mul_le_mul_right hle (2 ^ 13)) le_rfl

/-- **Raz–Wigderson monotone formula depth lower bound for general-graph perfect matching**
[RazWigderson1992]: on `2 * n` vertices, every monotone formula computing `perfectMatching (2 * n)`
has AND/OR depth at least `(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_eformulaDepth_perfectMatching_add (n : ℕ) :
    (n : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (perfectMatching (2 * n)) + 2 ^ 14 := by
  simpa only [kMatching_two_mul_eq_perfectMatching] using
    le_mul_eformulaDepth_kMatching_add (N := 2 * n) (k := n) le_rfl

/-- **Even-vertex form of Raz–Wigderson for general-graph perfect matching:** for every even `N`,
`N ≤ 2 ^ 14 * eformulaDepth (perfectMatching N) + 2 ^ 15`. -/
theorem le_mul_eformulaDepth_perfectMatching_of_even {N : ℕ} (hN : Even N) :
    (N : ℕ∞) ≤ 2 ^ 14 * eformulaDepth (perfectMatching N) + 2 ^ 15 := by
  obtain ⟨n, rfl⟩ := hN
  have h := le_mul_eformulaDepth_perfectMatching_add n
  rw [← two_mul]
  calc ((2 * n : ℕ) : ℕ∞) = 2 * (n : ℕ∞) := by
        push_cast
        rfl
    _ ≤ 2 * (2 ^ 13 * eformulaDepth (perfectMatching (2 * n)) + 2 ^ 14) := mul_le_mul_right h 2
    _ = 2 ^ 14 * eformulaDepth (perfectMatching (2 * n)) + 2 ^ 15 := by ring

/-- **Raz–Wigderson monotone circuit depth lower bound for general-graph `k`-matching**
[RazWigderson1992]: for `2 * k ≤ N`, every monotone circuit computing `kMatching N k` has depth
`C.depth` at least `(k - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N)
    (C : Circuit signature (edgeCount N) 1)
    (hC : C.Computes interpretation (single (kMatching N k))) :
    k ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  have h := (le_mul_eformulaDepth_kMatching_add hk).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)
  exact_mod_cast h

/-- **Raz–Wigderson monotone circuit depth lower bound for general-graph perfect matching**
[RazWigderson1992]: every monotone circuit computing `perfectMatching (2 * n)` has depth at least
`(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_perfectMatching_add (n : ℕ)
    (C : Circuit signature (edgeCount (2 * n)) 1)
    (hC : C.Computes interpretation (single (perfectMatching (2 * n)))) :
    n ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  rw [← kMatching_two_mul_eq_perfectMatching] at hC
  exact le_mul_depth_circuit_kMatching_add le_rfl C hC

/-- **Exponential `2 ^ Ω(k)` monotone formula leaf-size lower bound for general-graph `k`-matching**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_lt_leafSize_kMatching {N k : ℕ} (hk : 2 * k ≤ N) (hk' : 2 ^ 14 < k)
    {F : Formula signature (edgeCount N)} (hF : F.Computes interpretation (kMatching N k)) :
    2 ^ ((k - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_kMatching_add hk) hk' hF

/-- **Exponential `2 ^ Ω(n)` monotone formula leaf-size lower bound for general-graph perfect
matching** [RazWigderson1992], [Spira1971], [Wegener1983]: for every `n > 2 ^ 14`, every monotone
formula computing `perfectMatching (2 * n)` has more than `2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15)` input
leaves. -/
theorem two_pow_lt_leafSize_perfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (edgeCount (2 * n))}
    (hF : F.Computes interpretation (perfectMatching (2 * n))) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_perfectMatching_add n) hn hF

/-- **Exponential `2 ^ Ω(n)` monotone formula gate-size lower bound for general-graph perfect
matching** [RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_le_size_perfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (edgeCount (2 * n))}
    (hF : F.Computes interpretation (perfectMatching (2 * n))) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) ≤ F.size := by
  have hlt := two_pow_lt_leafSize_perfectMatching hn hF
  have hleaf := leafSize_le_size_add_one F
  omega

/-! ### Bipartite perfect matching and `k`-matching circuit depth and formula size bounds -/

/-- **Raz–Wigderson monotone circuit depth lower bound for bipartite perfect matching**
[RazWigderson1992]: every monotone circuit computing `bipartitePerfectMatching n` has depth at least
`(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_bipartitePerfectMatching_add (n : ℕ)
    (C : Circuit signature (n * n) 1)
    (hC : C.Computes interpretation (single (bipartitePerfectMatching n))) :
    n ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  have h := (le_mul_eformulaDepth_bipartitePerfectMatching_add n).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)
  exact_mod_cast h

/-- **Exponential `2 ^ Ω(n)` monotone formula leaf-size lower bound for bipartite perfect matching**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_lt_leafSize_bipartitePerfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (n * n)}
    (hF : F.Computes interpretation (bipartitePerfectMatching n)) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_bipartitePerfectMatching_add n) hn hF

/-- **Raz–Wigderson monotone formula depth lower bound for bipartite `k`-matching** (`k ≤ n`). -/
theorem le_mul_eformulaDepth_bipartiteKMatching_add {n k : ℕ} (hk : k ≤ n) :
    (k : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (bipartiteKMatching n k) + 2 ^ 14 := by
  refine (le_mul_eformulaDepth_bipartitePerfectMatching_add k).trans ?_
  have hle := eformulaDepth_le_of_projection (bipartiteEmbedSquareMap n k) (fun _ => false)
    (bipartiteKMatching_bipartiteEmbedSquare hk)
  exact add_le_add (mul_le_mul_right hle (2 ^ 13)) le_rfl

/-- **Raz–Wigderson monotone circuit depth lower bound for bipartite `k`-matching** (`k ≤ n`). -/
theorem le_mul_depth_circuit_bipartiteKMatching_add {n k : ℕ} (hk : k ≤ n)
    (C : Circuit signature (n * n) 1)
    (hC : C.Computes interpretation (single (bipartiteKMatching n k))) :
    k ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  have h := (le_mul_eformulaDepth_bipartiteKMatching_add hk).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)
  exact_mod_cast h

/-- **Exponential `2 ^ Ω(k)` monotone formula leaf-size lower bound for bipartite `k`-matching**
(`k ≤ n`, `2 ^ 14 < k`). -/
theorem two_pow_lt_leafSize_bipartiteKMatching {n k : ℕ} (hk : k ≤ n) (hk' : 2 ^ 14 < k)
    {F : Formula signature (n * n)}
    (hF : F.Computes interpretation (bipartiteKMatching n k)) :
    2 ^ ((k - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_bipartiteKMatching_add hk) hk' hF

end Monotone

end Cslib.Circuits

/-! ### Unconditional language separation `P ⊄ mNC` -/

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Monotone Turing.MultiTapeTM

/-- For every `A` and `i`, `2 ^ t` eventually outgrows `A * (t + 1) ^ i`. -/
private theorem exists_mul_pow_lt_two_pow (A i : ℕ) : ∃ t : ℕ, A * (t + 1) ^ i < 2 ^ t := by
  have hsq_pow : ∀ r, 4 ≤ r → r ^ 2 ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      have h1 : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := h1
        _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 1) := by rw [pow_succ']
  set r := max 4 (A + i + 2)
  refine ⟨2 ^ r, ?_⟩
  have hr4 : 4 ≤ r := le_max_left _ _
  have hrAi : A + i + 2 ≤ r := le_max_right _ _
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have hbase : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  have hpow : (2 ^ r + 1) ^ i ≤ 2 ^ ((r + 1) * i) := by
    calc (2 ^ r + 1) ^ i ≤ (2 ^ (r + 1)) ^ i := Nat.pow_le_pow_left hbase i
      _ = 2 ^ ((r + 1) * i) := (pow_mul 2 (r + 1) i).symm
  have hexp : A + (r + 1) * i ≤ 2 ^ r := by
    have hsq : A + (r + 1) * i ≤ r ^ 2 := by nlinarith
    exact hsq.trans (hsq_pow r hr4)
  calc A * (2 ^ r + 1) ^ i
      < 2 ^ A * (2 ^ r + 1) ^ i :=
        Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (Nat.succ_pos _))
    _ ≤ 2 ^ A * 2 ^ ((r + 1) * i) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (A + (r + 1) * i) := (pow_add 2 A _).symm
    _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp

namespace BipartitePerfectMatching

/-- **Bipartite perfect matching is outside `mNCⁱ`** for every `i : ℕ` [RazWigderson1992]: on
input length `N = n * n`, monotone circuit depth is `Ω(n) = Ω(√N)`, dominating every
polylogarithmic bound `c * (⌊log₂ N⌋ + 1) ^ i`. -/
theorem notMem_MonotoneNC (i : ℕ) : BipartitePerfectMatching ∉ MonotoneNC i := by
  rintro ⟨c, _, _, hall⟩
  obtain ⟨t, ht⟩ := exists_mul_pow_lt_two_pow (2 ^ 13 * c * 2 ^ i + 2 ^ 14) i
  set n := 2 ^ t
  obtain ⟨C, hCc, hCd, _⟩ := hall (n * n)
  rw [slice_mul_self] at hCc
  have hlb : n ≤ 2 ^ 13 * C.depth + 2 ^ 14 :=
    le_mul_depth_circuit_bipartitePerfectMatching_add n C hCc
  have hlog : Nat.log 2 (n * n) = 2 * t := by
    have hnn : n * n = 2 ^ (2 * t) := by
      simp only [n, ← pow_add, two_mul]
    rw [hnn, Nat.log_pow (by decide : 1 < 2)]
  have hub : C.depth ≤ c * 2 ^ i * (t + 1) ^ i := by
    calc C.depth ≤ c * (Nat.log 2 (n * n) + 1) ^ i := hCd
      _ = c * (2 * t + 1) ^ i := by rw [hlog]
      _ ≤ c * (2 * (t + 1)) ^ i := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) i)
      _ = c * 2 ^ i * (t + 1) ^ i := by rw [mul_pow, mul_assoc]
  have hcomb : 2 ^ t ≤ (2 ^ 13 * c * 2 ^ i + 2 ^ 14) * (t + 1) ^ i := by
    have h1 : 1 ≤ (t + 1) ^ i := Nat.one_le_pow i (t + 1) (Nat.succ_pos t)
    calc 2 ^ t = n := rfl
      _ ≤ 2 ^ 13 * C.depth + 2 ^ 14 := hlb
      _ ≤ 2 ^ 13 * (c * 2 ^ i * (t + 1) ^ i) + 2 ^ 14 * (t + 1) ^ i :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hub) (Nat.le_mul_of_pos_right _ h1)
      _ = (2 ^ 13 * c * 2 ^ i + 2 ^ 14) * (t + 1) ^ i := by ring
  omega

/-- **Bipartite perfect matching is outside the entire monotone NC hierarchy `mNC = ⋃ i, mNCⁱ`**
[RazWigderson1992]. -/
theorem notMem_MonotoneNCAll : BipartitePerfectMatching ∉ MonotoneNCAll := by
  simp only [MonotoneNCAll, Set.mem_iUnion, not_exists]
  exact notMem_MonotoneNC

end BipartitePerfectMatching

/-- **Unconditional separation `P ⊄ mNC`** [RazWigderson1992]: there exists a language in `P`
(under the plain bit encoding `encBits`) whose slices are all monotone, yet which lies outside the
entire non-uniform monotone polylogarithmic-depth hierarchy `mNC = ⋃ i, mNCⁱ`, with `Ω(√N)`
monotone circuit depth and `2 ^ Ω(√N)` monotone formula leaf size on every square length `N = n^2`.
-/
theorem exists_monotone_mem_P_notMem_MonotoneNCAll :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ (∀ m, Monotone (L.slice m)) ∧
      L ∉ MonotoneNCAll :=
  ⟨BipartitePerfectMatching, BipartitePerfectMatching.mem_P,
    BipartitePerfectMatching.monotone_slice, BipartitePerfectMatching.notMem_MonotoneNCAll⟩

end Cslib.Complexity
