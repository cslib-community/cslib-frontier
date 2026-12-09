/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import CslibFrontier.Foundations.Order.Mirsky
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chordal Graphs (Dirac, Fulkerson–Gross, Gavril) and Perfect Graphs (Lovász, Gasparian)

Strictly zero-`Real`, zero-`Complex`, and zero-`noncomputable` (`0` `noncomputable` public
declarations; `assert_not_exists Real`, `assert_not_exists Complex`) formalization of structural
chordal and perfect graph theory atop `SimpleGraph`:

1. **Dirac (1961), Fulkerson–Gross (1965), tree Helly, and Gavril (1974):**
   * Reuses `SimpleGraph.IsVertexSeparator` (`Separator.lean`) to prove G. A. Dirac's (1961)
     minimal-vertex-separator clique characterization (`dirac_isChordalGraph_iff_minSep_isClique`)
     and two-simplicial-vertices theorems (`dirac_two_nonadj_simplicial_in`,
     `dirac_two_simplicial_vertices`).
   * Proves D. R. Fulkerson and O. A. Gross's (1965) three-way perfect elimination ordering
     characterization (`dirac_fulkerson_gross_chordal_iff`).
   * Proves the Helly property for subtrees of a tree (`helly_subtrees_of_isTree`) and F. Gavril's
     (1974) subtree-intersection characterization of chordal graphs
     (`gavril_chordal_iff_subtree_intersection`).
2. **Berge perfection, Lovász's Replication Lemma, and Gasparian's pure-`ℚ` Perfect Graph Theorem:**
   * Defines computable `inducedCliqueNum`, `inducedIndepNum`, `inducedChromNum`, and
     `IsBergePerfect` (with computable `Decidable` instance and a bridge
     `inducedGraphInvariants_univ_eq_mathlib` to Mathlib's noncomputable `SimpleGraph.cliqueNum`,
     `SimpleGraph.indepNum`, and `SimpleGraph.chromaticNumber`).
   * Proves L. Lovász's (1972) Replication Lemma (`lovasz_replication_isBergePerfect`),
     product-inequality characterization `|S| ≤ ω(G[S]) α(G[S])`
     (`lovasz_isBergePerfect_iff_card_le`, following G. S. Gasparian's 1996 invertible
     `(α ω + 1) × (α ω + 1)` `J - I` incidence proof over `ℚ`), and Perfect Graph Theorem
     `IsBergePerfect G ↔ IsBergePerfect Gᶜ` (`lovasz_perfect_graph_theorem`).
3. **Classical perfect classes, Földes–Hammer split graphs, interval graphs, and odd holes:**
   * Proves perfection of chordal/co-chordal, bipartite/co-bipartite, and comparability /
     co-comparability graphs (L. Mirsky 1971 / R. P. Dilworth 1950).
   * Proves S. Földes and P. L. Hammer's (1977) three-way `{2 K_2, C_4, C_5}`-free split-graph
     characterization (`foldes_hammer_split_graph_iff`).
   * Proves that integer interval graphs are chordal, perfect, co-comparability, and
     asteroidal-triple-free, separated from trees by `subdividedClawGraph`
     (C. G. Lekkerkerker and J. C. Boland 1962;
     `intervalGraph_chordal_perfect_atFree_and_separation`).
   * Reuses Mathlib's `SimpleGraph.cycleGraph` to prove exact clique, independence, and chromatic
     numbers and imperfection of all odd holes `C_{2k+1}` and odd antiholes `C_{2k+1}ᶜ` (`k ≥ 2`),
     contrasted with `C_4` (`oddHole_and_oddAntihole_imperfect`).

## Main definitions

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsInducedHole`, `IsChordalGraph`,
  `IsSimplicialIn`, `IsSimplicialVertex`, `IsPerfectElimOrder`, `IsMinVertexSeparator`,
  `IsSubtreeFinset`, `HasSubtreeIntersectionRep`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedCliqueNum`, `inducedIndepNum`,
  `inducedChromNum`, `IsBergePerfect`, `replicateVertexGraph`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsComparabilityGraph`, `IsSplitGraph`,
  `IsTwoK2Free`, `IsIntervalGraph`, `IsAsteroidalTriple`, `subdividedClawGraph`

## Main results

* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_isChordalGraph_iff_minSep_isClique`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_nonadj_simplicial_in`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_two_simplicial_vertices`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.dirac_fulkerson_gross_chordal_iff`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.helly_subtrees_of_isTree`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.gavril_chordal_iff_subtree_intersection`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedGraphInvariants_basic`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.inducedGraphInvariants_univ_eq_mathlib`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_replication_isBergePerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_isBergePerfect_iff_card_le`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_perfect_graph_theorem`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.chordal_and_cochordal_isBergePerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.bipartite_and_cobipartite_isBergePerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.comparability_and_cocomparability_isBergePerfect`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.foldes_hammer_split_graph_iff`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.intervalGraph_chordal_perfect_atFree_and_separation`
* `Cslib.Combinatorics.ChordalAndPerfectGraphs.oddHole_and_oddAntihole_imperfect`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.ChordalAndPerfectGraphs

universe u

/-! ### 1. G. A. Dirac (1961), Fulkerson–Gross (1965), & F. Gavril (1974) chordal graph theory -/

/-- A list `L` of length at least `4` without duplicates forming an induced cycle (hole) in `G`. -/
@[expose] def IsInducedHole {V : Type u} (G : SimpleGraph V) (L : List V) : Prop :=
  4 ≤ L.length ∧ L.Nodup ∧
    ∀ i j : Fin L.length, i ≠ j →
      (G.Adj L[i.val] L[j.val] ↔
        (i.val + 1) % L.length = j.val ∨ (j.val + 1) % L.length = i.val)

/-- A graph `G` is chordal if it contains no induced cycle of length at least `4`. -/
@[expose] def IsChordalGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ L : List V, ¬ IsInducedHole G L

/-- Computable decidability of `IsChordalGraph G` on finite graphs. -/
instance instDecidableIsChordalGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsChordalGraph G) :=
  decidable_of_iff
    (∀ m : Fin (Fintype.card V + 1), 4 ≤ m.val → ∀ f : Fin m.val → V,
      ¬ ((∀ a b : Fin m.val, f a = f b → a = b) ∧
        ∀ i j : Fin m.val, i ≠ j →
          (G.Adj (f i) (f j) ↔ (i.val + 1) % m.val = j.val ∨ (j.val + 1) % m.val = i.val)))
    ⟨fun h L hL => by
      have hlen_le : L.length ≤ Fintype.card V := by
        have hcard := Finset.card_le_univ L.toFinset
        rwa [List.toFinset_card_of_nodup hL.right.left] at hcard
      let m : Fin (Fintype.card V + 1) := ⟨L.length, Nat.lt_succ_of_le hlen_le⟩
      refine h m hL.left (fun i => L[i.val]) ⟨fun i j heq => ?_, hL.right.right⟩
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL.right.left).1 heq),
    fun hG m hm f hf => by
      apply hG (List.ofFn f)
      refine ⟨by simpa using hm, List.nodup_ofFn.2 hf.left, fun i j hij => ?_⟩
      have hi : i.val < m.val := by simpa using i.isLt
      have hj : j.val < m.val := by simpa using j.isLt
      have hne : (⟨i.val, hi⟩ : Fin m.val) ≠ ⟨j.val, hj⟩ := fun h =>
        hij (Fin.ext (congrArg (Fin.val (n := m.val)) h))
      have hlen : (List.ofFn f).length = m.val := List.length_ofFn
      simpa only [List.getElem_ofFn, hlen] using hf.right ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne⟩

/-- `v` is simplicial in the induced subgraph `G[S]`: `v ∈ S` and its `S`-neighbors form a
clique. -/
@[expose] def IsSimplicialIn {V : Type u} (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- `v` is a simplicial vertex of `G`: its neighborhood is a clique. -/
@[expose] def IsSimplicialVertex {V : Type u} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x y : V, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- A perfect elimination ordering `σ : Fin |V| ≃ V` of `G`: each `σ i` is simplicial among
later vertices `{σ j | i ≤ j}`. -/
@[expose] def IsPerfectElimOrder {V : Type u} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i j k : Fin (Fintype.card V), i < j → i < k → j ≠ k →
    G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k)

/-- Inclusion-minimal `u`–`v` vertex separator in `G`, built directly atop
`SimpleGraph.IsVertexSeparator`. -/
@[expose] def IsMinVertexSeparator {V : Type u} (G : SimpleGraph V) (u v : V)
    (K : Finset V) : Prop :=
  G.IsVertexSeparator u v K ∧ ∀ K' : Finset V, K' ⊂ K → ¬ G.IsVertexSeparator u v K'

/-! #### Dirac's minimal-separator clique characterization -/

private theorem mem_reachAvoiding_singleton_iff {V : Type u} {G : SimpleGraph V} {u w : V}
    {K : Finset V} :
    w ∈ G.reachAvoiding {u} (K : Set V) ↔ ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∉ K := by
  by_cases hu : u ∈ K
  · constructor
    · intro hw
      have hsep : G.IsSeparator {u} {w} (K : Set V) :=
        SimpleGraph.isSeparator_of_subset_left (Set.singleton_subset_iff.2 hu)
      exact ((SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1 hsep) w rfl hw).elim
    · rintro ⟨p, hp⟩
      exact (hp u p.start_mem_support hu).elim
  · by_cases hw : w ∈ K
    · exact ⟨fun h => (SimpleGraph.notMem_of_mem_reachAvoiding h hw).elim,
        fun ⟨p, hp⟩ => (hp w p.end_mem_support hw).elim⟩
    · have h1 := SimpleGraph.isVertexSeparator_iff_isSeparator (G := G) (u := u) (v := w) (T := K)
      have h2 := SimpleGraph.isVertexSeparator_iff_forall_walk (G := G) (u := u) (v := w) (T := K)
      have h3 := SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding
        (G := G) (A := {u}) (B := {w}) (Y := (K : Set V))
      simp only [hu, hw, not_false_eq_true, true_and, Set.mem_singleton_iff, forall_eq] at h1 h2 h3
      rw [← not_iff_not, ← h3, ← h1, h2]
      push Not
      rfl

private theorem exists_adj_reachAvoiding_of_minSep {V : Type u} {G : SimpleGraph V} {u v x : V}
    {K : Finset V} (hmin : IsMinVertexSeparator G u v K) (hx : x ∈ K) :
    ∃ a : V, a ∈ G.reachAvoiding {u} (K : Set V) ∧ G.Adj a x := by
  classical
  have hsub : K.erase x ⊂ K := Finset.erase_ssubset hx
  have hnotsep : ¬ G.IsVertexSeparator u v (K.erase x) := hmin.right (K.erase x) hsub
  have huK : u ∉ K := hmin.left.left
  have hvK : v ∉ K := hmin.left.right.left
  have hex : ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ K.erase x := by
    by_contra hall
    push Not at hall
    apply hnotsep
    rw [SimpleGraph.isVertexSeparator_iff_forall_walk]
    exact ⟨fun h => huK (Finset.mem_of_mem_erase h), fun h => hvK (Finset.mem_of_mem_erase h),
      hall⟩
  obtain ⟨p, hp⟩ := hex
  have hx_mem : x ∈ p.support := by
    obtain ⟨w, hwp, hwK⟩ :=
      (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hmin.left).right.right p
    by_cases hwx : w = x
    · exact hwx ▸ hwp
    · exact absurd (Finset.mem_erase.2 ⟨hwx, hwK⟩) (hp w hwp)
  let q : G.Walk u x := p.takeUntil x hx_mem
  have hq_sub : ∀ w ∈ q.support, w ∈ p.support := fun w hw =>
    p.support_takeUntil_subset_support hx_mem hw
  have hq_not_last : ∀ w ∈ q.support.dropLast, w ≠ x := by
    intro w hw hwx
    have hcnt := p.count_support_takeUntil_eq_one hx_mem
    have hsplit : q.support = q.support.dropLast ++ [x] := by
      have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      have hlast : q.support.getLast hne = x := SimpleGraph.Walk.getLast_support q
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
    rw [hsplit, List.count_append, List.count_singleton_self] at hcnt
    have hpos : 0 < List.count x q.support.dropLast := List.count_pos_iff.2 (hwx ▸ hw)
    omega
  have hux : u ≠ x := fun h => huK (h ▸ hx)
  generalize hqr : q.reverse = qr
  cases qr with
  | nil => exact absurd rfl hux
  | @cons _ a _ hxa r' =>
    refine ⟨a, mem_reachAvoiding_singleton_iff.2 ⟨r'.reverse, fun z hz => ?_⟩, hxa.symm⟩
    have hq_eq : q = r'.reverse.concat hxa.symm := by
      have h1 := congrArg SimpleGraph.Walk.reverse hqr
      simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at h1
      exact h1
    have hz_drop : z ∈ q.support.dropLast := by
      rw [hq_eq, SimpleGraph.Walk.support_concat,
        List.dropLast_append_of_ne_nil (by simp : [x] ≠ [])]
      simpa [SimpleGraph.Walk.support_reverse] using hz
    have hzx : z ≠ x := hq_not_last z hz_drop
    have hzp : z ∈ p.support := hq_sub z (List.dropLast_subset _ hz_drop)
    intro hzK
    exact hp z hzp (Finset.mem_erase.2 ⟨hzx, hzK⟩)

private theorem isVertexSeparator_symm {V : Type u} {G : SimpleGraph V} {u v : V}
    {K : Finset V} (h : G.IsVertexSeparator u v K) : G.IsVertexSeparator v u K := by
  rw [SimpleGraph.isVertexSeparator_iff_forall_walk] at h ⊢
  refine ⟨h.right.left, h.left, fun p => ?_⟩
  obtain ⟨z, hz, hzK⟩ := h.right.right p.reverse
  exact ⟨z, by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz, hzK⟩

private theorem reachAvoiding_disjoint_of_isVertexSeparator {V : Type u} {G : SimpleGraph V}
    {u v w : V} {K : Finset V} (hsep : G.IsVertexSeparator u v K)
    (hw₁ : w ∈ G.reachAvoiding {u} (K : Set V)) : w ∉ G.reachAvoiding {v} (K : Set V) := by
  intro hw₂
  obtain ⟨p₁, hp₁⟩ := mem_reachAvoiding_singleton_iff.1 hw₁
  obtain ⟨p₂, hp₂⟩ := mem_reachAvoiding_singleton_iff.1 hw₂
  obtain ⟨z, hz, hzK⟩ :=
    (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hsep).right.right (p₁.append p₂.reverse)
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h1 | h2
  · exact hp₁ z h1 hzK
  · exact hp₂ z (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h2) hzK

private theorem exists_isMinVertexSeparator_of_not_adj {V : Type u} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnotadj : ¬ G.Adj u v) :
    ∃ K : Finset V, IsMinVertexSeparator G u v K := by
  classical
  cases nonempty_fintype V
  have hex : ∃ m : ℕ, ∃ K : Finset V, K.card = m ∧ G.IsVertexSeparator u v K := by
    let K₀ : Finset V := (Finset.univ.erase u).erase v
    refine ⟨K₀.card, K₀, rfl, SimpleGraph.isVertexSeparator_iff_forall_walk.2
      ⟨by simp [K₀], by simp [K₀], fun p => ?_⟩⟩
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw p' =>
      cases p' with
      | nil => exact absurd huw hnotadj
      | cons _ _ =>
        by_cases hwv : w = v
        · exact absurd (hwv ▸ huw) hnotadj
        · exact ⟨w, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
            Finset.mem_erase.2 ⟨hwv, Finset.mem_erase.2 ⟨huw.ne', Finset.mem_univ _⟩⟩⟩
  obtain ⟨K, hKcard, hKsep⟩ := Nat.find_spec hex
  exact ⟨K, hKsep, fun K' hsub hsep' =>
    Nat.find_min hex (hKcard ▸ Finset.card_lt_card hsub) ⟨K', rfl, hsep'⟩⟩

private theorem isInducedHole_of_lt {V : Type u} {G : SimpleGraph V} {L : List V}
    (hlen : 4 ≤ L.length) (hnd : L.Nodup)
    (hlt : ∀ i j : Fin L.length, i.val < j.val →
      (G.Adj (L[i.val]'i.isLt) (L[j.val]'j.isLt) ↔
        i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val + 1 = L.length))) :
    IsInducedHole G L := by
  have hmod_iff : ∀ i j : Fin L.length, i.val < j.val →
      ((i.val + 1) % L.length = j.val ∨ (j.val + 1) % L.length = i.val ↔
        i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val + 1 = L.length)) := by
    intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have h1 : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hj : j.val + 1 = L.length
    · rw [h1, hj, Nat.mod_self]
      exact ⟨fun h => h.imp id fun h0 => ⟨h0.symm, rfl⟩,
        fun h => h.imp id fun h0 => h0.left.symm⟩
    · rw [h1, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fun h => h.imp id fun h0 => by omega,
        fun h => h.imp id fun h0 => (hj h0.right).elim⟩
  refine ⟨hlen, hnd, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hgt_ij
  · exact (hlt i j hlt_ij).trans (hmod_iff i j hlt_ij).symm
  · exact (G.adj_comm _ _).trans <| (hlt j i hgt_ij).trans <|
      (hmod_iff j i hgt_ij).symm.trans or_comm

private theorem hole_getElem_ne {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) {i j : Fin L.length} (hij : i ≠ j) :
    L[i.val]'i.isLt ≠ L[j.val]'j.isLt :=
  fun heq => hij (Fin.ext ((List.Nodup.getElem_inj_iff hL.right.left).1 heq))

private theorem hole_adj_next {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) (i : Fin L.length) :
    G.Adj (L[i.val]'i.isLt)
      (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by have := hL.left; omega))) := by
  have hlen := hL.left
  have hi_lt := i.isLt
  let j : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro heq
    have hv : i.val = (i.val + 1) % L.length := congrArg Fin.val heq
    by_cases htop : i.val + 1 = L.length
    · rw [htop, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact (hL.right.right i j hij).2 (Or.inl rfl)

private theorem hole_adj_succ {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) (i j : Fin L.length) (hij : i.val + 1 = j.val) :
    G.Adj (L[i.val]'i.isLt) (L[j.val]'j.isLt) := by
  have hmod : (i.val + 1) % L.length = j.val := by rw [hij, Nat.mod_eq_of_lt j.isLt]
  simpa only [hmod] using hole_adj_next hL i

private theorem hole_not_adj_of_lt {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) {i j : Fin L.length} (hgap : i.val + 1 < j.val)
    (hwrap : ¬ (i.val = 0 ∧ j.val + 1 = L.length)) :
    ¬ G.Adj (L[i.val]'i.isLt) (L[j.val]'j.isLt) := by
  intro hadj
  have hj_lt := j.isLt
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  rcases (hL.right.right i j hij).1 hadj with h1 | h2
  · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  · by_cases htop : j.val + 1 = L.length
    · rw [htop, Nat.mod_self] at h2; exact hwrap ⟨h2.symm, htop⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega

private theorem hole_prev_next_spec {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) (i₀ : Fin L.length) :
    ∃ iprev inext : Fin L.length,
      i₀ ≠ iprev ∧ i₀ ≠ inext ∧ iprev ≠ inext ∧
      G.Adj (L[i₀.val]'i₀.isLt) (L[iprev.val]'iprev.isLt) ∧
      G.Adj (L[i₀.val]'i₀.isLt) (L[inext.val]'inext.isLt) ∧
      ¬ G.Adj (L[iprev.val]'iprev.isLt) (L[inext.val]'inext.isLt) := by
  have hk4 := hL.left
  have hi0_lt := i₀.isLt
  let iprev : Fin L.length := ⟨(i₀.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
  let inext : Fin L.length := ⟨(i₀.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  have hprev_val : iprev.val = if i₀.val = 0 then L.length - 1 else i₀.val - 1 := by
    change (i₀.val + L.length - 1) % L.length = _
    split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show i₀.val + L.length - 1 = L.length + (i₀.val - 1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  have hnext_val : inext.val = if i₀.val + 1 = L.length then 0 else i₀.val + 1 := by
    change (i₀.val + 1) % L.length = _
    split_ifs with htop
    · rw [htop, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hprev_eq : (iprev.val + 1) % L.length = i₀.val := by
    rw [hprev_val]
    split_ifs with h0
    · rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self, h0]
    · rw [show i₀.val - 1 + 1 = i₀.val by omega, Nat.mod_eq_of_lt hi0_lt]
  have hadj_prev : G.Adj (L[i₀.val]'i₀.isLt) (L[iprev.val]'iprev.isLt) := by
    have h := (hole_adj_next hL iprev).symm
    have hget : L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i₀.val]'i₀.isLt := by
      simp only [hprev_eq]
    rwa [hget] at h
  have hadj_next : G.Adj (L[i₀.val]'i₀.isLt) (L[inext.val]'inext.isLt) := hole_adj_next hL i₀
  have hi0_ne_prev : i₀ ≠ iprev := fun h => G.loopless.irrefl _ (h ▸ hadj_prev)
  have hi0_ne_next : i₀ ≠ inext := fun h => G.loopless.irrefl _ (h ▸ hadj_next)
  have hprev_ne_next : iprev ≠ inext := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [hprev_val, hnext_val] at hval
    clear hadj_prev hadj_next hi0_ne_prev hi0_ne_next hprev_eq hprev_val hnext_val
    split_ifs at hval <;> omega
  have hnot_pn : ¬ G.Adj (L[iprev.val]'iprev.isLt) (L[inext.val]'inext.isLt) := by
    intro hadj_pn
    rcases (hL.right.right iprev inext hprev_ne_next).1 hadj_pn with h1 | h2
    · exact hi0_ne_next (Fin.ext (hprev_eq.symm.trans h1))
    · rw [hprev_val, hnext_val] at h2
      clear hadj_prev hadj_next hi0_ne_prev hi0_ne_next hprev_ne_next hprev_eq hprev_val hnext_val
        hadj_pn hL
      split_ifs at h2 with h0 htop
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      · by_cases hlt2 : i₀.val + 1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · rw [show i₀.val + 1 + 1 = L.length by omega, Nat.mod_self] at h2; omega
  exact ⟨iprev, inext, hi0_ne_prev, hi0_ne_next, hprev_ne_next, hadj_prev, hadj_next, hnot_pn⟩

/-- Construct an induced hole from two internal walks between non-adjacent `x, y` passing through
disjoint sets `C₁, C₂` with no edges between them. -/
private theorem exists_hole_of_two_internal_walks {V : Type u} {G : SimpleGraph V} {x y : V}
    {K : Finset V} {C₁ C₂ : Set V}
    (hxy : x ≠ y) (hnotadj : ¬ G.Adj x y)
    (hxK : x ∈ K) (hyK : y ∈ K)
    (hC₁K : ∀ w ∈ C₁, w ∉ K) (hC₂K : ∀ w ∈ C₂, w ∉ K)
    (hdisj : ∀ w, w ∈ C₁ → w ∉ C₂)
    (hnoedge : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b)
    (hex₁ : ∃ a b : V, G.Adj x a ∧ G.Adj b y ∧ ∃ q : G.Walk a b, ∀ w ∈ q.support, w ∈ C₁)
    (hex₂ : ∃ a b : V, G.Adj y a ∧ G.Adj b x ∧ ∃ q : G.Walk a b, ∀ w ∈ q.support, w ∈ C₂) :
    ∃ L : List V, IsInducedHole G L := by
  classical
  have hmin_walk : ∀ (u v : V) (C : Set V),
      (∃ a b : V, G.Adj u a ∧ G.Adj b v ∧ ∃ q : G.Walk a b, ∀ w ∈ q.support, w ∈ C) →
      ∃ (a b : V) (ha : G.Adj u a) (hb : G.Adj b v) (q : G.Walk a b),
        (∀ w ∈ q.support, w ∈ C) ∧
        q.support.Nodup ∧
        (∀ i : Fin q.support.length, 0 < i.val → ¬ G.Adj u (q.support[i.val]'i.isLt)) ∧
        (∀ i : Fin q.support.length, i.val + 1 < q.support.length →
          ¬ G.Adj (q.support[i.val]'i.isLt) v) ∧
        (∀ i j : Fin q.support.length, i.val + 1 < j.val →
          ¬ G.Adj (q.support[i.val]'i.isLt) (q.support[j.val]'j.isLt)) := by
    intro u v C hex
    let P (len : ℕ) : Prop :=
      ∃ a b : V, G.Adj u a ∧ G.Adj b v ∧
        ∃ q : G.Walk a b, q.IsPath ∧ q.length = len ∧ ∀ w ∈ q.support, w ∈ C
    have hP : ∃ len, P len := by
      obtain ⟨a, b, ha, hb, q, hq⟩ := hex
      exact ⟨q.bypass.length, a, b, ha, hb, q.bypass, q.bypass_isPath, rfl, fun w hw =>
        hq w (q.support_bypass_subset_support hw)⟩
    let len₀ := Nat.find hP
    obtain ⟨a, b, ha, hb, q, hqpath, hqlen, hqC⟩ := Nat.find_spec hP
    have hmin : ∀ a' b' : V, G.Adj u a' → G.Adj b' v →
        ∀ q' : G.Walk a' b', (∀ w ∈ q'.support, w ∈ C) → len₀ ≤ q'.length :=
      fun a' b' ha' hb' q' hq' =>
      (Nat.find_min' hP ⟨a', b', ha', hb', q'.bypass, q'.bypass_isPath, rfl, fun w hw =>
        hq' w (q'.support_bypass_subset_support hw)⟩).trans q'.length_bypass_le_length
    have hnodup : q.support.Nodup := hqpath.support_nodup
    have hsupp_len : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
    refine ⟨a, b, ha, hb, q, hqC, hnodup, ?_, ?_, ?_⟩
    · intro i hi hadj
      have hmem : q.support[i.val]'i.isLt ∈ q.support := List.getElem_mem i.isLt
      have hge := hmin _ b hadj hb (q.dropUntil _ hmem) fun w hw =>
        hqC w (q.support_dropUntil_subset_support hmem hw)
      have hdrop : (q.dropUntil (q.support[i.val]'i.isLt) hmem).length = q.length - i.val := by
        rw [SimpleGraph.Walk.length_dropUntil, hnodup.idxOf_getElem]
      have := i.isLt
      omega
    · intro i hi hadj
      have hmem : q.support[i.val]'i.isLt ∈ q.support := List.getElem_mem i.isLt
      have hge := hmin a _ ha hadj (q.takeUntil _ hmem) fun w hw =>
        hqC w (q.support_takeUntil_subset_support hmem hw)
      have htake : (q.takeUntil (q.support[i.val]'i.isLt) hmem).length = i.val := by
        rw [SimpleGraph.Walk.length_takeUntil, hnodup.idxOf_getElem]
      omega
    · intro i j hij hadj
      have hmem_i : q.support[i.val]'i.isLt ∈ q.support := List.getElem_mem i.isLt
      have hmem_j : q.support[j.val]'j.isLt ∈ q.support := List.getElem_mem j.isLt
      let q₁ := q.takeUntil (q.support[i.val]'i.isLt) hmem_i
      let q₂ := q.dropUntil (q.support[j.val]'j.isLt) hmem_j
      let q' : G.Walk a b := q₁.append (SimpleGraph.Walk.cons hadj q₂)
      have hq'C : ∀ w ∈ q'.support, w ∈ C := by
        intro w hw
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with h1 | h2
        · exact hqC w (q.support_takeUntil_subset_support hmem_i h1)
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact hqC _ hmem_i
          · exact hqC w (q.support_dropUntil_subset_support hmem_j h2')
      have hge := hmin a b ha hb q' hq'C
      have hq₁_len : q₁.length = i.val := by
        rw [SimpleGraph.Walk.length_takeUntil, hnodup.idxOf_getElem]
      have hq₂_len : q₂.length = q.length - j.val := by
        rw [SimpleGraph.Walk.length_dropUntil, hnodup.idxOf_getElem]
      have hq'_len : q'.length = q₁.length + (q₂.length + 1) := by
        simp only [q', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      have hj_lt := j.isLt
      omega
  obtain ⟨a₁, b₁, ha₁, hb₁, q₁, hq₁C, hq₁nd, hq₁u, hq₁v, hq₁ch⟩ := hmin_walk x y C₁ hex₁
  obtain ⟨a₂, b₂, ha₂, hb₂, q₂, hq₂C, hq₂nd, hq₂u, hq₂v, hq₂ch⟩ := hmin_walk y x C₂ hex₂
  let L₁ : List V := x :: q₁.support
  let L₂ : List V := y :: q₂.support
  let L : List V := L₁ ++ L₂
  have hq₁_supp : q₁.support.length = q₁.length + 1 := SimpleGraph.Walk.length_support q₁
  have hq₂_supp : q₂.support.length = q₂.length + 1 := SimpleGraph.Walk.length_support q₂
  have hLlen : L.length = L₁.length + L₂.length := List.length_append
  have hq₁_len : L₁.length = q₁.support.length + 1 := rfl
  have hq₂_len : L₂.length = q₂.support.length + 1 := rfl
  have hL_zero : L[0]'(by omega) = x := rfl
  have hL_part1 : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k < L₁.length),
      L[k]'(by omega) = q₁.support[k - 1]'(by omega) := by
    intro k hk0 hk1
    rw [show L[k]'(by omega) = L₁[k]'hk1 from List.getElem_append_left hk1]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0) with ⟨r, rfl⟩
    rfl
  have hL_mid : L[L₁.length]'(by omega) = y := by
    have h := List.getElem_append_right (as := L₁) (bs := L₂) (i := L₁.length)
      (h₁ := le_rfl) (h₂ := by rw [List.length_append]; omega)
    simpa only [L, Nat.sub_self, L₂, List.getElem_cons_zero] using h
  have hL_part2 : ∀ (k : ℕ) (hk1 : L₁.length < k) (hk2 : k < L.length),
      L[k]'hk2 = q₂.support[k - L₁.length - 1]'(by omega) := by
    intro k hk1 hk2
    have h := List.getElem_append_right (as := L₁) (bs := L₂) (i := k)
      (h₁ := Nat.le_of_lt hk1) (h₂ := hk2)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - L₁.length ≠ 0) with ⟨r, hr⟩
    simpa only [L, hr, L₂, List.getElem_cons_succ, Nat.succ_sub_one] using h
  have hnodup_L : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.2 ⟨fun h => hC₁K x (hq₁C x h) hxK, hq₁nd⟩,
      List.nodup_cons.2 ⟨fun h => hC₂K y (hq₂C y h) hyK, hq₂nd⟩, ?_⟩
    intro u hu₁ v hv₂ huv
    subst huv
    simp only [L₁, L₂, List.mem_cons] at hu₁ hv₂
    rcases hu₁ with rfl | hu₁ <;> rcases hv₂ with rfl | hv₂
    · exact hxy rfl
    · exact hC₂K _ (hq₂C _ hv₂) hxK
    · exact hC₁K _ (hq₁C _ hu₁) hyK
    · exact hdisj _ (hq₁C _ hu₁) (hq₂C _ hv₂)
  have hwalk_adj : ∀ {a b : V} (q : G.Walk a b) (k : ℕ) (hk : k + 1 < q.support.length),
      G.Adj (q.support[k]'(Nat.lt_of_succ_lt hk)) (q.support[k + 1]'hk) := by
    intro a b q k hk
    rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
    have hsupp := SimpleGraph.Walk.length_support q
    exact SimpleGraph.Walk.adj_getVert_succ q (by omega)
  have hwalk_end : ∀ {a b : V} (q : G.Walk a b),
      q.support[q.support.length - 1]'(by simp) = b := by
    intro a b q
    rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.length_support,
      Nat.add_sub_cancel, SimpleGraph.Walk.getVert_length]
  refine ⟨L, isInducedHole_of_lt (by omega) hnodup_L fun i j hij => ?_⟩
  clear hmin_walk hC₁K hC₂K hdisj hnodup_L hxy hxK hyK hex₁ hex₂ hq₁nd hq₂nd
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  constructor
  · intro hadj
    by_contra hnot
    push Not at hnot
    have hij_gap : i.val + 1 < j.val := by omega
    have hwrap : ¬ (i.val = 0 ∧ j.val + 1 = L.length) := fun ⟨h1, h2⟩ => hnot.right h1 h2
    by_cases hi0 : i.val = 0
    · have hLi : L[i.val]'hi_lt = x := by simp only [hi0]; exact hL_zero
      rw [hLi] at hadj
      by_cases hj1 : j.val < L₁.length
      · rw [hL_part1 j.val (by omega) hj1] at hadj
        exact hq₁u ⟨j.val - 1, by omega⟩ (by dsimp; omega) hadj
      · by_cases hjy : j.val = L₁.length
        · have hLj : L[j.val]'hj_lt = y := by simp only [hjy]; exact hL_mid
          rw [hLj] at hadj; exact hnotadj hadj
        · rw [hL_part2 j.val (by omega) hj_lt] at hadj
          exact hq₂v ⟨j.val - L₁.length - 1, by omega⟩ (by dsimp; omega) hadj.symm
    · by_cases hi1 : i.val < L₁.length
      · rw [hL_part1 i.val (by omega) hi1] at hadj
        by_cases hj1 : j.val < L₁.length
        · rw [hL_part1 j.val (by omega) hj1] at hadj
          exact hq₁ch ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hadj
        · by_cases hjy : j.val = L₁.length
          · have hLj : L[j.val]'hj_lt = y := by simp only [hjy]; exact hL_mid
            rw [hLj] at hadj
            exact hq₁v ⟨i.val - 1, by omega⟩ (by dsimp; omega) hadj
          · rw [hL_part2 j.val (by omega) hj_lt] at hadj
            exact hnoedge _ (hq₁C _ (List.getElem_mem _)) _ (hq₂C _ (List.getElem_mem _)) hadj
      · by_cases hiy : i.val = L₁.length
        · have hLi : L[i.val]'hi_lt = y := by simp only [hiy]; exact hL_mid
          rw [hLi, hL_part2 j.val (by omega) hj_lt] at hadj
          exact hq₂u ⟨j.val - L₁.length - 1, by omega⟩ (by dsimp; omega) hadj
        · rw [hL_part2 i.val (by omega) hi_lt, hL_part2 j.val (by omega) hj_lt] at hadj
          exact hq₂ch ⟨i.val - L₁.length - 1, by omega⟩ ⟨j.val - L₁.length - 1, by omega⟩
            (by dsimp; omega) hadj
  · rintro (hsucc | ⟨hi0, hjlast⟩)
    · by_cases hi0 : i.val = 0
      · have hLi : L[i.val]'hi_lt = x := by simp only [hi0]; exact hL_zero
        have hLj : L[j.val]'hj_lt = q₁.support[0]'(by omega) := by
          have hj1 : j.val = 1 := by omega
          simp only [hj1]; exact hL_part1 1 (by omega) (by omega)
        rw [hLi, hLj]; simpa only [SimpleGraph.Walk.support_getElem_eq_getVert,
          SimpleGraph.Walk.getVert_zero] using ha₁
      · by_cases hj1 : j.val < L₁.length
        · rw [hL_part1 i.val (by omega) (by omega), hL_part1 j.val (by omega) hj1]
          have heq : j.val - 1 = (i.val - 1) + 1 := by omega
          simpa only [heq] using hwalk_adj q₁ (i.val - 1) (by omega)
        · by_cases hjy : j.val = L₁.length
          · have hLj : L[j.val]'hj_lt = y := by simp only [hjy]; exact hL_mid
            rw [hL_part1 i.val (by omega) (by omega), hLj]
            have heq : i.val - 1 = q₁.support.length - 1 := by omega
            simpa only [heq, hwalk_end q₁] using hb₁
          · by_cases hiy : i.val = L₁.length
            · have hLi : L[i.val]'hi_lt = y := by simp only [hiy]; exact hL_mid
              rw [hLi, hL_part2 j.val (by omega) hj_lt]
              have heq : j.val - L₁.length - 1 = 0 := by omega
              simpa only [heq, SimpleGraph.Walk.support_getElem_eq_getVert,
                SimpleGraph.Walk.getVert_zero] using ha₂
            · rw [hL_part2 i.val (by omega) hi_lt, hL_part2 j.val (by omega) hj_lt]
              have heq : j.val - L₁.length - 1 = (i.val - L₁.length - 1) + 1 := by omega
              simpa only [heq] using hwalk_adj q₂ (i.val - L₁.length - 1) (by omega)
    · have hLi : L[i.val]'hi_lt = x := by simp only [hi0]; exact hL_zero
      rw [hLi, hL_part2 j.val (by omega) hj_lt]
      have heq : j.val - L₁.length - 1 = q₂.support.length - 1 := by omega
      simpa only [heq, hwalk_end q₂] using hb₂.symm

/-- Build a walk in `G` along consecutive indices `a ≤ b` of an induced hole `L`. -/
private def holeArcWalk {V : Type u} {G : SimpleGraph V} {L : List V} (hL : IsInducedHole G L) :
    ∀ (d : ℕ) (a b : Fin L.length), a.val + d = b.val →
      G.Walk (L[a.val]'a.isLt) (L[b.val]'b.isLt)
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact SimpleGraph.Walk.nil
  | d + 1, a, b, h =>
    have ha1_lt : a.val + 1 < L.length := by have := b.isLt; omega
    let a' : Fin L.length := ⟨a.val + 1, ha1_lt⟩
    SimpleGraph.Walk.cons (hole_adj_succ hL a a' rfl)
      (holeArcWalk hL d a' b (by dsimp only [a']; omega))

private theorem mem_support_holeArcWalk {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) :
    ∀ (d : ℕ) (a b : Fin L.length) (h : a.val + d = b.val) (w : V),
      w ∈ (holeArcWalk hL d a b h).support →
        ∃ c : Fin L.length, a.val ≤ c.val ∧ c.val ≤ b.val ∧ w = L[c.val]'c.isLt
  | 0, a, b, h, w, hw => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp only [holeArcWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨a, le_rfl, le_rfl, hw⟩
  | d + 1, a, b, h, w, hw => by
    simp only [holeArcWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨a, le_rfl, by omega, rfl⟩
    · obtain ⟨c, hc1, hc2, rfl⟩ :=
        mem_support_holeArcWalk hL d ⟨a.val + 1, by have := b.isLt; omega⟩ b (by dsimp; omega) w hw'
      exact ⟨c, by dsimp at hc1; omega, hc2, rfl⟩

/-- **G. A. Dirac's (1961) Minimal-Vertex-Separator Clique Theorem (`iff`).** A finite graph `G`
is chordal iff every inclusion-minimal `u`–`v` vertex separator of `G` is a clique. -/
theorem dirac_isChordalGraph_iff_minSep_isClique {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsChordalGraph G ↔
      ∀ u v : V, ∀ K : Finset V, IsMinVertexSeparator G u v K → G.IsClique (K : Set V) := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hG u v K hmin x hx y hy hxy
    by_contra hnotadj
    let C₁ := G.reachAvoiding {u} (K : Set V)
    let C₂ := G.reachAvoiding {v} (K : Set V)
    have hC₁K : ∀ w ∈ C₁, w ∉ K := fun _ hw => SimpleGraph.notMem_of_mem_reachAvoiding hw
    have hC₂K : ∀ w ∈ C₂, w ∉ K := fun _ hw => SimpleGraph.notMem_of_mem_reachAvoiding hw
    have hdisj : ∀ w, w ∈ C₁ → w ∉ C₂ := fun _ =>
      reachAvoiding_disjoint_of_isVertexSeparator hmin.left
    have hnoedge : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b := fun a ha b hb hadj =>
      hdisj b (SimpleGraph.mem_reachAvoiding_of_adj ha hadj (hC₂K b hb)) hb
    have hmin_symm : IsMinVertexSeparator G v u K :=
      ⟨isVertexSeparator_symm hmin.left,
        fun K' hsub hsep' => hmin.right K' hsub (isVertexSeparator_symm hsep')⟩
    obtain ⟨ax, haxC, hax⟩ := exists_adj_reachAvoiding_of_minSep hmin hx
    obtain ⟨ay, hayC, hay⟩ := exists_adj_reachAvoiding_of_minSep hmin hy
    obtain ⟨bx, hbxC, hbx⟩ := exists_adj_reachAvoiding_of_minSep hmin_symm hx
    obtain ⟨by_, hbyC, hby⟩ := exists_adj_reachAvoiding_of_minSep hmin_symm hy
    have hconn : ∀ {w a b : V}, a ∈ G.reachAvoiding {w} (K : Set V) →
        b ∈ G.reachAvoiding {w} (K : Set V) →
        ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ G.reachAvoiding {w} (K : Set V) := by
      intro w a b ha hb
      obtain ⟨p₁, hp₁⟩ := mem_reachAvoiding_singleton_iff.1 ha
      obtain ⟨p₂, hp₂⟩ := mem_reachAvoiding_singleton_iff.1 hb
      refine ⟨p₁.reverse.append p₂, fun z hz => mem_reachAvoiding_singleton_iff.2 ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h1 | h2
      · have hz1 : z ∈ p₁.support := by
          simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h1
        exact ⟨p₁.takeUntil z hz1,
          fun t ht => hp₁ t (p₁.support_takeUntil_subset_support hz1 ht)⟩
      · exact ⟨p₂.takeUntil z h2,
          fun t ht => hp₂ t (p₂.support_takeUntil_subset_support h2 ht)⟩
    obtain ⟨q₁, hq₁⟩ := hconn haxC hayC
    obtain ⟨q₂, hq₂⟩ := hconn hbyC hbxC
    obtain ⟨L, hL⟩ := exists_hole_of_two_internal_walks hxy hnotadj hx hy hC₁K hC₂K hdisj hnoedge
      ⟨ax, ay, hax.symm, hay, q₁, hq₁⟩ ⟨by_, bx, hby.symm, hbx, q₂, hq₂⟩
    exact hG L hL
  · intro hclique L hL
    have hk4 : 4 ≤ L.length := hL.left
    let i0 : Fin L.length := ⟨0, by omega⟩
    let i1 : Fin L.length := ⟨1, by omega⟩
    let i2 : Fin L.length := ⟨2, by omega⟩
    let ilast : Fin L.length := ⟨L.length - 1, by omega⟩
    have huv : L[i0.val]'i0.isLt ≠ L[i2.val]'i2.isLt := hole_getElem_ne hL <| by
      intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
    have hnotadj : ¬ G.Adj (L[i0.val]'i0.isLt) (L[i2.val]'i2.isLt) :=
      hole_not_adj_of_lt hL (by dsimp only [i0, i2]; omega) (by dsimp only [i0, i2]; omega)
    obtain ⟨K, hmin⟩ := exists_isMinVertexSeparator_of_not_adj huv hnotadj
    have hKsep := hmin.left
    have hKclique := hclique _ _ K hmin
    have hKwalk := (SimpleGraph.isVertexSeparator_iff_forall_walk.1 hKsep).right.right
    have h01 : G.Adj (L[i0.val]'i0.isLt) (L[i1.val]'i1.isLt) := hole_adj_succ hL i0 i1 rfl
    have h12 : G.Adj (L[i1.val]'i1.isLt) (L[i2.val]'i2.isLt) := hole_adj_succ hL i1 i2 rfl
    have hL1K : L[i1.val]'i1.isLt ∈ K := by
      obtain ⟨w, hw, hwK⟩ := hKwalk (SimpleGraph.Walk.cons h01
        (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd hwK hKsep.left
      · exact hwK
      · exact absurd hwK hKsep.right.left
    have h0last : G.Adj (L[i0.val]'i0.isLt) (L[ilast.val]'ilast.isLt) := by
      have hmod : (ilast.val + 1) % L.length = i0.val := by
        dsimp only [ilast, i0]
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      simpa only [hmod] using (hole_adj_next hL ilast).symm
    let p2 : G.Walk (L[i0.val]'i0.isLt) (L[i2.val]'i2.isLt) :=
      SimpleGraph.Walk.cons h0last
        (holeArcWalk hL (L.length - 3) i2 ilast (by dsimp only [i2, ilast]; omega)).reverse
    obtain ⟨w, hw, hwK⟩ := hKwalk p2
    simp only [p2, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact absurd hwK hKsep.left
    · have hw'' : w ∈ (holeArcWalk hL (L.length - 3) i2 ilast
          (by dsimp only [i2, ilast]; omega)).support := by
        simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hw'
      obtain ⟨c, hc1, _, rfl⟩ :=
        mem_support_holeArcWalk hL (L.length - 3) i2 ilast
          (by dsimp only [i2, ilast]; omega) w hw''
      have hc_ne2 : c ≠ i2 := fun heq => hKsep.right.left (heq ▸ hwK)
      have hc_ge3 : 3 ≤ c.val := by
        have : c.val ≠ 2 := fun h => hc_ne2 (Fin.ext h)
        dsimp only [i2] at hc1; omega
      have h1_ne : i1 ≠ c := fun e => by have := congrArg Fin.val e; dsimp only [i1] at this; omega
      have hadj1c : G.Adj (L[i1.val]'i1.isLt) (L[c.val]'c.isLt) :=
        hKclique hL1K hwK (hole_getElem_ne hL h1_ne)
      exact hole_not_adj_of_lt hL (by dsimp only [i1]; omega) (by dsimp only [i1]; omega) hadj1c

/-! #### Dirac's two-simplicial theorems and Fulkerson–Gross PEO equivalence -/

private theorem isChordalGraph_induce {V : Type u} {G : SimpleGraph V} (hG : IsChordalGraph G)
    (S : Set V) : IsChordalGraph (G.induce S) := by
  intro L hL
  apply hG (L.map Subtype.val)
  refine ⟨by simpa using hL.left, hL.right.left.map Subtype.val_injective, fun i j hij => ?_⟩
  have hlen : (L.map Subtype.val).length = L.length := List.length_map _
  have hi : i.val < L.length := hlen ▸ i.isLt
  have hj : j.val < L.length := hlen ▸ j.isLt
  have hne : (⟨i.val, hi⟩ : Fin L.length) ≠ ⟨j.val, hj⟩ := fun h =>
    hij (Fin.ext (congrArg (Fin.val (n := L.length)) h))
  have h := hL.right.right ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
  simpa only [List.getElem_map, hlen, SimpleGraph.induce_adj] using h

private theorem isClique_map_subtype_val {V : Type u} {G : SimpleGraph V} {S : Finset V}
    {K' : Finset (S : Set V)}
    (hK' : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a.val b.val) :
    K'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S ∧
      G.IsClique ((K'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  refine ⟨fun z hz => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hz
    exact u.property
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact hK' u hu w hw fun heq => hxy (congrArg Subtype.val heq)

/-- **Dirac's Induced Two-Non-Adjacent-Simplicial Lemma (1961).** In any chordal graph `G`, every
vertex subset `S` that is not a clique contains two distinct non-adjacent vertices simplicial in
`G[S]`. -/
theorem dirac_two_nonadj_simplicial_in {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsChordalGraph G) {S : Finset V} (hnotclique : ¬ G.IsClique (S : Set V)) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialIn G S x ∧ IsSimplicialIn G S y := by
  classical
  cases nonempty_fintype V
  have hmain : ∀ m : ℕ, ∀ S : Finset V, S.card ≤ m → ¬ G.IsClique (S : Set V) →
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialIn G S x ∧ IsSimplicialIn G S y := by
    intro m
    induction m with
    | zero =>
      intro S hcard hnc
      have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      exact absurd (by simp [hSe]) hnc
    | succ m ih =>
      intro S hcard hnc
      have hpair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hall
        push Not at hall
        exact hnc fun a ha b hb hab => hall a ha b hb hab
      obtain ⟨a, haS, b, hbS, hab, hnotadj⟩ := hpair
      let G' := G.induce (S : Set V)
      have hG' : IsChordalGraph G' := isChordalGraph_induce hG (S : Set V)
      let a' : (S : Set V) := ⟨a, haS⟩
      let b' : (S : Set V) := ⟨b, hbS⟩
      have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
      obtain ⟨K', hmin⟩ := exists_isMinVertexSeparator_of_not_adj (G := G') hab' hnotadj
      have hK'sep := hmin.left
      have hK'clique : G'.IsClique (K' : Set (S : Set V)) :=
        (dirac_isChordalGraph_iff_minSep_isClique G').1 hG' a' b' K' hmin
      let K : Finset V := K'.map ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨hK_sub, hK_clique⟩ := isClique_map_subtype_val (G := G)
        (fun u hu w hw huw => hK'clique hu hw huw)
      have hside : ∀ (u' v' : (S : Set V)), G'.IsVertexSeparator u' v' K' →
          ∃ x : V, x ∈ S ∧
            (∃ hxS : x ∈ S,
              (⟨x, hxS⟩ : (S : Set V)) ∈ G'.reachAvoiding {u'} (K' : Set (S : Set V))) ∧
            IsSimplicialIn G S x := by
        intro u' v' hsep_uv
        let A' : Finset (S : Set V) :=
          Finset.univ.filter (fun w => w ∈ G'.reachAvoiding {u'} (K' : Set (S : Set V)))
        let A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
        have huA' : u' ∈ A' := Finset.mem_filter.2 ⟨Finset.mem_univ _,
          SimpleGraph.mem_reachAvoiding_of_mem rfl hsep_uv.left⟩
        have hv_notA' : v' ∉ A' := fun hvA =>
          (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1
            (SimpleGraph.isVertexSeparator_iff_isSeparator.1 hsep_uv).right.right)
            v' rfl (Finset.mem_filter.1 hvA).right
        have hv_notAK : v'.val ∉ A ∪ K := by
          intro hmem
          rcases Finset.mem_union.1 hmem with hA | hK
          · obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hA
            exact hv_notA' (Subtype.ext hwv ▸ hw)
          · obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hK
            exact hsep_uv.right.left (Subtype.ext hwv ▸ hw)
        have hAK_sub : A ∪ K ⊆ S := by
          intro z hz
          rcases Finset.mem_union.1 hz with hA | hK
          · obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hA; exact w.property
          · exact hK_sub hK
        have hAK_lt : (A ∪ K).card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hAK_sub, fun heq =>
            hv_notAK (heq.symm ▸ v'.property)⟩)
        have hnbr_in : ∀ x ∈ A, ∀ z ∈ S, G.Adj x z → z ∈ A ∪ K := by
          intro x hxA z hzS hxz
          obtain ⟨x', hx'A, rfl⟩ := Finset.mem_map.1 hxA
          by_cases hzK : (⟨z, hzS⟩ : (S : Set V)) ∈ K'
          · exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨⟨z, hzS⟩, hzK, rfl⟩)
          · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨⟨z, hzS⟩, ?_, rfl⟩)
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              SimpleGraph.mem_reachAvoiding_of_adj (Finset.mem_filter.1 hx'A).right hxz hzK⟩
        have hwin : ∀ x ∈ A, IsSimplicialIn G (A ∪ K) x →
            ∃ y : V, y ∈ S ∧
              (∃ hyS : y ∈ S,
                (⟨y, hyS⟩ : (S : Set V)) ∈ G'.reachAvoiding {u'} (K' : Set (S : Set V))) ∧
              IsSimplicialIn G S y := by
          intro x hxA hsimp
          obtain ⟨x', hx'A, hxeq⟩ := Finset.mem_map.1 hxA
          have hxS : x ∈ S := hAK_sub (Finset.mem_union_left _ hxA)
          have hx_sub : (⟨x, hxS⟩ : (S : Set V)) = x' := Subtype.ext hxeq.symm
          exact ⟨x, hxS, ⟨hxS, hx_sub ▸ (Finset.mem_filter.1 hx'A).right⟩,
            hxS, fun z₁ hz₁ z₂ hz₂ h1 h2 hne =>
              hsimp.right z₁ (hnbr_in x hxA z₁ hz₁ h1) z₂ (hnbr_in x hxA z₂ hz₂ h2) h1 h2 hne⟩
        by_cases hAK_cl : G.IsClique ((A ∪ K : Finset V) : Set V)
        · exact hwin u'.val (Finset.mem_map.2 ⟨u', huA', rfl⟩)
            ⟨Finset.mem_union_left _ (Finset.mem_map.2 ⟨u', huA', rfl⟩),
              fun z₁ hz₁ z₂ hz₂ _ _ hne => hAK_cl hz₁ hz₂ hne⟩
        · obtain ⟨x₁, x₂, hxne, hxnadj, hs₁, hs₂⟩ := ih (A ∪ K) (by omega) hAK_cl
          by_cases hx₁A : x₁ ∈ A
          · exact hwin x₁ hx₁A hs₁
          · have hx₁K : x₁ ∈ K := (Finset.mem_union.1 hs₁.left).resolve_left hx₁A
            have hx₂A : x₂ ∈ A := by
              by_contra hx₂nA
              exact hxnadj (hK_clique hx₁K ((Finset.mem_union.1 hs₂.left).resolve_left hx₂nA) hxne)
            exact hwin x₂ hx₂A hs₂
      obtain ⟨x, hxS, ⟨_, hxR⟩, hxs⟩ := hside a' b' hK'sep
      obtain ⟨y, hyS, ⟨_, hyR⟩, hys⟩ := hside b' a' (isVertexSeparator_symm hK'sep)
      exact ⟨x, y, by rintro rfl; exact reachAvoiding_disjoint_of_isVertexSeparator hK'sep hxR hyR,
        fun hadj => reachAvoiding_disjoint_of_isVertexSeparator hK'sep
          (SimpleGraph.mem_reachAvoiding_of_adj (v := ⟨y, hyS⟩) hxR
            (show G'.Adj ⟨x, _⟩ ⟨y, hyS⟩ from hadj)
            (SimpleGraph.notMem_of_mem_reachAvoiding hyR)) hyR, hxs, hys⟩
  exact hmain S.card S le_rfl hnotclique

/-- **G. A. Dirac's (1961) Two-Simplicial-Vertices Theorem.** Every chordal graph on at least `2`
vertices has two distinct simplicial vertices, and if not complete (`G ≠ ⊤`), two non-adjacent
simplicial vertices. -/
theorem dirac_two_simplicial_vertices {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : IsChordalGraph G) (hcard : 2 ≤ Fintype.card V) :
    (∃ x y : V, x ≠ y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) ∧
      (G ≠ ⊤ →
        ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y) := by
  classical
  have hnoncomplete : G ≠ ⊤ →
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ IsSimplicialVertex G x ∧ IsSimplicialVertex G y := by
    intro hne
    have hnotcl : ¬ G.IsClique ((Finset.univ : Finset V) : Set V) := by
      intro hcl
      apply hne
      ext a b
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h => h.ne, fun h => hcl (Finset.mem_univ a) (Finset.mem_univ b) h⟩
    obtain ⟨x, y, hxy, hna, hx, hy⟩ := dirac_two_nonadj_simplicial_in hG hnotcl
    exact ⟨x, y, hxy, hna,
      fun a b h1 h2 hab => hx.right a (Finset.mem_univ a) b (Finset.mem_univ b) h1 h2 hab,
      fun a b h1 h2 hab => hy.right a (Finset.mem_univ a) b (Finset.mem_univ b) h1 h2 hab⟩
  refine ⟨?_, hnoncomplete⟩
  by_cases htop : G = ⊤
  · subst htop
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    exact ⟨x, y, hxy, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · obtain ⟨x, y, hxy, _, hx, hy⟩ := hnoncomplete htop
    exact ⟨x, y, hxy, hx, hy⟩

/-- **Dirac (1961) — Fulkerson–Gross (1965) 3-Way Chordal Equivalence (`iff`).** A finite graph is
chordal iff it admits a perfect elimination ordering iff every nonempty induced subgraph contains
a simplicial vertex. -/
theorem dirac_fulkerson_gross_chordal_iff {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (IsChordalGraph G ↔ ∃ σ : Fin (Fintype.card V) ≃ V, IsPerfectElimOrder G σ) ∧
      (IsChordalGraph G ↔ ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) := by
  classical
  have h1_to_3 : IsChordalGraph G → ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v := by
    intro hG S hSne
    by_cases hcl : G.IsClique (S : Set V)
    · obtain ⟨v, hv⟩ := hSne
      exact ⟨v, hv, hv, fun x hx y hy _ _ hxy => hcl hx hy hxy⟩
    · obtain ⟨x, _, _, _, hx, _⟩ := dirac_two_nonadj_simplicial_in hG hcl
      exact ⟨x, hx.left, hx⟩
  have h3_to_2 : (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, IsSimplicialIn G S v) →
      ∃ σ : Fin (Fintype.card V) ≃ V, IsPerfectElimOrder G σ := by
    intro hall
    have hbuild : ∀ (n : ℕ) (S : Finset V), S.card = n →
        ∃ f : Fin n ≃ {x // x ∈ S},
          ∀ i j k : Fin n, i < j → i < k → j ≠ k →
            G.Adj (f i).val (f j).val → G.Adj (f i).val (f k).val → G.Adj (f j).val (f k).val := by
      intro n
      induction n with
      | zero =>
        intro S hS
        have hSe : S = ∅ := Finset.card_eq_zero.1 hS
        refine ⟨⟨fun i => i.elim0, fun x => False.elim (by simpa [hSe] using x.property),
          fun i => i.elim0, fun x => False.elim (by simpa [hSe] using x.property)⟩,
          fun i => i.elim0⟩
      | succ n ih =>
        intro S hS
        obtain ⟨v, hvS, hvsimp⟩ := hall S (Finset.card_pos.1 (by omega))
        have herase : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hvS, hS]; omega
        obtain ⟨f', hf'⟩ := ih (S.erase v) herase
        let toF : Fin (n + 1) → {x // x ∈ S} := fun i =>
          Fin.cases ⟨v, hvS⟩ (fun j => ⟨(f' j).val, Finset.mem_of_mem_erase (f' j).property⟩) i
        have htoF_inj : Function.Injective toF := by
          intro i₁ i₂
          refine Fin.cases ?_ (fun j₁ => ?_) i₁ <;>
            refine Fin.cases ?_ (fun j₂ => ?_) i₂ <;> intro heq
          · rfl
          · exfalso
            have hv_eq : v = (f' j₂).val := by simpa [toF] using congrArg Subtype.val heq
            exact (Finset.mem_erase.1 (f' j₂).property).left hv_eq.symm
          · exfalso
            have hv_eq : (f' j₁).val = v := by simpa [toF] using congrArg Subtype.val heq
            exact (Finset.mem_erase.1 (f' j₁).property).left hv_eq
          · have hsub : f' j₁ = f' j₂ :=
              Subtype.ext (by simpa [toF] using congrArg Subtype.val heq)
            exact congrArg Fin.succ (f'.injective hsub)
        have hcard_eq : Fintype.card (Fin (n + 1)) = Fintype.card {x // x ∈ S} := by
          rw [Fintype.card_fin, Fintype.card_coe, hS]
        let f : Fin (n + 1) ≃ {x // x ∈ S} :=
          Equiv.ofBijective toF
            ((Fintype.bijective_iff_injective_and_card toF).2 ⟨htoF_inj, hcard_eq⟩)
        refine ⟨f, fun i j k => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i <;> intro hij hik hjk hadj1 hadj2
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hij)
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hik)
          have hne_val : (f j'.succ).val ≠ (f k'.succ).val := fun heq =>
            hjk (f.injective (Subtype.ext heq))
          exact hvsimp.right _ (f j'.succ).property _ (f k'.succ).property
            (by simpa [f, toF] using hadj1) (by simpa [f, toF] using hadj2) hne_val
        · have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hij
          have hk0 : k ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hik
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk0
          exact hf' i' j' k' (Fin.succ_lt_succ_iff.1 hij) (Fin.succ_lt_succ_iff.1 hik)
            (fun h => hjk (congrArg Fin.succ h))
            (by simpa [f, toF] using hadj1) (by simpa [f, toF] using hadj2)
    obtain ⟨f, hf⟩ := hbuild (Fintype.card V) Finset.univ Finset.card_univ
    let eUniv : {x : V // x ∈ (Finset.univ : Finset V)} ≃ V :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨f.trans eUniv, fun i j k hij hik hjk h1 h2 => hf i j k hij hik hjk h1 h2⟩
  have h2_to_1 : (∃ σ : Fin (Fintype.card V) ≃ V, IsPerfectElimOrder G σ) → IsChordalGraph G := by
    rintro ⟨σ, hσ⟩ L hL
    have hk4 : 4 ≤ L.length := hL.left
    have hne_univ : (Finset.univ : Finset (Fin L.length)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin L.length => (σ.symm (L[i.val]'i.isLt)).val) hne_univ
    obtain ⟨iprev, inext, hi0_ne_prev, hi0_ne_next, hprev_ne_next, hadj_prev, hadj_next,
      hnot_pn⟩ := hole_prev_next_spec hL i₀
    have hlt_min : ∀ j : Fin L.length, i₀ ≠ j →
        σ.symm (L[i₀.val]'i₀.isLt) < σ.symm (L[j.val]'j.isLt) := fun j hj =>
      lt_of_le_of_ne (hi₀_min j (Finset.mem_univ _)) fun h =>
        hole_getElem_ne hL hj (σ.symm.injective h)
    have hne_pn : σ.symm (L[iprev.val]'iprev.isLt) ≠ σ.symm (L[inext.val]'inext.isLt) :=
      fun h => hole_getElem_ne hL hprev_ne_next (σ.symm.injective h)
    have hadj_pn := hσ (σ.symm (L[i₀.val]'i₀.isLt)) (σ.symm (L[iprev.val]'iprev.isLt))
      (σ.symm (L[inext.val]'inext.isLt))
      (hlt_min iprev hi0_ne_prev) (hlt_min inext hi0_ne_next) hne_pn
      (by simpa only [Equiv.apply_symm_apply] using hadj_prev)
      (by simpa only [Equiv.apply_symm_apply] using hadj_next)
    simp only [Equiv.apply_symm_apply] at hadj_pn
    exact hnot_pn hadj_pn
  exact ⟨⟨fun h => h3_to_2 (h1_to_3 h), h2_to_1⟩, ⟨h1_to_3, fun h => h2_to_1 (h3_to_2 h)⟩⟩

/-! #### Tree Helly and F. Gavril's (1974) subtree-intersection characterization -/

/-- A finite vertex set `U` forms a nonempty connected subtree of `T`. -/
@[expose] def IsSubtreeFinset {W : Type*} (T : SimpleGraph W) (U : Finset W) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ U

private theorem pathTo_subset_of_isSubtree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {U : Finset W} (hU : IsSubtreeFinset T U) {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    ∀ z ∈ (hT.pathTo y x).support, z ∈ U := by
  classical
  obtain ⟨p, hp⟩ := hU.right x hx y hy
  have heq : p.bypass = hT.pathTo y x := hT.eq_pathTo y p.bypass_isPath
  intro z hz
  rw [← heq] at hz
  exact hp z (p.support_bypass_subset_support hz)

private theorem isSubtree_inter {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {U₁ U₂ : Finset W} (h₁ : IsSubtreeFinset T U₁) (h₂ : IsSubtreeFinset T U₂)
    (hne : (U₁ ∩ U₂).Nonempty) : IsSubtreeFinset T (U₁ ∩ U₂) := by
  refine ⟨hne, fun x hx y hy => ⟨hT.pathTo y x, fun z hz => ?_⟩⟩
  exact Finset.mem_inter.2
    ⟨pathTo_subset_of_isSubtree hT h₁ (Finset.mem_inter.1 hx).left
      (Finset.mem_inter.1 hy).left z hz,
     pathTo_subset_of_isSubtree hT h₂ (Finset.mem_inter.1 hx).right
      (Finset.mem_inter.1 hy).right z hz⟩

private theorem helly_three_subtrees {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {U₁ U₂ U₃ : Finset W}
    (h₁ : IsSubtreeFinset T U₁) (h₂ : IsSubtreeFinset T U₂) (h₃ : IsSubtreeFinset T U₃)
    (h12 : (U₁ ∩ U₂).Nonempty) (h13 : (U₁ ∩ U₃).Nonempty) (h23 : (U₂ ∩ U₃).Nonempty) :
    ∃ w : W, w ∈ U₁ ∧ w ∈ U₂ ∧ w ∈ U₃ := by
  classical
  obtain ⟨a, ha⟩ := h12
  obtain ⟨b, hb⟩ := h13
  obtain ⟨c, hc⟩ := h23
  let pab : T.Walk a b := hT.pathTo b a
  let pac : T.Walk a c := hT.pathTo c a
  let idxs : Finset (Fin pab.support.length) :=
    Finset.univ.filter (fun i => pab.support[i.val]'i.isLt ∈ pac.support)
  have hidxs_ne : idxs.Nonempty :=
    ⟨⟨0, by simp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [pab, pac]⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image idxs Fin.val hidxs_ne
  let w := pab.support[i₀.val]'i₀.isLt
  have hw_ab : w ∈ pab.support := List.getElem_mem i₀.isLt
  have hw_ac : w ∈ pac.support := (Finset.mem_filter.1 hi₀_mem).right
  have hw1 : w ∈ U₁ := pathTo_subset_of_isSubtree hT h₁
    (Finset.mem_inter.1 ha).left (Finset.mem_inter.1 hb).left w hw_ab
  have hw2 : w ∈ U₂ := pathTo_subset_of_isSubtree hT h₂
    (Finset.mem_inter.1 ha).right (Finset.mem_inter.1 hc).left w hw_ac
  let q₁ : T.Walk c w := (pac.dropUntil w hw_ac).reverse
  let q₂ : T.Walk w b := pab.dropUntil w hw_ab
  have hq₁_path : q₁.IsPath := ((hT.isPath_pathTo c a).dropUntil hw_ac).reverse
  have hq₂_path : q₂.IsPath := (hT.isPath_pathTo b a).dropUntil hw_ab
  have hdisj_tail : ∀ z ∈ q₂.support.tail, z ∉ q₁.support := by
    intro z hz_tail hz_q1
    have hz_ab : z ∈ pab.support :=
      pab.support_dropUntil_subset_support hw_ab (List.mem_of_mem_tail hz_tail)
    have hz_ac : z ∈ pac.support :=
      pac.support_dropUntil_subset_support hw_ac
        (by simpa only [q₁, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz_q1)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hz_ab
    have hj_le : j ≤ i₀.val :=
      hi₀_max ⟨j, hj_lt⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_eq.symm ▸ hz_ac⟩)
    have hnd := (hT.isPath_pathTo b a).support_nodup
    have hsplit_supp : pab.support = (pab.takeUntil w hw_ab).support.dropLast ++ q₂.support := by
      have := congrArg SimpleGraph.Walk.support (pab.take_spec hw_ab)
      simpa only [q₂, SimpleGraph.Walk.support_append_eq_support_dropLast_append] using this.symm
    have htake_len : (pab.takeUntil w hw_ab).length = i₀.val := by
      rw [SimpleGraph.Walk.length_takeUntil, hnd.idxOf_getElem]
    have hdrop_len : (pab.takeUntil w hw_ab).support.dropLast.length = i₀.val := by
      rw [List.length_dropLast, SimpleGraph.Walk.length_support, htake_len, Nat.add_sub_cancel]
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hz_tail
    have hr1_lt : r + 1 < q₂.support.length := by rw [List.length_tail] at hr_lt; omega
    have hi_r_lt : i₀.val + (r + 1) < pab.support.length := by
      have := congrArg List.length hsplit_supp
      rw [List.length_append, hdrop_len] at this
      omega
    have hget_pab : pab.support[i₀.val + (r + 1)]'hi_r_lt = pab.support[j]'hj_lt := by
      have hlt_app : i₀.val + (r + 1) <
          ((pab.takeUntil w hw_ab).support.dropLast ++ q₂.support).length :=
        hsplit_supp ▸ hi_r_lt
      have happ := List.getElem_append_right (i := i₀.val + (r + 1))
        (h₁ := by rw [hdrop_len]; omega) (h₂ := hlt_app)
      have h1 : pab.support[i₀.val + (r + 1)]'hi_r_lt = q₂.support[r + 1]'hr1_lt := by
        simpa only [hsplit_supp, hdrop_len, Nat.add_sub_cancel_left] using happ
      rw [h1, ← List.getElem_tail (i := r) (h := hr_lt), hr_eq, hj_eq]
    have heq_idx := (List.Nodup.getElem_inj_iff hnd).1 hget_pab
    omega
  have happ_path : (q₁.append q₂).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    exact ⟨hq₁_path.support_nodup, hq₂_path.support_nodup.tail,
      fun _ hx₁ y hy₂ hxy => hdisj_tail y hy₂ (hxy ▸ hx₁)⟩
  have hw_cb : w ∈ (hT.pathTo b c).support := by
    rw [← hT.eq_pathTo b happ_path, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl q₁.end_mem_support
  exact ⟨w, hw1, hw2,
    pathTo_subset_of_isSubtree hT h₃ (Finset.mem_inter.1 hc).right (Finset.mem_inter.1 hb).right w
      hw_cb⟩

/-- **Helly Property for Subtrees of a Tree.** Every nonempty finite family of
pairwise-intersecting connected subtrees of a tree shares a common vertex. -/
theorem helly_subtrees_of_isTree {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {ι : Type*} [Finite ι] [Nonempty ι] (U : ι → Finset W)
    (hsub : ∀ i : ι, IsSubtreeFinset T (U i))
    (hpair : ∀ i j : ι, (U i ∩ U j).Nonempty) :
    ∃ w : W, ∀ i : ι, w ∈ U i := by
  classical
  cases nonempty_fintype ι
  have hmain : ∀ n : ℕ, ∀ (U : Fin (n + 1) → Finset W),
      (∀ i, IsSubtreeFinset T (U i)) → (∀ i j, (U i ∩ U j).Nonempty) →
      ∃ w : W, ∀ i, w ∈ U i := by
    intro n
    induction n with
    | zero =>
      intro U hU _
      obtain ⟨w, hw⟩ := (hU 0).left
      exact ⟨w, fun i => by rw [Fin.eq_zero i]; exact hw⟩
    | succ n ih =>
      intro U hU hp
      let U' : Fin (n + 1) → Finset W := fun i =>
        if i = 0 then U 0 ∩ U (Fin.last (n + 1)) else U i.castSucc
      have hU' : ∀ i, IsSubtreeFinset T (U' i) := by
        intro i
        dsimp only [U']
        split_ifs
        · exact isSubtree_inter hT (hU 0) (hU (Fin.last (n + 1))) (hp 0 (Fin.last (n + 1)))
        · exact hU i.castSucc
      have hp' : ∀ i j, (U' i ∩ U' j).Nonempty := by
        intro i j
        dsimp only [U']
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · simp only [hi, hj, ↓reduceIte, Finset.inter_self]
          exact hp 0 (Fin.last (n + 1))
        · simp only [hi, hj, ↓reduceIte]
          obtain ⟨w, hw1, hw2, hw3⟩ := helly_three_subtrees hT (hU 0) (hU (Fin.last (n + 1)))
            (hU j.castSucc) (hp 0 (Fin.last (n + 1))) (hp 0 j.castSucc)
            (hp (Fin.last (n + 1)) j.castSucc)
          exact ⟨w, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hw1, hw2⟩, hw3⟩⟩
        · simp only [hi, hj, ↓reduceIte]
          obtain ⟨w, hw1, hw2, hw3⟩ := helly_three_subtrees hT (hU 0) (hU (Fin.last (n + 1)))
            (hU i.castSucc) (hp 0 (Fin.last (n + 1))) (hp 0 i.castSucc)
            (hp (Fin.last (n + 1)) i.castSucc)
          exact ⟨w, Finset.mem_inter.2 ⟨hw3, Finset.mem_inter.2 ⟨hw1, hw2⟩⟩⟩
        · simp only [hi, hj, ↓reduceIte]
          exact hp i.castSucc j.castSucc
      obtain ⟨w, hw⟩ := ih U' hU' hp'
      refine ⟨w, fun k => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have h0 := hw 0
        simp only [U', ↓reduceIte, Finset.mem_inter] at h0
        exact h0.right
      · by_cases hj0 : j = 0
        · subst hj0
          have h0 := hw 0
          simp only [U', ↓reduceIte, Finset.mem_inter] at h0
          simpa using h0.left
        · have hj := hw j
          simpa only [U', hj0, ↓reduceIte] using hj
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let e : Fin ((Fintype.card ι - 1) + 1) ≃ ι :=
    (finCongr (by omega)).trans (Fintype.equivFin ι).symm
  obtain ⟨w, hw⟩ := hmain (Fintype.card ι - 1) (fun i => U (e i))
    (fun i => hsub (e i)) (fun i j => hpair (e i) (e j))
  exact ⟨w, fun i => by simpa using hw (e.symm i)⟩

/-- F. Gavril (1974) representation of `G` as the intersection graph of nonempty connected subtrees
of a finite tree `T` on `Fin m`. -/
@[expose] def HasSubtreeIntersectionRep {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)),
    T.IsTree ∧ ∃ S : V → Finset (Fin m),
      (∀ v : V, IsSubtreeFinset T (S v)) ∧
      (∀ u v : V, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty))

/-- Attaching a fresh leaf `Fin.last m` adjacent solely to `w₀.castSucc` in `T`. -/
private def attachLeafGraph {m : ℕ} (T : SimpleGraph (Fin m)) (w₀ : Fin m) :
    SimpleGraph (Fin (m + 1)) where
  Adj a b :=
    (∃ a' b' : Fin m, a = a'.castSucc ∧ b = b'.castSucc ∧ T.Adj a' b') ∨
    (a = Fin.last m ∧ b = w₀.castSucc) ∨
    (a = w₀.castSucc ∧ b = Fin.last m)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a', b', rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b', a', rfl, rfl, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨a', b', ha, hb, hab⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : a' = b' := Fin.castSucc_injective m (ha.symm.trans hb)
      exact T.loopless.irrefl _ (this ▸ hab)
    · exact Fin.castSucc_ne_last w₀ (h2.symm.trans h1)
    · exact Fin.castSucc_ne_last w₀ (h1.symm.trans h2)⟩

private theorem attachLeafGraph_isTree {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (w₀ : Fin m) : (attachLeafGraph T w₀).IsTree := by
  let r : Fin (m + 1) := w₀.castSucc
  let p : Fin (m + 1) → Fin (m + 1) :=
    Fin.lastCases r fun x => (hT.parent w₀ x).castSucc
  let rk : Fin (m + 1) → ℕ :=
    Fin.lastCases 1 fun x => (hT.pathTo w₀ x).length
  have hr : p r = r := by
    simp only [r, p, Fin.lastCases_castSucc, SimpleGraph.IsTree.parent_self]
  have hrk : ∀ x : Fin (m + 1), x ≠ r → rk (p x) < rk x := by
    intro x hx
    refine Fin.lastCases (fun _ => ?_) (fun x' hx' => ?_) x hx
    · simp only [p, rk, r, Fin.lastCases_last, Fin.lastCases_castSucc,
        SimpleGraph.IsTree.pathTo_self, SimpleGraph.Walk.length_nil]
      exact Nat.zero_lt_one
    · have hne : x' ≠ w₀ := fun h => hx' (congrArg Fin.castSucc h)
      simp only [p, rk, Fin.lastCases_castSucc]
      have hlen := hT.length_pathTo_parent w₀ hne
      omega
  have heq : attachLeafGraph T w₀ = SimpleGraph.parentGraph p := by
    ext a b
    rw [SimpleGraph.parentGraph_adj_of_rank hr hrk]
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · exact iff_of_false
        (by rintro (⟨a', _, ha, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
            · exact Fin.castSucc_ne_last a' ha.symm
            · exact Fin.castSucc_ne_last w₀ h.symm
            · exact Fin.castSucc_ne_last w₀ h.symm)
        (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
            · simp only [p, r, Fin.lastCases_last] at h
              exact Fin.castSucc_ne_last w₀ h)
    · constructor
      · rintro (⟨a', _, ha, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact (Fin.castSucc_ne_last a' ha.symm).elim
        · exact Or.inl ⟨(Fin.castSucc_ne_last w₀).symm, by simp [p, r, h]⟩
        · exact (Fin.castSucc_ne_last w₀ h.symm).elim
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · simp only [p, r, Fin.lastCases_last] at h
          exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
        · simp only [p, Fin.lastCases_castSucc] at h
          exact (Fin.castSucc_ne_last _ h).elim
    · constructor
      · rintro (⟨_, b', _, hb, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact (Fin.castSucc_ne_last b' hb.symm).elim
        · exact (Fin.castSucc_ne_last a' h).elim
        · exact Or.inr ⟨(Fin.castSucc_ne_last w₀).symm, by simp [p, r, h]⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · simp only [p, Fin.lastCases_castSucc] at h
          exact (Fin.castSucc_ne_last _ h).elim
        · simp only [p, r, Fin.lastCases_last] at h
          exact Or.inr (Or.inr ⟨h.symm, rfl⟩)
    · constructor
      · rintro (⟨a₁, b₁, ha, hb, hab⟩ | ⟨h, _⟩ | ⟨_, h⟩)
        · rw [← Fin.castSucc_injective m ha, ← Fin.castSucc_injective m hb] at hab
          rcases (hT.adj_iff_parent w₀).1 hab with ⟨hne, hp⟩ | ⟨hne, hp⟩
          · exact Or.inl ⟨fun h => hne (Fin.castSucc_injective m h), by simp [p, hp]⟩
          · exact Or.inr ⟨fun h => hne (Fin.castSucc_injective m h), by simp [p, hp]⟩
        · exact (Fin.castSucc_ne_last a' h).elim
        · exact (Fin.castSucc_ne_last b' h).elim
      · rintro (⟨hne, hp⟩ | ⟨hne, hp⟩)
        · simp only [p, Fin.lastCases_castSucc, Fin.castSucc_inj] at hp
          exact Or.inl ⟨a', b', rfl, rfl,
            (hT.adj_iff_parent w₀).2 (Or.inl ⟨fun h => hne (congrArg Fin.castSucc h), hp⟩)⟩
        · simp only [p, Fin.lastCases_castSucc, Fin.castSucc_inj] at hp
          exact Or.inl ⟨a', b', rfl, rfl,
            (hT.adj_iff_parent w₀).2 (Or.inr ⟨fun h => hne (congrArg Fin.castSucc h), hp⟩)⟩
  rw [heq]
  exact SimpleGraph.parentGraph_isTree_of_rank hr hrk

/-- **F. Gavril's (1974) Subtree-Intersection Characterization (`iff`).** A finite graph `G` is
chordal iff it is the intersection graph of nonempty connected subtrees of a finite tree. -/
theorem gavril_chordal_iff_subtree_intersection {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsChordalGraph G ↔ HasSubtreeIntersectionRep G := by
  classical
  cases nonempty_fintype V
  constructor
  · -- `(→)` Induct on `Fintype.card V`.
    have hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
        Fintype.card W = n → IsChordalGraph H → HasSubtreeIntersectionRep H := by
      intro n
      induction n with
      | zero =>
        intro W _ H hcard _
        have hempty : IsEmpty W := Fintype.card_eq_zero_iff.1 hcard
        refine ⟨1, ⊥, ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩, fun u p hp => ?_⟩,
          fun v => (hempty.false v).elim,
          fun v => (hempty.false v).elim,
          fun u => (hempty.false u).elim⟩
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons hadj _ => exact hadj
      | succ n ih =>
        intro W _ H hcard hH
        obtain ⟨v₀, _, hv₀_simp⟩ :=
          (dirac_fulkerson_gross_chordal_iff H).right.1 hH Finset.univ
            (Finset.card_pos.1 (by simp [hcard]))
        let W' := {u : W // u ≠ v₀}
        let H' : SimpleGraph W' := H.induce {u : W | u ≠ v₀}
        have hH' : IsChordalGraph H' := isChordalGraph_induce hH _
        have hcard' : Fintype.card W' = n := by
          have h1 := Fintype.card_subtype_compl (fun u : W => u = v₀)
          simp only [Fintype.card_unique] at h1
          dsimp only [W']
          rw [h1, hcard]
          omega
        obtain ⟨m, T', hT', S', hS'_sub, hS'_adj⟩ := ih W' H' hcard' hH'
        have hm_pos : 0 < m := by
          obtain ⟨w⟩ := hT'.connected.nonempty
          exact Nat.pos_of_ne_zero (Fin.pos w).ne'
        let N := {u : W' // H.Adj v₀ u.val}
        have hw₀_ex : ∃ w₀ : Fin m, ∀ u : W', H.Adj v₀ u.val → w₀ ∈ S' u := by
          by_cases hN : Nonempty N
          · obtain ⟨w₀, hw₀⟩ := helly_subtrees_of_isTree hT' (fun u : N => S' u.val)
              (fun u => hS'_sub u.val) (fun u₁ u₂ => by
                by_cases heq : u₁.val = u₂.val
                · rw [heq, Finset.inter_self]; exact (hS'_sub u₂.val).left
                · have hadj' : H'.Adj u₁.val u₂.val :=
                    hv₀_simp.right _ (Finset.mem_univ _) _ (Finset.mem_univ _)
                      u₁.property u₂.property (fun h => heq (Subtype.ext h))
                  exact (hS'_adj u₁.val u₂.val heq).1 hadj')
            exact ⟨w₀, fun u hu => hw₀ ⟨u, hu⟩⟩
          · exact ⟨⟨0, hm_pos⟩, fun u hu => False.elim (hN ⟨⟨u, hu⟩⟩)⟩
        obtain ⟨w₀, hw₀⟩ := hw₀_ex
        let T := attachLeafGraph T' w₀
        have hT : T.IsTree := attachLeafGraph_isTree hT' w₀
        let emb : T' ↪g T :=
          { toFun := Fin.castSucc
            inj' := Fin.castSucc_injective m
            map_rel_iff' := by
              intro a b
              constructor
              · rintro (⟨a', b', ha, hb, hab⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
                · rw [Fin.castSucc_injective m ha, Fin.castSucc_injective m hb]; exact hab
                · exact absurd h1 (Fin.castSucc_ne_last a)
                · exact absurd h2 (Fin.castSucc_ne_last b)
              · intro hab; exact Or.inl ⟨a, b, rfl, rfl, hab⟩ }
        have hadj_leaf : T.Adj (Fin.last m) w₀.castSucc := Or.inr (Or.inl ⟨rfl, rfl⟩)
        let S : W → Finset (Fin (m + 1)) := fun v =>
          if hv : v = v₀ then {Fin.last m}
          else if H.Adj v₀ v then insert (Fin.last m) ((S' ⟨v, hv⟩).image Fin.castSucc)
          else (S' ⟨v, hv⟩).image Fin.castSucc
        refine ⟨m + 1, T, hT, S, ?_, ?_⟩
        · intro v
          dsimp only [S]
          by_cases hv : v = v₀
          · simp only [hv, ↓reduceDIte]
            exact ⟨Finset.singleton_nonempty _, fun x hx y hy => by
              rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
              exact ⟨SimpleGraph.Walk.nil, fun z hz => by simpa using hz⟩⟩
          · simp only [hv, ↓reduceDIte]
            have hwalk_img : ∀ a b : Fin m, a ∈ S' ⟨v, hv⟩ → b ∈ S' ⟨v, hv⟩ →
                ∃ p : T.Walk a.castSucc b.castSucc,
                  ∀ z ∈ p.support, z ∈ (S' ⟨v, hv⟩).image Fin.castSucc := by
              intro a b ha hb
              obtain ⟨q, hq⟩ := (hS'_sub ⟨v, hv⟩).right a ha b hb
              refine ⟨q.map emb.toHom, fun z hz => ?_⟩
              obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map _ q ▸ hz)
              exact Finset.mem_image_of_mem _ (hq z' hz')
            split_ifs with hadj
            · refine ⟨⟨Fin.last m, Finset.mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
              rcases Finset.mem_insert.1 hx with rfl | hx' <;>
                rcases Finset.mem_insert.1 hy with rfl | hy'
              · exact ⟨SimpleGraph.Walk.nil, fun z hz => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                  exact hz ▸ Finset.mem_insert_self _ _⟩
              · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy'
                obtain ⟨q, hq⟩ := hwalk_img w₀ b (hw₀ ⟨v, hv⟩ hadj) hb
                refine ⟨SimpleGraph.Walk.cons hadj_leaf q, fun z hz => ?_⟩
                rcases List.mem_cons.1 (SimpleGraph.Walk.support_cons _ _ ▸ hz) with rfl | hz'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hq z hz')
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
                obtain ⟨q, hq⟩ := hwalk_img a w₀ ha (hw₀ ⟨v, hv⟩ hadj)
                refine ⟨q.concat hadj_leaf.symm, fun z hz => ?_⟩
                rcases List.mem_append.1 (q.support_concat hadj_leaf.symm ▸ hz) with h1 | h2
                · exact Finset.mem_insert_of_mem (hq z h1)
                · exact List.mem_singleton.1 h2 ▸ Finset.mem_insert_self _ _
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy'
                obtain ⟨q, hq⟩ := hwalk_img a b ha hb
                exact ⟨q, fun z hz => Finset.mem_insert_of_mem (hq z hz)⟩
            · refine ⟨((hS'_sub ⟨v, hv⟩).left).image Fin.castSucc, fun x hx y hy => ?_⟩
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
              exact hwalk_img a b ha hb
        · intro u v huv
          have hmem_last : ∀ x : W, Fin.last m ∈ S x ↔ x = v₀ ∨ H.Adj v₀ x := by
            intro x
            dsimp only [S]
            by_cases hx : x = v₀
            · simp [hx]
            · by_cases hadj : H.Adj v₀ x
              · simp [hx, hadj]
              · simp only [hx, hadj, ↓reduceDIte, ↓reduceIte, false_or, iff_false]
                intro hmem
                obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hmem
                exact Fin.castSucc_ne_last a ha
          have hv₀_iff : ∀ x : W, x ≠ v₀ → (H.Adj v₀ x ↔ (S v₀ ∩ S x).Nonempty) := by
            intro x hx
            constructor
            · intro hadj
              exact ⟨Fin.last m, Finset.mem_inter.2
                ⟨(hmem_last v₀).2 (Or.inl rfl), (hmem_last x).2 (Or.inr hadj)⟩⟩
            · rintro ⟨w, hw⟩
              have hw1 : w = Fin.last m := by
                have := (Finset.mem_inter.1 hw).left
                simpa [S] using this
              subst hw1
              exact ((hmem_last x).1 (Finset.mem_inter.1 hw).right).resolve_left hx
          rcases eq_or_ne u v₀ with rfl | hu
          · exact hv₀_iff v huv.symm
          · rcases eq_or_ne v v₀ with rfl | hv
            · rw [H.adj_comm, Finset.inter_comm]
              exact hv₀_iff u hu
            · have hne' : (⟨u, hu⟩ : W') ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
              have hcast_mem : ∀ (x : W) (hx : x ≠ v₀) (a : Fin m),
                  a ∈ S' ⟨x, hx⟩ → a.castSucc ∈ S x := by
                intro x hx a ha
                dsimp only [S]
                simp only [hx, ↓reduceDIte]
                split_ifs
                · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
                · exact Finset.mem_image_of_mem _ ha
              constructor
              · intro hadj
                obtain ⟨w, hw⟩ := (hS'_adj ⟨u, hu⟩ ⟨v, hv⟩ hne').1 hadj
                exact ⟨w.castSucc, Finset.mem_inter.2
                  ⟨hcast_mem u hu w (Finset.mem_inter.1 hw).left,
                   hcast_mem v hv w (Finset.mem_inter.1 hw).right⟩⟩
              · rintro ⟨w, hw⟩
                by_cases hwl : w = Fin.last m
                · subst hwl
                  exact hv₀_simp.right u (Finset.mem_univ _) v (Finset.mem_univ _)
                    (((hmem_last u).1 (Finset.mem_inter.1 hw).left).resolve_left hu)
                    (((hmem_last v).1 (Finset.mem_inter.1 hw).right).resolve_left hv) huv
                · let w' := w.castPred hwl
                  have hw_eq : w = w'.castSucc := (Fin.castSucc_castPred w hwl).symm
                  have hmem_S' : ∀ (x : W) (hx : x ≠ v₀), w'.castSucc ∈ S x → w' ∈ S' ⟨x, hx⟩ := by
                    intro x hx hmem
                    dsimp only [S] at hmem
                    simp only [hx, ↓reduceDIte] at hmem
                    have hmem_img : w'.castSucc ∈ (S' ⟨x, hx⟩).image Fin.castSucc := by
                      split_ifs at hmem
                      · exact (Finset.mem_insert.1 hmem).resolve_left (Fin.castSucc_ne_last w')
                      · exact hmem
                    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.1 hmem_img
                    exact Fin.castSucc_injective m haeq ▸ ha
                  exact (hS'_adj ⟨u, hu⟩ ⟨v, hv⟩ hne').2
                    ⟨w', Finset.mem_inter.2 ⟨hmem_S' u hu (hw_eq ▸ (Finset.mem_inter.1 hw).left),
                      hmem_S' v hv (hw_eq ▸ (Finset.mem_inter.1 hw).right)⟩⟩
    exact fun hG => hmain (Fintype.card V) V G rfl hG
  · -- `(←)` Subtree-intersection graphs are chordal (contradicting `hT.isAcyclic`).
    rintro ⟨m, T, hT, S, hS_sub, hS_adj⟩ L hL
    have hk4 : 4 ≤ L.length := hL.left
    have hstep_inter : ∀ i : Fin L.length,
        (S (L[i.val]'i.isLt) ∩
          S (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))).Nonempty := by
      intro i
      have hadj := hole_adj_next hL i
      exact (hS_adj _ _ (G.ne_of_adj hadj)).1 hadj
    have hdisj_lt : ∀ {i j : Fin L.length}, i.val + 1 < j.val →
        ¬ (i.val = 0 ∧ j.val + 1 = L.length) →
        Disjoint (S (L[i.val]'i.isLt)) (S (L[j.val]'j.isLt)) := by
      intro i j hgap hwrap
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      exact hole_not_adj_of_lt hL hgap hwrap
        ((hS_adj _ _ (hole_getElem_ne hL hij)).2 (Finset.ne_empty_iff_nonempty.1 hne))
    choose w hw using hstep_inter
    let i0 : Fin L.length := ⟨0, by omega⟩
    let i1 : Fin L.length := ⟨1, by omega⟩
    let i2 : Fin L.length := ⟨2, by omega⟩
    let ilast : Fin L.length := ⟨L.length - 1, by omega⟩
    have hw_next : ∀ (i j : Fin L.length), i.val + 1 = j.val → w i ∈ S (L[j.val]'j.isLt) := by
      intro i j hij
      have hmod : (i.val + 1) % L.length = j.val := by rw [hij, Nat.mod_eq_of_lt j.isLt]
      simpa only [hmod] using (Finset.mem_inter.1 (hw i)).right
    have hw_last0 : w ilast ∈ S (L[i0.val]'i0.isLt) := by
      have hmod : (ilast.val + 1) % L.length = i0.val := by
        dsimp only [ilast, i0]; rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      simpa only [hmod] using (Finset.mem_inter.1 (hw ilast)).right
    have hw_00 : w i0 ∈ S (L[i0.val]'i0.isLt) := (Finset.mem_inter.1 (hw i0)).left
    have hw_01 : w i0 ∈ S (L[i1.val]'i1.isLt) := hw_next i0 i1 rfl
    have hw_11 : w i1 ∈ S (L[i1.val]'i1.isLt) := (Finset.mem_inter.1 (hw i1)).left
    have hw_12 : w i1 ∈ S (L[i2.val]'i2.isLt) := hw_next i1 i2 rfl
    -- First vertex `x` on `P(w ilast, w i0) ⊆ S L[0]` lying in `S L[1]`.
    let p0 : T.Walk (w ilast) (w i0) := hT.pathTo (w i0) (w ilast)
    let idxs0 : Finset (Fin p0.support.length) :=
      Finset.univ.filter (fun k => p0.support[k.val]'k.isLt ∈ S (L[i1.val]'i1.isLt))
    have hidxs0_ne : idxs0.Nonempty := by
      refine ⟨⟨p0.length, by simp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.getVert_length]
      exact hw_01
    obtain ⟨kx, hkx_mem, hkx_min⟩ := Finset.exists_min_image idxs0 Fin.val hidxs0_ne
    let x := p0.support[kx.val]'kx.isLt
    have hx_p0 : x ∈ p0.support := List.getElem_mem kx.isLt
    have hx_S0 : x ∈ S (L[i0.val]'i0.isLt) :=
      pathTo_subset_of_isSubtree hT (hS_sub (L[i0.val]'i0.isLt)) hw_last0 hw_00 x hx_p0
    have hx_S1 : x ∈ S (L[i1.val]'i1.isLt) := (Finset.mem_filter.1 hkx_mem).right
    have hpref_notS1 : ∀ z ∈ (p0.takeUntil x hx_p0).support, z ≠ x → z ∉ S (L[i1.val]'i1.isLt) := by
      intro z hz hzx hzS1
      have hnd := (hT.isPath_pathTo (w i0) (w ilast)).support_nodup
      have htake_len : (p0.takeUntil x hx_p0).length = kx.val := by
        rw [SimpleGraph.Walk.length_takeUntil, hnd.idxOf_getElem]
      obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hz
      have hr_le : r ≤ kx.val := by rw [SimpleGraph.Walk.length_support, htake_len] at hr_lt; omega
      have hr_p0 : r < p0.support.length := by have := kx.isLt; omega
      have hget_p0 : p0.support[r]'hr_p0 = z := by
        rw [← (p0.support_takeUntil_prefix_support hx_p0).getElem hr_lt, hr_eq]
      have hkx_le : kx.val ≤ r :=
        hkx_min ⟨r, hr_p0⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hget_p0.symm ▸ hzS1⟩)
      have hreq : r = kx.val := by omega
      exact hzx (by simpa only [hreq, x] using hget_p0.symm)
    have hdisj02 : Disjoint (S (L[i0.val]'i0.isLt)) (S (L[i2.val]'i2.isLt)) :=
      hdisj_lt (by dsimp only [i0, i2]; omega) (by dsimp only [i0, i2]; omega)
    have hxy : x ≠ w i1 := fun h => Finset.disjoint_left.1 hdisj02 hx_S0 (h ▸ hw_12)
    have hcons_of_ne : ∀ {a b : Fin m} (p : T.Walk a b), a ≠ b →
        ∃ (a' : Fin m) (hadj : T.Adj a a') (r : T.Walk a' b), p = SimpleGraph.Walk.cons hadj r := by
      intro a b p hab
      cases p with
      | nil => exact absurd rfl hab
      | cons hadj r => exact ⟨_, hadj, r, rfl⟩
    let pxy : T.Walk x (w i1) := hT.pathTo (w i1) x
    obtain ⟨x', hxx', rxy, hpxy⟩ := hcons_of_ne pxy hxy
    have hx'_S1 : x' ∈ S (L[i1.val]'i1.isLt) := by
      apply pathTo_subset_of_isSubtree hT (hS_sub (L[i1.val]'i1.isLt)) hx_S1 hw_11
      rw [show hT.pathTo (w i1) x = pxy from rfl, hpxy]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    have hstep_arc : ∀ (a : Fin L.length), 2 ≤ a.val →
        ∃ q : T.Walk (w ⟨a.val - 1, by omega⟩) (w a), s(x, x') ∉ q.edges := by
      intro a ha2
      have hmem_l : w ⟨a.val - 1, by omega⟩ ∈ S (L[a.val]'a.isLt) := by
        have hmod : (a.val - 1 + 1) % L.length = a.val := by
          rw [show a.val - 1 + 1 = a.val by omega, Nat.mod_eq_of_lt a.isLt]
        simpa only [hmod] using (Finset.mem_inter.1 (hw ⟨a.val - 1, by omega⟩)).right
      refine ⟨hT.pathTo (w a) (w ⟨a.val - 1, by omega⟩), fun hedge => ?_⟩
      have hsub_Sa := pathTo_subset_of_isSubtree hT (hS_sub (L[a.val]'a.isLt)) hmem_l
        (Finset.mem_inter.1 (hw a)).left
      by_cases ha_eq2 : a.val = 2
      · have hx_in := hsub_Sa x (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hedge)
        exact Finset.disjoint_left.1 hdisj02 hx_S0 (by simpa only [i2, ha_eq2] using hx_in)
      · have hx'_in := hsub_Sa x' (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hedge)
        have hdisj1a : Disjoint (S (L[i1.val]'i1.isLt)) (S (L[a.val]'a.isLt)) :=
          hdisj_lt (by dsimp only [i1]; omega) (by dsimp only [i1]; omega)
        exact Finset.disjoint_left.1 hdisj1a hx'_S1 hx'_in
    have hwalk_arc : ∀ (d : ℕ) (a b : Fin L.length), a.val + d = b.val → 2 ≤ a.val →
        ∀ u : Fin m, u = w ⟨a.val - 1, by omega⟩ →
        ∃ q : T.Walk u (w b), s(x, x') ∉ q.edges := by
      intro d
      induction d with
      | zero =>
        intro a b hab ha2 u hu
        have heq : a = b := Fin.ext (by omega)
        subst heq; subst hu
        exact hstep_arc a ha2
      | succ d ih =>
        intro a b hab ha2 u hu
        subst hu
        have ha1_lt : a.val + 1 < L.length := by have := b.isLt; omega
        let a' : Fin L.length := ⟨a.val + 1, ha1_lt⟩
        obtain ⟨q₁, hq₁⟩ := hstep_arc a ha2
        obtain ⟨q₂, hq₂⟩ := ih a' b (by dsimp only [a']; omega) (by dsimp only [a']; omega) (w a)
          (congrArg w (Fin.ext (Nat.add_sub_cancel a.val 1)))
        refine ⟨q₁.append q₂, fun hedge => ?_⟩
        rcases List.mem_append.1 (SimpleGraph.Walk.edges_append q₁ q₂ ▸ hedge) with h1 | h2
        · exact hq₁ h1
        · exact hq₂ h2
    obtain ⟨qarc', hqarc'⟩ := hwalk_arc (L.length - 3) i2 ilast (by dsimp only [i2, ilast]; omega)
      (by dsimp only [i2]; omega) (w i1) rfl
    have hpref_edge : s(x, x') ∉ (p0.takeUntil x hx_p0).edges := fun hedge =>
      hpref_notS1 x' (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hedge) hxx'.ne' hx'_S1
    have hrxy_edge : s(x, x') ∉ rxy.edges := by
      have hnd := (hT.isPath_pathTo (w i1) x).edges_nodup
      rw [show hT.pathTo (w i1) x = pxy from rfl, hpxy, SimpleGraph.Walk.edges_cons,
        List.nodup_cons] at hnd
      exact hnd.left
    let w_back : T.Walk x' x := (rxy.append qarc').append (p0.takeUntil x hx_p0)
    have hw_back_edge : s(x, x') ∉ w_back.edges := by
      simp only [w_back, SimpleGraph.Walk.edges_append, List.mem_append, not_or]
      exact ⟨⟨hrxy_edge, hqarc'⟩, hpref_edge⟩
    have hbyp_edge : s(x, x') ∉ w_back.bypass.edges := fun h =>
      hw_back_edge (SimpleGraph.Walk.edges_bypass_subset_edges _ h)
    have hcyc : (SimpleGraph.Walk.cons hxx' w_back.bypass).IsCycle :=
      ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hbyp_edge, w_back.bypass_isPath.edges_nodup⟩⟩,
        by intro h; cases h⟩,
      by simpa using w_back.bypass_isPath.support_nodup⟩
    exact hT.isAcyclic _ hcyc

/-! ### 2. C. Berge (1961) perfect graphs & L. Lovász's (1972) Perfect Graph Theorem -/

/-- Computable induced clique number `ω(G[S])` (`0` when `S = ∅`). -/
@[expose] def inducedCliqueNum {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)).sup Finset.card

/-- Computable induced independence number `α(G[S])` (`0` when `S = ∅`). -/
@[expose] def inducedIndepNum {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y)).sup Finset.card

/-- Computable induced chromatic number `χ(G[S])` (`0` when `S = ∅`). -/
@[expose] def inducedChromNum {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((Finset.range (S.card + 1)).filter (fun k =>
    ∃ c : {x // x ∈ S} → Fin k,
      ∀ x y : {x // x ∈ S}, G.Adj x.val y.val → c x ≠ c y)).fold min S.card id

/-- C. Berge (1961) perfection: `χ(G[S]) = ω(G[S])` for every finite induced subgraph `G[S]`
(`S : Finset V`). -/
@[expose] def IsBergePerfect {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, inducedChromNum G S = inducedCliqueNum G S

/-- Computable decidability of `IsBergePerfect G` on finite graphs. -/
instance instDecidableIsBergePerfect {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsBergePerfect G) :=
  inferInstanceAs (Decidable (∀ S : Finset V, inducedChromNum G S = inducedCliqueNum G S))

private theorem fold_min_pred {s : Finset ℕ} {b : ℕ} {P : ℕ → Prop}
    (hb : P b) (hs : ∀ k ∈ s, P k) : P (s.fold min b id) := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    change P (min a (s.fold min b id))
    rcases le_total a (s.fold min b id) with hle | hle
    · rw [min_eq_left hle]
      exact hs a (Finset.mem_insert_self a s)
    · rw [min_eq_right hle]
      exact ih fun k hk => hs k (Finset.mem_insert_of_mem hk)

private theorem exists_subset_card_eq_powerset_sup {V : Type u} [DecidableEq V]
    (S : Finset V) (R : V → V → Prop) [DecidableRel R] :
    ∃ A ⊆ S, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y) ∧
      A.card = (S.powerset.filter (fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y)).sup Finset.card := by
  let F := S.powerset.filter (fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y)
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset S),
    fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
  obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hAF
  exact ⟨A, hAF.left, hAF.right, hAeq.symm⟩

private theorem card_le_inducedCliqueNum {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S C : Finset V} (hCS : C ⊆ S) (hC : G.IsClique (C : Set V)) :
    C.card ≤ inducedCliqueNum G S := by
  unfold inducedCliqueNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hCS, fun x hx y hy hne => hC hx hy hne⟩)

private theorem exists_clique_card_eq_inducedCliqueNum {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ C ⊆ S, G.IsClique (C : Set V) ∧ C.card = inducedCliqueNum G S := by
  obtain ⟨C, hCS, hC, hcard⟩ := exists_subset_card_eq_powerset_sup S G.Adj
  exact ⟨C, hCS, fun x hx y hy hne => hC x hx y hy hne, hcard⟩

private theorem card_le_inducedIndepNum {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S I : Finset V} (hIS : I ⊆ S) (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ inducedIndepNum G S := by
  unfold inducedIndepNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIS, fun x hx y hy hne => hI hx hy hne⟩)

private theorem exists_indep_card_eq_inducedIndepNum {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ I.card = inducedIndepNum G S := by
  obtain ⟨I, hIS, hI, hcard⟩ := exists_subset_card_eq_powerset_sup S (fun x y => ¬ G.Adj x y)
  exact ⟨I, hIS, fun x hx y hy hne => hI x hx y hy hne, hcard⟩

private theorem inducedCliqueNum_mono {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T S : Finset V} (hTS : T ⊆ S) :
    inducedCliqueNum G T ≤ inducedCliqueNum G S := by
  obtain ⟨C, hCT, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G T
  rw [← hcard]
  exact card_le_inducedCliqueNum (hCT.trans hTS) hC

private theorem colorable_inducedChromNum {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).Colorable (inducedChromNum G S) := by
  unfold inducedChromNum
  refine fold_min_pred ?_ fun k hk => ?_
  · simpa only [Finset.coe_sort_coe, Fintype.card_coe] using
      (G.induce (S : Set V)).colorable_of_fintype
  · obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hk).right
    exact ⟨SimpleGraph.Coloring.mk c fun hadj => hc _ _ hadj⟩

private theorem inducedChromNum_le_of_colorable {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hc : (G.induce (S : Set V)).Colorable k) : inducedChromNum G S ≤ k := by
  unfold inducedChromNum
  by_cases hk : k ≤ S.card
  · obtain ⟨c⟩ := hc
    exact (Finset.fold_min_le k).2 (Or.inr ⟨k, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), c, fun _ _ hadj => c.valid hadj⟩, le_rfl⟩)
  · exact (Finset.fold_min_le k).2 (Or.inl (by omega))

private theorem inducedChromNum_le_iff {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {k : ℕ} :
    inducedChromNum G S ≤ k ↔ (G.induce (S : Set V)).Colorable k :=
  ⟨fun h => (colorable_inducedChromNum G S).mono h, inducedChromNum_le_of_colorable⟩

private theorem colorable_succ_of_indep_sdiff {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {S I : Finset V} {k : ℕ}
    (hI : G.IsIndepSet (I : Set V))
    (hcol : (G.induce ((S \ I : Finset V) : Set V)).Colorable k) :
    (G.induce (S : Set V)).Colorable (k + 1) := by
  obtain ⟨c⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk (fun x =>
    if hxI : x.val ∈ I then ⟨k, Nat.lt_succ_self k⟩
    else ⟨(c ⟨x.val, Finset.mem_sdiff.2 ⟨x.prop, hxI⟩⟩).val,
      Nat.lt_succ_of_lt (c ⟨x.val, Finset.mem_sdiff.2 ⟨x.prop, hxI⟩⟩).isLt⟩) ?_⟩
  intro x y hadj heq
  by_cases hxI : x.val ∈ I <;> by_cases hyI : y.val ∈ I <;>
    simp only [hxI, hyI, ↓reduceDIte] at heq
  · exact hI hxI hyI (G.ne_of_adj hadj) hadj
  · exact Nat.ne_of_gt (c ⟨y.val, Finset.mem_sdiff.2 ⟨y.prop, hyI⟩⟩).isLt (congrArg Fin.val heq)
  · exact Nat.ne_of_lt (c ⟨x.val, Finset.mem_sdiff.2 ⟨x.prop, hxI⟩⟩).isLt (congrArg Fin.val heq)
  · exact c.valid (v := ⟨x.val, Finset.mem_sdiff.2 ⟨x.prop, hxI⟩⟩)
      (w := ⟨y.val, Finset.mem_sdiff.2 ⟨y.prop, hyI⟩⟩) hadj
      (Fin.ext (congrArg (Fin.val (n := k + 1)) heq))

private theorem inducedInvariants_congr {V W : Type u} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {S : Finset V} {T : Finset W} (e : {x // x ∈ S} ≃ {y // y ∈ T})
    (hadj : ∀ a b : {x // x ∈ S}, G.Adj a.val b.val ↔ H.Adj (e a).val (e b).val) :
    inducedCliqueNum G S = inducedCliqueNum H T ∧
      inducedChromNum G S = inducedChromNum H T := by
  have hle : ∀ {A B : Type u} [DecidableEq A] [DecidableEq B]
      {G₁ : SimpleGraph A} [DecidableRel G₁.Adj] {G₂ : SimpleGraph B} [DecidableRel G₂.Adj]
      {S₁ : Finset A} {S₂ : Finset B} (f : {x // x ∈ S₁} ≃ {y // y ∈ S₂}),
      (∀ a b, G₁.Adj a.val b.val ↔ G₂.Adj (f a).val (f b).val) →
      inducedCliqueNum G₁ S₁ ≤ inducedCliqueNum G₂ S₂ ∧
        inducedChromNum G₁ S₁ ≤ inducedChromNum G₂ S₂ := by
    intro A B _ _ G₁ _ G₂ _ S₁ S₂ f hf
    constructor
    · obtain ⟨C, hCS₁, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G₁ S₁
      let C' : Finset B := C.attach.image fun x => (f ⟨x.val, hCS₁ x.prop⟩).val
      have hC'sub : C' ⊆ S₂ := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
        exact (f ⟨x.val, hCS₁ x.prop⟩).prop
      have hC'clq : G₂.IsClique (C' : Set B) := by
        intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_image.1 hy₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.1 hy₂ with ⟨x₂, _, rfl⟩
        have hxne : x₁.val ≠ x₂.val := fun h => hne (by
          have : (⟨x₁.val, hCS₁ x₁.prop⟩ : {x // x ∈ S₁}) = ⟨x₂.val, hCS₁ x₂.prop⟩ := Subtype.ext h
          rw [this])
        exact (hf ⟨x₁.val, hCS₁ x₁.prop⟩ ⟨x₂.val, hCS₁ x₂.prop⟩).1 (hC x₁.prop x₂.prop hxne)
      have hC'card : C'.card = C.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro x₁ x₂ heq
          exact Subtype.ext
            (congrArg (fun z : {x // x ∈ S₁} => z.val) (f.injective (Subtype.ext heq)))
      rw [← hcard, ← hC'card]
      exact card_le_inducedCliqueNum hC'sub hC'clq
    · obtain ⟨c⟩ := colorable_inducedChromNum G₂ S₂
      exact inducedChromNum_le_of_colorable
        ⟨SimpleGraph.Coloring.mk (fun x => c (f x)) fun {a b} hab => c.valid ((hf a b).1 hab)⟩
  have hadj_symm : ∀ a b : {y // y ∈ T},
      H.Adj a.val b.val ↔ G.Adj (e.symm a).val (e.symm b).val := fun a b => by
    have := hadj (e.symm a) (e.symm b)
    simpa only [Equiv.apply_symm_apply] using this.symm
  obtain ⟨hω1, hχ1⟩ := hle e hadj
  obtain ⟨hω2, hχ2⟩ := hle e.symm hadj_symm
  exact ⟨le_antisymm hω1 hω2, le_antisymm hχ1 hχ2⟩

/-- Empty-set boundary values, `ω ≤ χ`, `|S| ≤ α * χ`, and complement duality `α(G) = ω(Gᶜ)`. -/
theorem inducedGraphInvariants_basic {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedCliqueNum G ∅ = 0 ∧
      inducedIndepNum G ∅ = 0 ∧
      inducedChromNum G ∅ = 0 ∧
      inducedCliqueNum G S ≤ inducedChromNum G S ∧
      S.card ≤ inducedIndepNum G S * inducedChromNum G S ∧
      inducedCliqueNum Gᶜ S = inducedIndepNum G S ∧
      inducedIndepNum Gᶜ S = inducedCliqueNum G S := by
  have hω0 : inducedCliqueNum G ∅ = 0 := by
    obtain ⟨C, hC, _, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G ∅
    rw [Finset.subset_empty.1 hC, Finset.card_empty] at hcard
    exact hcard.symm
  have hα0 : inducedIndepNum G ∅ = 0 := by
    obtain ⟨I, hI, _, hcard⟩ := exists_indep_card_eq_inducedIndepNum G ∅
    rw [Finset.subset_empty.1 hI, Finset.card_empty] at hcard
    exact hcard.symm
  have hχ0 : inducedChromNum G ∅ = 0 := Nat.eq_zero_of_le_zero <|
    inducedChromNum_le_of_colorable ⟨SimpleGraph.Coloring.mk
      (fun x => (Finset.notMem_empty _ x.prop).elim)
      fun {x} => (Finset.notMem_empty _ x.prop).elim⟩
  have hωχ : inducedCliqueNum G S ≤ inducedChromNum G S := by
    obtain ⟨C, hCS, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G S
    let C' : Finset (S : Set V) := C.attach.map
      ⟨fun x => ⟨x.val, hCS x.prop⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
    have hC' : (G.induce (S : Set V)).IsClique (C' : Set (S : Set V)) := by
      rintro x hx y hy hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
      exact hC a.prop b.prop fun h => hne (Subtype.ext h)
    have hle := hC'.card_le_of_colorable (colorable_inducedChromNum G S)
    simpa only [C', Finset.card_map, Finset.card_attach, hcard] using hle
  have hcard : S.card ≤ inducedIndepNum G S * inducedChromNum G S := by
    obtain ⟨c⟩ := colorable_inducedChromNum G S
    let k := inducedChromNum G S
    have hfib : ∀ i : Fin k,
        (Finset.univ.filter (fun x : {v // v ∈ S} => c x = i)).card ≤ inducedIndepNum G S := by
      intro i
      let I : Finset V :=
        (Finset.univ.filter (fun x : {v // v ∈ S} => c x = i)).image Subtype.val
      have hIS : I ⊆ S := by
        intro v hv
        rcases Finset.mem_image.1 hv with ⟨x, _, rfl⟩
        exact x.prop
      have hI : G.IsIndepSet (I : Set V) := by
        intro u hu v hv _ hadj
        rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
        exact c.valid hadj
          ((Finset.mem_filter.1 hx).right.trans (Finset.mem_filter.1 hy).right.symm)
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact card_le_inducedIndepNum hIS hI
    have hsum : S.card =
        ∑ i : Fin k, (Finset.univ.filter (fun x : {v // v ∈ S} => c x = i)).card := by
      rw [← Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset {v // v ∈ S})) (t := (Finset.univ : Finset (Fin k)))
        (f := c) (fun _ _ => Finset.mem_univ _)
    calc S.card
        = ∑ i : Fin k, (Finset.univ.filter (fun x : {v // v ∈ S} => c x = i)).card := hsum
      _ ≤ ∑ _i : Fin k, inducedIndepNum G S := Finset.sum_le_sum fun i _ => hfib i
      _ = k * inducedIndepNum G S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = inducedIndepNum G S * inducedChromNum G S := Nat.mul_comm _ _
  have hcompl1 : inducedCliqueNum Gᶜ S = inducedIndepNum G S :=
    Finset.sup_congr (Finset.ext fun C => by
      simp only [Finset.mem_filter, Finset.mem_powerset, SimpleGraph.compl_adj]
      exact ⟨fun ⟨hCS, h⟩ => ⟨hCS, fun x hx y hy hne => (h x hx y hy hne).right⟩,
        fun ⟨hCS, h⟩ => ⟨hCS, fun x hx y hy hne => ⟨hne, h x hx y hy hne⟩⟩⟩) fun _ _ => rfl
  have hcompl2 : inducedIndepNum Gᶜ S = inducedCliqueNum G S :=
    Finset.sup_congr (Finset.ext fun C => by
      simp only [Finset.mem_filter, Finset.mem_powerset, SimpleGraph.compl_adj]
      exact ⟨fun ⟨hCS, h⟩ => ⟨hCS, fun x hx y hy hne =>
          by_contra fun hnadj => h x hx y hy hne ⟨hne, hnadj⟩⟩,
        fun ⟨hCS, h⟩ => ⟨hCS, fun x hx y hy hne hp => hp.right (h x hx y hy hne)⟩⟩) fun _ _ => rfl
  exact ⟨hω0, hα0, hχ0, hωχ, hcard, hcompl1, hcompl2⟩

/-- Bridge between the computable invariants on `Finset.univ` and Mathlib's noncomputable
`SimpleGraph.cliqueNum`, `SimpleGraph.indepNum`, and `SimpleGraph.chromaticNumber`. -/
theorem inducedGraphInvariants_univ_eq_mathlib {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedCliqueNum G Finset.univ = G.cliqueNum ∧
      inducedIndepNum G Finset.univ = G.indepNum ∧
      (inducedChromNum G Finset.univ : ℕ∞) = G.chromaticNumber := by
  have hω : inducedCliqueNum G Finset.univ = G.cliqueNum := by
    apply le_antisymm
    · obtain ⟨C, _, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G Finset.univ
      rw [← hcard]
      exact hC.card_le_cliqueNum
    · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
      rw [← hC.card_eq]
      exact card_le_inducedCliqueNum (Finset.subset_univ C) hC.isClique
  have hα : inducedIndepNum G Finset.univ = G.indepNum := by
    apply le_antisymm
    · obtain ⟨I, _, hI, hcard⟩ := exists_indep_card_eq_inducedIndepNum G Finset.univ
      rw [← hcard]
      exact hI.card_le_indepNum
    · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      exact card_le_inducedIndepNum (Finset.subset_univ I) hI.isIndepSet
  have hχ : (inducedChromNum G Finset.univ : ℕ∞) = G.chromaticNumber := by
    have hcol_iff : ∀ k : ℕ,
        (G.induce ((Finset.univ : Finset V) : Set V)).Colorable k ↔ G.Colorable k := by
      intro k
      constructor
      · rintro ⟨c⟩
        exact ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩)
          fun hadj => c.valid hadj⟩
      · rintro ⟨c⟩
        exact ⟨SimpleGraph.Coloring.mk (fun x => c x.val) fun hadj => c.valid hadj⟩
    apply le_antisymm
    · have hfin : G.chromaticNumber ≠ ⊤ :=
        (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top (Fintype.card V))).ne
      have hcol : G.Colorable G.chromaticNumber.toNat :=
        SimpleGraph.colorable_chromaticNumber_of_fintype G
      have hle : inducedChromNum G Finset.univ ≤ G.chromaticNumber.toNat :=
        inducedChromNum_le_of_colorable ((hcol_iff _).2 hcol)
      calc (inducedChromNum G Finset.univ : ℕ∞)
          ≤ (G.chromaticNumber.toNat : ℕ∞) := Nat.cast_le.2 hle
        _ = G.chromaticNumber := ENat.natCast_toNat hfin
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.2
        ((hcol_iff _).1 (colorable_inducedChromNum G Finset.univ))
  exact ⟨hω, hα, hχ⟩

/-- L. Lovász's (1972) vertex replication of `v₀` in `G`, adjoining twin `none` adjacent to
`some v₀` and all neighbors `some u` of `v₀`. -/
@[expose] def replicateVertexGraph {V : Type u} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | some a, none => a = v₀ ∨ G.Adj a v₀
    | none, some b => b = v₀ ∨ G.Adj v₀ b
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h.imp id (fun hadj => hadj.symm)
    · exact h.imp id (fun hadj => hadj.symm)
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- Computable adjacency decidability for `replicateVertexGraph G v₀`. -/
instance instDecidableRelReplicateVertexGraphAdj {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    DecidableRel (replicateVertexGraph G v₀).Adj :=
  fun x y => match x, y with
    | some a, some b => inferInstanceAs (Decidable (G.Adj a b))
    | some a, none => inferInstanceAs (Decidable (a = v₀ ∨ G.Adj a v₀))
    | none, some b => inferInstanceAs (Decidable (b = v₀ ∨ G.Adj v₀ b))
    | none, none => inferInstanceAs (Decidable False)

/-- **L. Lovász's (1972) Replication Lemma.** Replicating any vertex of a perfect graph preserves
Berge perfection. -/
theorem lovasz_replication_isBergePerfect {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsBergePerfect G) (v₀ : V) :
    IsBergePerfect (replicateVertexGraph G v₀) := by
  let G' := replicateVertexGraph G v₀
  intro S
  let S₀ : Finset V := S.biUnion fun o => Option.elim o ∅ singleton
  have hmemS₀ : ∀ a : V, a ∈ S₀ ↔ some a ∈ S := by
    intro a
    simp only [S₀, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, ha⟩
      cases o with
      | none => simp at ha
      | some b =>
        simp only [Option.elim_some, Finset.mem_singleton] at ha
        rwa [ha]
    · intro h
      exact ⟨some a, h, by simp⟩
  by_cases hnone : none ∈ S
  · by_cases hv₀ : some v₀ ∈ S
    · -- Both `none` and `some v₀` lie in `S`.
      have hv₀S₀ : v₀ ∈ S₀ := (hmemS₀ v₀).2 hv₀
      let ω := inducedCliqueNum G S₀
      have hω_pos : 1 ≤ ω := by
        simpa using card_le_inducedCliqueNum (G := G) (S := S₀) (C := {v₀})
          (Finset.singleton_subset_iff.2 hv₀S₀) (by simp)
      have hS₀_sub : S₀.image some ⊆ S := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
        exact (hmemS₀ a).1 ha
      have hω_le : ω ≤ inducedCliqueNum G' S := by
        obtain ⟨C, hCS₀, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G S₀
        have hC'sub : C.image some ⊆ S := (Finset.image_subset_image hCS₀).trans hS₀_sub
        have hC'clq : G'.IsClique ((C.image some : Finset (Option V)) : Set (Option V)) := by
          intro x hx y hy hne
          rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
          exact hC ha hb (fun h => hne (congrArg some h))
        have hcard' : (C.image some).card = ω := by
          rw [Finset.card_image_of_injective _ (Option.some_injective V), hcard]
        rw [← hcard']
        exact card_le_inducedCliqueNum hC'sub hC'clq
      have hcol₀ : (G.induce (S₀ : Set V)).Colorable ω := by
        rw [show ω = inducedChromNum G S₀ from (hG S₀).symm]
        exact colorable_inducedChromNum G S₀
      obtain ⟨c₀⟩ := hcol₀
      by_cases hex : ∃ C ⊆ S₀, G.IsClique (C : Set V) ∧ C.card = ω ∧ v₀ ∈ C
      · -- Case 1: `v₀` lies in some maximum clique `C` of `G[S₀]`.
        obtain ⟨C, hCS₀, hC, hcard, hv₀C⟩ := hex
        let C' : Finset (Option V) := insert none (C.image some)
        have hC'sub : C' ⊆ S :=
          Finset.insert_subset hnone ((Finset.image_subset_image hCS₀).trans hS₀_sub)
        have hC'clq : G'.IsClique (C' : Set (Option V)) := by
          rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          refine ⟨fun x hx y hy hne => ?_, fun y hy _ => ?_⟩
          · rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
            exact hC ha hb (fun h => hne (congrArg some h))
          · rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
            exact (eq_or_ne b v₀).imp id fun hbv => hC hv₀C hb hbv.symm
        have hnone_not : none ∉ C.image some := by simp
        have hC'card : C'.card = ω + 1 := by
          rw [Finset.card_insert_of_notMem hnone_not,
            Finset.card_image_of_injective _ (Option.some_injective V), hcard]
        have hω1_le : ω + 1 ≤ inducedCliqueNum G' S := by
          rw [← hC'card]
          exact card_le_inducedCliqueNum hC'sub hC'clq
        have hcol_sdiff :
            (G'.induce ((S \ ({none} : Finset (Option V)) : Finset (Option V)) : Set (Option V)))
              |>.Colorable ω := by
          refine ⟨SimpleGraph.Coloring.mk (fun x => match x with
            | ⟨none, hx⟩ => ((Finset.mem_sdiff.1 hx).right (Finset.mem_singleton_self none)).elim
            | ⟨some a, ha⟩ => c₀ ⟨a, (hmemS₀ a).2 (Finset.mem_sdiff.1 ha).left⟩) ?_⟩
          rintro ⟨_ | a, hx⟩ ⟨_ | b, hy⟩ hadj
          · exact hadj.elim
          · exact ((Finset.mem_sdiff.1 hx).right (Finset.mem_singleton_self none)).elim
          · exact ((Finset.mem_sdiff.1 hy).right (Finset.mem_singleton_self none)).elim
          · exact c₀.valid (v := ⟨a, (hmemS₀ a).2 (Finset.mem_sdiff.1 hx).left⟩)
              (w := ⟨b, (hmemS₀ b).2 (Finset.mem_sdiff.1 hy).left⟩) hadj
        have hcol' : (G'.induce (S : Set (Option V))).Colorable (ω + 1) :=
          colorable_succ_of_indep_sdiff (I := {none}) (by simp) hcol_sdiff
        exact le_antisymm ((inducedChromNum_le_of_colorable hcol').trans hω1_le)
          (inducedGraphInvariants_basic G' S).right.right.right.left
      · -- Case 2: `v₀` lies in no `ω`-clique of `G[S₀]`.
        let col0 : Fin ω := c₀ ⟨v₀, hv₀S₀⟩
        let I : Finset V := S₀.filter fun a => ∃ ha : a ∈ S₀, c₀ ⟨a, ha⟩ = col0
        let I' : Finset V := I.erase v₀
        -- Every `ω`-clique `C ⊆ S₀` meets `I'` (misses `v₀`, meets color class `col0`).
        have hω_rem : inducedCliqueNum G (S₀ \ I') ≤ ω - 1 := by
          obtain ⟨C, hCsub, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G (S₀ \ I')
          have hCS₀ : C ⊆ S₀ := hCsub.trans Finset.sdiff_subset
          have hCle : C.card ≤ ω := card_le_inducedCliqueNum hCS₀ hC
          by_contra hgt
          have hCeq : C.card = ω := by omega
          have hv₀_notC : v₀ ∉ C := fun hv₀C => hex ⟨C, hCS₀, hC, hCeq, hv₀C⟩
          -- `c₀` maps `C` injectively into `Fin ω`, hence surjectively, hitting `col0`.
          let f : {x // x ∈ C} → Fin ω := fun x => c₀ ⟨x.val, hCS₀ x.prop⟩
          have hfinj : Function.Injective f := by
            intro x y hxy
            by_contra hne
            exact c₀.valid (v := ⟨x.val, hCS₀ x.prop⟩) (w := ⟨y.val, hCS₀ y.prop⟩)
              (hC x.prop y.prop fun h => hne (Subtype.ext h)) hxy
          have hfsurj : Function.Surjective f :=
            ((Fintype.bijective_iff_injective_and_card f).2
              ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_fin, hCeq]⟩).surjective
          obtain ⟨⟨a, haC⟩, ha_col⟩ := hfsurj col0
          have ha_ne : a ≠ v₀ := fun h => hv₀_notC (h ▸ haC)
          have haI' : a ∈ I' := Finset.mem_erase.2 ⟨ha_ne,
            Finset.mem_filter.2 ⟨hCS₀ haC, hCS₀ haC, ha_col⟩⟩
          exact (Finset.mem_sdiff.1 (hCsub haC)).right haI'
        have hcol_rem : (G.induce ((S₀ \ I' : Finset V) : Set V)).Colorable (ω - 1) :=
          inducedChromNum_le_iff.1 (by rw [hG (S₀ \ I')]; exact hω_rem)
        obtain ⟨c₁⟩ := hcol_rem
        -- Properly `ω`-color `G'[S]` using one new color on `I_opt = insert none (I'.image some)`.
        let I_opt : Finset (Option V) := insert none (I'.image some)
        have hnone_nadj : ∀ b ∈ I', ¬ G'.Adj none (some b) := by
          intro b hbI' hadj
          rcases hadj with rfl | hadj
          · exact (Finset.mem_erase.1 hbI').left rfl
          · obtain ⟨hbS₀, hceq⟩ := (Finset.mem_filter.1 (Finset.mem_erase.1 hbI').right).right
            exact c₀.valid (v := ⟨v₀, hv₀S₀⟩) (w := ⟨b, hbS₀⟩) hadj hceq.symm
        have hI_opt_ind : G'.IsIndepSet (I_opt : Set (Option V)) := by
          intro x hx y hy hne hadj
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx' <;>
            rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hy'
          · exact hadj
          · rcases Finset.mem_image.1 hy' with ⟨b, hbI', rfl⟩
            exact hnone_nadj b hbI' hadj
          · rcases Finset.mem_image.1 hx' with ⟨a, haI', rfl⟩
            exact hnone_nadj a haI' hadj.symm
          · rcases Finset.mem_image.1 hx' with ⟨a, haI', rfl⟩
            rcases Finset.mem_image.1 hy' with ⟨b, hbI', rfl⟩
            obtain ⟨haS₀, ha_col⟩ := (Finset.mem_filter.1 (Finset.mem_erase.1 haI').right).right
            obtain ⟨hbS₀, hb_col⟩ := (Finset.mem_filter.1 (Finset.mem_erase.1 hbI').right).right
            exact c₀.valid (v := ⟨a, haS₀⟩) (w := ⟨b, hbS₀⟩) hadj (ha_col.trans hb_col.symm)
        have hmem_rem : ∀ {a : V}, some a ∈ S \ I_opt → a ∈ S₀ \ I' := fun {a} ha =>
          Finset.mem_sdiff.2 ⟨(hmemS₀ a).2 (Finset.mem_sdiff.1 ha).left, fun haI' =>
            (Finset.mem_sdiff.1 ha).right
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haI'))⟩
        have hcol_sdiff :
            (G'.induce ((S \ I_opt : Finset (Option V)) : Set (Option V))).Colorable (ω - 1) := by
          refine ⟨SimpleGraph.Coloring.mk (fun x => match x with
            | ⟨none, hx⟩ => ((Finset.mem_sdiff.1 hx).right (Finset.mem_insert_self _ _)).elim
            | ⟨some a, ha⟩ => c₁ ⟨a, hmem_rem ha⟩) ?_⟩
          rintro ⟨_ | a, hx⟩ ⟨_ | b, hy⟩ hadj
          · exact hadj.elim
          · exact ((Finset.mem_sdiff.1 hx).right (Finset.mem_insert_self _ _)).elim
          · exact ((Finset.mem_sdiff.1 hy).right (Finset.mem_insert_self _ _)).elim
          · exact c₁.valid (v := ⟨a, hmem_rem hx⟩) (w := ⟨b, hmem_rem hy⟩) hadj
        have hcol' : (G'.induce (S : Set (Option V))).Colorable ω := by
          simpa only [Nat.sub_add_cancel hω_pos] using
            colorable_succ_of_indep_sdiff hI_opt_ind hcol_sdiff
        exact le_antisymm ((inducedChromNum_le_of_colorable hcol').trans hω_le)
          (inducedGraphInvariants_basic G' S).right.right.right.left
    · -- `none ∈ S` and `some v₀ ∉ S`: `G'[S]` is isomorphic to `G[insert v₀ S₀]`.
      let T : Finset V := insert v₀ S₀
      let e : {x // x ∈ S} ≃ {y // y ∈ T} :=
        { toFun := fun x => match x with
            | ⟨none, _⟩ => ⟨v₀, Finset.mem_insert_self v₀ S₀⟩
            | ⟨some a, ha⟩ => ⟨a, Finset.mem_insert_of_mem ((hmemS₀ a).2 ha)⟩
          invFun := fun y =>
            if hy : y.val = v₀ then ⟨none, hnone⟩
            else ⟨some y.val, (hmemS₀ y.val).1 ((Finset.mem_insert.1 y.prop).resolve_left hy)⟩
          left_inv := fun x => by
            rcases x with ⟨_ | a, ha⟩
            · simp
            · have hne : a ≠ v₀ := fun h => hv₀ (h ▸ ha)
              simp [hne]
          right_inv := fun y => by
            by_cases hy : y.val = v₀
            · simp only [hy, ↓reduceDIte]
              exact Subtype.ext hy.symm
            · simp [hy] }
      have he_adj : ∀ a b : {x // x ∈ S}, G'.Adj a.val b.val ↔ G.Adj (e a).val (e b).val := by
        intro a b
        rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
        · exact ⟨fun h => h.elim, fun h => (G.loopless.irrefl v₀ h).elim⟩
        · have hbne : b ≠ v₀ := fun h => hv₀ (h ▸ hb)
          change (b = v₀ ∨ G.Adj v₀ b) ↔ G.Adj v₀ b
          simp [hbne]
        · have hane : a ≠ v₀ := fun h => hv₀ (h ▸ ha)
          change (a = v₀ ∨ G.Adj a v₀) ↔ G.Adj a v₀
          simp [hane]
        · rfl
      have ⟨hω_eq, hχ_eq⟩ := inducedInvariants_congr e he_adj
      rw [hχ_eq, hω_eq, hG T]
  · -- `none ∉ S`: `G'[S]` is isomorphic to `G[S₀]`.
    let e : {x // x ∈ S} ≃ {y // y ∈ S₀} :=
      { toFun := fun x => match x with
          | ⟨none, hx⟩ => (hnone hx).elim
          | ⟨some a, ha⟩ => ⟨a, (hmemS₀ a).2 ha⟩
        invFun := fun y => ⟨some y.val, (hmemS₀ y.val).1 y.prop⟩
        left_inv := fun x => by
          rcases x with ⟨_ | a, ha⟩
          · exact (hnone ha).elim
          · rfl
        right_inv := fun y => rfl }
    have he_adj : ∀ a b : {x // x ∈ S}, G'.Adj a.val b.val ↔ G.Adj (e a).val (e b).val := by
      intro a b
      rcases a with ⟨_ | a, ha⟩
      · exact (hnone ha).elim
      · rcases b with ⟨_ | b, hb⟩
        · exact (hnone hb).elim
        · rfl
    have ⟨hω_eq, hχ_eq⟩ := inducedInvariants_congr e he_adj
    rw [hχ_eq, hω_eq, hG S₀]

/-- **L. Lovász's (1972) Product Inequality Characterization (`iff`, via G. S. Gasparian 1996).**
A graph `G` is Berge-perfect iff every finite `S : Finset V` satisfies
`S.card ≤ ω(G[S]) * α(G[S])`. Proved over `ℚ` with zero `Real` imports. -/
theorem lovasz_isBergePerfect_iff_card_le {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBergePerfect G ↔ ∀ S : Finset V, S.card ≤ inducedCliqueNum G S * inducedIndepNum G S := by
  constructor
  · intro hG S
    have hle := (inducedGraphInvariants_basic G S).right.right.right.right.left
    rw [hG S, Nat.mul_comm] at hle
    exact hle
  · intro hbound
    have hmain : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
        inducedChromNum G S = inducedCliqueNum G S := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro S hScard
        by_contra hne
        have hbasic := inducedGraphInvariants_basic G S
        have hωχ : inducedCliqueNum G S ≤ inducedChromNum G S := hbasic.right.right.right.left
        let ω := inducedCliqueNum G S
        let α := inducedIndepNum G S
        have hω_lt_χ : ω < inducedChromNum G S := lt_of_le_of_ne hωχ (Ne.symm hne)
        have hSne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty
          exact hne (hbasic.right.right.left.trans hbasic.left.symm)
        obtain ⟨v_any, hv_any⟩ := hSne
        have hω_pos : 1 ≤ ω := by
          simpa using card_le_inducedCliqueNum (G := G) (S := S) (C := {v_any})
            (Finset.singleton_subset_iff.2 hv_any) (by simp)
        have hα_pos : 1 ≤ α := by
          simpa using card_le_inducedIndepNum (G := G) (S := S) (I := {v_any})
            (Finset.singleton_subset_iff.2 hv_any) (by simp)
        -- Every proper subset `T ⊂ S` satisfies `χ(G[T]) = ω(G[T])`.
        have hproper : ∀ T : Finset V, T ⊂ S → inducedChromNum G T = inducedCliqueNum G T :=
          fun T hTS => ih T.card (hScard ▸ Finset.card_lt_card hTS) T rfl
        -- Criticality: for every independent set `I ⊆ S`, `ω(G[S \ I]) = ω`.
        have hcrit : ∀ I : Finset V, I ⊆ S → G.IsIndepSet (I : Set V) →
            inducedCliqueNum G (S \ I) = ω := by
          intro I hIS hI
          by_cases hIne : I.Nonempty
          · have hss : S \ I ⊂ S := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun heq => ?_⟩
              obtain ⟨x, hxI⟩ := hIne
              have hxS : x ∈ S := hIS hxI
              rw [← heq] at hxS
              exact (Finset.mem_sdiff.1 hxS).right hxI
            have hle : inducedCliqueNum G (S \ I) ≤ ω := inducedCliqueNum_mono Finset.sdiff_subset
            by_contra hne'
            have hlt : inducedCliqueNum G (S \ I) ≤ ω - 1 := by omega
            have hcol : (G.induce ((S \ I : Finset V) : Set V)).Colorable (ω - 1) :=
              inducedChromNum_le_iff.1 (by rw [hproper (S \ I) hss]; exact hlt)
            have hcolS : (G.induce (S : Set V)).Colorable ω := by
              simpa only [Nat.sub_add_cancel hω_pos] using colorable_succ_of_indep_sdiff hI hcol
            exact absurd (inducedChromNum_le_of_colorable hcolS) (not_le_of_gt hω_lt_χ)
          · rw [Finset.not_nonempty_iff_eq_empty] at hIne
            subst hIne
            simp only [Finset.sdiff_empty, ω]
        -- Pick a maximum independent set `A₀ ⊆ S` of size `α`.
        obtain ⟨A₀, hA₀S, hA₀_ind, hA₀_card⟩ := exists_indep_card_eq_inducedIndepNum G S
        let e₀ : Fin α ≃ {x // x ∈ A₀} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hA₀_card)).symm
        -- For each `r : Fin α`, color `S.erase (e₀ r).val` with `ω` colors.
        have hcol_er : ∀ r : Fin α,
            (G.induce ((S.erase (e₀ r).val : Finset V) : Set V)).Colorable ω := by
          intro r
          have hss : S.erase (e₀ r).val ⊂ S := Finset.erase_ssubset (hA₀S (e₀ r).prop)
          have hle : inducedChromNum G (S.erase (e₀ r).val) ≤ ω := by
            rw [hproper _ hss]
            exact inducedCliqueNum_mono (Finset.erase_subset _ S)
          exact inducedChromNum_le_iff.1 hle
        let c_er : ∀ r : Fin α,
            (G.induce ((S.erase (e₀ r).val : Finset V) : Set V)).Coloring (Fin ω) :=
          fun r => Classical.choice (hcol_er r)
        -- Assemble `m = α * ω + 1` independent sets indexed by `ι := Unit ⊕ (Fin α × Fin ω)`.
        let ι := Unit ⊕ (Fin α × Fin ω)
        let B : Fin α → Fin ω → Finset V := fun r t =>
          (S.erase (e₀ r).val).filter fun x =>
            ∃ hx : x ∈ S.erase (e₀ r).val, c_er r ⟨x, hx⟩ = t
        let A : ι → Finset V := fun i => match i with
          | Sum.inl () => A₀
          | Sum.inr (r, t) => B r t
        have hA_sub : ∀ i : ι, A i ⊆ S := by
          rintro (⟨⟩ | ⟨r, t⟩)
          · exact hA₀S
          · exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ S)
        have hA_ind : ∀ i : ι, G.IsIndepSet (A i : Set V) := by
          rintro (⟨⟩ | ⟨r, t⟩)
          · exact hA₀_ind
          · intro x hx y hy _ hadj
            obtain ⟨hx', hcx⟩ := (Finset.mem_filter.1 hx).right
            obtain ⟨hy', hcy⟩ := (Finset.mem_filter.1 hy).right
            exact (c_er r).valid (v := ⟨x, hx'⟩) (w := ⟨y, hy'⟩) hadj (hcx.trans hcy.symm)
        -- Every vertex `v ∈ S` belongs to exactly `α` sets `A i`.
        have hcover : ∀ v ∈ S, (Finset.univ.filter (fun i : ι => v ∈ A i)).card = α := by
          intro v hvS
          have hsum_nat : (Finset.univ.filter (fun i : ι => v ∈ A i)).card =
              ∑ i : ι, (if v ∈ A i then 1 else 0) := by
            rw [Finset.sum_boole, Nat.cast_id]
          rw [hsum_nat, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
          have hinner : ∀ r : Fin α,
              ∑ t : Fin ω, (if v ∈ B r t then 1 else 0) =
                if v = (e₀ r).val then 0 else 1 := by
            intro r
            by_cases hve : v = (e₀ r).val
            · simp only [hve, ↓reduceIte]
              refine Finset.sum_eq_zero fun t _ => ?_
              have hnot : (e₀ r).val ∉ B r t := fun h =>
                (Finset.mem_erase.1 (Finset.mem_filter.1 h).left).left rfl
              simp only [hnot, ↓reduceIte]
            · simp only [hve, ↓reduceIte]
              have hve' : v ∈ S.erase (e₀ r).val := Finset.mem_erase.2 ⟨hve, hvS⟩
              let t₀ : Fin ω := c_er r ⟨v, hve'⟩
              rw [Finset.sum_eq_single t₀]
              · have hmem : v ∈ B r t₀ := Finset.mem_filter.2 ⟨hve', hve', rfl⟩
                simp only [hmem, ↓reduceIte]
              · intro t _ htne
                have hnot : v ∉ B r t := fun h => by
                  obtain ⟨_, hceq⟩ := (Finset.mem_filter.1 h).right
                  exact htne hceq.symm
                simp only [hnot, ↓reduceIte]
              · intro h; exact (h (Finset.mem_univ t₀)).elim
          simp_rw [A, hinner]
          by_cases hvA₀ : v ∈ A₀
          · simp only [hvA₀, ↓reduceIte]
            let r₀ : Fin α := e₀.symm ⟨v, hvA₀⟩
            have hcond : ∀ r : Fin α, (v = (e₀ r).val) ↔ r = r₀ := fun r =>
              ⟨fun h => (e₀.symm_apply_eq.2 (Subtype.ext h)).symm,
               fun h => h ▸ (congrArg Subtype.val (e₀.apply_symm_apply ⟨v, hvA₀⟩)).symm⟩
            have hsum_r : ∑ r : Fin α, (if v = (e₀ r).val then 0 else 1) = α - 1 := by
              have h0 : (if v = (e₀ r₀).val then 0 else 1) = 0 := by
                simp only [(hcond r₀).2 rfl, ↓reduceIte]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), h0, zero_add]
              calc ∑ r ∈ Finset.univ.erase r₀, (if v = (e₀ r).val then 0 else 1)
                  = ∑ _r ∈ Finset.univ.erase r₀, 1 := Finset.sum_congr rfl fun r hr => by
                      have hne' : v ≠ (e₀ r).val :=
                        fun h => (Finset.mem_erase.1 hr).left ((hcond r).1 h)
                      simp only [hne', ↓reduceIte]
                _ = α - 1 := by
                    rw [Finset.sum_const, smul_eq_mul, mul_one,
                      Finset.card_erase_of_mem (Finset.mem_univ r₀),
                      Finset.card_univ, Fintype.card_fin]
            rw [hsum_r]; omega
          · simp only [hvA₀, ↓reduceIte, zero_add]
            have hne_all : ∀ r : Fin α, v ≠ (e₀ r).val := fun r h => hvA₀ (h ▸ (e₀ r).prop)
            calc ∑ r : Fin α, (if v = (e₀ r).val then 0 else 1)
                = ∑ _r : Fin α, 1 :=
                  Finset.sum_congr rfl fun r _ => by simp only [hne_all r, ↓reduceIte]
              _ = α := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        -- For each `i : ι`, pick an `ω`-clique `K i ⊆ S \ A i`.
        have hexK : ∀ i : ι, ∃ K ⊆ S \ A i, G.IsClique (K : Set V) ∧ K.card = ω := by
          intro i
          obtain ⟨K, hKsub, hK, hKcard⟩ := exists_clique_card_eq_inducedCliqueNum G (S \ A i)
          rw [hcrit (A i) (hA_sub i) (hA_ind i)] at hKcard
          exact ⟨K, hKsub, hK, hKcard⟩
        choose K hK_sub hK_clq hK_card using hexK
        -- Compute `|A i ∩ K j|`: `0` if `i = j`, and `1` if `i ≠ j`.
        have hAK_diag : ∀ j : ι, (A j ∩ K j).card = 0 := by
          intro j
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv
          exact (Finset.mem_sdiff.1 (hK_sub j (Finset.mem_inter.1 hv).right)).right
            (Finset.mem_inter.1 hv).left
        have hAK_le1 : ∀ i j : ι, (A i ∩ K j).card ≤ 1 := by
          intro i j
          rw [Finset.inter_comm]
          exact SimpleGraph.card_inter_le_one_of_isClique_of_isIndepSet (hK_clq j) (hA_ind i)
        have hcard_ι : Fintype.card ι = α * ω + 1 := by
          rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, Nat.add_comm]
        have hAK_off : ∀ i j : ι, i ≠ j → (A i ∩ K j).card = 1 := by
          intro i₀ j hij
          have hsum_all : ∑ i : ι, (A i ∩ K j).card = ω * α := by
            have h1 : ∀ i : ι, (A i ∩ K j).card = ∑ v ∈ K j, (if v ∈ A i then 1 else 0) := by
              intro i
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_boole, Nat.cast_id]
            simp_rw [h1]
            rw [Finset.sum_comm]
            calc ∑ v ∈ K j, ∑ i : ι, (if v ∈ A i then 1 else 0)
                = ∑ v ∈ K j, (Finset.univ.filter (fun i : ι => v ∈ A i)).card :=
                  Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_boole, Nat.cast_id]
              _ = ∑ _v ∈ K j, α := Finset.sum_congr rfl fun v hv =>
                  hcover v (Finset.sdiff_subset (hK_sub j hv))
              _ = ω * α := by rw [Finset.sum_const, smul_eq_mul, hK_card j]
          have hsum_er : ∑ i ∈ Finset.univ.erase j, (A i ∩ K j).card = ω * α := by
            have := Finset.add_sum_erase Finset.univ (fun i => (A i ∩ K j).card)
              (Finset.mem_univ j)
            rw [hAK_diag j, zero_add] at this
            rw [this, hsum_all]
          by_contra hne1
          have h0 : (A i₀ ∩ K j).card = 0 := by have := hAK_le1 i₀ j; omega
          have hi₀_mem : i₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.2 ⟨hij, Finset.mem_univ i₀⟩
          have hsplit := Finset.add_sum_erase (Finset.univ.erase j)
            (fun i => (A i ∩ K j).card) hi₀_mem
          rw [h0, zero_add] at hsplit
          have hle_rem : ∑ i ∈ (Finset.univ.erase j).erase i₀, (A i ∩ K j).card ≤
              ((Finset.univ.erase j).erase i₀).card := by
            calc ∑ i ∈ (Finset.univ.erase j).erase i₀, (A i ∩ K j).card
                ≤ ∑ _i ∈ (Finset.univ.erase j).erase i₀, 1 :=
                  Finset.sum_le_sum fun i _ => hAK_le1 i j
              _ = ((Finset.univ.erase j).erase i₀).card := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hcard_er2 : ((Finset.univ.erase j).erase i₀).card = α * ω - 1 := by
            rw [Finset.card_erase_of_mem hi₀_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, hcard_ι]
            omega
          have hlt : ω * α ≤ α * ω - 1 := by
            rw [← hsum_er, ← hsplit, ← hcard_er2]
            exact hle_rem
          have hmul_pos : 1 ≤ α * ω := Nat.mul_pos hα_pos hω_pos
          rw [Nat.mul_comm] at hlt
          omega
        -- Build `{0, 1}` incidence matrices over `ℚ`: `M * Nᵀ = J - 1`.
        let M : Matrix ι {v // v ∈ S} ℚ := Matrix.of fun i v => if v.val ∈ A i then 1 else 0
        let N : Matrix ι {v // v ∈ S} ℚ := Matrix.of fun j v => if v.val ∈ K j then 1 else 0
        let J : Matrix ι ι ℚ := Matrix.of fun _ _ => 1
        have hMN : M * N.transpose = J - 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.sub_apply, Matrix.one_apply, M, N, J]
          have hsum_q : (∑ v : {v // v ∈ S},
              (if v.val ∈ A i then (1 : ℚ) else 0) * (if v.val ∈ K j then 1 else 0)) =
              ((A i ∩ K j).card : ℚ) := by
            have h1 : ∀ v : {v // v ∈ S},
                (if v.val ∈ A i then (1 : ℚ) else 0) * (if v.val ∈ K j then 1 else 0) =
                  if v.val ∈ A i ∩ K j then 1 else 0 := by
              intro v
              by_cases h1 : v.val ∈ A i <;> by_cases h2 : v.val ∈ K j <;>
                simp only [h1, h2, Finset.mem_inter, and_self, and_false, false_and, ↓reduceIte,
                  mul_one, mul_zero]
            simp_rw [h1]
            rw [Finset.sum_boole]
            congr 1
            have hsub : A i ∩ K j ⊆ S := Finset.inter_subset_left.trans (hA_sub i)
            have hbi : (Finset.univ.filter (fun v : {v // v ∈ S} => v.val ∈ A i ∩ K j)).image
                Subtype.val = A i ∩ K j := by
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv, hxv⟩ => hxv ▸ hv, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
            exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans
              (congrArg Finset.card hbi)
          rw [hsum_q]
          by_cases hij : i = j
          · subst hij
            rw [hAK_diag i, Nat.cast_zero]
            simp only [↓reduceIte, sub_self]
          · rw [hAK_off i j hij, Nat.cast_one]
            simp only [hij, ↓reduceIte, sub_zero]
        -- Invert `J - 1` explicitly over `ℚ` via `R = ((α * ω : ℚ)⁻¹) • J - 1`.
        let c : ℚ := ((α * ω : ℕ) : ℚ)
        have hc_ne : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.mul_pos hα_pos hω_pos))
        let R : Matrix ι ι ℚ := c⁻¹ • J - 1
        have hRJ : R * (J - 1) = 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.of_apply, smul_eq_mul, mul_one, R, J]
          have hsum1 : ∑ k : ι, (c⁻¹ - if i = k then (1 : ℚ) else 0) *
              (1 - if k = j then (1 : ℚ) else 0) =
              (∑ _k : ι, c⁻¹) - (∑ k : ι, if k = j then c⁻¹ else 0) -
              (∑ k : ι, if i = k then (1 : ℚ) else 0) +
              (∑ k : ι, (if i = k then (1 : ℚ) else 0) * (if k = j then 1 else 0)) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hkj : k = j
            · simp only [hkj, ↓reduceIte, sub_self, mul_zero, mul_one, sub_self, zero_sub,
                neg_add_cancel]
            · simp only [hkj, ↓reduceIte, sub_zero, mul_one, mul_zero, add_zero]
          rw [hsum1]
          have hcard_q : (Fintype.card ι : ℚ) = c + 1 := by
            rw [hcard_ι, Nat.cast_add, Nat.cast_one]
          have hdiag : ∑ k : ι,
              (if i = k then (1 : ℚ) else 0) * (if k = j then 1 else 0) =
              if i = j then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero]
            · intro k _ hki; simp only [Ne.symm hki, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          have hsum_j : ∑ k : ι, (if k = j then c⁻¹ else 0) = c⁻¹ := by
            rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
          have hsum_i : ∑ k : ι, (if i = k then (1 : ℚ) else 0) = 1 := by
            rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
          have hsum_c : (∑ _k : ι, c⁻¹) = (c + 1) * c⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q]
          rw [hsum_c, hsum_j, hsum_i, hdiag, add_mul, one_mul, mul_inv_cancel₀ hc_ne]
          ring
        -- `N.transpose.mulVecLin : (ι → ℚ) →ₗ[ℚ] ({v // v ∈ S} → ℚ)` is injective.
        have hinj : Function.Injective (Matrix.mulVecLin N.transpose) := by
          intro x y hxy
          simp only [Matrix.mulVecLin_apply] at hxy
          have h1 := congrArg (Matrix.mulVec (R * M)) hxy
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hMN, hRJ,
            Matrix.one_mulVec, Matrix.one_mulVec] at h1
          exact h1
        have hdim := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, hcard_ι] at hdim
        have hSbound : S.card ≤ ω * α := hbound S
        have hcomm : ω * α = α * ω := Nat.mul_comm ω α
        omega
    intro S
    exact hmain S.card S rfl

/-- **L. Lovász's (1972) Perfect Graph Theorem (`0 Real`, `0 noncomputable`).** A simple graph is
Berge-perfect iff its complement is Berge-perfect. -/
theorem lovasz_perfect_graph_theorem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBergePerfect G ↔ IsBergePerfect Gᶜ := by
  rw [lovasz_isBergePerfect_iff_card_le G, lovasz_isBergePerfect_iff_card_le Gᶜ]
  refine forall_congr' fun S => ?_
  have hbasic := inducedGraphInvariants_basic G S
  rw [hbasic.right.right.right.right.right.left, hbasic.right.right.right.right.right.right,
    Nat.mul_comm]

/-! ### 3. Classical perfect classes, Földes–Hammer split graphs, interval graphs, & odd holes -/

/-- **Perfection of all chordal and co-chordal graphs** (yielding minimum clique cover `= α`). -/
theorem chordal_and_cochordal_isBergePerfect {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsChordalGraph G) :
    IsBergePerfect G ∧ IsBergePerfect Gᶜ ∧
      ∀ S : Finset V, inducedChromNum Gᶜ S = inducedIndepNum G S := by
  have hperf : IsBergePerfect G := by
    have hmain : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
        inducedChromNum G S = inducedCliqueNum G S := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro S hScard
        by_cases hSne : S.Nonempty
        · -- `G.induce (S : Set V)` is a finite chordal graph, so `S` has a simplicial vertex `v`.
          let H : SimpleGraph {x // x ∈ S} := G.induce (S : Set V)
          have hH : IsChordalGraph H := isChordalGraph_induce hG (S : Set V)
          have huniv_ne : (Finset.univ : Finset {x // x ∈ S}).Nonempty := by
            obtain ⟨x, hx⟩ := hSne
            exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
          obtain ⟨v, -, hv_simp⟩ :=
            ((dirac_fulkerson_gross_chordal_iff H).right.1 hH) Finset.univ huniv_ne
          -- `insert v.val N` is a clique in `S`, so `N.card < ω(G[S])`.
          let N : Finset V := (S.erase v.val).filter (G.Adj v.val)
          have hv_notN : v.val ∉ N := fun h =>
            (Finset.mem_erase.1 (Finset.mem_filter.1 h).left).left rfl
          have hclq_sub : insert v.val N ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hxN
            · exact v.prop
            · exact Finset.mem_of_mem_erase (Finset.mem_filter.1 hxN).left
          have hclq : G.IsClique ((insert v.val N : Finset V) : Set V) := by
            rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            refine ⟨fun x hx y hy hne => ?_, fun y hy _ => (Finset.mem_filter.1 hy).right⟩
            have hxS := Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).left
            have hyS := Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).left
            exact hv_simp.right ⟨x, hxS⟩ (Finset.mem_univ _) ⟨y, hyS⟩ (Finset.mem_univ _)
              (Finset.mem_filter.1 hx).right (Finset.mem_filter.1 hy).right
              (fun h => hne (congrArg Subtype.val h))
          let ω := inducedCliqueNum G S
          have hN_lt_ω : N.card < ω := by
            have hle := card_le_inducedCliqueNum hclq_sub hclq
            rw [Finset.card_insert_of_notMem hv_notN] at hle
            exact hle
          -- Color `S.erase v.val` using `ω` colors by IH.
          have her_card : (S.erase v.val).card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem v.prop
          have hcol_er : (G.induce ((S.erase v.val : Finset V) : Set V)).Colorable ω := by
            have hle : inducedChromNum G (S.erase v.val) ≤ ω := by
              rw [ih _ her_card (S.erase v.val) rfl]
              exact inducedCliqueNum_mono (Finset.erase_subset v.val S)
            exact inducedChromNum_le_iff.1 hle
          obtain ⟨c⟩ := hcol_er
          -- Pick a color in `Fin ω` unused on `N`.
          let used : Finset (Fin ω) := N.attach.image fun x =>
            c ⟨x.val, (Finset.mem_filter.1 x.prop).left⟩
          have hused_lt : used.card < (Finset.univ : Finset (Fin ω)).card := by
            have h1 : used.card ≤ N.attach.card := Finset.card_image_le
            rw [Finset.card_attach] at h1
            rw [Finset.card_univ, Fintype.card_fin]
            exact lt_of_le_of_lt h1 hN_lt_ω
          obtain ⟨col, -, hcol_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
          have hcolS : (G.induce (S : Set V)).Colorable ω := by
            refine ⟨SimpleGraph.Coloring.mk (fun x =>
              if hxv : x.val = v.val then col
              else c ⟨x.val, Finset.mem_erase.2 ⟨hxv, x.prop⟩⟩) ?_⟩
            intro x y hadj heq
            dsimp at heq
            by_cases hxv : x.val = v.val <;> by_cases hyv : y.val = v.val <;>
              simp only [hxv, hyv, ↓reduceDIte] at heq
            · exact G.ne_of_adj hadj (hxv.trans hyv.symm)
            · have hyN : y.val ∈ N := Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hyv, y.prop⟩, hxv ▸ hadj⟩
              exact hcol_not_used
                (Finset.mem_image.2 ⟨⟨y.val, hyN⟩, Finset.mem_attach _ _, heq.symm⟩)
            · have hxN : x.val ∈ N := Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hxv, x.prop⟩, hyv ▸ hadj.symm⟩
              exact hcol_not_used (Finset.mem_image.2 ⟨⟨x.val, hxN⟩, Finset.mem_attach _ _, heq⟩)
            · exact c.valid (v := ⟨x.val, Finset.mem_erase.2 ⟨hxv, x.prop⟩⟩)
                (w := ⟨y.val, Finset.mem_erase.2 ⟨hyv, y.prop⟩⟩) hadj heq
          exact le_antisymm (inducedChromNum_le_of_colorable hcolS)
            (inducedGraphInvariants_basic G S).right.right.right.left
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          subst hSne
          have hbasic := inducedGraphInvariants_basic G ∅
          exact hbasic.right.right.left.trans hbasic.left.symm
    intro S
    exact hmain S.card S rfl
  have hperf_compl : IsBergePerfect Gᶜ := (lovasz_perfect_graph_theorem G).1 hperf
  refine ⟨hperf, hperf_compl, fun S => ?_⟩
  rw [hperf_compl S]
  exact (inducedGraphInvariants_basic G S).right.right.right.right.right.left

/-- **Perfection of all bipartite and co-bipartite graphs.** -/
theorem bipartite_and_cobipartite_isBergePerfect {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Colorable 2) :
    IsBergePerfect G ∧ IsBergePerfect Gᶜ := by
  obtain ⟨c⟩ := hG
  have hperf : IsBergePerfect G := by
    intro S
    by_cases hSne : S.Nonempty
    · by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
        have hne : x ≠ y := G.ne_of_adj hxy
        have hclq : G.IsClique (({x, y} : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hxy
          · exact hxy.symm
          · exact (hab rfl).elim
        have hsub : ({x, y} : Finset V) ⊆ S :=
          Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
        have h2_le_ω : 2 ≤ inducedCliqueNum G S := by
          have := card_le_inducedCliqueNum hsub hclq
          rwa [Finset.card_pair hne] at this
        have hχ_le_2 : inducedChromNum G S ≤ 2 :=
          inducedChromNum_le_of_colorable
            ⟨SimpleGraph.Coloring.mk (fun v => c v.val) fun hadj => c.valid hadj⟩
        exact le_antisymm (hχ_le_2.trans h2_le_ω)
          (inducedGraphInvariants_basic G S).right.right.right.left
      · obtain ⟨v, hv⟩ := hSne
        have h1_le_ω : 1 ≤ inducedCliqueNum G S := by
          simpa using card_le_inducedCliqueNum (G := G) (S := S) (C := {v})
            (Finset.singleton_subset_iff.2 hv) (by simp)
        have hχ_le_1 : inducedChromNum G S ≤ 1 :=
          inducedChromNum_le_of_colorable
            ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, Nat.zero_lt_one⟩)
              fun {u v} hadj _ => hedge ⟨u.val, u.prop, v.val, v.prop, hadj⟩⟩
        exact le_antisymm (hχ_le_1.trans h1_le_ω)
          (inducedGraphInvariants_basic G S).right.right.right.left
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have hbasic := inducedGraphInvariants_basic G ∅
      exact hbasic.right.right.left.trans hbasic.left.symm
  exact ⟨hperf, (lovasz_perfect_graph_theorem G).1 hperf⟩

/-- Poset comparability graph: admits an irreflexive transitive orientation. -/
@[expose] def IsComparabilityGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ R : V → V → Prop,
    (∀ x : V, ¬ R x x) ∧
    (∀ x y z : V, R x y → R y z → R x z) ∧
    (∀ x y : V, G.Adj x y ↔ R x y ∨ R y x)

/-- **Perfection of all comparability and co-comparability graphs** (L. Mirsky 1971 via
`exists_antichain_coloring_iff` & R. P. Dilworth 1950 via Lovász's Perfect Graph Theorem). -/
theorem comparability_and_cocomparability_isBergePerfect {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsComparabilityGraph G) :
    IsBergePerfect G ∧ IsBergePerfect Gᶜ := by
  obtain ⟨R, hirr, htrans, hadj⟩ := hG
  have hasym : ∀ x y : V, R x y → ¬ R y x := fun x y hxy hyx => hirr x (htrans x y x hxy hyx)
  have hperf : IsBergePerfect G := by
    intro S
    let instPO : PartialOrder (S : Set V) :=
      { le := fun a b => a = b ∨ R a.val b.val
        lt := fun a b => R a.val b.val
        le_refl := fun _ => Or.inl rfl
        le_trans := fun _ _ _ hab hbc => by
          rcases hab with rfl | hab
          · exact hbc
          · rcases hbc with rfl | hbc
            · exact Or.inr hab
            · exact Or.inr (htrans _ _ _ hab hbc)
        lt_iff_le_not_ge := fun a b =>
          ⟨fun h => ⟨Or.inr h, fun h' => h'.elim (fun e => hirr _ (e ▸ h)) (hasym _ _ h)⟩,
           fun ⟨h1, h2⟩ => h1.resolve_left fun e => h2 (Or.inl e.symm)⟩
        le_antisymm := fun a b hab hba =>
          hab.elim id fun h1 => hba.elim Eq.symm fun h2 => (hasym _ _ h1 h2).elim }
    have hchain : ∀ C : Finset (S : Set V),
        IsChain instPO.le (C : Set (S : Set V)) → C.card ≤ inducedCliqueNum G S := by
      intro C hC
      obtain ⟨hC'sub, hC'clq⟩ := isClique_map_subtype_val (G := G) (K' := C) fun a ha b hb hab => by
        rcases hC ha hb hab with (rfl | hR) | (rfl | hR)
        · exact (hab rfl).elim
        · exact (hadj a.val b.val).2 (Or.inl hR)
        · exact (hab rfl).elim
        · exact (hadj a.val b.val).2 (Or.inr hR)
      simpa only [Finset.card_map] using card_le_inducedCliqueNum hC'sub hC'clq
    obtain ⟨f, hf⟩ := (@exists_antichain_coloring_iff (S : Set V) instPO _ _).2 hchain
    have hcol : (G.induce (S : Set V)).Colorable (inducedCliqueNum G S) := by
      refine ⟨SimpleGraph.Coloring.mk f fun {x y} hxy => ?_⟩
      intro hfx
      have hne : x ≠ y := fun h => G.ne_of_adj hxy (congrArg Subtype.val h)
      rcases (hadj x.val y.val).1 hxy with hR | hR
      · exact hf (f x) rfl hfx.symm hne (Or.inr hR)
      · exact hf (f x) hfx.symm rfl hne.symm (Or.inr hR)
    exact le_antisymm (inducedChromNum_le_of_colorable hcol)
      (inducedGraphInvariants_basic G S).right.right.right.left
  exact ⟨hperf, (lovasz_perfect_graph_theorem G).1 hperf⟩

/-- Split graph: vertex partition into a finite clique `C : Finset V` and an independent set
`V \ C`. -/
@[expose] def IsSplitGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ C : Finset V,
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
    (∀ x : V, x ∉ C → ∀ y : V, y ∉ C → ¬ G.Adj x y)

/-- Absence of an induced `2 K_2` (two vertex-disjoint edges with no crossing edges). -/
@[expose] def IsTwoK2Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → G.Adj a b → G.Adj c d →
      G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

private theorem isInducedHole_four {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj b d) :
    IsInducedHole G [a, b, c, d] :=
  isInducedHole_of_lt (by simp)
      (by simp [hab, hac, had, hbc, hbd, hcd]) fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij; simp only [List.length_cons, List.length_nil] at hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, false_and, true_and, or_false, or_true,
        and_self, e1, e2, e3, e4.symm, n1, n2, iff_self]

private theorem isInducedHole_five {V : Type u} {G : SimpleGraph V} {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj b d) (n4 : ¬ G.Adj b e)
    (n5 : ¬ G.Adj c e) :
    IsInducedHole G [a, b, c, d, e] :=
  isInducedHole_of_lt (by simp)
      (by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]) fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij; simp only [List.length_cons, List.length_nil] at hi hj
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;>
      first | omega | simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, false_and, true_and, or_false, or_true,
        and_self, e1, e2, e3, e4, e5.symm, n1, n2, n3, n4, n5, iff_self]

private theorem isChordalGraph_of_isSplitGraph {V : Type u} {G : SimpleGraph V}
    (hsplit : IsSplitGraph G) : IsChordalGraph G := by
  obtain ⟨C, hC_clq, hC_ind⟩ := hsplit
  intro L hL
  have hlen : 4 ≤ L.length := hL.left
  have hconsec : ∀ i : Fin L.length,
      L[i.val]'i.isLt ∈ C ∨
        L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ C := by
    intro i
    by_contra hneither
    push Not at hneither
    exact hC_ind _ hneither.left _ hneither.right (hole_adj_next hL i)
  have hconsec_succ : ∀ (i j : Fin L.length), i.val + 1 = j.val →
      L[i.val]'i.isLt ∈ C ∨ L[j.val]'j.isLt ∈ C := by
    intro i j hij
    have hmod : (i.val + 1) % L.length = j.val := by rw [hij, Nat.mod_eq_of_lt j.isLt]
    simpa only [hmod] using hconsec i
  have hnonadj_lt : ∀ (i j : Fin L.length), i.val + 1 < j.val →
      ¬ (i.val = 0 ∧ j.val + 1 = L.length) →
      ¬ (L[i.val]'i.isLt ∈ C ∧ L[j.val]'j.isLt ∈ C) := by
    intro i j hgap hwrap ⟨hiC, hjC⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    exact hole_not_adj_of_lt hL hgap hwrap (hC_clq _ hiC _ hjC (hole_getElem_ne hL hij))
  let i0 : Fin L.length := ⟨0, by omega⟩
  let i1 : Fin L.length := ⟨1, by omega⟩
  let i2 : Fin L.length := ⟨2, by omega⟩
  let i3 : Fin L.length := ⟨3, by omega⟩
  have h01 := hconsec_succ i0 i1 rfl
  have h12 := hconsec_succ i1 i2 rfl
  have h23 := hconsec_succ i2 i3 rfl
  have hnot02 := hnonadj_lt i0 i2 (by dsimp only [i0, i2]; omega) (by dsimp only [i0, i2]; omega)
  have hnot13 := hnonadj_lt i1 i3 (by dsimp only [i1, i3]; omega) (by dsimp only [i1, i3]; omega)
  by_cases h4 : L.length = 4
  · have h30 : L[i3.val]'i3.isLt ∈ C ∨ L[i0.val]'i0.isLt ∈ C := by
      have hmod : (i3.val + 1) % L.length = i0.val := by dsimp only [i3, i0]; rw [h4]
      simpa only [hmod] using hconsec i3
    rcases h01 with h0 | h1
    · exact h23.elim (fun h2 => hnot02 ⟨h0, h2⟩) fun h3 =>
        h12.elim (fun h1 => hnot13 ⟨h1, h3⟩) fun h2 => hnot02 ⟨h0, h2⟩
    · exact h23.elim (fun h2 =>
        h30.elim (fun h3 => hnot13 ⟨h1, h3⟩) fun h0 => hnot02 ⟨h0, h2⟩)
        fun h3 => hnot13 ⟨h1, h3⟩
  · have h5 : 5 ≤ L.length := by omega
    let i4 : Fin L.length := ⟨4, by omega⟩
    have h34 := hconsec_succ i3 i4 rfl
    have hnot03 := hnonadj_lt i0 i3 (by dsimp only [i0, i3]; omega) (by dsimp only [i0, i3]; omega)
    have hnot14 := hnonadj_lt i1 i4 (by dsimp only [i1, i4]; omega) (by dsimp only [i1, i4]; omega)
    rcases h01 with h0 | h1
    · exact h23.elim (fun h2 => hnot02 ⟨h0, h2⟩) fun h3 => hnot03 ⟨h0, h3⟩
    · exact h23.elim (fun h2 =>
        h34.elim (fun h3 => hnot13 ⟨h1, h3⟩) fun h4 => hnot14 ⟨h1, h4⟩)
        fun h3 => hnot13 ⟨h1, h3⟩

/-- **S. Földes & P. L. Hammer's (1977) Split Graph Theorem (`iff`).** `G` is a split graph iff
both `G` and `Gᶜ` are chordal iff `G` is `{2 K_2, C_4, C_5}`-free; every split graph is perfect. -/
theorem foldes_hammer_split_graph_iff {V : Type u} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (IsSplitGraph G ↔ IsChordalGraph G ∧ IsChordalGraph Gᶜ) ∧
      (IsSplitGraph G ↔
        IsTwoK2Free G ∧ ∀ L : List V, IsInducedHole G L → L.length ≠ 4 ∧ L.length ≠ 5) ∧
      (IsSplitGraph G → IsBergePerfect G) := by
  cases nonempty_fintype V
  have h12 : IsSplitGraph G → IsChordalGraph G ∧ IsChordalGraph Gᶜ := by
    intro hsplit
    refine ⟨isChordalGraph_of_isSplitGraph hsplit, ?_⟩
    obtain ⟨C, hC_clq, hC_ind⟩ := hsplit
    refine isChordalGraph_of_isSplitGraph ⟨Finset.univ \ C, ?_, ?_⟩
    · intro x hx y hy hne
      exact ⟨hne, hC_ind x (Finset.mem_sdiff.1 hx).right y (Finset.mem_sdiff.1 hy).right⟩
    · intro x hx y hy hpair
      have hxC : x ∈ C := by_contra fun h => hx (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, h⟩)
      have hyC : y ∈ C := by_contra fun h => hy (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, h⟩)
      exact hpair.right (hC_clq x hxC y hyC hpair.left)
  have h23 : IsChordalGraph G ∧ IsChordalGraph Gᶜ →
      IsTwoK2Free G ∧ ∀ L : List V, IsInducedHole G L → L.length ≠ 4 ∧ L.length ≠ 5 := by
    rintro ⟨hG, hGc⟩
    refine ⟨?_, fun L hL => (hG L hL).elim⟩
    intro a b c d hac had hbc hbd hab hcd
    by_contra hno
    push Not at hno
    obtain ⟨hnac, hnad, hnbc, hnbd⟩ := hno
    exact hGc [a, c, b, d] <|
      isInducedHole_four hac (G.ne_of_adj hab) had hbc.symm (G.ne_of_adj hcd) hbd
        ⟨hac, hnac⟩ ⟨hbc.symm, fun h => hnbc h.symm⟩ ⟨hbd, hnbd⟩
        ⟨had.symm, fun h => hnad h.symm⟩ (fun h => h.right hab) (fun h => h.right hcd)
  have h31 : (IsTwoK2Free G ∧ ∀ L : List V, IsInducedHole G L → L.length ≠ 4 ∧ L.length ≠ 5) →
      IsSplitGraph G := by
    rintro ⟨h2k2, hno45⟩
    let ω := inducedCliqueNum G Finset.univ
    let deg : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
    let degSum : Finset V → ℕ := fun C => ∑ c ∈ C, deg c
    let maxCliques : Finset (Finset V) :=
      Finset.univ.filter fun C : Finset V =>
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧ C.card = ω
    have hmax_ne : maxCliques.Nonempty := by
      obtain ⟨C, _, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum G Finset.univ
      exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ C, fun x hx y hy hne => hC hx hy hne, hcard⟩⟩
    obtain ⟨C, hCmem, hCdeg_max⟩ := Finset.exists_max_image maxCliques degSum hmax_ne
    have hCclq : G.IsClique (C : Set V) := fun x hx y hy hne =>
      (Finset.mem_filter.1 hCmem).right.left x hx y hy hne
    have hCcard : C.card = ω := (Finset.mem_filter.1 hCmem).right.right
    have hnot_all_adj : ∀ v : V, v ∉ C → ∃ a ∈ C, ¬ G.Adj v a := by
      intro v hvC
      by_contra hall
      push Not at hall
      have hins_clq : G.IsClique ((insert v C : Finset V) : Set V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hCclq, fun y hy _ => hall y hy⟩
      have hle := card_le_inducedCliqueNum (Finset.subset_univ (insert v C)) hins_clq
      rw [Finset.card_insert_of_notMem hvC, hCcard] at hle
      omega
    -- Core asymmetric case: `x, y ∉ C`, `G.Adj x y`, `a, b ∈ C`, `a ≠ b`,
    -- `¬ G.Adj x a`, `¬ G.Adj y b`, `G.Adj x b`, `¬ G.Adj y a` yields contradiction.
    have hstep : ∀ x y a b : V, x ∉ C → y ∉ C → G.Adj x y →
        a ∈ C → b ∈ C → a ≠ b → ¬ G.Adj x a → ¬ G.Adj y b → G.Adj x b → ¬ G.Adj y a → False := by
      intro x y a b hxC hyC hxy haC hbC hab hxa hyb hxb hya
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hxa_ne : x ≠ a := fun h => hxC (h ▸ haC)
      have hxb_ne : x ≠ b := fun h => hxC (h ▸ hbC)
      have hya_ne : y ≠ a := fun h => hyC (h ▸ haC)
      have hyb_ne : y ≠ b := fun h => hyC (h ▸ hbC)
      by_cases hex2 : ∃ a₂ ∈ C, a₂ ≠ a ∧ ¬ G.Adj x a₂
      · obtain ⟨a₂, ha₂C, ha₂a, hxa₂⟩ := hex2
        have ha₂b : a₂ ≠ b := fun h => hxa₂ (h ▸ hxb)
        have hxa₂_ne : x ≠ a₂ := fun h => hxC (h ▸ ha₂C)
        have hya₂_ne : y ≠ a₂ := fun h => hyC (h ▸ ha₂C)
        by_cases hya₂ : G.Adj y a₂
        · exact (hno45 [x, y, a₂, b] <|
            isInducedHole_four hxy_ne hxa₂_ne hxb_ne hya₂_ne hyb_ne ha₂b
              hxy hya₂ (hCclq ha₂C hbC ha₂b) hxb.symm hxa₂ hyb).left rfl
        · rcases h2k2 x y a a₂ hxa_ne hxa₂_ne hya_ne hya₂_ne hxy (hCclq haC ha₂C ha₂a.symm) with
            h | h | h | h
          · exact hxa h
          · exact hxa₂ h
          · exact hya h
          · exact hya₂ h
      · push Not at hex2
        -- Every `c ∈ C.erase a` is adjacent to `x`, so `C' = insert x (C.erase a)` is a max clique.
        let C' : Finset V := insert x (C.erase a)
        have hx_not_er : x ∉ C.erase a := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC'clq : G.IsClique (C' : Set V) := by
          rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hCclq.subset (Finset.coe_subset.2 (Finset.erase_subset a C)),
            fun v hv _ => hex2 v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.1 hv).left⟩
        have hC'card : C'.card = ω := by
          rw [Finset.card_insert_of_notMem hx_not_er, Finset.card_erase_of_mem haC, hCcard]
          have hpos : 1 ≤ ω := hCcard ▸ Finset.card_pos.2 ⟨a, haC⟩
          omega
        have hdeg_le : degSum C' ≤ degSum C :=
          hCdeg_max C' (Finset.mem_filter.2
            ⟨Finset.mem_univ C', fun u hu v hv => hC'clq hu hv, hC'card⟩)
        have hdeg_C' : degSum C' = deg x + degSum (C.erase a) := Finset.sum_insert hx_not_er
        have hdeg_C : degSum C = deg a + degSum (C.erase a) := (Finset.add_sum_erase C deg haC).symm
        have hdeg_xa : deg x ≤ deg a := by omega
        -- Since `y ∈ N(x) \ N(a)` and `deg x ≤ deg a`, `N(a) \ N(x)` must be nonempty!
        have hex_z : ∃ z : V, G.Adj a z ∧ ¬ G.Adj x z := by
          by_contra hsub
          push Not at hsub
          have hss : Finset.univ.filter (G.Adj a) ⊂ Finset.univ.filter (G.Adj x) := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw =>
              Finset.mem_filter.2 ⟨Finset.mem_univ w, hsub w (Finset.mem_filter.1 hw).right⟩,
              fun heq => ?_⟩
            have hy_in : y ∈ Finset.univ.filter (G.Adj x) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ y, hxy⟩
            rw [← heq] at hy_in
            exact hya (Finset.mem_filter.1 hy_in).right.symm
          exact absurd (Finset.card_lt_card hss) (not_lt_of_ge hdeg_xa)
        obtain ⟨z, haz, hxz⟩ := hex_z
        have hzC : z ∉ C := fun hzC => by
          by_cases hza : z = a
          · exact G.loopless.irrefl a (hza ▸ haz)
          · exact hxz (hex2 z hzC hza)
        have hzx_ne : z ≠ x := fun h => hxa (h ▸ haz.symm)
        have hzy_ne : z ≠ y := fun h => hya (h ▸ haz.symm)
        have hza_ne : z ≠ a := G.ne_of_adj haz.symm
        obtain ⟨c, hcC, hzc⟩ := hnot_all_adj z hzC
        have hca : c ≠ a := fun h => hzc (h ▸ haz.symm)
        have hxc : G.Adj x c := hex2 c hcC hca
        have hac : G.Adj a c := hCclq haC hcC hca.symm
        have hxc_ne : x ≠ c := fun h => hxC (h ▸ hcC)
        have hyc_ne : y ≠ c := fun h => hyC (h ▸ hcC)
        have hzc_ne : z ≠ c := fun h => hzC (h ▸ hcC)
        by_cases hyz : G.Adj y z
        · by_cases hyc : G.Adj y c
          · exact (hno45 [y, z, a, c] <|
              isInducedHole_four hzy_ne.symm hya_ne hyc_ne hza_ne hzc_ne hca.symm
                hyz haz.symm hac hyc.symm hya hzc).left rfl
          · exact (hno45 [x, y, z, a, c] <|
              isInducedHole_five hxy_ne hzx_ne.symm hxa_ne hxc_ne
                hzy_ne.symm hya_ne hyc_ne hza_ne hzc_ne hca.symm
                hxy hyz haz.symm hac hxc.symm hxz hxa hya hyc hzc).right rfl
        · rcases h2k2 x y a z hxa_ne hzx_ne.symm hya_ne hzy_ne.symm hxy haz with h | h | h | h
          · exact hxa h
          · exact hxz h
          · exact hya h
          · exact hyz h
    refine ⟨C, fun x hx y hy hne => hCclq hx hy hne, ?_⟩
    intro x hxC y hyC hxy
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    obtain ⟨a₀, ha₀C, hxa₀⟩ := hnot_all_adj x hxC
    obtain ⟨b₀, hb₀C, hyb₀⟩ := hnot_all_adj y hyC
    -- Find `a, b ∈ C` with `a ≠ b`, `¬ G.Adj x a`, `¬ G.Adj y b`.
    have hex_ab : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj y b := by
      by_cases hab₀ : a₀ ≠ b₀
      · exact ⟨a₀, ha₀C, b₀, hb₀C, hab₀, hxa₀, hyb₀⟩
      · push Not at hab₀
        subst hab₀
        by_cases hex_x : ∃ a ∈ C, a ≠ a₀ ∧ ¬ G.Adj x a
        · obtain ⟨a, haC, haa₀, hxa⟩ := hex_x
          exact ⟨a, haC, a₀, ha₀C, haa₀, hxa, hyb₀⟩
        · by_cases hex_y : ∃ b ∈ C, b ≠ a₀ ∧ ¬ G.Adj y b
          · obtain ⟨b, hbC, hba₀, hyb⟩ := hex_y
            exact ⟨a₀, ha₀C, b, hbC, hba₀.symm, hxa₀, hyb⟩
          · push Not at hex_x hex_y
            -- Both `x` and `y` are adjacent to every `c ∈ C.erase a₀`, giving an `(ω+1)`-clique!
            let C₁ : Finset V := insert x (insert y (C.erase a₀))
            have hC₁clq : G.IsClique (C₁ : Set V) := by
              rw [Finset.coe_insert, SimpleGraph.isClique_insert, Finset.coe_insert,
                SimpleGraph.isClique_insert]
              refine ⟨⟨hCclq.subset (Finset.coe_subset.2 (Finset.erase_subset a₀ C)),
                fun v hv _ => hex_y v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.1 hv).left⟩,
                fun v hv _ => ?_⟩
              rcases Set.mem_insert_iff.1 hv with rfl | hv'
              · exact hxy
              · exact hex_x v (Finset.mem_of_mem_erase hv') (Finset.mem_erase.1 hv').left
            have hy_not_er : y ∉ C.erase a₀ := fun h => hyC (Finset.mem_of_mem_erase h)
            have hx_not_in : x ∉ insert y (C.erase a₀) := fun h =>
              (Finset.mem_insert.1 h).elim hxy_ne fun hx' => hxC (Finset.mem_of_mem_erase hx')
            have hle := card_le_inducedCliqueNum (Finset.subset_univ C₁) hC₁clq
            rw [Finset.card_insert_of_notMem hx_not_in, Finset.card_insert_of_notMem hy_not_er,
              Finset.card_erase_of_mem ha₀C, hCcard] at hle
            have hpos : 1 ≤ ω := hCcard ▸ Finset.card_pos.2 ⟨a₀, ha₀C⟩
            omega
    obtain ⟨a, haC, b, hbC, hab, hxa, hyb⟩ := hex_ab
    have hxa_ne : x ≠ a := fun h => hxC (h ▸ haC)
    have hxb_ne : x ≠ b := fun h => hxC (h ▸ hbC)
    have hya_ne : y ≠ a := fun h => hyC (h ▸ haC)
    have hyb_ne : y ≠ b := fun h => hyC (h ▸ hbC)
    by_cases hxb : G.Adj x b
    · by_cases hya : G.Adj y a
      · exact (hno45 [x, y, a, b] <|
          isInducedHole_four hxy_ne hxa_ne hxb_ne hya_ne hyb_ne hab
            hxy hya (hCclq haC hbC hab) hxb.symm hxa hyb).left rfl
      · exact hstep x y a b hxC hyC hxy haC hbC hab hxa hyb hxb hya
    · by_cases hya : G.Adj y a
      · exact hstep y x b a hyC hxC hxy.symm hbC haC hab.symm hyb hxa hya hxb
      · rcases h2k2 x y a b hxa_ne hxb_ne hya_ne hyb_ne hxy (hCclq haC hbC hab) with h | h | h | h
        · exact hxa h
        · exact hxb h
        · exact hya h
        · exact hyb h
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩,
    fun h => (chordal_and_cochordal_isBergePerfect (h12 h).left).left⟩

/-- Integer interval intersection graph (`[l v, r v] ⊆ ℤ`). -/
@[expose] def IsIntervalGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℤ,
    (∀ v : V, l v ≤ r v) ∧
    (∀ u v : V, u ≠ v → (G.Adj u v ↔ max (l u) (l v) ≤ min (r u) (r v)))

/-- Asteroidal triple `(a, b, c)` (C. G. Lekkerkerker & J. C. Boland 1962): three pairwise
non-adjacent vertices such that each pair is connected by a walk avoiding the closed neighborhood
of the third. -/
@[expose] def IsAsteroidalTriple {V : Type u} (G : SimpleGraph V) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
    (∃ p : G.Walk a b, ∀ w ∈ p.support, w ≠ c ∧ ¬ G.Adj w c) ∧
    (∃ p : G.Walk a c, ∀ w ∈ p.support, w ≠ b ∧ ¬ G.Adj w b) ∧
    (∃ p : G.Walk b c, ∀ w ∈ p.support, w ≠ a ∧ ¬ G.Adj w a)

/-- The `7`-vertex subdivided claw tree (center `0`, arms `0-1-4`, `0-2-5`, `0-3-6`). -/
@[expose] def subdividedClawGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
    (u.val = 1 ∧ v.val = 4) ∨ (v.val = 1 ∧ u.val = 4) ∨
    (u.val = 2 ∧ v.val = 5) ∨ (v.val = 2 ∧ u.val = 5) ∨
    (u.val = 3 ∧ v.val = 6) ∨ (v.val = 3 ∧ u.val = 6)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩
  loopless := ⟨fun x h => absurd h (by revert x; decide)⟩

/-- Computable adjacency decidability for `subdividedClawGraph`. -/
instance instDecidableRelSubdividedClawGraphAdj : DecidableRel subdividedClawGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3)) ∨
    (u.val = 1 ∧ v.val = 4) ∨ (v.val = 1 ∧ u.val = 4) ∨
    (u.val = 2 ∧ v.val = 5) ∨ (v.val = 2 ∧ u.val = 5) ∨
    (u.val = 3 ∧ v.val = 6) ∨ (v.val = 3 ∧ u.val = 6)))

private theorem holeArcWalk_isPath {V : Type u} {G : SimpleGraph V} {L : List V}
    (hL : IsInducedHole G L) :
    ∀ (d : ℕ) (a b : Fin L.length) (h : a.val + d = b.val),
      (holeArcWalk hL d a b h).IsPath
  | 0, a, b, h => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact SimpleGraph.Walk.IsPath.nil
  | d + 1, a, b, h => by
    have ha1_lt : a.val + 1 < L.length := by have := b.isLt; omega
    let a' : Fin L.length := ⟨a.val + 1, ha1_lt⟩
    have hih := holeArcWalk_isPath hL d a' b (by dsimp only [a']; omega)
    refine SimpleGraph.Walk.IsPath.cons hih fun hmem => ?_
    obtain ⟨c, hc1, _, hceq⟩ := mem_support_holeArcWalk hL d a' b (by dsimp only [a']; omega) _ hmem
    have hca : a.val = c.val := (List.Nodup.getElem_inj_iff hL.right.left).1 hceq
    dsimp only [a'] at hc1
    omega

private theorem isChordalGraph_of_isAcyclic {V : Type u} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsChordalGraph G := by
  intro L hL
  have hlen : 4 ≤ L.length := hL.left
  let i0 : Fin L.length := ⟨0, by omega⟩
  let i1 : Fin L.length := ⟨1, by omega⟩
  let ilast : Fin L.length := ⟨L.length - 1, by omega⟩
  have hlast0 : G.Adj (L[ilast.val]'ilast.isLt) (L[i0.val]'i0.isLt) := by
    have hmod : (ilast.val + 1) % L.length = i0.val := by
      dsimp only [ilast, i0]; rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    simpa only [hmod] using hole_adj_next hL ilast
  have h01 : G.Adj (L[i0.val]'i0.isLt) (L[i1.val]'i1.isLt) := hole_adj_succ hL i0 i1 rfl
  let q := holeArcWalk hL (L.length - 2) i1 ilast (by dsimp only [i1, ilast]; omega)
  have hq_not0 : L[i0.val]'i0.isLt ∉ q.support := fun hmem => by
    obtain ⟨c, hc1, _, hceq⟩ :=
      mem_support_holeArcWalk hL (L.length - 2) i1 ilast (by dsimp only [i1, ilast]; omega) _ hmem
    have := (List.Nodup.getElem_inj_iff hL.right.left).1 hceq
    dsimp only [i0, i1] at this hc1; omega
  let p : G.Walk (L[i0.val]'i0.isLt) (L[ilast.val]'ilast.isLt) := SimpleGraph.Walk.cons h01 q
  have hp_path : p.IsPath :=
    (holeArcWalk_isPath hL (L.length - 2) i1 ilast (by dsimp only [i1, ilast]; omega)).cons hq_not0
  have hedge_not_mem : s(L[ilast.val]'ilast.isLt, L[i0.val]'i0.isLt) ∉ p.edges := by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (hfirst | htail)
    · rw [Sym2.eq_iff] at hfirst
      rcases hfirst with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hole_getElem_ne hL (by
          intro h; have := congrArg Fin.val h; dsimp only [ilast, i0] at this; omega) h1
      · exact hole_getElem_ne hL (by
          intro h; have := congrArg Fin.val h; dsimp only [ilast, i1] at this; omega) h2
    · exact hq_not0 (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ htail)
  have hcyc : (SimpleGraph.Walk.cons hlast0 p).IsCycle :=
    ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨hedge_not_mem, hp_path.edges_nodup⟩⟩,
      by intro h; cases h⟩,
    by simpa using hp_path.support_nodup⟩
  exact hG _ hcyc

private theorem subdividedClawGraph_isTree : subdividedClawGraph.IsTree := by
  let p : Fin 7 → Fin 7 := fun i =>
    match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3
  have hlt : ∀ i : Fin 7, i ≠ 0 → p i < i := by decide
  have heq : subdividedClawGraph = SimpleGraph.parentTree p := by
    ext u v
    rw [SimpleGraph.parentTree_adj hlt]
    revert u v
    decide
  rw [heq]
  exact SimpleGraph.parentTree_isTree hlt

private theorem intervalGraph_props {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : IsIntervalGraph H) :
    IsChordalGraph H ∧ IsBergePerfect H ∧ IsComparabilityGraph Hᶜ ∧
    ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
  obtain ⟨l, r, hlr, hadj⟩ := hH
  have hchord : IsChordalGraph H := by
    intro L hL
    have hlen : 4 ≤ L.length := hL.left
    have hne : L.toFinset.Nonempty :=
      ⟨L[0]'(by omega), List.mem_toFinset.2 (List.getElem_mem _)⟩
    obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image L.toFinset r hne
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hv_mem)
    let i₀ : Fin L.length := ⟨i, hi_lt⟩
    obtain ⟨iprev, inext, _, _, hpn_ne, hadj_prev, hadj_next, hnot_pn⟩ :=
      hole_prev_next_spec hL i₀
    have hmin_prev : r (L[i₀.val]'i₀.isLt) ≤ r (L[iprev.val]'iprev.isLt) :=
      hi_eq.symm ▸ hv_min _ (List.mem_toFinset.2 (List.getElem_mem iprev.isLt))
    have hmin_next : r (L[i₀.val]'i₀.isLt) ≤ r (L[inext.val]'inext.isLt) :=
      hi_eq.symm ▸ hv_min _ (List.mem_toFinset.2 (List.getElem_mem inext.isLt))
    have hp_int := (hadj _ _ (H.ne_of_adj hadj_prev)).1 hadj_prev
    have hn_int := (hadj _ _ (H.ne_of_adj hadj_next)).1 hadj_next
    have hadj_pn : H.Adj (L[iprev.val]'iprev.isLt) (L[inext.val]'inext.isLt) := by
      refine (hadj _ _ (hole_getElem_ne hL hpn_ne)).2 ?_
      have h1 : l (L[iprev.val]'iprev.isLt) ≤ r (L[i₀.val]'i₀.isLt) :=
        (le_max_right _ _).trans (hp_int.trans (min_le_left _ _))
      have h2 : l (L[inext.val]'inext.isLt) ≤ r (L[i₀.val]'i₀.isLt) :=
        (le_max_right _ _).trans (hn_int.trans (min_le_left _ _))
      exact (max_le h1 h2).trans (le_min hmin_prev hmin_next)
    exact hnot_pn hadj_pn
  have hperf : IsBergePerfect H := (chordal_and_cochordal_isBergePerfect hchord).left
  have hdisj : ∀ u v : W, u ≠ v → ¬ H.Adj u v → r u < l v ∨ r v < l u := by
    intro u v huv hnadj
    rw [hadj u v huv] at hnadj
    by_contra hneither
    push Not at hneither
    exact hnadj (max_le (le_min (hlr u) hneither.right) (le_min hneither.left (hlr v)))
  have hsep_compl : ∀ u v : W, r u < l v → u ≠ v ∧ ¬ H.Adj u v := by
    intro u v h
    have hu := hlr u
    have hv := hlr v
    have huv : u ≠ v := fun heq => by subst heq; omega
    refine ⟨huv, fun hA => ?_⟩
    have h1 : l v ≤ r u :=
      (le_max_right _ _).trans (((hadj u v huv).1 hA).trans (min_le_left _ _))
    omega
  have hcomp : IsComparabilityGraph Hᶜ := by
    refine ⟨fun u v => r u < l v, fun x hx => by have := hlr x; omega,
      fun x y z hxy hyz => by have := hlr y; omega, fun u v => ?_⟩
    simp only [SimpleGraph.compl_adj]
    refine ⟨fun ⟨huv, hnadj⟩ => hdisj u v huv hnadj, ?_⟩
    rintro (h | h)
    · exact hsep_compl u v h
    · exact ⟨(hsep_compl v u h).left.symm, fun hA => (hsep_compl v u h).right hA.symm⟩
  have hnoAT : ∀ a b c : W, ¬ IsAsteroidalTriple H a b c := by
    -- Along any walk from `u` (`r u < l m`) to `v` (`r m < l v`), some vertex hits `N[m]`.
    have hno_cross : ∀ (m : W) {u v : W} (p : H.Walk u v),
        (∀ w ∈ p.support, w ≠ m ∧ ¬ H.Adj w m) → r u < l m → r m < l v → False := by
      intro m u v p
      induction p with
      | @nil u₀ =>
        intro _ h1 h2
        have hu := hlr u₀
        have hm := hlr m
        omega
      | @cons u x v hux q ih =>
        intro hp h1 h2
        by_cases hx : r x < l m
        · exact ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) hx h2
        · have hx_av := hp x (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))
          have hux_int := (hadj u x (H.ne_of_adj hux)).1 hux
          have hle_lx : l x ≤ r u := (le_max_right _ _).trans (hux_int.trans (min_le_left _ _))
          have hm := hlr m
          have hx' := hlr x
          exact hx_av.right <|
            (hadj x m hx_av.left).2 (max_le (le_min hx' (by omega)) (le_min (by omega) hm))
    have hno_cross_rev : ∀ (m : W) {u v : W} (p : H.Walk u v),
        (∀ w ∈ p.support, w ≠ m ∧ ¬ H.Adj w m) → r v < l m → r m < l u → False :=
      fun m _ _ p hp =>
        hno_cross m p.reverse (fun w hw =>
          hp w (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hw))
    intro a b c ⟨hab, hac, hbc, hnab, hnac, hnbc, ⟨pab, hpab⟩, ⟨pac, hpac⟩, ⟨pbc, hpbc⟩⟩
    rcases hdisj a b hab hnab with h_ab | h_ba <;>
      rcases hdisj a c hac hnac with h_ac | h_ca <;>
      rcases hdisj b c hbc hnbc with h_bc | h_cb
    · exact hno_cross b pac hpac h_ab h_bc
    · exact hno_cross c pab hpab h_ac h_cb
    · have ha := hlr a; have hb := hlr b; have hc := hlr c; omega
    · exact hno_cross_rev a pbc hpbc h_ca h_ab
    · exact hno_cross a pbc hpbc h_ba h_ac
    · have ha := hlr a; have hb := hlr b; have hc := hlr c; omega
    · exact hno_cross_rev c pab hpab h_bc h_ca
    · exact hno_cross_rev b pac hpac h_cb h_ba
  exact ⟨hchord, hperf, hcomp, hnoAT⟩

/-- **Integer-interval-graph hierarchy and asteroidal-triple separation.** Every integer interval
graph (`IsIntervalGraph`) is chordal, Berge-perfect, co-comparability, and asteroidal-triple-free;
whereas `subdividedClawGraph` is a tree (hence chordal and Berge-perfect) with asteroidal triple
`(4, 5, 6)`, so strictly not an integer interval graph. -/
theorem intervalGraph_chordal_perfect_atFree_and_separation {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (IsIntervalGraph G →
      IsChordalGraph G ∧ IsBergePerfect G ∧ IsComparabilityGraph Gᶜ ∧
      ∀ a b c : V, ¬ IsAsteroidalTriple G a b c) ∧
    (subdividedClawGraph.IsTree ∧ IsChordalGraph subdividedClawGraph ∧
      IsBergePerfect subdividedClawGraph ∧
      IsAsteroidalTriple subdividedClawGraph 4 5 6 ∧ ¬ IsIntervalGraph subdividedClawGraph) := by
  have htree : subdividedClawGraph.IsTree := subdividedClawGraph_isTree
  have hclaw_chord : IsChordalGraph subdividedClawGraph :=
    isChordalGraph_of_isAcyclic htree.isAcyclic
  have hclaw_perf : IsBergePerfect subdividedClawGraph :=
    (chordal_and_cochordal_isBergePerfect hclaw_chord).left
  have hclaw_AT : IsAsteroidalTriple subdividedClawGraph 4 5 6 := by
    have hwalk4 : ∀ (a u v b c : Fin 7),
        subdividedClawGraph.Adj a u → subdividedClawGraph.Adj u 0 →
        subdividedClawGraph.Adj 0 v → subdividedClawGraph.Adj v b →
        (∀ w ∈ ([a, u, 0, v, b] : List (Fin 7)), w ≠ c ∧ ¬ subdividedClawGraph.Adj w c) →
        ∃ p : subdividedClawGraph.Walk a b,
          ∀ w ∈ p.support, w ≠ c ∧ ¬ subdividedClawGraph.Adj w c := by
      intro a u v b c h1 h2 h3 h4 hav
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil))),
        fun w hw => hav w
          (by simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hw)⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      hwalk4 4 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk4 4 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hwalk4 5 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hclaw_not_int : ¬ IsIntervalGraph subdividedClawGraph := fun h =>
    (intervalGraph_props subdividedClawGraph h).right.right.right 4 5 6 hclaw_AT
  exact ⟨intervalGraph_props G, htree, hclaw_chord, hclaw_perf, hclaw_AT, hclaw_not_int⟩

/-- **Exact Imperfection of All Odd Holes `C_{2k+1}` and Odd Antiholes `C_{2k+1}ᶜ` (`k ≥ 2`)**
(contrasted with even hole `C_4`, which is Berge-perfect yet not chordal), stated directly on
Mathlib's `SimpleGraph.cycleGraph`. -/
theorem oddHole_and_oddAntihole_imperfect {k : ℕ} (hk : 2 ≤ k) :
    inducedCliqueNum (SimpleGraph.cycleGraph (2 * k + 1)) Finset.univ = 2 ∧
      inducedIndepNum (SimpleGraph.cycleGraph (2 * k + 1)) Finset.univ = k ∧
      inducedChromNum (SimpleGraph.cycleGraph (2 * k + 1)) Finset.univ = 3 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph (2 * k + 1)) ∧
      inducedCliqueNum (SimpleGraph.cycleGraph (2 * k + 1))ᶜ Finset.univ = k ∧
      inducedIndepNum (SimpleGraph.cycleGraph (2 * k + 1))ᶜ Finset.univ = 2 ∧
      inducedChromNum (SimpleGraph.cycleGraph (2 * k + 1))ᶜ Finset.univ = k + 1 ∧
      ¬ IsBergePerfect (SimpleGraph.cycleGraph (2 * k + 1))ᶜ ∧
      (IsBergePerfect (SimpleGraph.cycleGraph 4) ∧
        ¬ IsChordalGraph (SimpleGraph.cycleGraph 4)) := by
  let n := 2 * k + 1
  let Cn := SimpleGraph.cycleGraph n
  have hadj_iff : ∀ u v : Fin n,
      Cn.Adj u v ↔
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
    intro u v
    have hsub : ∀ a b : Fin n,
        (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
      intro a b
      have ha := a.isLt; have hb := b.isLt
      rw [Fin.val_sub]
      by_cases hab : b.val ≤ a.val
      · have hmod : (n - b.val + a.val) % n = a.val - b.val := by
          rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        constructor
        · intro h; exact Or.inl (by omega)
        · rintro (h | ⟨h1, h2⟩) <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro h; exact Or.inr ⟨by omega, by omega⟩
        · rintro (h | ⟨h1, h2⟩) <;> omega
    rw [SimpleGraph.cycleGraph_adj', hsub u v, hsub v u]
    exact ⟨fun
      | .inl (.inl h) => .inr (.inl h)
      | .inl (.inr h) => .inr (.inr (.inl h))
      | .inr (.inl h) => .inl h
      | .inr (.inr h) => .inr (.inr (.inr h)),
      fun
      | .inl h => .inr (.inl h)
      | .inr (.inl h) => .inl (.inl h)
      | .inr (.inr (.inl h)) => .inl (.inr h)
      | .inr (.inr (.inr h)) => .inr (.inr h)⟩
  -- 1. `ω(C_n) = 2`.
  have hω : inducedCliqueNum Cn Finset.univ = 2 := by
    apply le_antisymm
    · obtain ⟨C, _, hC, hcard⟩ := exists_clique_card_eq_inducedCliqueNum Cn Finset.univ
      rw [← hcard]
      by_contra hgt
      obtain ⟨x, hxC, y, hyC, z, hzC, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < C.card)
      have h1 := (hadj_iff x y).1 (hC hxC hyC hxy)
      have h2 := (hadj_iff x z).1 (hC hxC hzC hxz)
      have h3' := (hadj_iff y z).1 (hC hyC hzC hyz)
      have hxlt := x.isLt; have hylt := y.isLt; have hzlt := z.isLt
      have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have hxzv : x.val ≠ z.val := fun h => hxz (Fin.ext h)
      have hyzv : y.val ≠ z.val := fun h => hyz (Fin.ext h)
      clear hadj_iff hC hcard hgt hxC hyC hzC hxy hxz hyz
      rcases h1 with h1 | h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> omega
    · let u0 : Fin n := ⟨0, by omega⟩
      let u1 : Fin n := ⟨1, by omega⟩
      have h01 : u0 ≠ u1 := fun h => by
        have := congrArg Fin.val h; dsimp only [u0, u1] at this; omega
      have hclq : Cn.IsClique (({u0, u1} : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        refine ⟨by simp, fun y hy _ => ?_⟩
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        rw [hy]
        exact (hadj_iff u0 u1).2 (Or.inl rfl)
      have := card_le_inducedCliqueNum (Finset.subset_univ ({u0, u1} : Finset (Fin n))) hclq
      rwa [Finset.card_pair h01] at this
  -- 2. `α(C_n) = k`.
  have hα : inducedIndepNum Cn Finset.univ = k := by
    clear hω
    apply le_antisymm
    · obtain ⟨I, _, hI, hcard⟩ := exists_indep_card_eq_inducedIndepNum Cn Finset.univ
      rw [← hcard]
      let f : Fin n → Fin n := fun v => v + 1
      have hfinj : Function.Injective f := add_left_injective (1 : Fin n)
      have hdisj : Disjoint I (I.image f) := by
        rw [Finset.disjoint_left]
        intro v hvI hvIm
        rcases Finset.mem_image.1 hvIm with ⟨u, huI, rfl⟩
        have hadj_uv : Cn.Adj u (u + 1) := by
          rw [SimpleGraph.cycleGraph_adj']
          refine Or.inr ?_
          rw [add_sub_cancel_left, Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        exact hI huI hvI (Cn.ne_of_adj hadj_uv) hadj_uv
      have hle_n : (I ∪ I.image f).card ≤ n := by
        calc (I ∪ I.image f).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfinj] at hle_n
      omega
    · let I₀ : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image fun j =>
        ⟨2 * j.val, by have := j.isLt; omega⟩
      have hI₀_card : I₀.card = k := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_fin]
        · intro a b hab
          have := congrArg Fin.val hab
          dsimp only at this
          exact Fin.ext (by omega)
      have hI₀_ind : Cn.IsIndepSet (I₀ : Set (Fin n)) := by
        intro u hu v hv _ hadj
        rcases Finset.mem_image.1 hu with ⟨a, _, rfl⟩
        rcases Finset.mem_image.1 hv with ⟨b, _, rfl⟩
        rw [hadj_iff] at hadj
        dsimp only at hadj
        have ha := a.isLt; have hb := b.isLt
        omega
      rw [← hI₀_card]
      exact card_le_inducedIndepNum (Finset.subset_univ I₀) hI₀_ind
  -- 3. `χ(C_n) = 3`.
  have hχ : inducedChromNum Cn Finset.univ = 3 := by
    apply le_antisymm
    · refine inducedChromNum_le_of_colorable ⟨SimpleGraph.Coloring.mk (fun x =>
        if x.val.val = 0 then ⟨2, by decide⟩
        else ⟨x.val.val % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩) ?_⟩
      intro x y hadj heq
      have hadj' : Cn.Adj x.val y.val := hadj
      rw [hadj_iff] at hadj'
      have hxv := congrArg Fin.val heq
      by_cases hx0 : x.val.val = 0 <;> by_cases hy0 : y.val.val = 0 <;>
        simp only [hx0, hy0, ↓reduceIte] at hxv
      · omega
      · have hmod := Nat.mod_lt y.val.val (by decide : 0 < 2); clear hadj_iff hadj' hadj; omega
      · have hmod := Nat.mod_lt x.val.val (by decide : 0 < 2); clear hadj_iff hadj' hadj; omega
      · clear hadj_iff hadj
        rcases hadj' with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have hcard_le := (inducedGraphInvariants_basic Cn Finset.univ).right.right.right.right.left
      rw [Finset.card_univ, Fintype.card_fin, hα] at hcard_le
      by_contra hlt
      have hmul : k * inducedChromNum Cn Finset.univ ≤ k * 2 := Nat.mul_le_mul_left k (by omega)
      omega
  have hnot_perf : ¬ IsBergePerfect Cn := fun hperf => by
    have := hperf Finset.univ; rw [hχ, hω] at this; omega
  -- 4. Complement `C_nᶜ`: `ω = k`, `α = 2`, `χ = k + 1`, `¬ IsBergePerfect C_nᶜ`.
  have hbasic_c := inducedGraphInvariants_basic Cn Finset.univ
  have hωc : inducedCliqueNum Cnᶜ Finset.univ = k := by
    rw [hbasic_c.right.right.right.right.right.left, hα]
  have hαc : inducedIndepNum Cnᶜ Finset.univ = 2 := by
    rw [hbasic_c.right.right.right.right.right.right, hω]
  have hχc : inducedChromNum Cnᶜ Finset.univ = k + 1 := by
    clear hω hα hχ hnot_perf hbasic_c hωc
    apply le_antisymm
    · refine inducedChromNum_le_of_colorable ⟨SimpleGraph.Coloring.mk (fun x =>
        if x.val.val = 0 then ⟨k, Nat.lt_succ_self k⟩
        else ⟨(x.val.val - 1) / 2, by have := x.val.isLt; omega⟩) ?_⟩
      intro x y hadj heq
      have hxv := congrArg Fin.val heq
      have hxlt := x.val.isLt; have hylt := y.val.isLt
      have hne : x.val.val ≠ y.val.val := fun h => hadj.left (Fin.ext h)
      by_cases hx0 : x.val.val = 0 <;> by_cases hy0 : y.val.val = 0 <;>
        simp only [hx0, hy0, ↓reduceIte] at hxv
      · exact hne (hx0.trans hy0.symm)
      · omega
      · omega
      · have hconsec : x.val.val + 1 = y.val.val ∨ y.val.val + 1 = x.val.val := by
          clear hadj_iff hadj heq; omega
        exact hadj.right ((hadj_iff x.val y.val).2 (hconsec.imp id Or.inl))
    · have hcard_le := (inducedGraphInvariants_basic Cnᶜ Finset.univ).right.right.right.right.left
      rw [Finset.card_univ, Fintype.card_fin, hαc] at hcard_le
      omega
  have hnot_perfc : ¬ IsBergePerfect Cnᶜ := fun hperf => by
    have := hperf Finset.univ; rw [hχc, hωc] at this; omega
  -- 5. Even hole `C_4`: Berge-perfect (bipartite!) yet not chordal.
  have hC4_perf : IsBergePerfect (SimpleGraph.cycleGraph 4) := by
    refine (bipartite_and_cobipartite_isBergePerfect ?_).left
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    have hval : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v →
        (⟨u.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
          ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩ := by
      decide
    exact fun {u v} hadj => hval u v hadj
  have hC4_not_chord : ¬ IsChordalGraph (SimpleGraph.cycleGraph 4) := fun hchord =>
    hchord [0, 1, 2, 3] <|
      isInducedHole_four (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hω, hα, hχ, hnot_perf, hωc, hαc, hχc, hnot_perfc, hC4_perf, hC4_not_chord⟩

end Cslib.Combinatorics.ChordalAndPerfectGraphs
