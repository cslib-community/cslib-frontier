/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted

/-!
# Tree centroid decomposition and redundant-bag contraction

Graph-theoretic lemmas on `SimpleGraph.IsTree` and `SimpleGraph.TreeDecomposition`
([CyganEtAl2015]):

1. **Tree centroid decomposition (`exists_subtree_centroid`):**
   every finite nonempty connected subtree `S` of a tree `T` contains a centroid `c ∈ S` whose
   removal partitions `S.erase c` into connected subtrees `subtreeSide hT S u c` each of
   cardinality at most `S.card / 2`.
2. **Redundant-bag contraction (`exists_treeDecomp_card_le`):**
   derived from `RootedTreeDecomposition.prune`, every finite graph admits a tree decomposition
   of at most the same width with at most `Fintype.card V + 1` bags.

## Main definitions

* `SimpleGraph.subtreeSide`: vertices of `S` strictly closer to `u` than to `c` in `T`.

## Main results

* `SimpleGraph.exists_subtree_centroid`
* `SimpleGraph.mem_bag_of_mem_treeSide_and_notMem`
* `SimpleGraph.exists_treeDecomp_card_le`

## References

* [Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace SimpleGraph

open scoped BigOperators

/-! ### Part 1: Tree centroid lemma and halving depth -/

section TreeCentroid

variable {ι : Type*} {T : SimpleGraph ι}

open scoped Classical in
/-- Vertices of a finite subset `S` lying strictly closer to `u` than to `c` in tree `T`. -/
noncomputable def subtreeSide (hT : T.IsTree) (S : Finset ι) (u c : ι) : Finset ι :=
  S.filter fun w => w ∈ hT.treeSide u c

/-- Membership characterization for `subtreeSide`. -/
theorem mem_subtreeSide_iff (hT : T.IsTree) {S : Finset ι} {u c w : ι} :
    w ∈ subtreeSide hT S u c ↔ w ∈ S ∧ w ∈ hT.treeSide u c := by
  classical
  simp only [subtreeSide, Finset.mem_filter]

/-- When `T.Adj c u` and `u ∈ S`, `u` lies in `subtreeSide hT S u c`. -/
theorem self_mem_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u : ι} (hu : u ∈ S)
    (hcu : T.Adj c u) : u ∈ subtreeSide hT S u c :=
  (mem_subtreeSide_iff hT).mpr ⟨hu, hT.self_mem_treeSide_of_adj hcu.symm⟩

/-- When `T.Adj c u` and `u ∈ S`, `subtreeSide hT S u c` is nonempty. -/
theorem subtreeSide_nonempty (hT : T.IsTree) {S : Finset ι} {c u : ι} (hu : u ∈ S)
    (hcu : T.Adj c u) : (subtreeSide hT S u c).Nonempty :=
  ⟨u, self_mem_subtreeSide hT hu hcu⟩

/-- When `T.Adj c u`, `c` does not lie in `subtreeSide hT S u c`. -/
theorem notMem_subtreeSide_self (hT : T.IsTree) {S : Finset ι} {c u : ι} (hcu : T.Adj c u) :
    c ∉ subtreeSide hT S u c := by
  intro hc
  have hmem : c ∈ hT.treeSide u c := ((mem_subtreeSide_iff hT).mp hc).2
  have hcompl : hT.treeSide u c = (hT.treeSide c u)ᶜ := hT.treeSide_compl_of_adj hcu
  rw [hcompl] at hmem
  exact hmem (hT.self_mem_treeSide_of_adj hcu)

/-- `subtreeSide hT S u c ⊆ S.erase c` when `T.Adj c u`. -/
theorem subtreeSide_subset_erase [DecidableEq ι] (hT : T.IsTree) {S : Finset ι} {c u : ι}
    (hcu : T.Adj c u) : subtreeSide hT S u c ⊆ S.erase c := by
  intro w hw
  refine Finset.mem_erase.mpr ⟨?_, ((mem_subtreeSide_iff hT).mp hw).1⟩
  rintro rfl
  exact notMem_subtreeSide_self hT hcu hw

/-- Distinct neighbors `u ≠ u'` of `c` determine disjoint `subtreeSide`s in `S`. -/
theorem disjoint_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u u' : ι} (hu : T.Adj c u)
    (hu' : T.Adj c u') (hne : u ≠ u') :
    Disjoint (subtreeSide hT S u c) (subtreeSide hT S u' c) := by
  refine Finset.disjoint_left.mpr fun w hwu hwu' => ?_
  exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj hu hu' hne)
    ((mem_subtreeSide_iff hT).mp hwu).2 ((mem_subtreeSide_iff hT).mp hwu').2

/-- Any walk crossing from `hT.treeSide u c` to its complement passes through both `u` and `c`. -/
theorem walk_crosses_treeSide (hT : T.IsTree) {u c a b : ι} (huc : T.Adj u c) (p : T.Walk a b)
    (ha : a ∈ hT.treeSide u c) (hb : b ∉ hT.treeSide u c) :
    u ∈ p.support ∧ c ∈ p.support := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hxy q ih =>
      by_cases hy : y ∈ hT.treeSide u c
      · obtain ⟨huq, hcq⟩ := ih hy hb
        exact ⟨List.mem_cons_of_mem x huq, List.mem_cons_of_mem x hcq⟩
      · obtain ⟨hxu, hyc⟩ := hT.eq_of_mem_treeSide_of_adj_notMem huc ha hy hxy
        exact ⟨hxu ▸ List.mem_cons_self,
          List.mem_cons_of_mem x (hyc ▸ q.start_mem_support)⟩

/-- For a connected vertex subset `S`, every `w ∈ S` with `w ≠ c ∈ S` lies in
`subtreeSide hT S u c` for some neighbor `u ∈ S` of `c`. -/
theorem exists_adj_mem_subtreeSide (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c w : ι} (hc : c ∈ S) (hw : w ∈ S)
    (hwc : w ≠ c) :
    ∃ u ∈ S, T.Adj c u ∧ w ∈ subtreeSide hT S u c := by
  let u : ι := hT.parent w c
  have hcw : c ≠ w := hwc.symm
  have hcu : T.Adj c u := hT.adj_parent w hcw
  have hlen : (hT.pathTo w u).length + 1 = (hT.pathTo w c).length :=
    hT.length_pathTo_parent w hcw
  have hw_side : w ∈ hT.treeSide u c := by
    rw [SimpleGraph.IsTree.mem_treeSide]
    omega
  have hc_not : c ∉ hT.treeSide u c := by
    rw [hT.treeSide_compl_of_adj hcu]
    exact fun h => h (hT.self_mem_treeSide_of_adj hcu)
  obtain ⟨p⟩ := hconn ⟨w, hw⟩ ⟨c, hc⟩
  obtain ⟨huq, _⟩ := walk_crosses_treeSide hT hcu.symm
    (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom) hw_side hc_not
  rw [SimpleGraph.Walk.support_map, List.mem_map] at huq
  obtain ⟨⟨u', hu'S⟩, _, hu'eq⟩ := huq
  have hu'eq' : u' = u := hu'eq
  exact ⟨u', hu'S, hu'eq' ▸ hcu, (mem_subtreeSide_iff hT).mpr ⟨hw, hu'eq' ▸ hw_side⟩⟩

/-- In a tree, a simple path whose endpoints both lie in `hT.treeSide u c` stays entirely inside
`hT.treeSide u c`. -/
theorem isPath_subset_treeSide (hT : T.IsTree) {u c a b : ι} (huc : T.Adj u c) {p : T.Walk a b}
    (hp : p.IsPath) (ha : a ∈ hT.treeSide u c) (hb : b ∈ hT.treeSide u c) :
    ∀ x ∈ p.support, x ∈ hT.treeSide u c := by
  induction p with
  | nil =>
      intro x hx
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
  | @cons x y z hxy q ih =>
      have hq_path : q.IsPath := hp.of_cons
      have hx_not_q : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hy : y ∈ hT.treeSide u c := by
        by_contra hynot
        obtain ⟨hxu, hyc⟩ := hT.eq_of_mem_treeSide_of_adj_notMem huc ha hynot hxy
        have hrev := walk_crosses_treeSide hT huc q.reverse hb hynot
        have hu_in_q : u ∈ q.support := by
          simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hrev.1
        exact hx_not_q (hxu ▸ hu_in_q)
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwq
      · exact ha
      · exact ih hq_path hy hb w hwq

/-- Lift a walk in `T` whose support lies inside `A` to a walk in `T.induce A`. -/
private def walkLiftInduce {A : Set ι} :
    ∀ {a b : ι} (p : T.Walk a b) (h : ∀ x ∈ p.support, x ∈ A),
      (T.induce A).Walk ⟨a, h a p.start_mem_support⟩ ⟨b, h b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ hxy q, h =>
      let hy : y ∈ A := h y (List.mem_cons_of_mem x q.start_mem_support)
      .cons (show (T.induce A).Adj ⟨x, h x (List.mem_cons_self)⟩ ⟨y, hy⟩ from hxy)
        (walkLiftInduce q fun z hz => h z (List.mem_cons_of_mem x hz))

/-- When `S` is connected and `T.Adj c u`, `subtreeSide hT S u c` is again connected. -/
theorem subtreeSide_preconnected (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c u : ι} (hcu : T.Adj c u) :
    (T.induce (subtreeSide hT S u c : Set ι)).Preconnected := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := (mem_subtreeSide_iff hT).mp ha
  have hb' := (mem_subtreeSide_iff hT).mp hb
  obtain ⟨p⟩ := hconn ⟨a, ha'.1⟩ ⟨b, hb'.1⟩
  let q : T.Walk a b := (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom).toPath.val
  have hq_path : q.IsPath :=
      (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom).toPath.property
  have hq_in_S : ∀ x ∈ q.support, x ∈ S := by
    intro x hx
    have hx' : x ∈ (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom).support :=
      SimpleGraph.Walk.support_toPath_subset_support _ hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
    obtain ⟨⟨x', hx'S⟩, _, rfl⟩ := hx'
    exact hx'S
  have hq_in_side : ∀ x ∈ q.support, x ∈ hT.treeSide u c :=
    isPath_subset_treeSide hT hcu.symm hq_path ha'.2 hb'.2
  have hq_all : ∀ x ∈ q.support, x ∈ (subtreeSide hT S u c : Set ι) :=
    fun x hx => (mem_subtreeSide_iff hT).mpr ⟨hq_in_S x hx, hq_in_side x hx⟩
  exact ⟨walkLiftInduce q hq_all⟩

/-- Two vertices of `S.erase c` lie in the same connected component of `T.induce (S.erase c)` iff
they lie in the same `subtreeSide hT S u c`. -/
theorem reachable_erase_iff_same_subtreeSide [DecidableEq ι] (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c : ι} (hc : c ∈ S)
    {a b : {x : ι // x ∈ S.erase c}} :
    (T.induce (S.erase c : Set ι)).Reachable a b ↔
      ∃ u ∈ S, T.Adj c u ∧ a.val ∈ subtreeSide hT S u c ∧ b.val ∈ subtreeSide hT S u c := by
  constructor
  · intro hab
    obtain ⟨ha_ne, ha_S⟩ := Finset.mem_erase.mp a.property
    obtain ⟨u, huS, hcu, hau⟩ := exists_adj_mem_subtreeSide hT hconn hc ha_S ha_ne
    refine ⟨u, huS, hcu, hau, ?_⟩
    obtain ⟨p⟩ := hab
    have hb_side : b.val ∈ hT.treeSide u c := by
      by_contra hbnot
      have hcross_c := (walk_crosses_treeSide hT hcu.symm
        (p.map (SimpleGraph.Embedding.induce (S.erase c : Set ι)).toHom)
        ((mem_subtreeSide_iff hT).mp hau).2 hbnot).2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hcross_c
      obtain ⟨⟨c', hc'⟩, _, hceq⟩ := hcross_c
      exact (Finset.mem_erase.mp hc').1 hceq
    exact (mem_subtreeSide_iff hT).mpr ⟨(Finset.mem_erase.mp b.property).2, hb_side⟩
  · rintro ⟨u, _, hcu, hau, hbu⟩
    obtain ⟨p⟩ := subtreeSide_preconnected hT hconn hcu ⟨a.val, hau⟩ ⟨b.val, hbu⟩
    have hq_erase : ∀ x ∈ (p.map (SimpleGraph.Embedding.induce
        (subtreeSide hT S u c : Set ι)).toHom).support, x ∈ (S.erase c : Set ι) := by
      intro x hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨⟨x', hx'⟩, _, rfl⟩ := hx
      exact subtreeSide_subset_erase hT hcu hx'
    exact ⟨walkLiftInduce (p.map (SimpleGraph.Embedding.induce
      (subtreeSide hT S u c : Set ι)).toHom) hq_erase⟩

/-- Total path-distance potential `Φ(t) = ∑ w ∈ S, (hT.pathTo w t).length`. -/
private noncomputable def distPotential (hT : T.IsTree) (S : Finset ι) (t : ι) : ℕ :=
  ∑ w ∈ S, (hT.pathTo w t).length

/-- Along any edge `T.Adj c u`, the distance potential satisfies
`Φ(u) + |subtreeSide S u c| = Φ(c) + |S \ subtreeSide S u c|`. -/
private theorem distPotential_edge_identity (hT : T.IsTree) (S : Finset ι) {c u : ι}
    (hcu : T.Adj c u) :
    distPotential hT S u + (subtreeSide hT S u c).card =
      distPotential hT S c + (S.card - (subtreeSide hT S u c).card) := by
  classical
  have hstep : ∀ w : ι,
      (hT.pathTo w u).length + (if w ∈ hT.treeSide u c then 1 else 0) =
        (hT.pathTo w c).length + (if w ∈ hT.treeSide u c then 0 else 1) := by
    intro w
    rcases (hT.adj_iff_parent w).mp hcu with ⟨hcw, hp⟩ | ⟨huw, hp⟩
    · have hlen := hT.length_pathTo_parent w hcw
      rw [hp] at hlen
      have hmem : w ∈ hT.treeSide u c := by
        rw [SimpleGraph.IsTree.mem_treeSide]
        omega
      simp only [hmem, ite_true]
      omega
    · have hlen := hT.length_pathTo_parent w huw
      rw [hp] at hlen
      have hnot : w ∉ hT.treeSide u c := by
        rw [SimpleGraph.IsTree.mem_treeSide]
        omega
      simp only [hnot, ite_false]
      omega
  have hsum :
      ∑ w ∈ S, ((hT.pathTo w u).length + (if w ∈ hT.treeSide u c then 1 else 0)) =
        ∑ w ∈ S, ((hT.pathTo w c).length + (if w ∈ hT.treeSide u c then 0 else 1)) :=
    Finset.sum_congr rfl fun w _ => hstep w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcnt1 :
      ∑ w ∈ S, (if w ∈ hT.treeSide u c then (1 : ℕ) else 0) = (subtreeSide hT S u c).card := by
    simp only [Finset.sum_boole, Nat.cast_id, subtreeSide]
  have hcnt2 :
      ∑ w ∈ S, (if w ∈ hT.treeSide u c then (0 : ℕ) else 1) =
        (S.filter fun w => ¬ w ∈ hT.treeSide u c).card := by
    have hflip :
        ∑ w ∈ S, (if w ∈ hT.treeSide u c then (0 : ℕ) else 1) =
          ∑ w ∈ S, (if ¬ w ∈ hT.treeSide u c then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun w _ => by
        by_cases hw : w ∈ hT.treeSide u c <;> simp only [hw, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false]
    rw [hflip]
    simp only [Finset.sum_boole, Nat.cast_id]
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ∈ hT.treeSide u c)
  have hsub : (S.filter fun w => ¬ w ∈ hT.treeSide u c).card =
      S.card - (subtreeSide hT S u c).card := by
    simp only [subtreeSide] at hpart ⊢
    omega
  rw [hcnt1, hcnt2, hsub] at hsum
  exact hsum

/-- **Tree centroid theorem (subtree form):** every finite nonempty subset `S` of a tree `T`
contains a centroid vertex `c ∈ S` whose removal splits `S` into sides `subtreeSide hT S u c`
each of cardinality at most `S.card / 2`. -/
theorem exists_subtree_centroid (hT : T.IsTree) {S : Finset ι} (hS : S.Nonempty) :
    ∃ c ∈ S, ∀ u ∈ S, T.Adj c u → (subtreeSide hT S u c).card ≤ S.card / 2 := by
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S (distPotential hT S) hS
  refine ⟨c, hcS, fun u huS hcu => ?_⟩
  have hle : distPotential hT S c ≤ distPotential hT S u := hcmin u huS
  have hid := distPotential_edge_identity hT S hcu
  have hsub : (subtreeSide hT S u c).card ≤ S.card := by
    classical
    exact Finset.card_filter_le _ _
  omega

end TreeCentroid

/-! ### Part 2: Redundant-bag contraction (`|V(T)| ≤ |V(G)| + 1`) -/

section BagContraction

variable {V ι : Type*} {G : SimpleGraph V}

/-- Running-intersection separator lemma: along any tree edge `D.tree.Adj c u`, every graph
vertex appearing in both `hT.treeSide u c` and its complement lies in `D.bag c` and `D.bag u`. -/
theorem mem_bag_of_mem_treeSide_and_notMem (D : G.TreeDecomposition ι) {c u a b : ι} {v : V}
    (hcu : D.tree.Adj c u) (ha : a ∈ D.isTree.treeSide u c) (hb : b ∉ D.isTree.treeSide u c)
    (hva : v ∈ D.bag a) (hvb : v ∈ D.bag b) :
    v ∈ D.bag c ∧ v ∈ D.bag u := by
  obtain ⟨p⟩ := D.preconnected_bag v ⟨a, hva⟩ ⟨b, hvb⟩
  obtain ⟨huq, hcq⟩ := walk_crosses_treeSide D.isTree hcu.symm
    (p.map (SimpleGraph.Embedding.induce {t | v ∈ D.bag t}).toHom) ha hb
  rw [SimpleGraph.Walk.support_map, List.mem_map] at huq hcq
  obtain ⟨⟨_, hvu⟩, _, rfl⟩ := huq
  obtain ⟨⟨_, hvc⟩, _, rfl⟩ := hcq
  exact ⟨hvc, hvu⟩

/-- **Redundant-bag contraction theorem:** for any finite graph `G` and any finite tree
decomposition `D`, rooting and pruning via `RootedTreeDecomposition.prune` yields a tree
decomposition indexed by `Fin m` with `1 ≤ m ≤ Fintype.card V + 1` and `width ≤ D.width`. -/
theorem exists_treeDecomp_card_le [Fintype V] [Fintype ι]
    (D : G.TreeDecomposition ι) :
    ∃ (m : ℕ) (D' : G.TreeDecomposition (Fin m)),
      1 ≤ m ∧ m ≤ Fintype.card V + 1 ∧ D'.width ≤ D.width := by
  classical
  obtain ⟨_, R, hR⟩ := D.exists_rooted_width_eq
  refine ⟨R.prune.1 + 1, R.prune.2.toTreeDecomposition, Nat.succ_pos _,
    Nat.add_le_add_right R.prune_nodes_le 1, ?_⟩
  rw [RootedTreeDecomposition.width_toTreeDecomposition, ← hR]
  exact R.prune_width_le

end BagContraction

end SimpleGraph
