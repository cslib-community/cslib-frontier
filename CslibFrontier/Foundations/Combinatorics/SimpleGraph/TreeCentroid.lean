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

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable

/-!
# Tree centroid decomposition and running-intersection separation

Graph-theoretic lemmas on `SimpleGraph.IsTree` and `SimpleGraph.TreeDecomposition`
([CyganEtAl2015]):

1. **Tree centroid decomposition (`exists_subtree_centroid`):**
   every finite connected subtree `S` of a tree `T` contains a centroid `c ∈ S` whose
   removal partitions `S.erase c` into connected subtrees `subtreeSide hT S u c` each of
   cardinality at most `S.card / 2` (derived from `SimpleGraph.exists_weighted_tree_centroid`).
2. **Running-intersection edge separation (`mem_bag_of_mem_treeSide_and_notMem`):**
   along any tree edge `D.tree.Adj c u` of a tree decomposition `D`, any vertex appearing in
   bags on both sides of the edge lies in both `D.bag c` and `D.bag u`.

## Main definitions

* `SimpleGraph.subtreeSide`: vertices of `S` strictly closer to `u` than to `c` in `T`.

## Main results

* `SimpleGraph.exists_subtree_centroid`
* `SimpleGraph.mem_bag_of_mem_treeSide_and_notMem`

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [R. Diestel, *Graph Theory*][Diestel2025]
-/

public section

namespace SimpleGraph

/-! ### Part 1: Tree centroid lemma and connected branches -/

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

/-- When `c ≠ u` and `u ∈ S`, `u` lies in `subtreeSide hT S u c`. -/
theorem self_mem_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u : ι} (hu : u ∈ S)
    (hcu : c ≠ u) : u ∈ subtreeSide hT S u c := by
  refine (mem_subtreeSide_iff hT).mpr ⟨hu, ?_⟩
  simp only [SimpleGraph.IsTree.mem_treeSide, SimpleGraph.IsTree.pathTo_self,
    SimpleGraph.Walk.length_nil]
  cases hT.pathTo u c with
  | nil => exact absurd rfl hcu
  | cons _ _ => exact Nat.succ_pos _

/-- `c` does not lie in `subtreeSide hT S u c`. -/
theorem notMem_subtreeSide_self (hT : T.IsTree) {S : Finset ι} {c u : ι} :
    c ∉ subtreeSide hT S u c := fun hc =>
  Nat.not_lt_zero _ <| by
    simpa only [SimpleGraph.IsTree.mem_treeSide, SimpleGraph.IsTree.pathTo_self,
      SimpleGraph.Walk.length_nil] using ((mem_subtreeSide_iff hT).mp hc).2

/-- `subtreeSide hT S u c ⊆ S.erase c`. -/
theorem subtreeSide_subset_erase [DecidableEq ι] (hT : T.IsTree) {S : Finset ι} {c u : ι} :
    subtreeSide hT S u c ⊆ S.erase c := by
  intro w hw
  refine Finset.mem_erase.mpr ⟨?_, ((mem_subtreeSide_iff hT).mp hw).1⟩
  rintro rfl
  exact notMem_subtreeSide_self hT hw

/-- Distinct neighbors `u ≠ u'` of `c` determine disjoint `subtreeSide`s in `S`. -/
theorem disjoint_subtreeSide (hT : T.IsTree) {S : Finset ι} {c u u' : ι} (hu : T.Adj c u)
    (hu' : T.Adj c u') (hne : u ≠ u') :
    Disjoint (subtreeSide hT S u c) (subtreeSide hT S u' c) := by
  refine Finset.disjoint_left.mpr fun w hwu hwu' => ?_
  exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj hu hu' hne)
    ((mem_subtreeSide_iff hT).mp hwu).2 ((mem_subtreeSide_iff hT).mp hwu').2

/-- Any walk crossing from `hT.treeSide u c` to its complement passes through both `u` and `c`. -/
private theorem walk_crosses_treeSide (hT : T.IsTree) {u c a b : ι} (huc : T.Adj u c)
    (p : T.Walk a b) (ha : a ∈ hT.treeSide u c) (hb : b ∉ hT.treeSide u c) :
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
  obtain ⟨p⟩ := hconn ⟨w, hw⟩ ⟨c, hc⟩
  obtain ⟨huq, _⟩ := walk_crosses_treeSide hT hcu.symm
    (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom) hw_side
    (hT.not_mem_treeSide_other hcu.symm)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at huq
  obtain ⟨⟨u', hu'S⟩, _, hu'eq⟩ := huq
  have hu'eq' : u' = u := hu'eq
  exact ⟨u', hu'S, hu'eq' ▸ hcu, (mem_subtreeSide_iff hT).mpr ⟨hw, hu'eq' ▸ hw_side⟩⟩

/-- In a tree, a simple path whose endpoints both lie in `hT.treeSide u c` stays entirely inside
`hT.treeSide u c`. -/
private theorem isPath_subset_treeSide (hT : T.IsTree) {u c a b : ι}
    {p : T.Walk a b} (hp : p.IsPath) (ha : a ∈ hT.treeSide u c) (hb : b ∈ hT.treeSide u c) :
    ∀ x ∈ p.support, x ∈ hT.treeSide u c := by
  have hmem (x : ι) : x ∈ hT.treeSide u c ↔ (hT.pathTo u x).length < (hT.pathTo c x).length := by
    have h (r : ι) : (hT.pathTo x r).length = (hT.pathTo r x).length := by
      rw [← SimpleGraph.Walk.length_reverse, hT.eq_pathTo r (hT.isPath_pathTo x r).reverse]
    rw [SimpleGraph.IsTree.mem_treeSide, h u, h c]
  have hmono {x y : ι} (hyu : y ≠ u) (hpy : hT.parent u y = x) (hx : x ∉ hT.treeSide u c) :
      y ∉ hT.treeSide u c := by
    have hu := hpy ▸ hT.length_pathTo_parent u hyu
    have hc : (hT.pathTo c y).length ≤ (hT.pathTo c x).length + 1 := by
      rcases (hT.adj_iff_parent c).mp (hpy ▸ hT.adj_parent u hyu) with ⟨hyc, rfl⟩ | ⟨hxc, rfl⟩
      · have := hT.length_pathTo_parent c hyc
        omega
      · have := hT.length_pathTo_parent c hxc
        omega
    rw [hmem] at hx ⊢
    omega
  have hout : ∀ {x y b : ι} {q : T.Walk y b}, q.IsPath → y ∉ hT.treeSide u c →
      hT.parent u y = x → x ∉ q.support → b ∉ hT.treeSide u c := by
    intro x y b q
    induction q generalizing x with
    | nil => exact fun _ hy _ _ => hy
    | @cons y z b hyz q' ih =>
      intro hq hy hpy hx_not
      rcases (hT.adj_iff_parent u).mp hyz with ⟨_, hpy'⟩ | ⟨hzu, hpz⟩
      · rw [hpy.symm.trans hpy'] at hx_not
        exact (hx_not (List.mem_cons_of_mem y q'.start_mem_support)).elim
      · exact ih hq.of_cons (hmono hzu hpz hy) hpz (List.nodup_cons.mp hq.support_nodup).1
  induction p with
  | nil => exact fun x hx => (List.mem_singleton.mp hx) ▸ ha
  | @cons x y z hxy q ih =>
    have hy : y ∈ hT.treeSide u c := by
      by_contra hynot
      rcases (hT.adj_iff_parent u).mp hxy with ⟨hxu, hpx⟩ | ⟨_, hpy⟩
      · exact hmono hxu hpx hynot ha
      · exact hout hp.of_cons hynot hpy (List.nodup_cons.mp hp.support_nodup).1 hb
    intro w hw
    exact (List.mem_cons.mp hw).elim (· ▸ ha) (ih hp.of_cons hy hb w)

/-- When `S` is connected, `subtreeSide hT S u c` is again connected. -/
theorem subtreeSide_preconnected (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Preconnected) {c u : ι} :
    (T.induce (subtreeSide hT S u c : Set ι)).Preconnected := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := (mem_subtreeSide_iff hT).mp ha
  have hb' := (mem_subtreeSide_iff hT).mp hb
  obtain ⟨p⟩ := hconn ⟨a, ha'.1⟩ ⟨b, hb'.1⟩
  let q := (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom).toPath
  have hq_in_S : ∀ x ∈ q.val.support, x ∈ S := fun x hx => by
    have hx' := SimpleGraph.Walk.support_toPath_subset_support _ hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
    obtain ⟨⟨_, hx'S⟩, _, rfl⟩ := hx'
    exact hx'S
  exact ⟨q.val.induce (subtreeSide hT S u c : Set ι) fun x hx =>
    (mem_subtreeSide_iff hT).mpr ⟨hq_in_S x hx,
      isPath_subset_treeSide hT q.property ha'.2 hb'.2 x hx⟩⟩

/-- **Tree centroid theorem (subtree form):** every finite connected subtree `S` of a tree `T`
contains a centroid vertex `c ∈ S` such that for every neighbor `u` of `c` in `T`, the branch
`subtreeSide hT S u c` has cardinality at most `S.card / 2`. -/
theorem exists_subtree_centroid (hT : T.IsTree) {S : Finset ι}
    (hconn : (T.induce (S : Set ι)).Connected) :
    ∃ c ∈ S, ∀ u : ι, T.Adj c u → (subtreeSide hT S u c).card ≤ S.card / 2 := by
  classical
  let T' := T.induce (S : Set ι)
  let emb : T' ↪g T := SimpleGraph.Embedding.induce (S : Set ι)
  have hemb : Function.Injective emb.toHom := emb.injective
  have hT' : T'.IsTree := ⟨hconn, fun _ _ hp => hT.isAcyclic _ (hp.map hemb)⟩
  have hlen : ∀ a b : ↥(S : Set ι), (hT'.pathTo a b).length = (hT.pathTo a.val b.val).length := by
    intro a b
    have hmap : ((hT'.pathTo a b).map emb.toHom).IsPath := (hT'.isPath_pathTo a b).map hemb
    rw [← SimpleGraph.Walk.length_map emb.toHom, hT.eq_pathTo a.val hmap]
    rfl
  obtain ⟨c, hc⟩ := exists_weighted_tree_centroid hT' (fun _ => 1)
  refine ⟨c.val, c.property, fun u hcu => ?_⟩
  by_cases huS : u ∈ S
  · let u' : ↥(S : Set ι) := ⟨u, huS⟩
    have hside : ∀ x : ↥(S : Set ι), x ∈ hT'.treeSide u' c ↔ x.val ∈ hT.treeSide u c.val :=
      fun x => by simp only [SimpleGraph.IsTree.mem_treeSide, hlen]; rfl
    have hcard : (subtreeSide hT S u c.val).card =
        (Finset.univ.filter fun x : ↥(S : Set ι) => x ∈ hT'.treeSide u' c).card := by
      refine Finset.card_bij (fun w hw => ⟨w, ((mem_subtreeSide_iff hT).mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hside ⟨w, ((mem_subtreeSide_iff hT).mp hw).1⟩).mpr ((mem_subtreeSide_iff hT).mp hw).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x hx
        exact ⟨x.val, (mem_subtreeSide_iff hT).mpr ⟨x.property,
          (hside x).mp (Finset.mem_filter.mp hx).2⟩, rfl⟩
    have hbound := hc u' hcu
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Finset.coe_sort_coe,
      Fintype.card_coe] at hbound
    have hcard' : (subtreeSide hT S u c.val).card =
        (@Finset.filter ↥(S : Set ι) (fun x => x ∈ hT'.treeSide u' c)
          (Classical.decPred _) Finset.univ).card := by
      convert hcard
    have h2 : 2 * (subtreeSide hT S u c.val).card ≤ S.card := by
      rw [hcard']
      convert hbound
    omega
  · have hempty : subtreeSide hT S u c.val = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwS, hwside⟩ := (mem_subtreeSide_iff hT).mp hw
      obtain ⟨p⟩ := hconn ⟨w, hwS⟩ c
      have hu_in := (walk_crosses_treeSide hT hcu.symm
        (p.map (SimpleGraph.Embedding.induce (S : Set ι)).toHom)
        hwside (hT.not_mem_treeSide_other hcu.symm)).1
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hu_in
      obtain ⟨⟨u', hu'S⟩, _, rfl⟩ := hu_in
      exact huS hu'S
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

end TreeCentroid

/-! ### Part 2: Running-intersection edge separation -/

section BagSeparation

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

end BagSeparation

end SimpleGraph
