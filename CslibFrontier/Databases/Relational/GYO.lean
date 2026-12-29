/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Databases.Relational.JoinTree
public import CslibFrontier.Databases.Relational.Yannakakis
public import CslibFrontier.Foundations.Data.List.SortBy
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide

/-!
# Acyclic query recognition and join-tree construction via GYO reduction

A full conjunctive query is given by a finite family of relation-occurrence schemas
`bag : ι → Finset Attr` (indexed by occurrence identifiers `ι`, so repeated schemas remain
distinct). It admits a *join tree* (`HasJoinTree bag`) when there is a tree `T` on `ι` satisfying
the running-intersection property (`IsJoinTree bag T`): for every attribute `a`, the occurrences
whose bags contain `a` induce a preconnected subgraph of `T`.

The Graham-Yu-Ozsoyoglu (GYO) reduction iteratively identifies an *ear* (`IsEar`): a distinct pair
`(i, j)` of active occurrences such that every attribute shared by `i` with any other active
occurrence lies in `bag j`. Removing an arbitrary ear (even one that is not a leaf of a given
witnessing tree) preserves join-tree existence in both directions
(`hasJoinTree_erase_iff_of_isEar`), and every nontrivial join tree supplies an ear via a leaf
(`exists_ear_of_isJoinTree`).

Using structural fuel recursion on a duplicate-free enumeration of occurrences, GYO both decides
acyclicity (`isAcyclicQuery`, `decidableHasJoinTree`) and incrementally reconstructs an inductive
`JoinTree` paired with a bag-preserving node bijection (`JoinTreePresentation`,
`buildJoinTreeOfList`, `buildJoinTree`). Cast-free table transport via `project` feeds any
occurrence-indexed database instance directly into Yannakakis's full-reducer evaluation
(`JoinTree.reduce` and `JoinTree.evaluate`), characterizing the output rows directly in terms of
membership in every original relation (`JoinTreePresentation.mem_evaluateTables`,
`mem_evaluateAcyclic`).

The algorithm is classical, originating with Graham [Graham1979], Yu and Ozsoyoglu
[YuOzsoyoglu1979], and Beeri, Fagin, Maier, and Yannakakis [BeeriFaginMaierYannakakis1983], paired
here with Yannakakis's algorithm [Yannakakis1981]. The definitions and proofs below are this
library's own set-semantics formulation for full conjunctive queries; the texts of the papers were
not consulted, and no running-time or intermediate-size bounds are claimed.

## Main definitions

* `IsJoinTree`, `HasJoinTree`: graph-theoretic join trees and join-tree existence on occurrence
  identifiers.
* `IsEar`: the GYO ear condition on a finite set of active occurrences.
* `fullSchema`: the union of all occurrence bags in a finite query.
* `JoinTreePresentation`: an inductive `JoinTree` paired with a bag- and root-preserving node
  bijection to the original occurrence index type.
* `buildJoinTreeOfList`, `buildJoinTree`: computable GYO join-tree constructors.
* `isAcyclicQuery`, `decidableHasJoinTree`: order-independent computable acyclicity recognition.
* `JoinTreePresentation.transportTables`, `JoinTreePresentation.evaluateTables`, `evaluateAcyclic`:
  cast-free transport of occurrence-indexed tables into Yannakakis's algorithm.

## Main results

* `exists_ear_of_isJoinTree`, `exists_isEar_of_hasJoinTree`: every nontrivial finite join tree
  supplies a GYO ear.
* `hasJoinTree_subtype_ne_iff_of_ear`, `hasJoinTree_erase_iff_of_isEar`: removing any ear
  preserves join-tree existence in both directions.
* `buildJoinTreeOfList_isSome_iff`, `buildJoinTree_isSome_iff`, `isAcyclicQuery_eq_true_iff`:
  soundness and completeness of executable GYO recognition and join-tree construction.
* `JoinTreePresentation.mem_evaluateTables`, `mem_evaluateAcyclic`: end-to-end correctness of
  GYO join-tree construction followed by Yannakakis's algorithm.
* `JoinTreePresentation.table_reduce_transportTables`: full-reducer property transported back to
  each occurrence's bag.

## References

* [C. Beeri, R. Fagin, D. Maier, and M. Yannakakis, *On the Desirability of Acyclic Database
  Schemes*][BeeriFaginMaierYannakakis1983]
* [M. H. Graham, *On the Universal Relation*][Graham1979]
* [M. Yannakakis, *Algorithms for Acyclic Database Schemes*][Yannakakis1981]
* [C. T. Yu and M. Z. Ozsoyoglu, *An Algorithm for Tree-Query Membership of a Distributed
  Query*][YuOzsoyoglu1979]
-/

public section

namespace Cslib.Database

open Cslib.ForMathlib.SimpleGraph

variable {Attr : Type*} {ι ι' : Type*}

/-! ### Graph-theoretic join trees -/

/-- A graph `T` on relation occurrences `ι` is a join tree for `bag` when `T` is a tree and every
attribute induces a preconnected subgraph on the occurrences whose bags contain it. -/
@[expose] def IsJoinTree (bag : ι → Finset Attr) (T : SimpleGraph ι) : Prop :=
  T.IsTree ∧ ∀ a : Attr, (T.induce {i | a ∈ bag i}).Preconnected

/-- A family of relation-occurrence schemas admits a join tree. Because a tree is connected and
therefore nonempty, an empty occurrence type has no join tree. -/
@[expose] def HasJoinTree (bag : ι → Finset Attr) : Prop :=
  ∃ T : SimpleGraph ι, IsJoinTree bag T

private theorem isJoinTree_comap {bag : ι → Finset Attr} {T : SimpleGraph ι}
    (h : IsJoinTree bag T) (e : ι' ≃ ι) : IsJoinTree (bag ∘ e) (T.comap e) := by
  obtain ⟨hT, hbag⟩ := h
  let iso : T.comap e ≃g T := ⟨e, Iff.rfl⟩
  refine ⟨iso.isTree_iff.mpr hT, fun a => ?_⟩
  let eInd : (T.comap e).induce {j | a ∈ bag (e j)} ≃g T.induce {i | a ∈ bag i} :=
    ⟨Equiv.subtypeEquiv e (fun _ => Iff.rfl), Iff.rfl⟩
  exact eInd.preconnected_iff.mpr (hbag a)

/-- Join-tree existence is invariant under reindexing the relation occurrences by an equivalence. -/
theorem HasJoinTree.iff_of_equiv (e : ι' ≃ ι) (bag : ι → Finset Attr) :
    HasJoinTree (bag ∘ e) ↔ HasJoinTree bag := by
  refine ⟨fun ⟨T, h⟩ => ⟨T.comap e.symm, ?_⟩, fun ⟨T, h⟩ => ⟨T.comap e, isJoinTree_comap h e⟩⟩
  have h' := isJoinTree_comap h e.symm
  have hcomp : (bag ∘ e) ∘ e.symm = bag := by
    funext i
    simp
  rwa [hcomp] at h'

private theorem not_hasJoinTree_of_isEmpty [IsEmpty ι] (bag : ι → Finset Attr) :
    ¬ HasJoinTree bag := by
  rintro ⟨_, hT, _⟩
  exact IsEmpty.elim ‹IsEmpty ι› hT.connected.nonempty.some

private theorem hasJoinTree_of_subsingleton [Subsingleton ι] [Nonempty ι]
    (bag : ι → Finset Attr) : HasJoinTree bag := by
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, fun _ x y => ?_⟩
  rw [Subsingleton.elim x y]

/-! ### GYO ears and ear-removal invariance -/

/-- Occurrence `i` is a GYO ear of `active` with parent `j` when `i` and `j` are distinct active
occurrences and every attribute shared by `i` with any other active occurrence lies in `bag j`. -/
@[expose] def IsEar [DecidableEq Attr] (active : Finset ι) (bag : ι → Finset Attr)
    (i j : ι) : Prop :=
  i ∈ active ∧ j ∈ active ∧ i ≠ j ∧ ∀ k ∈ active, k ≠ i → bag i ∩ bag k ⊆ bag j

/-- The GYO ear predicate on a finite active occurrence set is decidable. -/
instance decidableIsEar [DecidableEq ι] [DecidableEq Attr]
    (active : Finset ι) (bag : ι → Finset Attr) (i j : ι) :
    Decidable (IsEar active bag i j) :=
  inferInstanceAs (Decidable
    (i ∈ active ∧ j ∈ active ∧ i ≠ j ∧ ∀ k ∈ active, k ≠ i → bag i ∩ bag k ⊆ bag j))

/-- Every nontrivial finite join tree has a leaf whose unique neighbor covers every attribute
shared by the leaf with any other occurrence. -/
theorem exists_ear_of_isJoinTree [Finite ι] [Nontrivial ι] [DecidableEq Attr]
    {bag : ι → Finset Attr} {T : SimpleGraph ι} (h : IsJoinTree bag T) :
    ∃ i j : ι, i ≠ j ∧ ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hT, hbag⟩ := h
  obtain ⟨i, hi⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨j, hij, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hi
  refine ⟨i, j, hij.ne, fun k hki a ha => ?_⟩
  obtain ⟨hai, hak⟩ := Finset.mem_inter.mp ha
  obtain ⟨w⟩ := hbag a ⟨i, hai⟩ ⟨k, hak⟩
  cases w with
  | nil => exact (hki rfl).elim
  | @cons _ y _ hiy _ =>
    have hyj : y.val = j := huniq y.val hiy
    exact hyj ▸ y.property

/-- Any active set of at least two occurrences admitting a join tree contains a GYO ear. -/
theorem exists_isEar_of_hasJoinTree [DecidableEq Attr] {active : Finset ι}
    {bag : ι → Finset Attr} (hcard : 2 ≤ active.card)
    (h : HasJoinTree (fun k : active => bag k.val)) :
    ∃ i j : ι, IsEar active bag i j := by
  have : Nontrivial active := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
    omega
  obtain ⟨T, hT⟩ := h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hcov⟩ := exists_ear_of_isJoinTree hT
  refine ⟨i, j, hi, hj, fun hEq => hij (Subtype.ext hEq), fun k hk hki => ?_⟩
  exact hcov ⟨k, hk⟩ (fun hEq => hki (congrArg Subtype.val hEq))

/-- In a join tree rooted at `j`, any attribute shared by an ear `i` with another occurrence lies
in the bag of `i`'s parent `hT.parent j i`. -/
private theorem mem_bag_parent_of_ear [DecidableEq Attr] {bag : ι → Finset Attr}
    {T : SimpleGraph ι} (hT : T.IsTree)
    (hbag : ∀ a : Attr, (T.induce {k | a ∈ bag k}).Preconnected)
    {i j u : ι} (hij : i ≠ j) (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j)
    (hui : u ≠ i) {a : Attr} (ha : a ∈ bag i ∩ bag u) :
    a ∈ bag (hT.parent j i) := by
  have haj : a ∈ bag j := hcov u hui ha
  have hai : a ∈ bag i := (Finset.mem_inter.mp ha).1
  obtain ⟨w⟩ := hbag a ⟨i, hai⟩ ⟨j, haj⟩
  have hadj : T.Adj i (hT.parent j i) := hT.adj_parent j hij
  have hi_side : i ∈ hT.treeSide i (hT.parent j i) := hT.self_mem_treeSide_of_adj hadj
  have hj_not : j ∉ hT.treeSide i (hT.parent j i) := by
    rw [hT.mem_treeSide]
    have hlen := hT.length_pathTo_parent j hij
    omega
  exact (mem_of_induce_walk_crosses_treeSide hT hadj w hi_side hj_not).2

/-- Re-parent every child of `i` to `hT.parent j i` after deleting `i` from a tree rooted at `j`. -/
private noncomputable def contractParent {T : SimpleGraph ι} (hT : T.IsTree)
    {i j : ι} (hij : i ≠ j) (x : {k : ι // k ≠ i}) : {k : ι // k ≠ i} :=
  letI := Classical.decEq ι
  if h : hT.parent j x.val = i then
    ⟨hT.parent j i, (hT.adj_parent j hij).ne.symm⟩
  else
    ⟨hT.parent j x.val, h⟩

private theorem contractParent_root {T : SimpleGraph ι} (hT : T.IsTree) {i j : ι} (hij : i ≠ j) :
    contractParent hT hij ⟨j, hij.symm⟩ = ⟨j, hij.symm⟩ := by
  apply Subtype.ext
  simp [contractParent, hij.symm]

private theorem rank_contractParent_lt {T : SimpleGraph ι} (hT : T.IsTree)
    {i j : ι} (hij : i ≠ j) (x : {k : ι // k ≠ i}) (hx : x ≠ ⟨j, hij.symm⟩) :
    (hT.pathTo j (contractParent hT hij x).val).length < (hT.pathTo j x.val).length := by
  have hxj : x.val ≠ j := fun h => hx (Subtype.ext h)
  have hlen₁ := hT.length_pathTo_parent j hxj
  by_cases hpi : hT.parent j x.val = i
  · have hlen₂ := hT.length_pathTo_parent j hij
    have hval : (contractParent hT hij x).val = hT.parent j i := by
      simp [contractParent, hpi]
    rw [hval]
    rw [hpi] at hlen₁
    omega
  · have hval : (contractParent hT hij x).val = hT.parent j x.val := by
      simp [contractParent, hpi]
    rw [hval]
    omega

private theorem isTree_parentGraph_contractParent {T : SimpleGraph ι} (hT : T.IsTree)
    {i j : ι} (hij : i ≠ j) : (SimpleGraph.parentGraph (contractParent hT hij)).IsTree := by
  classical
  let p := contractParent hT hij
  let r : {k : ι // k ≠ i} := ⟨j, hij.symm⟩
  let rk (x : {k : ι // k ≠ i}) : ℕ := (hT.pathTo j x.val).length
  have hadj_iff := @SimpleGraph.parentGraph_adj_of_rank _ p r rk
    (contractParent_root hT hij) (rank_contractParent_lt hT hij)
  have hreach (x) : (SimpleGraph.parentGraph p).Reachable x r := by
    induction x using (measure rk).wf.induction with
    | h x ih =>
      exact if hx : x = r then hx ▸ .refl _ else
        (hadj_iff.mpr (Or.inl ⟨hx, rfl⟩)).reachable.trans
          (ih _ (rank_contractParent_lt hT hij x hx))
  refine ⟨{ preconnected := fun x y => (hreach x).trans (hreach y).symm, nonempty := ⟨r⟩ },
    fun v c hc => ?_⟩
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image rk
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  let c' := c.rotate m (List.mem_toFinset.mp hm)
  have hc' : c'.IsCycle := hc.rotate (List.mem_toFinset.mp hm)
  have huniq {x} (hmx : (SimpleGraph.parentGraph p).Adj m x) (hx : x ∈ c'.support) : x = p m := by
    have hxle := hmax x (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m _).mp hx))
    rcases hadj_iff.mp hmx with ⟨-, rfl⟩ | ⟨hxr, hpx⟩
    · rfl
    · exact absurd (hpx ▸ rank_contractParent_lt hT hij x hxr) (Nat.not_lt.mpr hxle)
  exact hc'.snd_ne_penultimate
    ((huniq (c'.adj_snd hc'.not_nil) (c'.getVert_mem_support 1)).trans
      (huniq (c'.adj_penultimate hc'.not_nil).symm (c'.getVert_mem_support _)).symm)

private theorem reachable_contractParent_step {bag : ι → Finset Attr}
    {T : SimpleGraph ι} (hT : T.IsTree) {i j : ι} (hij : i ≠ j) {a : Attr}
    (hp0 : a ∈ bag i → a ∈ bag (hT.parent j i))
    {x y : {k : ι // a ∈ bag k}} (hxj : x.val ≠ j) (hpx : hT.parent j x.val = y.val) :
    letI := Classical.decEq ι
    let T' := SimpleGraph.parentGraph (contractParent hT hij)
    let S' : Set {k : ι // k ≠ i} := {z | a ∈ bag z.val}
    let p0 : {k : ι // k ≠ i} := ⟨hT.parent j i, (hT.adj_parent j hij).ne.symm⟩
    let lift (k : {k : ι // a ∈ bag k}) : S' :=
      if hk : k.val = i then ⟨p0, hp0 (hk ▸ k.property)⟩ else ⟨⟨k.val, hk⟩, k.property⟩
    (T'.induce S').Reachable (lift x) (lift y) := by
  classical
  intro T' S' p0 lift
  by_cases hxi : x.val = i
  · have hyval : y.val = p0.val := by rw [← hpx, hxi]
    have heq : lift x = lift y := by
      apply Subtype.ext
      apply Subtype.ext
      simp [lift, hxi, hyval, p0.property]
    rw [heq]
  · have hne : (⟨x.val, hxi⟩ : {k : ι // k ≠ i}) ≠ ⟨j, hij.symm⟩ :=
      fun h => hxj (congrArg Subtype.val h)
    have hadj : T'.Adj ⟨x.val, hxi⟩ (contractParent hT hij ⟨x.val, hxi⟩) :=
      (SimpleGraph.parentGraph_adj_of_rank
        (rk := fun z : {k : ι // k ≠ i} => (hT.pathTo j z.val).length)
        (contractParent_root hT hij) (rank_contractParent_lt hT hij)).mpr (Or.inl ⟨hne, rfl⟩)
    have hcp : contractParent hT hij ⟨x.val, hxi⟩ = (lift y).val := by
      by_cases hyi : y.val = i
      · apply Subtype.ext
        simp [contractParent, hpx, hyi, lift, p0]
      · apply Subtype.ext
        simp [contractParent, hpx, hyi, lift]
    have hreach : (T'.induce S').Adj (lift x) (lift y) := by
      change T'.Adj (lift x).val (lift y).val
      rw [← hcp]
      have hlx : (lift x).val = ⟨x.val, hxi⟩ := by simp [lift, hxi]
      rw [hlx]
      exact hadj
    exact hreach.reachable

private theorem preconnected_parentGraph_contractParent [DecidableEq Attr]
    {bag : ι → Finset Attr} {T : SimpleGraph ι} (hT : T.IsTree)
    (hbag : ∀ a : Attr, (T.induce {k | a ∈ bag k}).Preconnected)
    {i j : ι} (hij : i ≠ j) (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j) (a : Attr) :
    ((SimpleGraph.parentGraph (contractParent hT hij)).induce
      {x : {k : ι // k ≠ i} | a ∈ bag x.val}).Preconnected := by
  classical
  let p0 : {k : ι // k ≠ i} := ⟨hT.parent j i, (hT.adj_parent j hij).ne.symm⟩
  intro u v
  have hp0 : a ∈ bag i → a ∈ bag p0.val := fun hai =>
    mem_bag_parent_of_ear hT hbag hij hcov u.val.property (Finset.mem_inter.mpr ⟨hai, u.property⟩)
  let lift (k : {k : ι // a ∈ bag k}) : {x : {k : ι // k ≠ i} // a ∈ bag x.val} :=
    if hk : k.val = i then ⟨p0, hp0 (hk ▸ k.property)⟩ else ⟨⟨k.val, hk⟩, k.property⟩
  have hlift {x y : {k : ι // a ∈ bag k}} (w : (T.induce {k | a ∈ bag k}).Walk x y) :
      ((SimpleGraph.parentGraph (contractParent hT hij)).induce
        {z : {k : ι // k ≠ i} | a ∈ bag z.val}).Reachable (lift x) (lift y) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      rcases (hT.adj_iff_parent j).mp hxy with ⟨hxj, hpx⟩ | ⟨hyj, hpy⟩
      · exact (reachable_contractParent_step hT hij hp0 hxj hpx).trans ih
      · exact (reachable_contractParent_step hT hij hp0 hyj hpy).symm.trans ih
  obtain ⟨w⟩ := hbag a ⟨u.val.val, u.property⟩ ⟨v.val.val, v.property⟩
  have hself (z : {x : {k : ι // k ≠ i} // a ∈ bag x.val}) : lift ⟨z.val.val, z.property⟩ = z :=
    Subtype.ext (by simp [lift, z.val.property])
  simpa only [hself u, hself v] using hlift w

/-- Removing an ear `i` (with parent `j`) preserves join-tree existence in both directions on an
arbitrary occurrence index type, even when `i` is an internal (non-leaf) node of a witnessing join
tree. -/
theorem hasJoinTree_subtype_ne_iff_of_ear [DecidableEq Attr]
    {bag : ι → Finset Attr} {i j : ι} (hij : i ≠ j)
    (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j) :
    HasJoinTree (fun k : {k : ι // k ≠ i} => bag k.val) ↔ HasJoinTree bag := by
  classical
  constructor
  · rintro ⟨T₀, hT₀, hbag₀⟩
    let T : SimpleGraph ι :=
      T₀.map (Function.Embedding.subtype (· ≠ i)) ⊔ SimpleGraph.edge i j
    let emb : T₀ →g T :=
      ⟨Subtype.val, fun h => Or.inl ((SimpleGraph.map_adj ..).mpr ⟨_, _, h, rfl, rfl⟩)⟩
    have hadj_ij : T.Adj i j := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hij⟩)
    have hadj_i {v : ι} (h : T.Adj i v) : v = j := by
      simp only [T, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj] at h
      rcases h with ⟨a, -, -, hEq, -⟩ | ⟨⟨-, rfl⟩ | ⟨hji, -⟩, -⟩
      · exact (a.property hEq).elim
      · rfl
      · exact (hij hji).elim
    have hreach (u : ι) : T.Reachable u j :=
      if hu : u = i then hu ▸ hadj_ij.reachable else (hT₀.connected ⟨u, hu⟩ ⟨j, hij.symm⟩).map emb
    have hacyc : T.IsAcyclic := fun v c hc => by
      by_cases hi : i ∈ c.support
      · exact (hc.rotate hi).snd_ne_penultimate
          ((hadj_i ((c.rotate i hi).adj_snd (hc.rotate hi).not_nil)).trans
            (hadj_i ((c.rotate i hi).adj_penultimate (hc.rotate hi).not_nil).symm).symm)
      · let f : T.induce {k : ι | k ≠ i} →g T₀ :=
          ⟨id, fun {x y} h => by
            simp only [SimpleGraph.induce_adj, T, SimpleGraph.sup_adj, SimpleGraph.map_adj,
              SimpleGraph.edge_adj] at h
            rcases h with ⟨a, b, hab, ha, hb⟩ | ⟨⟨hx, -⟩ | ⟨-, hy⟩, -⟩
            · rwa [← Subtype.ext ha, ← Subtype.ext hb]
            · exact (x.property hx).elim
            · exact (y.property hy).elim⟩
        exact hT₀.isAcyclic _ ((SimpleGraph.Walk.IsCycle.of_map
          (f := (SimpleGraph.Embedding.induce _).toHom)
          (p := c.induce {k : ι | k ≠ i} fun x hx hEq => hi (hEq ▸ hx))
          (by rwa [SimpleGraph.Walk.map_induce])).map (f := f) Function.injective_id)
    refine ⟨T, ⟨{ preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨j⟩ },
      hacyc⟩, fun a u v => ?_⟩
    let embA : (T₀.induce {x : {k : ι // k ≠ i} | a ∈ bag x.val}) →g (T.induce {k | a ∈ bag k}) :=
      ⟨fun x => ⟨x.val.val, x.property⟩,
        fun h => Or.inl ((SimpleGraph.map_adj ..).mpr ⟨_, _, h, rfl, rfl⟩)⟩
    have hfrom_i {u w : {k : ι // a ∈ bag k}} (hu : u.val = i) (hw : w.val ≠ i) :
        (T.induce {k | a ∈ bag k}).Reachable u w :=
      let haj := hcov w.val hw (Finset.mem_inter.mpr ⟨hu ▸ u.property, w.property⟩)
      (SimpleGraph.Adj.reachable (G := T.induce {k | a ∈ bag k})
        (v := ⟨j, haj⟩) (hu.symm ▸ hadj_ij : T.Adj u.val j)).trans
        ((hbag₀ a ⟨⟨j, hij.symm⟩, haj⟩ ⟨⟨w.val, hw⟩, w.property⟩).map embA)
    by_cases hu : u.val = i <;> by_cases hv : v.val = i
    · rw [Subtype.ext (hu.trans hv.symm)]
    · exact hfrom_i hu hv
    · exact (hfrom_i hv hu).symm
    · exact (hbag₀ a ⟨⟨u.val, hu⟩, u.property⟩ ⟨⟨v.val, hv⟩, v.property⟩).map embA
  · rintro ⟨T, hT, hbag⟩
    exact ⟨SimpleGraph.parentGraph (contractParent hT hij),
      isTree_parentGraph_contractParent hT hij,
      preconnected_parentGraph_contractParent hT hbag hij hcov⟩

/-- Active-`Finset` form of ear-removal invariance: erasing any GYO ear from `active` preserves
join-tree existence in both directions. -/
theorem hasJoinTree_erase_iff_of_isEar [DecidableEq ι] [DecidableEq Attr]
    {active : Finset ι} {bag : ι → Finset Attr} {i j : ι} (hear : IsEar active bag i j) :
    HasJoinTree (fun k : active.erase i => bag k.val) ↔
      HasJoinTree (fun k : active => bag k.val) := by
  obtain ⟨hi, hj, hij, hcov⟩ := hear
  let e : {k : active // k ≠ ⟨i, hi⟩} ≃ active.erase i :=
    { toFun := fun k =>
        ⟨k.val.val, Finset.mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩⟩
      invFun := fun k =>
        ⟨⟨k.val, Finset.mem_of_mem_erase k.property⟩,
          fun h => (Finset.mem_erase.mp k.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : HasJoinTree (fun k : active.erase i => bag k.val) ↔
      HasJoinTree (fun k : {k : active // k ≠ ⟨i, hi⟩} => bag k.val.val) :=
    (HasJoinTree.iff_of_equiv e (fun k : active.erase i => bag k.val)).symm
  refine h1.trans (hasJoinTree_subtype_ne_iff_of_ear
    (bag := fun k : active => bag k.val) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun h => hij (congrArg Subtype.val h)) ?_)
  intro k hki
  exact hcov k.val k.property (fun h => hki (Subtype.ext h))

/-! ### Full schema and join-tree presentations -/

/-- The full schema of a finite query: the union of all occurrence bags. -/
@[expose] def fullSchema [Fintype ι] [DecidableEq Attr] (bag : ι → Finset Attr) : Finset Attr :=
  Finset.univ.biUnion bag

/-- Every occurrence's bag is contained in `fullSchema bag`. -/
theorem subset_fullSchema [Fintype ι] [DecidableEq Attr] (bag : ι → Finset Attr) (i : ι) :
    bag i ⊆ fullSchema bag :=
  Finset.subset_biUnion_of_mem bag (Finset.mem_univ i)

/-- An attribute belongs to `fullSchema bag` if and only if it belongs to some occurrence's bag. -/
@[simp] theorem mem_fullSchema [Fintype ι] [DecidableEq Attr]
    {bag : ι → Finset Attr} {a : Attr} :
    a ∈ fullSchema bag ↔ ∃ i : ι, a ∈ bag i := by
  simp [fullSchema]

/-- An inductive `JoinTree` presenting a relation-occurrence family `bag : ι → Finset Attr`,
paired with a bijection between tree nodes and occurrences preserving bags and the root. -/
structure JoinTreePresentation [DecidableEq Attr] (bag : ι → Finset Attr) where
  /-- The relation occurrence placed at the root of `tree`. -/
  root : ι
  /-- The union of all bags in `tree`. -/
  schema : Finset Attr
  /-- The inductive join tree rooted at `bag root`. -/
  tree : JoinTree (bag root) schema
  /-- Bijection between tree nodes and relation occurrences. -/
  equiv : tree.Node ≃ ι
  /-- Each tree node carries the bag of its corresponding relation occurrence. -/
  bag_eq : ∀ x : tree.Node, tree.bag x = bag (equiv x)
  /-- The root node corresponds to `root`. -/
  root_eq : equiv tree.rootNode = root

namespace JoinTreePresentation

variable [DecidableEq Attr] {bag : ι → Finset Attr}

/-- Evaluating `tree.bag` at the node corresponding to occurrence `i` recovers `bag i`. -/
@[simp, scoped grind =]
theorem bag_symm (pres : JoinTreePresentation bag) (i : ι) :
    pres.tree.bag (pres.equiv.symm i) = bag i := by
  simp [pres.bag_eq]

/-- Every `JoinTreePresentation` witnesses graph-theoretic join-tree existence. -/
theorem hasJoinTree (pres : JoinTreePresentation bag) : HasJoinTree bag := by
  refine (HasJoinTree.iff_of_equiv pres.equiv bag).mp ⟨pres.tree.graph, pres.tree.isTree_graph, ?_⟩
  intro a
  have hset : {x : pres.tree.Node | a ∈ (bag ∘ pres.equiv) x} =
      {x : pres.tree.Node | a ∈ pres.tree.bag x} := by
    ext x
    simp [pres.bag_eq]
  rw [hset]
  exact pres.tree.preconnected_bag a

/-- The schema accumulated by a `JoinTreePresentation` equals `fullSchema bag`. -/
theorem schema_eq_fullSchema [Fintype ι] (pres : JoinTreePresentation bag) :
    pres.schema = fullSchema bag := by
  ext a
  rw [mem_fullSchema]
  refine ⟨fun ha => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := pres.tree.exists_mem_bag ha
    exact ⟨pres.equiv x, (pres.bag_eq x).subset hx⟩
  · exact pres.tree.bag_subset (pres.equiv.symm i) (by simpa using hi)

/-- Reindex a join-tree presentation along an equivalence of relation occurrences. -/
@[expose] def reindex {e : ι' ≃ ι} (pres : JoinTreePresentation (bag ∘ e)) :
    JoinTreePresentation bag where
  root := e pres.root
  schema := pres.schema
  tree := pres.tree
  equiv := pres.equiv.trans e
  bag_eq x := pres.bag_eq x
  root_eq := congrArg e pres.root_eq

end JoinTreePresentation

/-! ### Computable GYO recognition and incremental `JoinTree` construction -/

namespace GYO

/-- Result of attaching a single leaf bag `B` below a node of `p`, packaged with a cast-free schema
witness and node equivalence. -/
structure LeafAttach [DecidableEq Attr] {R S : Finset Attr}
    (p : JoinTree R S) (B : Finset Attr) where
  /-- Accumulated schema of the extended tree. -/
  schema : Finset Attr
  /-- Extended inductive join tree with the same root bag `R`. -/
  tree : JoinTree R schema
  /-- Equality between `schema` and `S ∪ B`. -/
  schema_eq : schema = S ∪ B
  /-- Node equivalence separating original nodes of `p` from the newly attached leaf. -/
  nodeEquiv : tree.Node ≃ p.Node ⊕ Unit
  /-- Each node carries either its original bag in `p` or the attached leaf bag `B`. -/
  bag_eq : ∀ y : tree.Node, tree.bag y = Sum.elim p.bag (fun _ => B) (nodeEquiv y)
  /-- The root node of `tree` corresponds to the original root node of `p`. -/
  root_eq : nodeEquiv tree.rootNode = Sum.inl p.rootNode

private theorem sep_attach_left [DecidableEq Attr] {R S₁ T U B : Finset Attr}
    {p₁ : JoinTree R S₁} {x₁ : p₁.Node} (sep : S₁ ∩ U ⊆ R ∩ T)
    (hsep : (S₁ ∪ U) ∩ B ⊆ p₁.bag x₁) : (S₁ ∪ B) ∩ U ⊆ R ∩ T := by
  intro a ha
  obtain ⟨ha₁, haU⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp ha₁ with haS₁ | haB
  · exact sep (Finset.mem_inter.mpr ⟨haS₁, haU⟩)
  · have hax : a ∈ p₁.bag x₁ :=
      hsep (Finset.mem_inter.mpr ⟨Finset.mem_union_right S₁ haU, haB⟩)
    exact sep (Finset.mem_inter.mpr ⟨p₁.bag_subset x₁ hax, haU⟩)

private theorem sep_attach_right [DecidableEq Attr] {R S₁ T U B : Finset Attr}
    {p₂ : JoinTree T U} {x₂ : p₂.Node} (sep : S₁ ∩ U ⊆ R ∩ T)
    (hsep : (S₁ ∪ U) ∩ B ⊆ p₂.bag x₂) : S₁ ∩ (U ∪ B) ⊆ R ∩ T := by
  intro a ha
  obtain ⟨haS₁, ha₂⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp ha₂ with haU | haB
  · exact sep (Finset.mem_inter.mpr ⟨haS₁, haU⟩)
  · have hax : a ∈ p₂.bag x₂ :=
      hsep (Finset.mem_inter.mpr ⟨Finset.mem_union_left U haS₁, haB⟩)
    exact sep (Finset.mem_inter.mpr ⟨haS₁, p₂.bag_subset x₂ hax⟩)

/-- Attach a new leaf bag `B` below any node `x` of `p` satisfying `S ∩ B ⊆ p.bag x`, without
using dependent casts or rebuilding from a graph. -/
@[expose] def attachLeafAt [DecidableEq Attr] :
    {R S : Finset Attr} → (p : JoinTree R S) → (B : Finset Attr) → (x : p.Node) →
    (S ∩ B ⊆ p.bag x) → LeafAttach p B
  | R, _, .leaf _, B, _, _ =>
      { schema := R ∪ B
        tree := JoinTree.attach (.leaf R) (.leaf B) (Finset.Subset.refl _)
        schema_eq := rfl
        nodeEquiv := Equiv.refl _
        bag_eq := fun y => by cases y <;> rfl
        root_eq := rfl }
  | R, _, .attach (S := S₁) (U := U) p₁ p₂ sep, B, x, hsep =>
      match x, hsep with
      | Sum.inl x₁, hsep =>
        let res := attachLeafAt p₁ B x₁
          ((Finset.inter_subset_inter_right (Finset.subset_union_left (s₂ := U))).trans hsep)
        let swapRight : (p₁.Node ⊕ Unit) ⊕ p₂.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
          { toFun
              | .inl (.inl a) => .inl (.inl a)
              | .inl (.inr c) => .inr c
              | .inr b => .inl (.inr b)
            invFun
              | .inl (.inl a) => .inl (.inl a)
              | .inl (.inr b) => .inr b
              | .inr c => .inl (.inr c)
            left_inv := by rintro ((a | c) | b) <;> rfl
            right_inv := by rintro ((a | b) | c) <;> rfl }
        let e : res.tree.Node ⊕ p₂.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
          (res.nodeEquiv.sumCongr (Equiv.refl p₂.Node)).trans swapRight
        have hsep' : res.schema ∩ U ⊆ R ∩ _ := by
          exact res.schema_eq.symm ▸ sep_attach_left sep hsep
        { schema := res.schema ∪ U
          tree := JoinTree.attach res.tree p₂ hsep'
          schema_eq := by rw [res.schema_eq, Finset.union_right_comm]
          nodeEquiv := e
          bag_eq := fun y => by
            cases y with
            | inl y₁ =>
              change res.tree.bag y₁ = Sum.elim (Sum.elim p₁.bag p₂.bag) (fun _ => B)
                (swapRight (.inl (res.nodeEquiv y₁)))
              rw [res.bag_eq y₁]
              cases res.nodeEquiv y₁ <;> rfl
            | inr _ => rfl
          root_eq := by
            change swapRight (.inl (res.nodeEquiv res.tree.rootNode)) = .inl (.inl p₁.rootNode)
            rw [res.root_eq]
            rfl }
      | Sum.inr x₂, hsep =>
        let res := attachLeafAt p₂ B x₂
          ((Finset.inter_subset_inter_right (Finset.subset_union_right (s₁ := S₁))).trans hsep)
        let e : p₁.Node ⊕ res.tree.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
          ((Equiv.refl p₁.Node).sumCongr res.nodeEquiv).trans
            (Equiv.sumAssoc p₁.Node p₂.Node Unit).symm
        have hsep' : S₁ ∩ res.schema ⊆ R ∩ _ := by
          exact res.schema_eq.symm ▸ sep_attach_right sep hsep
        { schema := S₁ ∪ res.schema
          tree := JoinTree.attach p₁ res.tree hsep'
          schema_eq := by rw [res.schema_eq, Finset.union_assoc]
          nodeEquiv := e
          bag_eq := fun y => by
            cases y with
            | inl _ => rfl
            | inr y₂ =>
              change res.tree.bag y₂ = Sum.elim (Sum.elim p₁.bag p₂.bag) (fun _ => B)
                ((Equiv.sumAssoc p₁.Node p₂.Node Unit).symm (.inr (res.nodeEquiv y₂)))
              rw [res.bag_eq y₂]
              cases res.nodeEquiv y₂ <;> rfl
          root_eq := rfl }

/-- Search `active` for a GYO ear pair `(i, j)`. -/
@[expose] def findEar [DecidableEq ι] [DecidableEq Attr]
    (active : List ι) (bag : ι → Finset Attr) : Option (ι × ι) :=
  active.findSome? fun i =>
    (active.find? fun j =>
      decide (i ≠ j) && active.all fun k => decide (k = i ∨ bag i ∩ bag k ⊆ bag j)).map (i, ·)

private theorem findEar_eq_some [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr} {i j : ι} (hf : findEar active bag = some (i, j)) :
    IsEar active.toFinset bag i j := by
  obtain ⟨i', hi', hmap⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨j', hj', heq⟩ := Option.map_eq_some_iff.mp hmap
  cases heq
  have hj_mem : j ∈ active := List.mem_of_find?_eq_some hj'
  have hpred := List.find?_some hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpred
  refine ⟨List.mem_toFinset.mpr hi', List.mem_toFinset.mpr hj_mem, hpred.1, fun k hk hki => ?_⟩
  exact (hpred.2 k (List.mem_toFinset.mp hk)).resolve_left hki

private theorem findEar_eq_none [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr} (hf : findEar active bag = none)
    {i j : ι} : ¬ IsEar active.toFinset bag i j := by
  rintro ⟨hi, hj, hij, hcov⟩
  have hnone := List.findSome?_eq_none_iff.mp hf i (List.mem_toFinset.mp hi)
  have hfnone := Option.map_eq_none_iff.mp hnone
  have hfalse := List.find?_eq_none.mp hfnone j (List.mem_toFinset.mp hj)
  apply hfalse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hij, fun k hk => ?_⟩
  by_cases hki : k = i
  · exact Or.inl hki
  · exact Or.inr (hcov k (List.mem_toFinset.mpr hk) hki)

/-- Extend a join-tree presentation on `active.erase i` by attaching ear `i` below its parent
`j`. -/
@[expose] def attachEar [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} (hnd : active.Nodup) {bag : ι → Finset Attr}
    {i j : ι} (hear : IsEar active.toFinset bag i j)
    (pres : JoinTreePresentation (fun k : {k : ι // k ∈ active.erase i} => bag k.val)) :
    JoinTreePresentation (fun k : {k : ι // k ∈ active} => bag k.val) :=
  let ⟨hiF, hjF, hij, hcov⟩ := hear
  let hi : i ∈ active := List.mem_toFinset.mp hiF
  let hj : j ∈ active := List.mem_toFinset.mp hjF
  let j' : {k : ι // k ∈ active.erase i} := ⟨j, hnd.mem_erase_iff.mpr ⟨hij.symm, hj⟩⟩
  have hsep : pres.schema ∩ bag i ⊆ pres.tree.bag (pres.equiv.symm j') := by
    intro a ha
    obtain ⟨haS, hai⟩ := Finset.mem_inter.mp ha
    obtain ⟨y, hy⟩ := pres.tree.exists_mem_bag haS
    have hay : a ∈ bag (pres.equiv y).val := (pres.bag_eq y).subset hy
    obtain ⟨hyi, hymem⟩ := hnd.mem_erase_iff.mp (pres.equiv y).property
    have haj : a ∈ bag j :=
      hcov (pres.equiv y).val (List.mem_toFinset.mpr hymem) hyi (Finset.mem_inter.mpr ⟨hai, hay⟩)
    simpa only [pres.bag_symm] using haj
  let att := attachLeafAt pres.tree (bag i) (pres.equiv.symm j') hsep
  let eSub : {k : ι // k ∈ active.erase i} ⊕ Unit ≃ {k : ι // k ∈ active} :=
    { toFun
        | .inl ⟨k, hk⟩ => ⟨k, List.mem_of_mem_erase hk⟩
        | .inr () => ⟨i, hi⟩
      invFun := fun ⟨k, hk⟩ =>
        if hki : k = i then .inr () else .inl ⟨k, hnd.mem_erase_iff.mpr ⟨hki, hk⟩⟩
      left_inv
        | .inl ⟨k, hk⟩ => by
          have hki : k ≠ i := (hnd.mem_erase_iff.mp hk).1
          simp [hki]
        | .inr () => by simp
      right_inv := fun ⟨k, hk⟩ => by
        by_cases hki : k = i
        · subst hki
          simp
        · simp [hki] }
  let E : att.tree.Node ≃ {k : ι // k ∈ active} :=
    att.nodeEquiv.trans ((pres.equiv.sumCongr (Equiv.refl Unit)).trans eSub)
  { root := ⟨pres.root.val, List.mem_of_mem_erase pres.root.property⟩
    schema := att.schema
    tree := att.tree
    equiv := E
    bag_eq := fun y => by
      have hb := att.bag_eq y
      cases h : att.nodeEquiv y with
      | inl z => simp [E, eSub, hb, h, pres.bag_eq]
      | inr u => simp [E, eSub, hb, h]
    root_eq := by simp [E, eSub, att.root_eq, pres.root_eq] }

/-- Fuel-bounded structural recursion implementing GYO ear removal and join-tree reconstruction. -/
@[expose] def fuel [DecidableEq ι] [DecidableEq Attr] (bag : ι → Finset Attr) :
    (n : ℕ) → (active : List ι) → active.Nodup →
    Option (JoinTreePresentation (fun k : {k : ι // k ∈ active} => bag k.val))
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, [r], _ =>
      some
        { root := ⟨r, List.mem_singleton_self r⟩
          schema := bag r
          tree := .leaf (bag r)
          equiv :=
            { toFun := fun _ => ⟨r, List.mem_singleton_self r⟩
              invFun := fun _ => ()
              left_inv := fun _ => rfl
              right_inv := fun ⟨_, hk⟩ => Subtype.ext (List.mem_singleton.mp hk).symm }
          bag_eq := fun _ => rfl
          root_eq := rfl }
  | n + 1, a :: b :: rest, hnd =>
      match hf : findEar (a :: b :: rest) bag with
      | none => none
      | some (i, j) =>
          have hear : IsEar (a :: b :: rest).toFinset bag i j := by exact findEar_eq_some hf
          (fuel bag n ((a :: b :: rest).erase i) (hnd.erase i)).map (attachEar hnd hear)

private theorem isSome_fuel_iff [DecidableEq ι] [DecidableEq Attr] (bag : ι → Finset Attr) :
    ∀ (n : ℕ) (active : List ι) (hnd : active.Nodup), active.length ≤ n →
      ((fuel bag n active hnd).isSome ↔
        HasJoinTree (fun k : active.toFinset => bag k.val))
  | 0, active, _, hlen => by
    have hnil : active = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have : IsEmpty ([] : List ι).toFinset := ⟨fun ⟨_, h⟩ => by simp at h⟩
    exact iff_of_false (by simp [fuel]) (not_hasJoinTree_of_isEmpty _)
  | _ + 1, [], _, _ => by
    have : IsEmpty ([] : List ι).toFinset := ⟨fun ⟨_, h⟩ => by simp at h⟩
    exact iff_of_false (by simp [fuel]) (not_hasJoinTree_of_isEmpty _)
  | _ + 1, [r], _, _ => by
    have : Subsingleton [r].toFinset := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
      simp only [List.mem_toFinset, List.mem_singleton] at hx hy
      exact hx.trans hy.symm)⟩
    have : Nonempty [r].toFinset := ⟨⟨r, by simp⟩⟩
    exact iff_of_true (by simp [fuel]) (hasJoinTree_of_subsingleton _)
  | n + 1, a :: b :: rest, hnd, hlen => by
    unfold fuel
    split
    · rename_i hf
      refine iff_of_false (by simp) fun h => ?_
      have hcard : 2 ≤ (a :: b :: rest).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]
        simp
      obtain ⟨i, j, hear⟩ := exists_isEar_of_hasJoinTree hcard h
      exact findEar_eq_none hf hear
    · rename_i i j hf
      have hear : IsEar (a :: b :: rest).toFinset bag i j := findEar_eq_some hf
      have hi : i ∈ a :: b :: rest := List.mem_toFinset.mp hear.1
      have hlen' : ((a :: b :: rest).erase i).length ≤ n := by
        have := List.length_erase_of_mem hi
        omega
      have htf : ((a :: b :: rest).erase i).toFinset = (a :: b :: rest).toFinset.erase i := by
        ext k
        simp [hnd.mem_erase_iff]
      simp only [Option.isSome_map]
      rw [isSome_fuel_iff bag n ((a :: b :: rest).erase i) (hnd.erase i) hlen']
      have heq : HasJoinTree (fun k : ((a :: b :: rest).erase i).toFinset => bag k.val) ↔
          HasJoinTree (fun k : (a :: b :: rest).toFinset.erase i => bag k.val) :=
        HasJoinTree.iff_of_equiv (Equiv.subtypeEquivRight fun k => by rw [htf])
          (fun k : (a :: b :: rest).toFinset.erase i => bag k.val)
      exact heq.trans (hasJoinTree_erase_iff_of_isEar hear)

/-- Kernel-reducible sorted enumeration of `Finset.univ` via `List.sortBy`. -/
@[expose] def sortedUniv [Fintype ι] [LinearOrder ι] : List ι :=
  let le : ι → ι → Bool := fun a b => decide (a ≤ b)
  have htrans : ∀ a b c : ι, le a b → le b c → le a c := fun _ _ _ hab hbc =>
    decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal : ∀ a b : ι, le a b || le b a := fun a b => by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a b
  have hpw : ∀ l : List ι, (List.sortBy le l).Pairwise (· ≤ ·) := fun l =>
    (List.pairwise_sortBy le htrans htotal l).imp fun h => of_decide_eq_true h
  Quot.liftOn (Finset.univ : Finset ι).val (List.sortBy le) fun l₁ l₂ h =>
    ((List.perm_sortBy le l₁).trans (h.trans (List.perm_sortBy le l₂).symm)).eq_of_pairwise'
      (hpw l₁) (hpw l₂)

private theorem sortedUniv_nodup [Fintype ι] [LinearOrder ι] :
    (sortedUniv (ι := ι)).Nodup := by
  unfold sortedUniv
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
  rw [← hl]
  have hnd : l.Nodup := by
    have : (Finset.univ : Finset ι).val.Nodup := Finset.univ.nodup
    rwa [← hl] at this
  exact (List.perm_sortBy _ l).nodup_iff.mpr hnd

private theorem mem_sortedUniv [Fintype ι] [LinearOrder ι] (i : ι) :
    i ∈ sortedUniv := by
  unfold sortedUniv
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
  rw [← hl]
  have hi : i ∈ l := by
    have : i ∈ (Finset.univ : Finset ι).val := Finset.mem_univ i
    rwa [← hl] at this
  exact (List.perm_sortBy _ l).mem_iff.mpr hi

end GYO

/-- Run GYO ear removal along a duplicate-free enumeration `occ` of all relation occurrences,
returning a `JoinTreePresentation` when the query is acyclic and `none` otherwise. -/
@[expose] def buildJoinTreeOfList [DecidableEq ι] [DecidableEq Attr]
    (occ : List ι) (hnd : occ.Nodup) (hmem : ∀ i : ι, i ∈ occ)
    (bag : ι → Finset Attr) : Option (JoinTreePresentation bag) :=
  let e : {k : ι // k ∈ occ} ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, hmem i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (GYO.fuel bag occ.length occ hnd).map (JoinTreePresentation.reindex (e := e))

/-- `buildJoinTreeOfList` succeeds if and only if the query admits a join tree. -/
theorem buildJoinTreeOfList_isSome_iff [DecidableEq ι] [DecidableEq Attr]
    (occ : List ι) (hnd : occ.Nodup) (hmem : ∀ i : ι, i ∈ occ)
    (bag : ι → Finset Attr) :
    (buildJoinTreeOfList occ hnd hmem bag).isSome ↔ HasJoinTree bag := by
  simp only [buildJoinTreeOfList, Option.isSome_map]
  rw [GYO.isSome_fuel_iff bag occ.length occ hnd le_rfl]
  exact HasJoinTree.iff_of_equiv
    (Equiv.subtypeUnivEquiv fun i => List.mem_toFinset.mpr (hmem i)) bag

/-- Run GYO ear removal on all occurrences in sorted order, returning a `JoinTreePresentation`
when the query is acyclic and `none` otherwise. -/
@[expose] def buildJoinTree [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Option (JoinTreePresentation bag) :=
  buildJoinTreeOfList GYO.sortedUniv (by exact GYO.sortedUniv_nodup) (by exact GYO.mem_sortedUniv)
    bag

/-- `buildJoinTree` succeeds if and only if the query admits a join tree. -/
theorem buildJoinTree_isSome_iff [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) :
    (buildJoinTree bag).isSome ↔ HasJoinTree bag :=
  buildJoinTreeOfList_isSome_iff ..

/-- Order-independent computable GYO recognition of acyclic queries, requiring only `[Fintype ι]`
and `[DecidableEq ι]` without any linear order on occurrence identifiers. -/
@[expose] def isAcyclicQuery [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Bool :=
  Quot.liftOn (Finset.univ : Finset ι).val
    (fun l => (GYO.fuel bag l.dedup.length l.dedup l.nodup_dedup).isSome)
    (fun l₁ l₂ hperm => by
      have htf : l₁.dedup.toFinset = l₂.dedup.toFinset := by
        ext k
        simp [hperm.mem_iff]
      rw [Bool.eq_iff_iff, GYO.isSome_fuel_iff bag l₁.dedup.length l₁.dedup l₁.nodup_dedup le_rfl,
        GYO.isSome_fuel_iff bag l₂.dedup.length l₂.dedup l₂.nodup_dedup le_rfl]
      exact HasJoinTree.iff_of_equiv (Equiv.subtypeEquivRight fun k => by rw [htf])
        (fun k : l₂.dedup.toFinset => bag k.val))

/-- `isAcyclicQuery` returns `true` if and only if the query admits a join tree. -/
theorem isAcyclicQuery_eq_true_iff [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) :
    isAcyclicQuery bag = true ↔ HasJoinTree bag := by
  unfold isAcyclicQuery
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
  rw [← hl]
  change (GYO.fuel bag l.dedup.length l.dedup l.nodup_dedup).isSome = true ↔ HasJoinTree bag
  rw [GYO.isSome_fuel_iff bag l.dedup.length l.dedup l.nodup_dedup le_rfl]
  have hmem : ∀ i : ι, i ∈ l.dedup.toFinset := fun i => by
    rw [List.mem_toFinset, List.mem_dedup]
    have hi : i ∈ (Finset.univ : Finset ι).val := Finset.mem_univ i
    rwa [← hl] at hi
  exact HasJoinTree.iff_of_equiv (Equiv.subtypeUnivEquiv hmem) bag

/-- Join-tree existence is decidable for finite relation-occurrence families via GYO reduction. -/
instance decidableHasJoinTree [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Decidable (HasJoinTree bag) :=
  decidable_of_iff (isAcyclicQuery bag = true) (isAcyclicQuery_eq_true_iff bag)

/-! ### Cast-free table transport and Yannakakis evaluation -/

private theorem mem_project_eq {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    {S T : Finset Attr} (h : S = T) {R : Table D T} {r : Row D S} :
    r ∈ project h.subset R ↔ Finset.restrict₂ h.symm.subset r ∈ R := by
  rw [mem_project]
  refine ⟨?_, fun hr => ⟨Finset.restrict₂ h.symm.subset r, hr, funext fun _ => rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  have hcomp : Finset.restrict₂ h.symm.subset (Finset.restrict₂ h.subset u) = u :=
    funext fun _ => rfl
  rwa [hcomp]

namespace JoinTreePresentation

variable [DecidableEq Attr] {D : Attr → Type*} [∀ a, DecidableEq (D a)] {bag : ι → Finset Attr}

/-- Transport occurrence-indexed tables onto `pres.tree` via `project`, avoiding dependent casts
so evaluation remains kernel-reducible. -/
@[expose] def transportTables (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) : pres.tree.Tables D where
  table x := project (pres.bag_eq x).subset (tables (pres.equiv x))

/-- Evaluate an occurrence-indexed database instance via Yannakakis's full-reducer passes
(`JoinTree.reduce`) and join (`JoinTree.evaluate`), projecting onto `fullSchema bag`. -/
@[expose] def evaluateTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) : Table D (fullSchema bag) :=
  project pres.schema_eq_fullSchema.symm.subset
    (pres.tree.evaluate (pres.tree.reduce (pres.transportTables tables)))

/-- Evaluating `tables` via Yannakakis's algorithm along a `JoinTreePresentation` returns exactly
the rows over `fullSchema bag` whose restriction to each occurrence's bag belongs to that
occurrence's input table. -/
theorem mem_evaluateTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) (t : Row D (fullSchema bag)) :
    t ∈ pres.evaluateTables tables ↔
      ∀ i : ι, Finset.restrict₂ (subset_fullSchema bag i) t ∈ tables i := by
  rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm, JoinTree.mem_evaluate_reduce]
  refine (forall_congr' fun x => ?_).trans pres.equiv.surjective.forall.symm
  rw [transportTables, mem_project_eq (pres.bag_eq x)]
  rfl

/-- Transported full-reducer property: after Yannakakis's two semijoin passes on
`pres.transportTables tables`, each node's reduced table projects back to the projection of
`pres.evaluateTables tables` onto that occurrence's bag. -/
theorem table_reduce_transportTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) (x : pres.tree.Node) :
    project (pres.bag_eq x).symm.subset
        ((pres.tree.reduce (pres.transportTables tables)).table x) =
      project (subset_fullSchema bag (pres.equiv x)) (pres.evaluateTables tables) := by
  ext r
  rw [mem_project_eq (pres.bag_eq x).symm, pres.tree.table_reduce, mem_project, mem_project]
  refine ⟨fun ⟨t, ht, htr⟩ => ?_, fun ⟨t, ht, htr⟩ => ?_⟩
  · refine ⟨Finset.restrict₂ pres.schema_eq_fullSchema.symm.subset t, ?_, ?_⟩
    · rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm, pres.tree.evaluate_reduce]
      have hrt : Finset.restrict₂ pres.schema_eq_fullSchema.subset
          (Finset.restrict₂ pres.schema_eq_fullSchema.symm.subset t) = t := funext fun _ => rfl
      rwa [hrt]
    · funext a
      exact congrFun htr ⟨a.val, (pres.bag_eq x).symm.subset a.property⟩
  · rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm,
      pres.tree.evaluate_reduce] at ht
    refine ⟨Finset.restrict₂ pres.schema_eq_fullSchema.subset t, ht, ?_⟩
    funext a
    exact congrFun htr ⟨a.val, (pres.bag_eq x).subset a.property⟩

end JoinTreePresentation

/-- Recognize whether `bag` is acyclic via GYO, construct a join tree, and evaluate `tables` with
Yannakakis's algorithm; returns `none` if and only if the query has no join tree. -/
@[expose] def evaluateAcyclic [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    (bag : ι → Finset Attr) (tables : (i : ι) → Table D (bag i)) :
    Option (Table D (fullSchema bag)) :=
  (buildJoinTree bag).map fun pres => pres.evaluateTables tables

/-- `evaluateAcyclic` returns a result table if and only if the query admits a join tree. -/
theorem evaluateAcyclic_isSome_iff [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    (bag : ι → Finset Attr) (tables : (i : ι) → Table D (bag i)) :
    (evaluateAcyclic bag tables).isSome ↔ HasJoinTree bag := by
  simp only [evaluateAcyclic, Option.isSome_map]
  exact buildJoinTree_isSome_iff bag

/-- Whenever `evaluateAcyclic` succeeds with table `R`, `R` consists of exactly the rows over
`fullSchema bag` whose restriction to each occurrence's bag belongs to that occurrence's table. -/
theorem mem_evaluateAcyclic [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    {bag : ι → Finset Attr} {tables : (i : ι) → Table D (bag i)}
    {R : Table D (fullSchema bag)} (hR : evaluateAcyclic bag tables = some R)
    (t : Row D (fullSchema bag)) :
    t ∈ R ↔ ∀ i : ι, Finset.restrict₂ (subset_fullSchema bag i) t ∈ tables i := by
  obtain ⟨pres, -, rfl⟩ := Option.map_eq_some_iff.mp hR
  exact pres.mem_evaluateTables tables t

end Cslib.Database
