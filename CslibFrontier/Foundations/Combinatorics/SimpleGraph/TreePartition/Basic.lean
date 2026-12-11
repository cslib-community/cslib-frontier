/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tree partitions and tree-partition-width

A *tree partition* of a simple graph `G` on `V` is a tree `T` on an index type `ι` together with a
finite *bag* `bag t ⊆ V` for every node `t`, such that

1. every vertex lies in some bag;
2. distinct bags are pairwise disjoint;
3. the endpoints of every edge of `G` lie either in the same bag or in adjacent bags of `T`

[Seese1985], [Wood2009]. The *width* of a tree partition with finitely many
nodes is the largest bag size, and the *tree-partition-width* `SimpleGraph.treePartitionWidth G` is
the least width of a tree partition of `G` with finitely many nodes. Following
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic`, we minimize over
`Fin n`-indexed tree partitions in `ℕ∞` (`SimpleGraph.etreePartitionWidth`, equal to `⊤` iff `V` is
infinite) and truncate to `ℕ`.

## Main definitions

* `SimpleGraph.TreePartition G ι`: a tree partition of `G` indexed by a tree on `ι`.
* `SimpleGraph.TreePartition.width`: maximum bag cardinality on a finite index type.
* `SimpleGraph.TreePartition.reindex`, `SimpleGraph.TreePartition.comap`,
  `SimpleGraph.TreePartition.singleBag`, `SimpleGraph.TreePartition.ofIsTree`: index transport,
  pullback along injective graph homomorphisms, the single-bag partition, and the singleton-bag
  partition of a tree.
* `SimpleGraph.etreePartitionWidth`, `SimpleGraph.treePartitionWidth`: extended (`ℕ∞`) and
  truncated (`ℕ`) tree-partition-width.
* `SimpleGraph.TreePartition.toTreeDecomposition`: the tree decomposition of width at most
  `2 * P.width - 1` obtained by uniting each bag with its parent bag in the rooted index tree.

## Main results

* `SimpleGraph.etreePartitionWidth_le_of_hom`, `SimpleGraph.treePartitionWidth_le_of_hom`,
  `SimpleGraph.treePartitionWidth_mono`, `SimpleGraph.Iso.treePartitionWidth_eq`: monotonicity
  under injective homomorphisms and subgraphs, and isomorphism invariance.
* `SimpleGraph.treePartitionWidth_eq_zero_iff`: for finite `V`, `G.treePartitionWidth = 0` iff
  `IsEmpty V`.
* `SimpleGraph.treePartitionWidth_le_one_iff`, `SimpleGraph.IsTree.treePartitionWidth_eq_one`: a
  finite graph has tree-partition-width at most `1` iff it is acyclic (a forest), and every finite
  tree has tree-partition-width `1`.
* `SimpleGraph.treewidth_le_two_mul_treePartitionWidth_sub_one`: Seese's bound
  `G.treewidth ≤ 2 * G.treePartitionWidth - 1` (`G.treewidth + 1 ≤ 2 * G.treePartitionWidth` when
  `V` is nonempty) [Seese1985], [Wood2009].
* `SimpleGraph.treePartitionWidth_top`: `(⊤ : SimpleGraph V).treePartitionWidth = (|V| + 1) / 2`,
  witnessing tightness of Seese's bound on complete graphs.

## References

* [D. Seese, *Tree-partite graphs and the complexity of algorithms*][Seese1985]
* [D. R. Wood, *On tree-partition-width*][Wood2009]
-/

public section

namespace SimpleGraph

universe uV uW uι uκ

variable {V : Type uV} {W : Type uW} {ι : Type uι} {κ : Type uκ}

/-- A *tree partition* of a simple graph `G` indexed by a tree on `ι`: pairwise disjoint finite bags
covering `V` such that every edge of `G` lies within a single bag or between adjacent bags of the
index tree [Seese1985], [Wood2009]. -/
structure TreePartition (G : SimpleGraph V) (ι : Type uι) where
  /-- The index tree. -/
  tree : SimpleGraph ι
  /-- The index graph is a tree. -/
  isTree : tree.IsTree
  /-- The finite bag of vertices assigned to each tree node. -/
  bag : ι → Finset V
  /-- Every vertex belongs to at least one bag. -/
  exists_mem_bag (v : V) : ∃ t, v ∈ bag t
  /-- Distinct nodes have pairwise disjoint bags. -/
  pairwise_disjoint : Pairwise fun s t => Disjoint (bag s) (bag t)
  /-- Every edge of `G` has endpoints in the same bag or in adjacent bags of `tree`. -/
  adj_or_eq ⦃u v : V⦄ : G.Adj u v → ∀ s t, u ∈ bag s → v ∈ bag t → s = t ∨ tree.Adj s t

namespace TreePartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two bags sharing a vertex are equal. -/
theorem eq_of_mem_bag (P : G.TreePartition ι) {s t : ι} {v : V}
    (hs : v ∈ P.bag s) (ht : v ∈ P.bag t) : s = t :=
  Classical.byContradiction fun hne => Finset.disjoint_left.mp (P.pairwise_disjoint hne) hs ht

/-- The width of a tree partition with finitely many nodes: the largest bag cardinality. -/
def width [Fintype ι] (P : G.TreePartition ι) : ℕ :=
  Finset.univ.sup fun t => (P.bag t).card

theorem width_le_iff [Fintype ι] (P : G.TreePartition ι) {k : ℕ} :
    P.width ≤ k ↔ ∀ t, (P.bag t).card ≤ k := by
  simp [width]

theorem card_bag_le [Fintype ι] (P : G.TreePartition ι) (t : ι) :
    (P.bag t).card ≤ P.width :=
  P.width_le_iff.mp le_rfl t

/-- Finitely many finite bags cover `V`, so a graph admitting a tree partition over a finite index
type has a finite vertex type. -/
theorem finite [Finite ι] (P : G.TreePartition ι) : Finite V :=
  Set.finite_univ_iff.mp ((Set.finite_iUnion fun t => (P.bag t).finite_toSet).subset fun v _ =>
    let ⟨t, ht⟩ := P.exists_mem_bag v; Set.mem_iUnion.mpr ⟨t, ht⟩)

/-- Transport a tree partition along an equivalence of index types. -/
def reindex (P : G.TreePartition ι) (e : ι ≃ κ) : G.TreePartition κ where
  tree := P.tree.comap e.symm
  isTree := (Iso.comap e.symm P.tree).symm.isTree_iff.mp P.isTree
  bag := P.bag ∘ e.symm
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag v; ⟨e t, by simpa using ht⟩
  pairwise_disjoint _ _ hab := P.pairwise_disjoint fun h => hab (e.symm.injective h)
  adj_or_eq _ _ huv a b hu hv :=
    (P.adj_or_eq huv (e.symm a) (e.symm b) hu hv).imp (fun h => e.symm.injective h) id

@[simp]
theorem reindex_bag (P : G.TreePartition ι) (e : ι ≃ κ) (a : κ) :
    (P.reindex e).bag a = P.bag (e.symm a) := by
  unfold reindex
  rfl

@[simp]
theorem width_reindex [Fintype ι] [Fintype κ] (P : G.TreePartition ι) (e : ι ≃ κ) :
    (P.reindex e).width = P.width := by
  refine le_antisymm ((P.reindex e).width_le_iff.mpr fun a => P.card_bag_le _)
    (P.width_le_iff.mpr fun t => ?_)
  simpa using (P.reindex e).card_bag_le (e t)

/-- Pull a tree partition of `G` back along an injective graph homomorphism `H →g G`. -/
noncomputable def comap (P : G.TreePartition ι) (f : H →g G) (hf : Function.Injective f) :
    H.TreePartition ι where
  tree := P.tree
  isTree := P.isTree
  bag t := (P.bag t).preimage f hf.injOn
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag (f v); ⟨t, by simpa using ht⟩
  pairwise_disjoint _ _ hst := Finset.disjoint_left.mpr fun _ hvs hvt =>
    Finset.disjoint_left.mp (P.pairwise_disjoint hst)
      (Finset.mem_preimage.mp hvs) (Finset.mem_preimage.mp hvt)
  adj_or_eq _ _ huv s t hu hv :=
    P.adj_or_eq (f.map_rel huv) s t (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)

@[simp]
theorem mem_comap_bag (P : G.TreePartition ι) (f : H →g G) (hf : Function.Injective f)
    {t : ι} {v : W} : v ∈ (P.comap f hf).bag t ↔ f v ∈ P.bag t := by
  simp only [comap, Finset.mem_preimage]

theorem width_comap_le [Fintype ι] (P : G.TreePartition ι) (f : H →g G)
    (hf : Function.Injective f) : (P.comap f hf).width ≤ P.width :=
  (P.comap f hf).width_le_iff.mpr fun t =>
    (Finset.card_le_card_of_injOn f (fun _ hx => (P.mem_comap_bag f hf).mp hx) hf.injOn).trans
      (P.card_bag_le t)

/-- The single-bag tree partition of a finite graph, of width `Fintype.card V`. -/
def singleBag [Fintype V] (G : SimpleGraph V) : G.TreePartition (Fin 1) where
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  pairwise_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  adj_or_eq _ _ _ i j _ _ := Or.inl (Subsingleton.elim i j)

@[simp]
theorem width_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).width = Fintype.card V := by
  simp [singleBag, width]

/-- Every tree is a singleton-bag tree partition of itself [Wood2009]. -/
def ofIsTree (hG : G.IsTree) : G.TreePartition V where
  tree := G
  isTree := hG
  bag v := {v}
  exists_mem_bag v := ⟨v, Finset.mem_singleton_self v⟩
  pairwise_disjoint _ _ hst := Finset.disjoint_singleton.mpr hst
  adj_or_eq _ _ huv s t hu hv :=
    Or.inr (by rwa [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv)

@[simp]
theorem width_ofIsTree [Fintype V] (hG : G.IsTree) : (ofIsTree hG).width = 1 := by
  have : Nonempty V := hG.connected.nonempty
  exact le_antisymm ((ofIsTree hG).width_le_iff.mpr fun v => by simp [ofIsTree])
    (by simpa [ofIsTree] using (ofIsTree hG).card_bag_le (Classical.arbitrary V))

/-- Pairing each bag of a tree partition `P` with its parent bag in the index tree (rooted at an
arbitrary node) yields a tree decomposition of `G` on the same index tree, of width at most
`2 * P.width - 1` [Seese1985]. -/
noncomputable def toTreeDecomposition [DecidableEq V] (P : G.TreePartition ι) :
    G.TreeDecomposition ι :=
  let r : ι := P.isTree.connected.nonempty.some
  let par : ι → ι := P.isTree.parent r
  { tree := P.tree
    isTree := P.isTree
    bag := fun t => P.bag t ∪ P.bag (par t)
    exists_mem_bag := fun v => let ⟨t, ht⟩ := P.exists_mem_bag v; ⟨t, Finset.mem_union_left _ ht⟩
    exists_adj_mem_bag := fun {u v} hadj => by
      obtain ⟨s, hs⟩ := P.exists_mem_bag u
      obtain ⟨t, ht⟩ := P.exists_mem_bag v
      rcases P.adj_or_eq hadj s t hs ht with rfl | hadjT
      · exact ⟨s, Finset.mem_union_left _ hs, Finset.mem_union_left _ ht⟩
      · rcases (P.isTree.adj_iff_parent r).mp hadjT with ⟨_, hpar⟩ | ⟨_, hpar⟩
        · exact ⟨s, Finset.mem_union_left _ hs, Finset.mem_union_right _ (by rwa [show par s = t
            from hpar])⟩
        · exact ⟨t, Finset.mem_union_right _ (by rwa [show par t = s from hpar]),
            Finset.mem_union_left _ ht⟩
    preconnected_bag := fun v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ => by
      obtain ⟨i₀, hi₀⟩ := P.exists_mem_bag v
      have hreach : ∀ k (hk : v ∈ P.bag k ∪ P.bag (par k)),
          (P.tree.induce {t | v ∈ P.bag t ∪ P.bag (par t)}).Reachable
            ⟨k, hk⟩ ⟨i₀, Finset.mem_union_left _ hi₀⟩ := fun k hk => by
        rcases Finset.mem_union.mp hk with h1 | h2
        · cases P.eq_of_mem_bag h1 hi₀
          exact Reachable.refl _
        · have hpar : par k = i₀ := P.eq_of_mem_bag h2 hi₀
          by_cases hkr : k = r
          · rw [hkr, show par r = r from P.isTree.parent_self r] at hpar
            have hki : k = i₀ := hkr.trans hpar
            cases hki
            exact Reachable.refl _
          · have hadj : P.tree.Adj k i₀ := hpar ▸ P.isTree.adj_parent r hkr
            exact Adj.reachable hadj
      exact (hreach i₁ hi₁).trans (hreach i₂ hi₂).symm }

theorem width_toTreeDecomposition_le [DecidableEq V] [Fintype ι] (P : G.TreePartition ι) :
    P.toTreeDecomposition.width ≤ 2 * P.width - 1 := by
  rw [TreeDecomposition.width_le_iff]
  intro t
  let r : ι := P.isTree.connected.nonempty.some
  have h1 := P.card_bag_le t
  have h2 := P.card_bag_le (P.isTree.parent r t)
  have hun := Finset.card_union_le (P.bag t) (P.bag (P.isTree.parent r t))
  change (P.bag t ∪ P.bag (P.isTree.parent r t)).card ≤ 2 * P.width - 1 + 1
  omega

end TreePartition

/-! ### Tree-partition-width -/

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The extended tree-partition-width of `G` in `ℕ∞`: the infimum of `P.width` over all tree
partitions of `G` on `Fin n`, or `⊤` when `V` is infinite. -/
noncomputable def etreePartitionWidth (G : SimpleGraph V) : ℕ∞ :=
  ⨅ P : Σ n : ℕ, G.TreePartition (Fin n), (P.2.width : ℕ∞)

theorem etreePartitionWidth_le_width [Fintype ι] (P : G.TreePartition ι) :
    G.etreePartitionWidth ≤ P.width :=
  (iInf_le _ ⟨_, P.reindex (Fintype.equivFin ι)⟩).trans_eq (by simp)

theorem exists_width_eq_etreePartitionWidth (h : G.etreePartitionWidth ≠ ⊤) :
    ∃ n, ∃ P : G.TreePartition (Fin n), (P.width : ℕ∞) = G.etreePartitionWidth := by
  have : Nonempty (Σ n : ℕ, G.TreePartition (Fin n)) :=
    not_isEmpty_iff.mp fun _ => h (iInf_of_empty _)
  obtain ⟨⟨n, P⟩, hP⟩ := ciInf_mem fun P : Σ n : ℕ, G.TreePartition (Fin n) => (P.2.width : ℕ∞)
  exact ⟨n, P, hP⟩

theorem le_etreePartitionWidth_iff {k : ℕ∞} :
    k ≤ G.etreePartitionWidth ↔ ∀ n (P : G.TreePartition (Fin n)), k ≤ P.width :=
  ⟨fun h _ P => h.trans (etreePartitionWidth_le_width P), fun h => le_iInf fun P => h _ P.2⟩

theorem etreePartitionWidth_le_card [Fintype V] : G.etreePartitionWidth ≤ Fintype.card V :=
  (etreePartitionWidth_le_width (TreePartition.singleBag G)).trans_eq (by simp)

theorem etreePartitionWidth_ne_top [Finite V] : G.etreePartitionWidth ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) etreePartitionWidth_le_card

/-- `G.etreePartitionWidth = ⊤` if and only if `V` is infinite. -/
theorem etreePartitionWidth_eq_top_iff : G.etreePartitionWidth = ⊤ ↔ Infinite V :=
  ⟨fun h => Classical.byContradiction fun hV =>
      have := not_infinite_iff_finite.mp hV; etreePartitionWidth_ne_top h,
    fun h => iInf_eq_top.mpr fun P => absurd P.2.finite (not_finite_iff_infinite.mpr h)⟩

/-- The *tree-partition-width* of `G` [Seese1985], [Wood2009]: the minimum width of a tree
partition of `G` with finitely many nodes (truncated to `0` when `V` is infinite). -/
noncomputable def treePartitionWidth (G : SimpleGraph V) : ℕ :=
  G.etreePartitionWidth.toNat

theorem coe_treePartitionWidth [Finite V] : (G.treePartitionWidth : ℕ∞) = G.etreePartitionWidth :=
  ENat.natCast_toNat etreePartitionWidth_ne_top

theorem treePartitionWidth_le_width [Finite V] [Fintype ι] (P : G.TreePartition ι) :
    G.treePartitionWidth ≤ P.width := by
  rw [← ENat.natCast_le_natCast, coe_treePartitionWidth]
  exact etreePartitionWidth_le_width P

theorem exists_width_eq_treePartitionWidth [Finite V] :
    ∃ n, ∃ P : G.TreePartition (Fin n), P.width = G.treePartitionWidth := by
  obtain ⟨n, P, hP⟩ := exists_width_eq_etreePartitionWidth (G := G) etreePartitionWidth_ne_top
  exact ⟨n, P, ENat.natCast_inj.mp (hP.trans coe_treePartitionWidth.symm)⟩

theorem le_treePartitionWidth_iff [Finite V] {k : ℕ} :
    k ≤ G.treePartitionWidth ↔ ∀ n (P : G.TreePartition (Fin n)), k ≤ P.width := by
  refine ⟨fun h _ P => h.trans (treePartitionWidth_le_width P), fun h => ?_⟩
  obtain ⟨n, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact hP ▸ h n P

theorem treePartitionWidth_le_iff [Finite V] {k : ℕ} :
    G.treePartitionWidth ≤ k ↔ ∃ n, ∃ P : G.TreePartition (Fin n), P.width ≤ k := by
  refine ⟨fun h => ?_, fun ⟨_, P, hP⟩ => (treePartitionWidth_le_width P).trans hP⟩
  obtain ⟨n, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact ⟨n, P, hP.trans_le h⟩

theorem treePartitionWidth_le_card [Fintype V] : G.treePartitionWidth ≤ Fintype.card V :=
  (treePartitionWidth_le_width (TreePartition.singleBag G)).trans_eq
    (TreePartition.width_singleBag G)

/-- Extended tree-partition-width does not increase along injective graph homomorphisms. -/
theorem etreePartitionWidth_le_of_hom (f : H →g G) (hf : Function.Injective f) :
    H.etreePartitionWidth ≤ G.etreePartitionWidth :=
  le_etreePartitionWidth_iff.mpr fun _ P =>
    (etreePartitionWidth_le_width (P.comap f hf)).trans
      (ENat.natCast_le_natCast.mpr (P.width_comap_le f hf))

/-- Tree-partition-width does not increase along injective homomorphisms into a finite graph. -/
theorem treePartitionWidth_le_of_hom [Finite V] (f : H →g G) (hf : Function.Injective f) :
    H.treePartitionWidth ≤ G.treePartitionWidth :=
  ENat.toNat_le_toNat (etreePartitionWidth_le_of_hom f hf) etreePartitionWidth_ne_top

/-- Tree-partition-width is monotone under taking subgraphs. -/
theorem treePartitionWidth_mono [Finite V] {G' : SimpleGraph V} (h : G' ≤ G) :
    G'.treePartitionWidth ≤ G.treePartitionWidth :=
  treePartitionWidth_le_of_hom (Hom.ofLE h) Function.injective_id

theorem Iso.etreePartitionWidth_eq (e : G ≃g H) :
    G.etreePartitionWidth = H.etreePartitionWidth :=
  le_antisymm (etreePartitionWidth_le_of_hom e.toHom e.injective)
    (etreePartitionWidth_le_of_hom e.symm.toHom e.symm.injective)

theorem Iso.treePartitionWidth_eq (e : G ≃g H) :
    G.treePartitionWidth = H.treePartitionWidth := by
  rw [treePartitionWidth, treePartitionWidth, e.etreePartitionWidth_eq]

/-! ### Basic characterizations and Seese's treewidth lower bound -/

/-- A finite graph has tree-partition-width `0` if and only if its vertex type is empty. -/
theorem treePartitionWidth_eq_zero_iff [Finite V] : G.treePartitionWidth = 0 ↔ IsEmpty V := by
  cases nonempty_fintype V
  refine ⟨fun h => ⟨fun v => ?_⟩, fun _ => Nat.eq_zero_of_le_zero <|
    treePartitionWidth_le_card.trans (by simp)⟩
  obtain ⟨_, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  obtain ⟨t, ht⟩ := P.exists_mem_bag v
  have hpos : 0 < (P.bag t).card := Finset.card_pos.mpr ⟨v, ht⟩
  have hle := P.card_bag_le t
  omega

theorem treePartitionWidth_pos [Finite V] [Nonempty V] : 0 < G.treePartitionWidth :=
  Nat.pos_of_ne_zero fun h => not_isEmpty_of_nonempty V (treePartitionWidth_eq_zero_iff.mp h)

/-- **Forests are the graphs of tree-partition-width at most `1`**: for finite `V`,
`G.treePartitionWidth ≤ 1` if and only if `G` is acyclic. -/
theorem treePartitionWidth_le_one_iff [Finite V] : G.treePartitionWidth ≤ 1 ↔ G.IsAcyclic := by
  cases nonempty_fintype V
  refine ⟨fun h => ?_, fun hG => ?_⟩
  · obtain ⟨_, P, hP⟩ := treePartitionWidth_le_iff.mp h
    let f : V → _ := fun v => (P.exists_mem_bag v).choose
    have hf_mem : ∀ v, v ∈ P.bag (f v) := fun v => (P.exists_mem_bag v).choose_spec
    have hf_inj : Function.Injective f := fun u v huv =>
      Finset.card_le_one.mp ((P.card_bag_le (f u)).trans hP) u (hf_mem u) v (huv ▸ hf_mem v)
    let hf_hom : G →g P.tree :=
      ⟨f, fun {u v} hadj => (P.adj_or_eq hadj _ _ (hf_mem u) (hf_mem v)).resolve_left
        fun heq => hadj.ne (hf_inj heq)⟩
    exact fun _ c hc => P.isTree.isAcyclic (c.map hf_hom) (hc.map hf_inj)
  · rcases isEmpty_or_nonempty V with hE | _
    · rw [treePartitionWidth_eq_zero_iff.mpr hE]
      exact Nat.zero_le 1
    · obtain ⟨T, hGT, -, hT⟩ :=
        (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
      exact (treePartitionWidth_mono hGT).trans
        ((treePartitionWidth_le_width (TreePartition.ofIsTree hT)).trans_eq
          (TreePartition.width_ofIsTree hT))

/-- Every finite tree has tree-partition-width `1` [Wood2009]. -/
theorem IsTree.treePartitionWidth_eq_one [Finite V] (hG : G.IsTree) :
    G.treePartitionWidth = 1 :=
  have := hG.connected.nonempty
  le_antisymm (treePartitionWidth_le_one_iff.mpr hG.isAcyclic) treePartitionWidth_pos

/-- **Seese's treewidth bound**: for every finite simple graph `G`,
`G.treewidth ≤ 2 * G.treePartitionWidth - 1` [Seese1985], [Wood2009]. -/
theorem treewidth_le_two_mul_treePartitionWidth_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ 2 * G.treePartitionWidth - 1 := by
  classical
  obtain ⟨_, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact (treewidth_le_width P.toTreeDecomposition).trans
    (P.width_toTreeDecomposition_le.trans_eq (by rw [hP]))

/-- Nonempty form of Seese's bound: `G.treewidth + 1 ≤ 2 * G.treePartitionWidth`
[Seese1985], [Wood2009]. -/
theorem treewidth_add_one_le_two_mul_treePartitionWidth [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.treewidth + 1 ≤ 2 * G.treePartitionWidth := by
  have h := G.treewidth_le_two_mul_treePartitionWidth_sub_one
  have hpos : 0 < G.treePartitionWidth := treePartitionWidth_pos
  omega

private theorem treePartitionWidth_top_le [Fintype V] :
    (⊤ : SimpleGraph V).treePartitionWidth ≤ (Fintype.card V + 1) / 2 := by
  classical
  set N := Fintype.card V
  set m := (N + 1) / 2
  let e : V ≃ Fin N := Fintype.equivFin V
  have htree2 : (⊤ : SimpleGraph (Fin 2)).IsTree :=
    ⟨connected_top, fun u c hc => by
      have hlen := hc.three_le_length
      have hsup : c.support.tail.Nodup := hc.support_nodup
      have hcard := hsup.length_le_card
      rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hcard
      omega⟩
  let P₀ : (⊤ : SimpleGraph V).TreePartition (Fin 2) :=
    { tree := ⊤
      isTree := htree2
      bag := fun t => if t = 0 then Finset.univ.filter fun v => (e v).val < m
        else Finset.univ.filter fun v => m ≤ (e v).val
      exists_mem_bag := fun v =>
        if h : (e v).val < m then ⟨0, by simp [h]⟩ else ⟨1, by simp [Nat.le_of_not_lt h]⟩
      pairwise_disjoint := fun s t hst => by
        fin_cases s <;> fin_cases t
        · exact absurd rfl hst
        · exact Finset.disjoint_left.mpr fun v h0 h1 => by
            dsimp only at h0 h1
            rw [ite_eq_left (by decide), Finset.mem_filter] at h0
            rw [ite_eq_right (by decide), Finset.mem_filter] at h1
            omega
        · exact Finset.disjoint_left.mpr fun v h1 h0 => by
            dsimp only at h0 h1
            rw [ite_eq_left (by decide), Finset.mem_filter] at h0
            rw [ite_eq_right (by decide), Finset.mem_filter] at h1
            omega
        · exact absurd rfl hst
      adj_or_eq := fun _ _ _ s t _ _ => em (s = t) }
  refine (treePartitionWidth_le_width P₀).trans (P₀.width_le_iff.mpr fun t => ?_)
  fin_cases t
  · simpa [P₀] using Finset.card_le_card_of_injOn (fun v : V => (e v).val)
      (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
      fun _ _ _ _ h => e.injective (Fin.ext h)
  · have h1 : (Finset.univ.filter fun v : V => m ≤ (e v).val).card ≤
        (Finset.range (N - m)).card :=
      Finset.card_le_card_of_injOn (fun v : V => (e v).val - m)
        (fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr (by
          dsimp only
          have := (e v).isLt
          have := (Finset.mem_filter.mp hv).2
          omega)))
        fun u hu v hv h => e.injective (Fin.ext (by
          dsimp only at h
          have := (Finset.mem_filter.mp hu).2
          have := (Finset.mem_filter.mp hv).2
          omega))
    rw [Finset.card_range] at h1
    have hbag1 : (P₀.bag 1).card ≤ N - m := h1
    change (P₀.bag 1).card ≤ m
    omega

private theorem card_le_two_mul_width_top [Fintype V] {n : ℕ}
    (P : (⊤ : SimpleGraph V).TreePartition (Fin n)) :
    Fintype.card V ≤ 2 * P.width := by
  classical
  set N := Fintype.card V
  let S : Finset (Fin n) := Finset.univ.filter fun t => (P.bag t).Nonempty
  have hadjS : ∀ {s t}, s ∈ S → t ∈ S → s ≠ t → P.tree.Adj s t := fun {s t} hs ht hst => by
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp ht).2
    exact (P.adj_or_eq (fun huv => hst (P.eq_of_mem_bag hu (by rwa [huv]))) s t hu
      hv).resolve_left hst
  have hScard : S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have ha : a ∈ S := hTS (by simp)
    have hb : b ∈ S := hTS (by simp)
    have hc : c ∈ S := hTS (by simp)
    have hab' := hadjS ha hb hab
    have hbc' := hadjS hb hc hbc
    have hca' := hadjS hc ha hac.symm
    have hp1 : (Walk.cons hab' (.cons hbc' .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hbc])) (by simp [hab, hac])
    have hp2 : (Walk.cons hca'.symm .nil).IsPath := Walk.IsPath.cons .nil (by simp [hac])
    have heq := congrArg Walk.length ((P.isTree.existsUnique_path a c).unique hp1 hp2)
    simp at heq
  have hsum : N = ∑ t ∈ S, (P.bag t).card := by
    rw [← Finset.card_biUnion (fun s _ t _ hst => P.pairwise_disjoint hst)]
    dsimp only [N]
    rw [← Finset.card_univ]
    congr 1
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, S, Finset.mem_filter, true_and, true_iff]
    obtain ⟨t, ht⟩ := P.exists_mem_bag v
    exact ⟨t, ⟨v, ht⟩, ht⟩
  have hle : N ≤ S.card * P.width := by
    rw [hsum, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ P.width fun t _ => P.card_bag_le t
  exact hle.trans (Nat.mul_le_mul_right P.width hScard)

/-- **Tree-partition-width of complete graphs**: `(⊤ : SimpleGraph V).treePartitionWidth` is
`⌈|V| / 2⌉ = (Fintype.card V + 1) / 2`, witnessing tightness of Seese's bound for every even `|V|`.
-/
theorem treePartitionWidth_top [Fintype V] :
    (⊤ : SimpleGraph V).treePartitionWidth = (Fintype.card V + 1) / 2 :=
  le_antisymm treePartitionWidth_top_le <| le_treePartitionWidth_iff.mpr fun _ P => by
    have h2 := card_le_two_mul_width_top P
    omega

end SimpleGraph
