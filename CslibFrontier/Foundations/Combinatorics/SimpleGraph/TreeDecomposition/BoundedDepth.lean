/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Path
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Linarith

/-!
# Bounded-Depth Treewidth and Bounded-Length Pathwidth

This module formalizes bounded-depth treewidth `tw_Δ(G)` and bounded-length pathwidth `pw_Δ(G)` on
top of `SimpleGraph.RootedTreeDecomposition` and the shared `Cslib.SimpleGraph.PathDecomposition`
interface, following Section 3 of [BhargavChenCurticapeanDwivedi2025].

## Conventions and Source Mapping

Following [BhargavChenCurticapeanDwivedi2025, Section 3.1], a rooted tree with a single node has
**height `1`** (`nodeDepth R 0 = 1`), and more generally `nodeDepth R i` counts the number of nodes
on the path from `i` to the root `0`, so `treeHeight R = sup_i (nodeDepth R i) ≥ 1`. Likewise, a
`PathDecomposition G m` has `m + 1` bags, so its underlying path has **length `m + 1 ≥ 1`** (a
single-bag path has length `1`, matching `treeHeight P.toRootedTreeDecomposition = m + 1`).

* **Definition 13** ([BhargavChenCurticapeanDwivedi2025, Section 3.1], `Δ`-treewidth `tw_Δ(G)`):
  formalized by `boundedTreewidth G Δ` (defined as `boundedBagWidth G Δ - 1`, where
  `boundedBagWidth G Δ` takes `sInf` over maximum bag sizes of height-`≤ Δ` rooted tree
  decompositions). For finite `V` and `1 ≤ Δ`, the infimum is attained and agrees with the standard
  width `max_t |X_t| - 1`. At `Δ = 0`, no decomposition exists because every tree has height at
  least `1`, so the eligible width set is empty and `sInf ∅ = 0` yields the junk value `0` (and
  similarly for infinite `V`, where no finite-node finite-bag decomposition exists).
* **Section 3.1 graph-parameter bounds** ([BhargavChenCurticapeanDwivedi2025, Section 3.1]):
  `boundedTreewidth_one` gives `tw_1(G) = |V(G)| - 1` (and `boundedBagWidth_one` gives
  `boundedBagWidth G 1 = |V(G)|`; note the prose of Section 3.1 writes `|V(H)|` for `1`-treewidth
  whereas Section 3.2 uses the standard `max_t |X_t| - 1` width convention, which this module
  follows uniformly); `boundedTreewidth_two_le_of_vertexCover` gives `tw_2(G) ≤ |C|` for any vertex
  cover `C`, and `boundedTreewidth_two_le_card_edgeFinset` specializes this to `|E(G)|`.
* **Definition 15** ([BhargavChenCurticapeanDwivedi2025, Section 3.1], `Δ`-pathwidth `pw_Δ(G)`):
  formalized by `boundedPathwidth G Δ` (via `boundedPathBagWidth G Δ`) over `PathDecomposition G m`
  with `m + 1 ≤ Δ`, proved equivalent via `hasBoundedPathBagWidth_iff_exists_isPathRooted` to
  path-shaped rooted tree decompositions (`IsPathRooted`) of height at most `Δ`. The same `Δ = 0`
  empty-set convention applies.
* **Lemma 18** ([BhargavChenCurticapeanDwivedi2025, Section 3.2]): formalized by
  `subgraph_treewidth_lemma`, taking `1 ≤ Δ` and assuming the `(Δ - 1)`-treewidth lower bound when
  `2 ≤ Δ` (for `Δ = 1`, the root bag already hits all `d` nonempty disjoint subgraphs).
* **Theorem 17** ([BhargavChenCurticapeanDwivedi2025, Section 3.2]): formalized by
  `boundedTreewidth_fullDaryTree` for `1 ≤ d` and `2 ≤ Δ`. Although the paper's theorem statement
  writes "positive integers `Δ, d`", its proof begins its induction at the base case `Δ = 2`: at
  `Δ = 1`, the height-`1` full `d`-ary tree `T_1` is a single isolated vertex (edgeless), so
  `tw_1(T_1) = 0 ≠ 1`, and `Δ - 1 = 0` lies in the empty-set boundary where `boundedTreewidth T_1 0`
  takes the junk value `0`, violating `d - 1 ≤ tw_0(T_1)` for `d ≥ 2`.

## Main definitions

* `nodeDepth`, `treeHeight`, `maxBagSize`: root-to-node depth (root at depth `1`), tree height, and
  maximum bag size of a `SimpleGraph.RootedTreeDecomposition`.
* `IsPathRooted`: predicate for path-shaped rooted tree decompositions (each node has at most one
  child).
* `HasBoundedBagWidth`, `HasBoundedPathBagWidth`, `boundedBagWidth`, `boundedTreewidth`,
  `boundedPathBagWidth`, `boundedPathwidth`: bounded-depth treewidth and bounded-length pathwidth.
* `DaryVert`, `daryParent`, `fullDaryTree`: full `d`-ary trees of fixed height `h`.

## Main results

* `IsPathRooted.exists_pathDecomposition` and `hasBoundedPathBagWidth_iff_exists_isPathRooted`:
  equivalence between path-shaped rooted tree decompositions and
  `Cslib.SimpleGraph.PathDecomposition`.
* `boundedBagWidth_le_of_hom`, `boundedTreewidth_eq_of_iso`, `boundedTreewidth_le_boundedPathwidth`:
  monotonicity under injective graph homomorphisms, isomorphism invariance, and comparison with
  bounded-length pathwidth.
* `boundedTreewidth_one`, `boundedTreewidth_two_le_of_vertexCover`,
  `boundedTreewidth_two_le_card_edgeFinset`: exact height-`1` width and vertex-cover / edge-count
  height-`2` upper bounds.
* `subgraph_treewidth_lemma`: [BhargavChenCurticapeanDwivedi2025, Section 3.2, Lemma 18].
* `boundedTreewidth_fullDaryTree`: [BhargavChenCurticapeanDwivedi2025, Section 3.2, Theorem 17]
  for `1 ≤ d` and `2 ≤ Δ`.

## References

* [C. S. Bhargav, S. Chen, R. Curticapean, and P. Dwivedi, *Monotone Bounded-Depth Complexity of
  Homomorphism Polynomials*, MFCS 2025, Section 3][BhargavChenCurticapeanDwivedi2025]
-/

public section

namespace Cslib.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph _root_.SimpleGraph.RootedTreeDecomposition

section HeightAndWidth

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The depth of node `i` in a rooted tree decomposition `R`, counting the number of vertices on
the path from `i` to the root `0` (so the root has depth `1`). -/
def nodeDepth {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) : ℕ :=
  if hi : i = 0 then 1 else nodeDepth R (R.parent i) + 1
termination_by i.val
decreasing_by exact R.parent_lt i hi

@[simp]
theorem nodeDepth_zero {n : ℕ} (R : G.RootedTreeDecomposition n) : nodeDepth R 0 = 1 := by
  rw [nodeDepth]
  simp

theorem nodeDepth_of_ne_zero {n : ℕ} (R : G.RootedTreeDecomposition n) {i : Fin (n + 1)}
    (hi : i ≠ 0) : nodeDepth R i = nodeDepth R (R.parent i) + 1 := by
  rw [nodeDepth]
  simp [hi]

theorem one_le_nodeDepth {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    1 ≤ nodeDepth R i := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [nodeDepth_of_ne_zero R hi]; omega

/-- The height of a rooted tree decomposition `R`: the maximum number of vertices on a root-to-leaf
path. Under this convention, a single-node tree has height `1` (`one_le_treeHeight`). -/
def treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) : ℕ :=
  Finset.univ.sup (nodeDepth R)

theorem nodeDepth_le_treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    nodeDepth R i ≤ treeHeight R :=
  Finset.le_sup (f := nodeDepth R) (Finset.mem_univ i)

theorem treeHeight_le_iff {n : ℕ} (R : G.RootedTreeDecomposition n) {Δ : ℕ} :
    treeHeight R ≤ Δ ↔ ∀ i, nodeDepth R i ≤ Δ := by
  simp [treeHeight]

theorem one_le_treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) : 1 ≤ treeHeight R :=
  (one_le_nodeDepth R 0).trans (nodeDepth_le_treeHeight R 0)

private theorem nodeDepth_le_val_add_one {n : ℕ} (R : G.RootedTreeDecomposition n)
    (i : Fin (n + 1)) : nodeDepth R i ≤ i.val + 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst hi; simp
    · rw [nodeDepth_of_ne_zero R hi]
      have hlt : R.parent i < i := R.parent_lt i hi
      have := ih (R.parent i) hlt
      have : (R.parent i).val < i.val := hlt
      omega

theorem treeHeight_le_succ {n : ℕ} (R : G.RootedTreeDecomposition n) : treeHeight R ≤ n + 1 :=
  (treeHeight_le_iff R).2 fun i => (nodeDepth_le_val_add_one R i).trans (by omega)

/-- The maximum bag size of a rooted tree decomposition `R`. -/
def maxBagSize {n : ℕ} (R : G.RootedTreeDecomposition n) : ℕ :=
  Finset.univ.sup fun i => (R.bag i).card

theorem card_bag_le_maxBagSize {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    (R.bag i).card ≤ maxBagSize R :=
  Finset.le_sup (f := fun j => (R.bag j).card) (Finset.mem_univ i)

theorem maxBagSize_le_iff {n : ℕ} (R : G.RootedTreeDecomposition n) {w : ℕ} :
    maxBagSize R ≤ w ↔ ∀ i, (R.bag i).card ≤ w := by
  simp [maxBagSize]

theorem width_eq_maxBagSize_sub_one {n : ℕ} (R : G.RootedTreeDecomposition n) :
    R.width = maxBagSize R - 1 := by
  refine le_antisymm ?_ ?_
  · rw [R.width_le_iff]
    intro i
    have := card_bag_le_maxBagSize R i
    omega
  · have hle : maxBagSize R ≤ R.width + 1 :=
      (maxBagSize_le_iff R).2 fun i => R.card_bag_le i
    omega

theorem one_le_maxBagSize [Nonempty V] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    1 ≤ maxBagSize R := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i, hi⟩ := R.exists_mem_bag v
  exact (Finset.card_pos.2 ⟨v, hi⟩).trans_le (card_bag_le_maxBagSize R i)

theorem width_add_one_eq_maxBagSize [Nonempty V] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    R.width + 1 = maxBagSize R := by
  have := one_le_maxBagSize R
  rw [width_eq_maxBagSize_sub_one]
  omega

/-- A rooted tree decomposition is *path-shaped* if every node has at most one child, so its
underlying tree is a path starting at the root `0`. -/
def IsPathRooted {n : ℕ} (R : G.RootedTreeDecomposition n) : Prop :=
  ∀ i : Fin (n + 1), (R.children i).card ≤ 1

theorem isPathRooted_iff {n : ℕ} (R : G.RootedTreeDecomposition n) :
    IsPathRooted R ↔ ∀ i : Fin (n + 1), (R.children i).card ≤ 1 :=
  Iff.rfl

/-- The rooted tree decomposition associated to a `PathDecomposition` is path-shaped. -/
theorem isPathRooted_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    IsPathRooted P.toRootedTreeDecomposition :=
  P.card_children_toRootedTreeDecomposition_le_one

/-- Node `i` in `P.toRootedTreeDecomposition` has depth `i.val + 1`. -/
@[simp]
theorem nodeDepth_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m)
    (i : Fin (m + 1)) : nodeDepth P.toRootedTreeDecomposition i = i.val + 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst hi; simp
    · rw [nodeDepth_of_ne_zero _ hi, ih _ (P.toRootedTreeDecomposition.parent_lt i hi)]
      simp only [PathDecomposition.toRootedTreeDecomposition_parent]
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega

/-- A `PathDecomposition G m` induces a rooted tree decomposition of height `m + 1`. -/
@[simp]
theorem treeHeight_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    treeHeight P.toRootedTreeDecomposition = m + 1 := by
  refine le_antisymm (treeHeight_le_succ _) ?_
  have := nodeDepth_le_treeHeight P.toRootedTreeDecomposition (Fin.last m)
  rwa [nodeDepth_toRootedTreeDecomposition, Fin.val_last] at this

/-- Converting a `PathDecomposition` to a rooted tree decomposition preserves maximum bag size. -/
@[simp]
theorem maxBagSize_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    maxBagSize P.toRootedTreeDecomposition = P.maxBagSize := by
  refine le_antisymm ((maxBagSize_le_iff _).2 fun i => ?_) (P.maxBagSize_le_iff.2 fun i => ?_)
  · simpa using P.card_bag_le_maxBagSize i
  · simpa using card_bag_le_maxBagSize P.toRootedTreeDecomposition i

private theorem IsPathRooted.nodeDepth_injective {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) : Function.Injective (nodeDepth R) := by
  intro a b hab
  suffices h : ∀ d : ℕ, ∀ x y : Fin (n + 1),
      nodeDepth R x = d → nodeDepth R y = d → x = y from h _ a b rfl hab.symm
  intro d
  induction d with
  | zero =>
    intro x _ hx
    have := one_le_nodeDepth R x
    omega
  | succ d ih =>
    intro x y hx hy
    rcases d with _ | d
    · have hx0 : x = 0 := by
        by_contra hx0
        rw [nodeDepth_of_ne_zero R hx0] at hx
        have := one_le_nodeDepth R (R.parent x)
        omega
      have hy0 : y = 0 := by
        by_contra hy0
        rw [nodeDepth_of_ne_zero R hy0] at hy
        have := one_le_nodeDepth R (R.parent y)
        omega
      exact hx0.trans hy0.symm
    · have hx0 : x ≠ 0 := fun h => by rw [h, nodeDepth_zero] at hx; omega
      have hy0 : y ≠ 0 := fun h => by rw [h, nodeDepth_zero] at hy; omega
      rw [nodeDepth_of_ne_zero R hx0] at hx
      rw [nodeDepth_of_ne_zero R hy0] at hy
      have hpar : R.parent x = R.parent y := ih (R.parent x) (R.parent y) (by omega) (by omega)
      have hxc : x ∈ R.children (R.parent x) := mem_children.2 ⟨hx0, rfl⟩
      have hyc : y ∈ R.children (R.parent x) := mem_children.2 ⟨hy0, hpar.symm⟩
      exact Finset.card_le_one.1 (hP (R.parent x)) x hxc y hyc

theorem IsPathRooted.treeHeight_eq {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) : treeHeight R = n + 1 := by
  refine le_antisymm (treeHeight_le_succ R) ?_
  have himg : (Finset.univ.image (nodeDepth R)) ⊆ Finset.Icc 1 (treeHeight R) := by
    intro d hd
    rcases Finset.mem_image.1 hd with ⟨i, -, rfl⟩
    exact Finset.mem_Icc.2 ⟨one_le_nodeDepth R i, nodeDepth_le_treeHeight R i⟩
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hP.nodeDepth_injective, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc] at hcard
  omega

/-- Every path-shaped rooted tree decomposition reindexes to a `PathDecomposition` on the same
number of nodes with the same bags and maximum bag size. -/
theorem IsPathRooted.exists_pathDecomposition {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) :
    ∃ (P : PathDecomposition G n) (e : Fin (n + 1) ≃ Fin (n + 1)),
      (∀ i, P.bag i = R.bag (e i)) ∧ P.maxBagSize = maxBagSize R := by
  classical
  have hht : treeHeight R = n + 1 := hP.treeHeight_eq
  have hbd : ∀ i, nodeDepth R i - 1 < n + 1 := fun i => by
    have h1 := one_le_nodeDepth R i
    have h2 := nodeDepth_le_treeHeight R i
    omega
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨nodeDepth R i - 1, hbd i⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hnd : nodeDepth R a = nodeDepth R b := by
      have h1 := one_le_nodeDepth R a
      have h2 := one_le_nodeDepth R b
      have h3 := congrArg Fin.val hab
      dsimp only [f] at h3
      omega
    exact hP.nodeDepth_injective hnd
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)).symm
  have he0 : e 0 = 0 := by
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    change 0 = nodeDepth R 0 - 1
    simp
  have hpar : ∀ j : Fin (n + 1), j ≠ 0 → R.parent (e j) = e ⟨j.val - 1, by omega⟩ := by
    intro j hj
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    have hej0 : e j ≠ 0 := fun h => hj (by rw [← he0] at h; exact e.injective h)
    have hndj : nodeDepth R (e j) = j.val + 1 := by
      have h1 : e.symm (e j) = j := e.symm_apply_apply j
      have h2 := congrArg Fin.val h1
      change nodeDepth R (e j) - 1 = j.val at h2
      have h3 := one_le_nodeDepth R (e j)
      omega
    ext
    change nodeDepth R (R.parent (e j)) - 1 = j.val - 1
    have h4 := nodeDepth_of_ne_zero R hej0
    have h5 := one_le_nodeDepth R (R.parent (e j))
    omega
  have hdesc : ∀ {a b : Fin (n + 1)}, a ≤ b → R.IsDescendant (e b) (e a) := by
    intro a b hab
    suffices h : ∀ d : ℕ, ∀ x y : Fin (n + 1), y.val = x.val + d →
        R.IsDescendant (e y) (e x) from
      h (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega)
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : y = x := Fin.ext (by omega)
      subst this
      exact R.isDescendant_refl _
    | succ d ih =>
      intro x y hxy
      have hy0 : y ≠ 0 := fun h => by rw [h] at hxy; simp at hxy
      have hy_pred : R.IsDescendant (e y) (e ⟨y.val - 1, by omega⟩) :=
        hpar y hy0 ▸ R.isDescendant_parent (e y)
      exact hy_pred.trans (ih x ⟨y.val - 1, by omega⟩ (by dsimp only; omega))
  let P : PathDecomposition G n :=
    { bag := fun i => R.bag (e i)
      exists_mem_bag := fun v => let ⟨i, hi⟩ := R.exists_mem_bag v; ⟨e.symm i, by simpa using hi⟩
      exists_adj_mem_bag := fun u v huv =>
        let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag huv
        ⟨e.symm i, by simpa using hu, by simpa using hv⟩
      mem_bag_of_le := fun hab hbc ha hc =>
        R.mem_bag_of_isDescendant hc (hdesc hbc) ((hdesc hab).trans (R.isDescendant_top ha)) }
  refine ⟨P, e, fun _ => rfl, ?_⟩
  refine le_antisymm (P.maxBagSize_le_iff.2 fun i => card_bag_le_maxBagSize R (e i))
    ((maxBagSize_le_iff R).2 fun i => ?_)
  have := P.card_bag_le_maxBagSize (e.symm i)
  simpa [P] using this

/-- Pull back a rooted tree decomposition along an injective graph homomorphism `f : H →g G`. -/
noncomputable def comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) : H.RootedTreeDecomposition n where
  parent := R.parent
  parent_zero := R.parent_zero
  parent_lt := R.parent_lt
  bag i := (R.bag i).preimage f hf.injOn
  exists_mem_bag v := let ⟨i, hi⟩ := R.exists_mem_bag (f v); ⟨i, by simpa using hi⟩
  exists_adj_mem_bag u v huv :=
    let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (f.map_rel huv)
    ⟨i, by simpa using hu, by simpa using hv⟩
  top_unique v i j hi hit hj hjt :=
    R.top_unique (f v) i j (Finset.mem_preimage.1 hi)
      (hit.imp id fun h => mt Finset.mem_preimage.2 h)
      (Finset.mem_preimage.1 hj)
      (hjt.imp id fun h => mt Finset.mem_preimage.2 h)

private theorem nodeDepth_comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) (i : Fin (n + 1)) :
    nodeDepth (comapRooted R f hf) i = nodeDepth R i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst hi; simp
    · rw [nodeDepth_of_ne_zero _ hi, nodeDepth_of_ne_zero _ hi]
      change nodeDepth (comapRooted R f hf) (R.parent i) + 1 = _
      rw [ih (R.parent i) (R.parent_lt i hi)]

theorem treeHeight_comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) :
    treeHeight (comapRooted R f hf) = treeHeight R := by
  unfold treeHeight
  refine Finset.sup_congr rfl fun i _ => nodeDepth_comapRooted R f hf i

theorem maxBagSize_comapRooted_le {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) :
    maxBagSize (comapRooted R f hf) ≤ maxBagSize R :=
  (maxBagSize_le_iff _).2 fun i => by
    have hcard : ((R.bag i).preimage f hf.injOn).card ≤ (R.bag i).card :=
      Finset.card_le_card_of_injOn f (fun _ hx => Finset.mem_preimage.1 hx) hf.injOn
    exact hcard.trans (card_bag_le_maxBagSize R i)

end HeightAndWidth

section BoundedParameters

variable {V W : Type*}

/-- `G` admits a rooted tree decomposition of height at most `Δ` (with a single-node tree having
height `1`) and maximum bag size at most `w`. -/
def HasBoundedBagWidth (G : SimpleGraph V) (Δ w : ℕ) : Prop :=
  ∃ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ ∧ maxBagSize R ≤ w

theorem hasBoundedBagWidth_iff {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedBagWidth G Δ w ↔
      ∃ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ ∧ maxBagSize R ≤ w :=
  Iff.rfl

/-- `G` admits a `PathDecomposition` of length at most `Δ` (i.e., `m + 1 ≤ Δ` bags) and maximum bag
size at most `w`. -/
def HasBoundedPathBagWidth (G : SimpleGraph V) (Δ w : ℕ) : Prop :=
  ∃ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ ∧ P.maxBagSize ≤ w

theorem hasBoundedPathBagWidth_iff {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedPathBagWidth G Δ w ↔
      ∃ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ ∧ P.maxBagSize ≤ w :=
  Iff.rfl

/-- `HasBoundedPathBagWidth` is equivalent to admitting a path-shaped rooted tree decomposition of
height at most `Δ` and maximum bag size at most `w`. -/
theorem hasBoundedPathBagWidth_iff_exists_isPathRooted {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedPathBagWidth G Δ w ↔
      ∃ (n : ℕ) (R : G.RootedTreeDecomposition n),
        IsPathRooted R ∧ treeHeight R ≤ Δ ∧ maxBagSize R ≤ w := by
  constructor
  · rintro ⟨m, P, hm, hW⟩
    exact ⟨m, P.toRootedTreeDecomposition, isPathRooted_toRootedTreeDecomposition P,
      by rwa [treeHeight_toRootedTreeDecomposition],
      by rwa [maxBagSize_toRootedTreeDecomposition]⟩
  · rintro ⟨n, R, hP, hH, hW⟩
    obtain ⟨P, _, _, hbag⟩ := hP.exists_pathDecomposition
    exact ⟨n, P, hP.treeHeight_eq ▸ hH, hbag.trans_le hW⟩

theorem HasBoundedPathBagWidth.hasBoundedBagWidth {G : SimpleGraph V} {Δ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ w) : HasBoundedBagWidth G Δ w :=
  let ⟨m, P, hm, hW⟩ := h
  ⟨m, P.toRootedTreeDecomposition, by rwa [treeHeight_toRootedTreeDecomposition],
    by rwa [maxBagSize_toRootedTreeDecomposition]⟩

theorem HasBoundedBagWidth.mono_height {G : SimpleGraph V} {Δ₁ Δ₂ w : ℕ}
    (h : HasBoundedBagWidth G Δ₁ w) (hΔ : Δ₁ ≤ Δ₂) : HasBoundedBagWidth G Δ₂ w :=
  let ⟨n, R, hH, hW⟩ := h; ⟨n, R, hH.trans hΔ, hW⟩

theorem HasBoundedBagWidth.mono_width {G : SimpleGraph V} {Δ w₁ w₂ : ℕ}
    (h : HasBoundedBagWidth G Δ w₁) (hw : w₁ ≤ w₂) : HasBoundedBagWidth G Δ w₂ :=
  let ⟨n, R, hH, hW⟩ := h; ⟨n, R, hH, hW.trans hw⟩

theorem HasBoundedPathBagWidth.mono_length {G : SimpleGraph V} {Δ₁ Δ₂ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ₁ w) (hΔ : Δ₁ ≤ Δ₂) : HasBoundedPathBagWidth G Δ₂ w :=
  let ⟨m, P, hm, hW⟩ := h; ⟨m, P, hm.trans hΔ, hW⟩

theorem HasBoundedPathBagWidth.mono_width {G : SimpleGraph V} {Δ w₁ w₂ : ℕ}
    (h : HasBoundedPathBagWidth G Δ w₁) (hw : w₁ ≤ w₂) : HasBoundedPathBagWidth G Δ w₂ :=
  let ⟨m, P, hm, hW⟩ := h; ⟨m, P, hm, hW.trans hw⟩

theorem hasBoundedPathBagWidth_of_singleBag [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : HasBoundedPathBagWidth G Δ (Fintype.card V) :=
  ⟨0, PathDecomposition.singleBag G, hΔ, by simp⟩

theorem hasBoundedBagWidth_of_singleBag [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    HasBoundedBagWidth G Δ (Fintype.card V) :=
  (hasBoundedPathBagWidth_of_singleBag G hΔ).hasBoundedBagWidth

theorem not_hasBoundedBagWidth_zero (G : SimpleGraph V) (w : ℕ) :
    ¬ HasBoundedBagWidth G 0 w := by
  rintro ⟨_, R, hH, _⟩
  have := one_le_treeHeight R
  omega

theorem not_hasBoundedPathBagWidth_zero (G : SimpleGraph V) (w : ℕ) :
    ¬ HasBoundedPathBagWidth G 0 w := by
  rintro ⟨m, _, hm, _⟩
  omega

theorem HasBoundedBagWidth.comap {G : SimpleGraph V} {H : SimpleGraph W} {Δ w : ℕ}
    (h : HasBoundedBagWidth G Δ w) (f : H →g G) (hf : Function.Injective f) :
    HasBoundedBagWidth H Δ w :=
  let ⟨n, R, hH, hW⟩ := h
  ⟨n, comapRooted R f hf, by rwa [treeHeight_comapRooted],
    (maxBagSize_comapRooted_le R f hf).trans hW⟩

theorem HasBoundedPathBagWidth.comap {G : SimpleGraph V} {H : SimpleGraph W} {Δ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ w) (f : H →g G) (hf : Function.Injective f) :
    HasBoundedPathBagWidth H Δ w :=
  let ⟨m, P, hm, hW⟩ := h
  ⟨m, P.comap f hf, hm, (P.maxBagSize_comap_le f hf).trans hW⟩

/-- The minimum maximum bag size over all height-`≤ Δ` rooted tree decompositions of `G`.

For finite `V` and positive height bound `1 ≤ Δ`, the infimum is attained
(`hasBoundedBagWidth_boundedBagWidth`): for nonempty `V` it equals `boundedTreewidth G Δ + 1`
(`boundedTreewidth_add_one`), and for empty `V` it is `0` (`boundedBagWidth_of_isEmpty`).

At `Δ = 0`, even a single-bag tree has height `1`, so `{w | HasBoundedBagWidth G 0 w}` is empty and
`sInf ∅ = 0` yields the junk value `0` (`boundedBagWidth_zero`); the same junk value `0` occurs for
infinite `V`, where no finite-node finite-bag decomposition exists. -/
noncomputable def boundedBagWidth (G : SimpleGraph V) (Δ : ℕ) : ℕ :=
  sInf {w : ℕ | HasBoundedBagWidth G Δ w}

/-- The `Δ`-treewidth `tw_Δ(G)` of `G`
([BhargavChenCurticapeanDwivedi2025, Section 3.1, Definition 13]): the minimum width
`max_t |X_t| - 1` over all rooted tree decompositions of `G` of height at most `Δ` (where a
single-node tree has height `1`).

For finite `V` and `1 ≤ Δ`, the infimum in `boundedBagWidth G Δ` is attained, and for nonempty `V`
satisfies `boundedTreewidth G Δ + 1 = boundedBagWidth G Δ` (`boundedTreewidth_add_one`). At `Δ = 0`
(or infinite `V`), the eligible width set is empty, so `boundedBagWidth` and `boundedTreewidth`
both return the `sInf ∅ = 0` junk value `0` (`boundedTreewidth_zero`). -/
noncomputable def boundedTreewidth (G : SimpleGraph V) (Δ : ℕ) : ℕ :=
  boundedBagWidth G Δ - 1

/-- The minimum maximum bag size over all length-`≤ Δ` path decompositions of `G`.

For finite `V` and positive length bound `1 ≤ Δ`, the infimum is attained
(`hasBoundedPathBagWidth_boundedPathBagWidth`): for nonempty `V` it equals
`boundedPathwidth G Δ + 1` (`boundedPathwidth_add_one`), and for empty `V` it is `0`.

At `Δ = 0`, even a single-bag path has length `1`, so `{w | HasBoundedPathBagWidth G 0 w}` is empty
and `sInf ∅ = 0` yields the junk value `0` (`boundedPathBagWidth_zero`); the same junk value `0`
occurs for infinite `V`. -/
noncomputable def boundedPathBagWidth (G : SimpleGraph V) (Δ : ℕ) : ℕ :=
  sInf {w : ℕ | HasBoundedPathBagWidth G Δ w}

/-- The `Δ`-pathwidth `pw_Δ(G)` of `G`
([BhargavChenCurticapeanDwivedi2025, Section 3.1, Definition 15]): the minimum width
`max_t |X_t| - 1` over all path decompositions of `G` of length at most `Δ` (where a single-bag
path has length `1`).

For finite `V` and `1 ≤ Δ`, the infimum in `boundedPathBagWidth G Δ` is attained, and for nonempty
`V` satisfies `boundedPathwidth G Δ + 1 = boundedPathBagWidth G Δ` (`boundedPathwidth_add_one`).
At `Δ = 0` (or infinite `V`), the eligible width set is empty, so `boundedPathBagWidth` and
`boundedPathwidth` both return the `sInf ∅ = 0` junk value `0` (`boundedPathwidth_zero`). -/
noncomputable def boundedPathwidth (G : SimpleGraph V) (Δ : ℕ) : ℕ :=
  boundedPathBagWidth G Δ - 1

@[simp]
theorem boundedBagWidth_zero (G : SimpleGraph V) : boundedBagWidth G 0 = 0 := by
  have hempty : {w : ℕ | HasBoundedBagWidth G 0 w} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 (not_hasBoundedBagWidth_zero G)
  simp [boundedBagWidth, hempty]

@[simp]
theorem boundedTreewidth_zero (G : SimpleGraph V) : boundedTreewidth G 0 = 0 := by
  simp [boundedTreewidth]

@[simp]
theorem boundedPathBagWidth_zero (G : SimpleGraph V) : boundedPathBagWidth G 0 = 0 := by
  have hempty : {w : ℕ | HasBoundedPathBagWidth G 0 w} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 (not_hasBoundedPathBagWidth_zero G)
  simp [boundedPathBagWidth, hempty]

@[simp]
theorem boundedPathwidth_zero (G : SimpleGraph V) : boundedPathwidth G 0 = 0 := by
  simp [boundedPathwidth]

theorem hasBoundedBagWidth_boundedBagWidth [Finite V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    HasBoundedBagWidth G Δ (boundedBagWidth G Δ) := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {w : ℕ | HasBoundedBagWidth G Δ w})
    ⟨Fintype.card V, hasBoundedBagWidth_of_singleBag G hΔ⟩

theorem boundedBagWidth_le_iff [Finite V] {G : SimpleGraph V} {Δ w : ℕ} (hΔ : 1 ≤ Δ) :
    boundedBagWidth G Δ ≤ w ↔ HasBoundedBagWidth G Δ w :=
  ⟨fun h => (hasBoundedBagWidth_boundedBagWidth G hΔ).mono_width h, fun h => Nat.sInf_le h⟩

theorem le_boundedBagWidth_iff [Finite V] {G : SimpleGraph V} {Δ w : ℕ} (hΔ : 1 ≤ Δ) :
    w ≤ boundedBagWidth G Δ ↔
      ∀ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ → w ≤ maxBagSize R := by
  refine ⟨fun h n R hH => h.trans ((boundedBagWidth_le_iff hΔ).2 ⟨n, R, hH, le_rfl⟩), fun h => ?_⟩
  obtain ⟨n, R, hH, hW⟩ := hasBoundedBagWidth_boundedBagWidth G hΔ
  exact (h n R hH).trans hW

theorem boundedBagWidth_le_card [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    boundedBagWidth G Δ ≤ Fintype.card V :=
  (boundedBagWidth_le_iff hΔ).2 (hasBoundedBagWidth_of_singleBag G hΔ)

theorem one_le_boundedBagWidth [Finite V] [Nonempty V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    1 ≤ boundedBagWidth G Δ := by
  obtain ⟨n, R, _, hW⟩ := hasBoundedBagWidth_boundedBagWidth G hΔ
  exact (one_le_maxBagSize R).trans hW

theorem boundedTreewidth_add_one [Finite V] [Nonempty V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedTreewidth G Δ + 1 = boundedBagWidth G Δ := by
  have := one_le_boundedBagWidth G hΔ
  rw [boundedTreewidth]
  omega

theorem boundedTreewidth_le_iff [Finite V] {G : SimpleGraph V} {Δ k : ℕ} (hΔ : 1 ≤ Δ) :
    boundedTreewidth G Δ ≤ k ↔ HasBoundedBagWidth G Δ (k + 1) := by
  rw [boundedTreewidth, Nat.sub_le_iff_le_add, boundedBagWidth_le_iff hΔ]

theorem le_boundedTreewidth_iff [Finite V] {G : SimpleGraph V} {Δ k : ℕ} (hΔ : 1 ≤ Δ) :
    k ≤ boundedTreewidth G Δ ↔
      ∀ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ → k ≤ R.width := by
  refine ⟨fun h n R hH => ?_, fun h => ?_⟩
  · have h1 := (le_boundedBagWidth_iff hΔ).1 (le_rfl) n R hH
    rw [boundedTreewidth] at h
    rw [width_eq_maxBagSize_sub_one]
    omega
  · obtain ⟨n, R, hH, hW⟩ := hasBoundedBagWidth_boundedBagWidth G hΔ
    have hk := h n R hH
    rw [boundedTreewidth]
    rw [width_eq_maxBagSize_sub_one] at hk
    omega

theorem boundedBagWidth_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedBagWidth G Δ = 0 := by
  have := Fintype.ofFinite V
  exact Nat.eq_zero_of_le_zero ((boundedBagWidth_le_card G hΔ).trans (by simp))

theorem boundedBagWidth_le_of_hom [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (f : H →g G) (hf : Function.Injective f) :
    boundedBagWidth H Δ ≤ boundedBagWidth G Δ :=
  (boundedBagWidth_le_iff hΔ).2 ((hasBoundedBagWidth_boundedBagWidth G hΔ).comap f hf)

theorem boundedTreewidth_le_of_hom [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (f : H →g G) (hf : Function.Injective f) :
    boundedTreewidth H Δ ≤ boundedTreewidth G Δ :=
  Nat.sub_le_sub_right (boundedBagWidth_le_of_hom hΔ f hf) 1

theorem boundedBagWidth_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Δ : ℕ} (hΔ : 1 ≤ Δ) : boundedBagWidth G Δ = boundedBagWidth H Δ :=
  le_antisymm (boundedBagWidth_le_of_hom hΔ e.toHom e.injective)
    (boundedBagWidth_le_of_hom hΔ e.symm.toHom e.symm.injective)

theorem boundedTreewidth_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Δ : ℕ} (hΔ : 1 ≤ Δ) : boundedTreewidth G Δ = boundedTreewidth H Δ := by
  simp only [boundedTreewidth, boundedBagWidth_eq_of_iso e hΔ]

theorem hasBoundedPathBagWidth_boundedPathBagWidth [Finite V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : HasBoundedPathBagWidth G Δ (boundedPathBagWidth G Δ) := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {w : ℕ | HasBoundedPathBagWidth G Δ w})
    ⟨Fintype.card V, hasBoundedPathBagWidth_of_singleBag G hΔ⟩

theorem boundedPathBagWidth_le_iff [Finite V] {G : SimpleGraph V} {Δ w : ℕ} (hΔ : 1 ≤ Δ) :
    boundedPathBagWidth G Δ ≤ w ↔ HasBoundedPathBagWidth G Δ w :=
  ⟨fun h => (hasBoundedPathBagWidth_boundedPathBagWidth G hΔ).mono_width h, fun h => Nat.sInf_le h⟩

theorem le_boundedPathBagWidth_iff [Finite V] {G : SimpleGraph V} {Δ w : ℕ} (hΔ : 1 ≤ Δ) :
    w ≤ boundedPathBagWidth G Δ ↔
      ∀ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ → w ≤ P.maxBagSize := by
  refine ⟨fun h m P hm => h.trans ((boundedPathBagWidth_le_iff hΔ).2 ⟨m, P, hm, le_rfl⟩),
    fun h => ?_⟩
  obtain ⟨m, P, hm, hW⟩ := hasBoundedPathBagWidth_boundedPathBagWidth G hΔ
  exact (h m P hm).trans hW

theorem one_le_boundedPathBagWidth [Finite V] [Nonempty V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : 1 ≤ boundedPathBagWidth G Δ := by
  obtain ⟨m, P, _, hW⟩ := hasBoundedPathBagWidth_boundedPathBagWidth G hΔ
  exact P.one_le_maxBagSize.trans hW

theorem boundedPathwidth_add_one [Finite V] [Nonempty V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedPathwidth G Δ + 1 = boundedPathBagWidth G Δ := by
  have := one_le_boundedPathBagWidth G hΔ
  rw [boundedPathwidth]
  omega

theorem boundedBagWidth_le_boundedPathBagWidth [Finite V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedBagWidth G Δ ≤ boundedPathBagWidth G Δ :=
  (boundedBagWidth_le_iff hΔ).2
    (hasBoundedPathBagWidth_boundedPathBagWidth G hΔ).hasBoundedBagWidth

theorem boundedTreewidth_le_boundedPathwidth [Finite V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedTreewidth G Δ ≤ boundedPathwidth G Δ :=
  Nat.sub_le_sub_right (boundedBagWidth_le_boundedPathBagWidth G hΔ) 1

/-- The height-`1` maximum bag size of a finite graph `G` is `|V(G)|`, because a height-`1` tree
decomposition has a single bag containing all vertices. -/
theorem boundedBagWidth_one [Fintype V] (G : SimpleGraph V) :
    boundedBagWidth G 1 = Fintype.card V := by
  refine le_antisymm (boundedBagWidth_le_card G le_rfl) ((le_boundedBagWidth_iff le_rfl).2 ?_)
  intro n R hH
  have hn0 : ∀ i : Fin (n + 1), i = 0 := by
    intro i
    by_contra hi
    have h1 := nodeDepth_of_ne_zero R hi
    have h2 := one_le_nodeDepth R (R.parent i)
    have h3 := (treeHeight_le_iff R).1 hH i
    omega
  have hall : Finset.univ ⊆ R.bag 0 := by
    intro v _
    obtain ⟨i, hi⟩ := R.exists_mem_bag v
    rwa [hn0 i] at hi
  calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ (R.bag 0).card := Finset.card_le_card hall
    _ ≤ maxBagSize R := card_bag_le_maxBagSize R 0

/-- The `1`-treewidth of a finite graph `G` is `|V(G)| - 1`
([BhargavChenCurticapeanDwivedi2025, Section 3.1], using the standard `max_t |X_t| - 1` width
convention). -/
theorem boundedTreewidth_one [Fintype V] (G : SimpleGraph V) :
    boundedTreewidth G 1 = Fintype.card V - 1 := by
  rw [boundedTreewidth, boundedBagWidth_one]

/-- Every edge forces at least one bag of size `≥ 2`, so any graph with an edge has
`boundedTreewidth G Δ ≥ 1` for every `1 ≤ Δ`. -/
theorem one_le_boundedTreewidth_of_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {Δ : ℕ} (hΔ : 1 ≤ Δ) : 1 ≤ boundedTreewidth G Δ := by
  classical
  rw [le_boundedTreewidth_iff hΔ]
  intro n R _
  obtain ⟨i, hu, hv⟩ := R.exists_adj_mem_bag huv
  have hsub : ({u, v} : Finset V) ⊆ R.bag i :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)
  have h2 : 2 ≤ (R.bag i).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair huv.ne] at this
  have := card_bag_le_maxBagSize R i
  rw [width_eq_maxBagSize_sub_one]
  omega

/-- A vertex cover `C` of `G` yields a height-`2` tree decomposition of width at most `|C|`
([BhargavChenCurticapeanDwivedi2025, Section 3.1]). -/
theorem boundedTreewidth_two_le_of_vertexCover [Finite V] {G : SimpleGraph V}
    {C : Finset V} (hC : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ C ∨ v ∈ C) :
    boundedTreewidth G 2 ≤ C.card := by
  classical
  have := Fintype.ofFinite V
  rw [boundedTreewidth_le_iff (by omega : 1 ≤ 2)]
  let rest : Finset V := Finset.univ \ C
  let e : Fin rest.card ≃ {v : V // v ∈ rest} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
  let bagFn : Fin (rest.card + 1) → Finset V := fun i =>
    if hi : i = 0 then C else insert (e ⟨i.val - 1, by omega⟩).val C
  have hmem_leaf : ∀ {x : V} (hx : x ∉ C),
      ∃ i : Fin (rest.card + 1), x ∈ bagFn i ∧ C ⊆ bagFn i := by
    intro x hx
    have hxr : x ∈ rest := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
    let idx := e.symm ⟨x, hxr⟩
    refine ⟨⟨idx.val + 1, by omega⟩, ?_, ?_⟩
    · have hne : (⟨idx.val + 1, by omega⟩ : Fin (rest.card + 1)) ≠ 0 := by
        intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h)
      have heq : e ⟨idx.val, by omega⟩ = ⟨x, hxr⟩ := e.apply_symm_apply ⟨x, hxr⟩
      simp only [bagFn, hne, ↓reduceDIte, Nat.add_sub_cancel, heq]
      exact Finset.mem_insert_self x C
    · have hne : (⟨idx.val + 1, by omega⟩ : Fin (rest.card + 1)) ≠ 0 := by
        intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h)
      simp only [bagFn, hne, ↓reduceDIte]
      exact Finset.subset_insert _ _
  have hpair_cover : ∀ {a b : V}, a ∈ C → ∃ i : Fin (rest.card + 1), a ∈ bagFn i ∧ b ∈ bagFn i := by
    intro a b ha
    by_cases hb : b ∈ C
    · exact ⟨0, by simp [bagFn, ha], by simp [bagFn, hb]⟩
    · obtain ⟨i, hbi, hCi⟩ := hmem_leaf hb
      exact ⟨i, hCi ha, hbi⟩
  let R : G.RootedTreeDecomposition rest.card :=
    { parent := fun _ => 0
      parent_zero := rfl
      parent_lt := fun i hi => Fin.pos_iff_ne_zero.2 hi
      bag := bagFn
      exists_mem_bag := fun v => by
        by_cases hv : v ∈ C
        · exact ⟨0, by simp [bagFn, hv]⟩
        · obtain ⟨i, hvi, _⟩ := hmem_leaf hv
          exact ⟨i, hvi⟩
      exists_adj_mem_bag := fun u v huv => by
        rcases hC huv with hu | hv
        · exact hpair_cover hu
        · obtain ⟨i, hvi, hui⟩ := hpair_cover (b := u) hv
          exact ⟨i, hui, hvi⟩
      top_unique := fun v i j hi hit hj hjt => by
        by_cases hv : v ∈ C
        · have hi0 : i = 0 := hit.elim id fun hn => absurd (by simpa [bagFn] using hv) hn
          have hj0 : j = 0 := hjt.elim id fun hn => absurd (by simpa [bagFn] using hv) hn
          exact hi0.trans hj0.symm
        · have hi0 : i ≠ 0 := fun h => hv (by simpa [bagFn, h] using hi)
          have hj0 : j ≠ 0 := fun h => hv (by simpa [bagFn, h] using hj)
          simp only [bagFn, hi0, ↓reduceDIte, Finset.mem_insert, hv, or_false] at hi
          simp only [bagFn, hj0, ↓reduceDIte, Finset.mem_insert, hv, or_false] at hj
          have hsub : (e ⟨i.val - 1, by omega⟩) = (e ⟨j.val - 1, by omega⟩) :=
            Subtype.ext (hi.symm.trans hj)
          have hidx := e.injective hsub
          have hiv : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have := congrArg Fin.val hidx
          dsimp only at this
          exact Fin.ext (by omega) }
  refine ⟨rest.card, R, (treeHeight_le_iff R).2 fun i => ?_, (maxBagSize_le_iff R).2 fun i => ?_⟩
  · by_cases hi : i = 0
    · subst hi; simp
    · rw [nodeDepth_of_ne_zero R hi]; change nodeDepth R 0 + 1 ≤ 2; simp
  · by_cases hi : i = 0
    · simp [R, bagFn, hi]
    · simp only [R, bagFn, hi, ↓reduceDIte]
      exact Finset.card_insert_le _ _

/-- Every finite graph satisfies `boundedTreewidth G 2 ≤ |E(G)|` (picking one endpoint of each
edge gives a vertex cover of size at most `|E(G)|`). -/
theorem boundedTreewidth_two_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : boundedTreewidth G 2 ≤ G.edgeFinset.card := by
  classical
  have hmem : ∀ e : Sym2 V, e ∈ G.edgeFinset → ∃ u : V, u ∈ e := fun e _ =>
    Sym2.ind (fun u _ => ⟨u, Sym2.mem_mk_left u _⟩) e
  let C : Finset V := G.edgeFinset.biUnion fun e =>
    if he : e ∈ G.edgeFinset then {(hmem e he).choose} else ∅
  have hCcard : C.card ≤ G.edgeFinset.card := by
    calc C.card ≤ ∑ e ∈ G.edgeFinset,
          (if he : e ∈ G.edgeFinset then ({(hmem e he).choose} : Finset V) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ G.edgeFinset, 1 := Finset.sum_le_sum fun e he => by simp [he]
      _ = G.edgeFinset.card := by simp
  refine (boundedTreewidth_two_le_of_vertexCover (C := C) ?_).trans hCcard
  intro u v huv
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.2 huv
  have hcho := (hmem s(u, v) he).choose_spec
  rcases Sym2.mem_iff.1 hcho with h | h
  · left; exact Finset.mem_biUnion.2 ⟨s(u, v), he, by simp [he, h]⟩
  · right; exact Finset.mem_biUnion.2 ⟨s(u, v), he, by simp [he, h]⟩

end BoundedParameters

section SubgraphTreewidthLemma

variable {V : Type*}

/-- If `i` is a strict descendant of `c` in `R`, then `R.parent i` is also a descendant of `c`. -/
private theorem isDescendant_parent_of_ne {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {i c : Fin (n + 1)} (hdesc : R.IsDescendant i c)
    (hne : i ≠ c) : R.IsDescendant (R.parent i) c := by
  rcases (R.isDescendant_parent i).total hdesc with h | h
  · exact h
  · rcases eq_or_ne c (R.parent i) with rfl | hcp
    · exact R.isDescendant_refl _
    · obtain ⟨d, hd, hcd⟩ := exists_mem_children_of_isDescendant h hcp
      have hi0 : i ≠ 0 := by
        intro h0
        rw [h0] at hdesc
        exact hne (h0.trans (le_antisymm hdesc.le (Fin.zero_le _)).symm)
      have hdi : i = d := eq_of_mem_children (mem_children.2 ⟨hi0, rfl⟩) hd
        (R.isDescendant_refl i) (hdesc.trans hcd)
      exact absurd (le_antisymm hdesc.le (hdi ▸ hcd).le).symm hne

/-- Restricting a rooted tree decomposition `R` to the strict subtree rooted at a child `c` of the
root `0` produces a rooted tree decomposition of height at most `treeHeight R - 1` for any
subgraph whose vertices lie outside the root bag and inside the subtree of `c`. -/
private theorem exists_subtree_rootedTD {G : SimpleGraph V} {W : Type*} {G₁ : SimpleGraph W}
    {n : ℕ} (R : G.RootedTreeDecomposition n) (c : Fin (n + 1)) (hc : c ∈ R.children 0)
    (φ : G₁ →g G) (hφ : Function.Injective φ)
    (hmiss : ∀ w : W, φ w ∉ R.bag 0)
    (hsub : ∀ w : W, ∀ i, φ w ∈ R.bag i → R.IsDescendant i c) :
    ∃ (m : ℕ) (R' : G₁.RootedTreeDecomposition m),
      treeHeight R' + 1 ≤ treeHeight R ∧ maxBagSize R' ≤ maxBagSize R := by
  classical
  let D : Finset (Fin (n + 1)) := Finset.univ.filter (R.IsDescendant · c)
  have hcD : c ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ c, R.isDescendant_refl c⟩
  have hDpos : 0 < D.card := Finset.card_pos.2 ⟨c, hcD⟩
  set m := D.card - 1 with hm_def
  have hcard : Fintype.card {i : Fin (n + 1) // i ∈ D} = m + 1 := by
    rw [Fintype.card_coe]; omega
  let e : Fin (m + 1) ≃o {i : Fin (n + 1) // i ∈ D} :=
    monoEquivOfFin {i : Fin (n + 1) // i ∈ D} hcard
  have hc_le : ∀ x : {i : Fin (n + 1) // i ∈ D}, (⟨c, hcD⟩ : {i // i ∈ D}) ≤ x := fun x =>
    (Finset.mem_filter.1 x.property).2.le
  have he0 : (e 0).val = c := by
    have h1 : e.symm ⟨c, hcD⟩ ≤ 0 := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact hc_le _
    have h2 : e 0 = ⟨c, hcD⟩ := by
      have := congrArg e (le_antisymm h1 (Fin.zero_le _)).symm
      simpa using this
    exact congrArg Subtype.val h2
  have hpar_mem : ∀ j : Fin (m + 1), j ≠ 0 → R.parent (e j).val ∈ D := by
    intro j hj
    have hne : (e j).val ≠ c := fun h => hj (e.injective (Subtype.ext (h.trans he0.symm)))
    have hdesc : R.IsDescendant (e j).val c := (Finset.mem_filter.1 (e j).property).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isDescendant_parent_of_ne R hdesc hne⟩
  have hej_ne_zero : ∀ j : Fin (m + 1), (e j).val ≠ 0 := by
    intro j h0
    have hle : c ≤ (e j).val := hc_le (e j)
    rw [h0] at hle
    exact (mem_children.1 hc).1 (le_antisymm hle (Fin.zero_le _))
  let par' : Fin (m + 1) → Fin (m + 1) := fun j =>
    if hj : j = 0 then 0 else e.symm ⟨R.parent (e j).val, hpar_mem j hj⟩
  have hpar'_lt : ∀ j : Fin (m + 1), j ≠ 0 → par' j < j := by
    intro j hj
    simp only [par', hj, ↓reduceDIte]
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    exact R.parent_lt (e j).val (hej_ne_zero j)
  let R' : G₁.RootedTreeDecomposition m :=
    { parent := par'
      parent_zero := by simp [par']
      parent_lt := hpar'_lt
      bag := fun j => (R.bag (e j).val).preimage φ hφ.injOn
      exists_mem_bag := fun w => by
        obtain ⟨i, hi⟩ := R.exists_mem_bag (φ w)
        have hiD : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub w i hi⟩
        refine ⟨e.symm ⟨i, hiD⟩, ?_⟩
        rw [Finset.mem_preimage, e.apply_symm_apply]
        exact hi
      exists_adj_mem_bag := fun u v huv => by
        obtain ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (φ.map_rel huv)
        have hiD : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub u i hu⟩
        refine ⟨e.symm ⟨i, hiD⟩, ?_, ?_⟩
        · rw [Finset.mem_preimage, e.apply_symm_apply]; exact hu
        · rw [Finset.mem_preimage, e.apply_symm_apply]; exact hv
      top_unique := fun w i j hi hit hj hjt => by
        have htop_R : ∀ k : Fin (m + 1),
            w ∈ (R.bag (e k).val).preimage φ hφ.injOn →
            (k = 0 ∨ w ∉ (R.bag (e (par' k)).val).preimage φ hφ.injOn) →
            (e k).val = 0 ∨ φ w ∉ R.bag (R.parent (e k).val) := by
          intro k _ hkt
          rcases hkt with rfl | hnk
          · right
            rw [he0, (mem_children.1 hc).2]
            exact hmiss w
          · by_cases hk0 : k = 0
            · right; rw [hk0, he0, (mem_children.1 hc).2]; exact hmiss w
            · right
              simp only [par', hk0, ↓reduceDIte, e.apply_symm_apply, Finset.mem_preimage] at hnk
              exact hnk
        have heq := R.top_unique (φ w) (e i).val (e j).val
          (Finset.mem_preimage.1 hi) (htop_R i hi hit)
          (Finset.mem_preimage.1 hj) (htop_R j hj hjt)
        exact e.injective (Subtype.ext heq) }
  have hdepth : ∀ j : Fin (m + 1), nodeDepth R' j + 1 = nodeDepth R (e j).val := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : j = 0
      · subst hj
        rw [nodeDepth_zero, he0, nodeDepth_of_ne_zero R (mem_children.1 hc).1,
          (mem_children.1 hc).2, nodeDepth_zero]
      · rw [nodeDepth_of_ne_zero R' hj, nodeDepth_of_ne_zero R (hej_ne_zero j)]
        have hp := ih (R'.parent j) (R'.parent_lt j hj)
        have hpe : (e (R'.parent j)).val = R.parent (e j).val := by
          change (e (par' j)).val = _
          simp [par', hj]
        rw [hpe] at hp
        omega
  refine ⟨m, R', ?_, (maxBagSize_le_iff R').2 fun j => ?_⟩
  · have hle : ∀ j : Fin (m + 1), nodeDepth R' j + 1 ≤ treeHeight R := fun j =>
      (hdepth j).symm ▸ nodeDepth_le_treeHeight R (e j).val
    have h1 : treeHeight R' ≤ treeHeight R - 1 :=
      (treeHeight_le_iff R').2 fun j => by have := hle j; omega
    have h2 := hle 0
    omega
  · have hc' : ((R.bag (e j).val).preimage φ hφ.injOn).card ≤ (R.bag (e j).val).card :=
      Finset.card_le_card_of_injOn φ (fun _ hx => Finset.mem_preimage.1 hx) hφ.injOn
    exact hc'.trans (card_bag_le_maxBagSize R (e j).val)

/-- Subgraph treewidth lower bound ([BhargavChenCurticapeanDwivedi2025, Section 3.2, Lemma 18]):
if a finite graph `G` contains `d` pairwise disjoint connected subgraphs `G_1, ..., G_d` such that
each `G_i` has `(Δ - 1)`-treewidth at least `d - 1` (for `Δ ≥ 2`, or vacuously for `Δ = 1`), then
the `Δ`-treewidth of `G` is at least `d - 1`. -/
theorem subgraph_treewidth_lemma [Finite V] {G : SimpleGraph V} {d Δ : ℕ} (hΔ : 1 ≤ Δ)
    {W : Fin d → Type*} [∀ i, Finite (W i)] {Hsub : ∀ i, SimpleGraph (W i)}
    (φ : ∀ i, Hsub i →g G) (hinj : ∀ i, Function.Injective (φ i))
    (hdisj : Pairwise fun i j => Disjoint (Set.range (φ i)) (Set.range (φ j)))
    (hconn : ∀ i, (Hsub i).Connected)
    (htw : 2 ≤ Δ → ∀ i, d - 1 ≤ boundedTreewidth (Hsub i) (Δ - 1)) :
    d - 1 ≤ boundedTreewidth G Δ := by
  classical
  rw [le_boundedTreewidth_iff hΔ]
  intro n R hH
  by_cases hall : ∀ i : Fin d, ∃ w : W i, φ i w ∈ R.bag 0
  · -- Case 1: the root bag hits every disjoint subgraph, so |R.bag 0| ≥ d.
    choose pick hpick using hall
    have hpinj : Function.Injective (fun i => φ i (pick i)) := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨pick i, rfl⟩ ⟨pick j, hij.symm⟩
    have hsub : (Finset.univ.image fun i => φ i (pick i)) ⊆ R.bag 0 := by
      intro v hv
      rcases Finset.mem_image.1 hv with ⟨i, -, rfl⟩
      exact hpick i
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin] at hcard
    have := card_bag_le_maxBagSize R 0
    rw [width_eq_maxBagSize_sub_one]
    omega
  · -- Case 2: some subgraph `Hsub i₀` avoids the root bag `R.bag 0`.
    push Not at hall
    obtain ⟨i₀, hmiss⟩ := hall
    obtain ⟨w₀⟩ := (hconn i₀).nonempty
    obtain ⟨t₀, ht₀⟩ := R.exists_mem_bag (φ i₀ w₀)
    have ht₀0 : t₀ ≠ 0 := fun h => hmiss w₀ (h ▸ ht₀)
    obtain ⟨c, hc, ht₀c⟩ := exists_mem_children_of_isDescendant (R.isDescendant_zero t₀) ht₀0
    have hpar_c : R.parent c = 0 := (mem_children.1 hc).2
    have hwalk : ∀ {u v : W i₀}, (Hsub i₀).Walk u v →
        φ i₀ u ∈ R.subtreeVerts c → φ i₀ v ∈ R.subtreeVerts c := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons a b _ hab _ ih =>
        refine ih (mem_subtreeVerts_of_adj hu ?_ ((φ i₀).map_rel hab))
        rw [hpar_c]
        exact hmiss a
    have hsubVerts : ∀ w : W i₀, φ i₀ w ∈ R.subtreeVerts c := fun w =>
      let ⟨p⟩ := (hconn i₀) w₀ w
      hwalk p (mem_subtreeVerts.2 ⟨t₀, ht₀c, ht₀⟩)
    have hsubBag : ∀ w : W i₀, ∀ j, φ i₀ w ∈ R.bag j → R.IsDescendant j c := fun w j hj =>
      isDescendant_of_mem_bag_of_notMem_bag_parent (hsubVerts w)
        (by rw [hpar_c]; exact hmiss w) hj
    obtain ⟨m, R', hH', hW'⟩ :=
      exists_subtree_rootedTD R c hc (φ i₀) (hinj i₀) hmiss hsubBag
    have hΔ2 : 2 ≤ Δ := by
      have := one_le_treeHeight R'
      omega
    have hR'H : treeHeight R' ≤ Δ - 1 := by omega
    have hlb := (le_boundedTreewidth_iff (by omega : 1 ≤ Δ - 1)).1 (htw hΔ2 i₀) m R' hR'H
    rw [width_eq_maxBagSize_sub_one] at hlb ⊢
    omega

end SubgraphTreewidthLemma

section FullDaryTree

/-- Vertices of the full `d`-ary tree of height `h`: pairs `(k, f)` where `0 ≤ k < h` is the
level and `f : Fin k → Fin d` is the root-to-node address. -/
abbrev DaryVert (d h : ℕ) : Type :=
  Σ k : Fin h, (Fin k.val → Fin d)

/-- The parent map on `DaryVert d h`: drops the last coordinate of the address (and fixes the
root at level `0`). -/
def daryParent {d h : ℕ} (v : DaryVert d h) : DaryVert d h :=
  match v with
  | ⟨⟨0, h0⟩, _⟩ => ⟨⟨0, h0⟩, Fin.elim0⟩
  | ⟨⟨k + 1, hk⟩, f⟩ => ⟨⟨k, Nat.lt_of_succ_lt hk⟩, fun i => f i.castSucc⟩

/-- The full `d`-ary tree of height `h` (`h ≥ 1`, where a single-node tree has height `1`),
defined as the parent graph of `daryParent`. -/
def fullDaryTree (d h : ℕ) : SimpleGraph (DaryVert d h) :=
  parentGraph (daryParent (d := d) (h := h))

theorem fullDaryTree_adj_iff {d h : ℕ} {u v : DaryVert d h} :
    (fullDaryTree d h).Adj u v ↔ u ≠ v ∧ (daryParent u = v ∨ daryParent v = u) :=
  parentGraph_adj

instance instDecidableRelFullDaryTreeAdj (d h : ℕ) : DecidableRel (fullDaryTree d h).Adj :=
  fun _ _ => decidable_of_iff _ fullDaryTree_adj_iff.symm

theorem card_daryVert (d h : ℕ) :
    Fintype.card (DaryVert d h) = ∑ k : Fin h, d ^ k.val := by
  simp [DaryVert]

private def daryRoot (d : ℕ) {h : ℕ} (hh : 1 ≤ h) : DaryVert d h :=
  ⟨⟨0, hh⟩, Fin.elim0⟩

private theorem daryParent_root (d : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    daryParent (daryRoot d hh) = daryRoot d hh := by
  simp [daryRoot, daryParent]

private theorem daryParent_level_lt {d h : ℕ} {v : DaryVert d h} (hv : v.1.val ≠ 0) :
    (daryParent v).1.val < v.1.val := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  rcases k with _ | k
  · exact absurd rfl hv
  · exact Nat.lt_succ_self k

private theorem eq_daryRoot_of_level_zero {d h : ℕ} (hh : 1 ≤ h) {v : DaryVert d h}
    (hv : v.1.val = 0) : v = daryRoot d hh := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  dsimp only at hv
  subst hv
  refine Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))

private theorem daryParent_ne_self {d h : ℕ} {v : DaryVert d h} (hv : v.1.val ≠ 0) :
    daryParent v ≠ v := fun heq =>
  Nat.ne_of_lt (daryParent_level_lt hv) (congrArg (fun x => x.1.val) heq)

private theorem fullDaryTree_adj_parent {d h : ℕ} {v : DaryVert d h} (hv : v.1.val ≠ 0) :
    (fullDaryTree d h).Adj v (daryParent v) :=
  fullDaryTree_adj_iff.2 ⟨(daryParent_ne_self hv).symm, Or.inl rfl⟩

private theorem fullDaryTree_reachable_root {d h : ℕ} (hh : 1 ≤ h) (v : DaryVert d h) :
    (fullDaryTree d h).Reachable v (daryRoot d hh) := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  induction k with
  | zero =>
    have : (⟨⟨0, hk⟩, f⟩ : DaryVert d h) = daryRoot d hh :=
      eq_daryRoot_of_level_zero hh rfl
    rw [this]
  | succ k ih =>
    have hadj : (fullDaryTree d h).Adj ⟨⟨k + 1, hk⟩, f⟩
        (daryParent ⟨⟨k + 1, hk⟩, f⟩) := fullDaryTree_adj_parent (Nat.succ_ne_zero k)
    exact hadj.reachable.trans (ih (Nat.lt_of_succ_lt hk) (fun i => f i.castSucc))

/-- For `h ≥ 1`, `fullDaryTree d h` is connected. -/
theorem fullDaryTree_connected {d h : ℕ} (hh : 1 ≤ h) : (fullDaryTree d h).Connected :=
  have : Nonempty (DaryVert d h) := ⟨daryRoot d hh⟩
  ⟨fun u v => (fullDaryTree_reachable_root hh u).trans (fullDaryTree_reachable_root hh v).symm⟩

private theorem exists_rootedTD_fullDaryTree (d : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ∃ R : (fullDaryTree d h).RootedTreeDecomposition (Fintype.card (DaryVert d h) - 1),
      treeHeight R ≤ h ∧ maxBagSize R ≤ 2 := by
  classical
  have hpos : 0 < Fintype.card (DaryVert d h) := Fintype.card_pos_iff.2 ⟨daryRoot d hh⟩
  let key : DaryVert d h → ℕ ×ₗ Fin (Fintype.card (DaryVert d h)) :=
    fun v => toLex (v.1.val, Fintype.equivFin _ v)
  have hkey : Function.Injective key := fun a b hab =>
    (Fintype.equivFin _).injective (congrArg (fun x => (ofLex x).2) hab)
  let _ : LinearOrder (DaryVert d h) := LinearOrder.lift' key hkey
  have hlt_iff : ∀ a b : DaryVert d h, a < b ↔ key a < key b := fun _ _ => Iff.rfl
  set n := Fintype.card (DaryVert d h) - 1
  have hcard : Fintype.card (DaryVert d h) = n + 1 := by omega
  let e : Fin (n + 1) ≃o DaryVert d h := monoEquivOfFin (DaryVert d h) hcard
  have hroot_le : ∀ v : DaryVert d h, daryRoot d hh ≤ v := fun v => by
    rcases eq_or_ne v.1.val 0 with h0 | h0
    · rw [eq_daryRoot_of_level_zero hh h0]
    · exact le_of_lt ((hlt_iff _ _).2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by
        change 0 < v.1.val; omega))))
  have he0 : e 0 = daryRoot d hh := by
    have h1 : e.symm (daryRoot d hh) ≤ 0 := by
      rw [← e.le_iff_le, e.apply_symm_apply]; exact hroot_le _
    exact (congrArg e (le_antisymm h1 (Fin.zero_le _))).symm.trans (e.apply_symm_apply _)
  have he_ne_zero : ∀ i : Fin (n + 1), i ≠ 0 → (e i).1.val ≠ 0 := fun i hi h0 =>
    hi (e.injective ((eq_daryRoot_of_level_zero hh h0).trans he0.symm))
  let par : Fin (n + 1) → Fin (n + 1) := fun i => e.symm (daryParent (e i))
  have hpar_zero : par 0 = 0 := by
    simp only [par, he0, daryParent_root]; rw [← he0, e.symm_apply_apply]
  have hpar_lt : ∀ i : Fin (n + 1), i ≠ 0 → par i < i := fun i hi => by
    simp only [par]
    rw [← e.lt_iff_lt, e.apply_symm_apply, hlt_iff]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (daryParent_level_lt (he_ne_zero i hi)))
  let R : (fullDaryTree d h).RootedTreeDecomposition n :=
    { parent := par
      parent_zero := hpar_zero
      parent_lt := hpar_lt
      bag := fun i => {e i, daryParent (e i)}
      exists_mem_bag := fun v => ⟨e.symm v, by simp⟩
      exists_adj_mem_bag := fun u v huv => by
        rcases (fullDaryTree_adj_iff.1 huv).2 with h | h
        · exact ⟨e.symm u, by simp [h]⟩
        · exact ⟨e.symm v, by simp [h]⟩
      top_unique := fun v i j hi hit hj hjt => by
        have htop_eq : ∀ k : Fin (n + 1), v ∈ ({e k, daryParent (e k)} : Finset (DaryVert d h)) →
            (k = 0 ∨ v ∉ ({e (par k), daryParent (e (par k))} : Finset (DaryVert d h))) →
            k = e.symm v := by
          intro k hk hkt
          rcases Finset.mem_insert.1 hk with hve | hvp
          · exact e.injective (by rw [e.apply_symm_apply, hve])
          · rw [Finset.mem_singleton] at hvp
            rcases hkt with rfl | hnp
            · rw [he0, daryParent_root] at hvp
              exact e.injective (by rw [e.apply_symm_apply, he0, hvp])
            · exfalso
              apply hnp
              simp only [par, e.apply_symm_apply, Finset.mem_insert, hvp, true_or]
        exact (htop_eq i hi hit).trans (htop_eq j hj hjt).symm }
  have hdepth : ∀ i : Fin (n + 1), nodeDepth R i = (e i).1.val + 1 := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i = 0
      · subst hi; simp [he0, daryRoot]
      · rw [nodeDepth_of_ne_zero R hi, ih _ (R.parent_lt i hi)]
        change (e (par i)).1.val + 1 + 1 = (e i).1.val + 1
        simp only [par, e.apply_symm_apply]
        rcases h_ei : e i with ⟨⟨k, hk⟩, f⟩
        rcases k with _ | k
        · exact absurd (by simp [h_ei]) (he_ne_zero i hi)
        · rfl
  refine ⟨R, (treeHeight_le_iff R).2 fun i => ?_, (maxBagSize_le_iff R).2 fun i => ?_⟩
  · rw [hdepth i]; exact (e i).1.isLt
  · exact Finset.card_insert_le _ _

private def darySubtreeMap {d k : ℕ} (a : Fin d) (v : DaryVert d k) : DaryVert d (k + 1) :=
  ⟨⟨v.1.val + 1, Nat.succ_lt_succ v.1.isLt⟩, Fin.cons a v.2⟩

private theorem darySubtreeMap_injective {d k : ℕ} (a : Fin d) :
    Function.Injective (darySubtreeMap (d := d) (k := k) a) := by
  rintro ⟨⟨mu, hmu⟩, fu⟩ ⟨⟨mv, hmv⟩, fv⟩ heq
  dsimp only [darySubtreeMap] at heq
  have hlen : mu = mv := Nat.succ.inj (congrArg (fun x => x.1.val) heq)
  subst hlen
  have hf : (Fin.cons a fu : Fin (mu + 1) → Fin d) =
      (Fin.cons a fv : Fin (mu + 1) → Fin d) := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  simpa using congrFun hf i.succ

private theorem daryParent_darySubtreeMap {d k : ℕ} (a : Fin d) {x : DaryVert d k}
    (hne : x.1.val ≠ 0) :
    daryParent (darySubtreeMap a x) = darySubtreeMap a (daryParent x) := by
  rcases x with ⟨⟨m, hm⟩, f⟩
  rcases m with _ | m
  · exact absurd rfl hne
  · refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem level_ne_zero_of_daryParent_ne {d k : ℕ} {x y : DaryVert d k}
    (hne : x ≠ y) (hp : daryParent x = y) : x.1.val ≠ 0 := by
  intro h0
  apply hne
  rw [← hp]
  rcases x with ⟨⟨m, hm⟩, f⟩
  dsimp only at h0; subst h0
  exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))

private def darySubtreeHom {d k : ℕ} (a : Fin d) :
    fullDaryTree d k →g fullDaryTree d (k + 1) where
  toFun := darySubtreeMap a
  map_rel' {u v} huv := by
    rcases fullDaryTree_adj_iff.1 huv with ⟨hne, hp | hp⟩
    · rw [fullDaryTree_adj_iff]
      exact ⟨fun heq => hne (darySubtreeMap_injective a heq),
        Or.inl (by rw [daryParent_darySubtreeMap a (level_ne_zero_of_daryParent_ne hne hp), hp])⟩
    · rw [fullDaryTree_adj_iff]
      exact ⟨fun heq => hne (darySubtreeMap_injective a heq),
        Or.inr (by
          rw [daryParent_darySubtreeMap a (level_ne_zero_of_daryParent_ne hne.symm hp), hp])⟩

private theorem darySubtreeHom_disjoint {d k : ℕ} :
    Pairwise fun a b : Fin d =>
      Disjoint (Set.range (darySubtreeHom (d := d) (k := k) a))
        (Set.range (darySubtreeHom (d := d) (k := k) b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hlen : v.1.val = u.1.val := Nat.succ.inj (congrArg (fun x => x.1.val) hv)
  rcases u with ⟨⟨mu, hmu⟩, fu⟩
  rcases v with ⟨⟨mv, hmv⟩, fv⟩
  dsimp only at hlen; subst mv
  change darySubtreeMap b ⟨⟨mu, hmv⟩, fv⟩ = darySubtreeMap a ⟨⟨mu, hmu⟩, fu⟩ at hv
  have hf : (Fin.cons b fv : Fin (mu + 1) → Fin d) =
      (Fin.cons a fu : Fin (mu + 1) → Fin d) := eq_of_heq (Sigma.mk.inj_iff.1 hv).2
  have h0 := congrFun hf 0
  simp only [Fin.cons_zero] at h0
  exact hab h0.symm

/-- Height-width separation for full `d`-ary trees
([BhargavChenCurticapeanDwivedi2025, Section 3.2, Theorem 17]):
for integers `d ≥ 1` and `Δ ≥ 2`, the full `d`-ary tree `T_Δ` of height `Δ` satisfies
`tw_Δ(T_Δ) = 1` and `tw_{Δ-1}(T_Δ) ≥ d - 1`.

The hypothesis `2 ≤ Δ` is necessary (matching the `Δ = 2` base case of the paper's induction):
at `Δ = 1`, `fullDaryTree d 1` is a single isolated vertex so `tw_1(T_1) = 0 ≠ 1`, and `Δ - 1 = 0`
falls into the empty-set boundary where `boundedTreewidth (fullDaryTree d 1) 0 = 0`. -/
theorem boundedTreewidth_fullDaryTree {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) :
    boundedTreewidth (fullDaryTree d Δ) Δ = 1 ∧
      d - 1 ≤ boundedTreewidth (fullDaryTree d Δ) (Δ - 1) := by
  constructor
  · obtain ⟨R, hH, hW⟩ := exists_rootedTD_fullDaryTree d (by omega : 1 ≤ Δ)
    refine le_antisymm ((boundedTreewidth_le_iff (by omega)).2 ⟨_, R, hH, hW⟩) ?_
    let c0 : DaryVert d Δ := ⟨⟨1, by omega⟩, fun _ => ⟨0, hd⟩⟩
    exact one_le_boundedTreewidth_of_adj
      (fullDaryTree_adj_parent (v := c0) (by simp [c0])) (by omega)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hΔ
    clear hΔ
    induction m with
    | zero =>
      rw [Nat.add_zero]
      change d - 1 ≤ boundedTreewidth (fullDaryTree d 2) 1
      rw [boundedTreewidth_one, card_daryVert, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      omega
    | succ m ih =>
      have hstep : 2 + (m + 1) - 1 = 2 + m := by omega
      rw [hstep]
      exact subgraph_treewidth_lemma (by omega)
        (fun a : Fin d => darySubtreeHom (d := d) (k := 2 + m) a)
        (fun a => darySubtreeMap_injective a)
        darySubtreeHom_disjoint
        (fun _ => fullDaryTree_connected (by omega))
        (fun _ _ => ih)

end FullDaryTree

end Cslib.SimpleGraph.TreeDecomposition
