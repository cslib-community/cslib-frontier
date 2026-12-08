/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Path Decompositions

A *path decomposition* of a simple graph `G` indexed by `Fin (m + 1)` is a linear sequence of
`m + 1` finite vertex bags `bag : Fin (m + 1) → Finset V` covering every vertex and edge of `G`
such that the bag indices containing any fixed vertex form a contiguous interval. Under the
vertex-count length convention (a single-bag path has length `1`), a `PathDecomposition G m` has
length `m + 1`.

Every `PathDecomposition G m` induces a canonical linear-chain `SimpleGraph.RootedTreeDecomposition`
(`parent i = i - 1` for `i ≠ 0`) and hence a `SimpleGraph.TreeDecomposition` with the same bags and
width, so its width upper-bounds `SimpleGraph.treewidth G`.

## Main definitions

* `Cslib.SimpleGraph.PathDecomposition`: finite-bag path decomposition indexed by `Fin (m + 1)`.
* `Cslib.SimpleGraph.PathDecomposition.maxBagSize`: largest bag cardinality.
* `Cslib.SimpleGraph.PathDecomposition.width`: largest bag cardinality minus one.
* `Cslib.SimpleGraph.PathDecomposition.toRootedTreeDecomposition`: canonical linear-chain rooted
  tree decomposition associated to a path decomposition.
* `Cslib.SimpleGraph.PathDecomposition.toTreeDecomposition`: underlying tree decomposition.
* `Cslib.SimpleGraph.PathDecomposition.singleBag`: single-bag path decomposition of a finite graph.
* `Cslib.SimpleGraph.PathDecomposition.comap`: pullback along an injective graph homomorphism.

## Main results

* `Cslib.SimpleGraph.PathDecomposition.treewidth_le_width`: every path decomposition upper-bounds
  the graph's treewidth.
* `Cslib.SimpleGraph.PathDecomposition.card_children_toRootedTreeDecomposition_le_one`: every node
  in `toRootedTreeDecomposition` has at most one child.
-/

public section

namespace Cslib.SimpleGraph

open _root_.SimpleGraph _root_.SimpleGraph.RootedTreeDecomposition

universe uV uW

variable {V : Type uV} {W : Type uW} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A finite-bag path decomposition of `G` indexed by `Fin (m + 1)`: a linear sequence of `m + 1`
finite bags covering every vertex and edge of `G` with the interval property. -/
@[ext]
structure PathDecomposition (G : SimpleGraph V) (m : ℕ) where
  /-- The bag of vertices at each position along the path. -/
  bag : Fin (m + 1) → Finset V
  /-- Every vertex lies in at least one bag. -/
  exists_mem_bag (v : V) : ∃ i, v ∈ bag i
  /-- Both endpoints of every edge lie in a common bag. -/
  exists_adj_mem_bag ⦃u v : V⦄ : G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  /-- Vertices occur on contiguous intervals of bag indices. -/
  mem_bag_of_le {v : V} {a b c : Fin (m + 1)} :
    a ≤ b → b ≤ c → v ∈ bag a → v ∈ bag c → v ∈ bag b

namespace PathDecomposition

variable {m : ℕ} (P : PathDecomposition G m)

/-- The maximum bag size of a path decomposition. -/
def maxBagSize : ℕ :=
  Finset.univ.sup fun i : Fin (m + 1) => (P.bag i).card

/-- Every bag has size at most `P.maxBagSize`. -/
theorem card_bag_le_maxBagSize (i : Fin (m + 1)) : (P.bag i).card ≤ P.maxBagSize :=
  Finset.le_sup (f := fun j : Fin (m + 1) => (P.bag j).card) (Finset.mem_univ i)

/-- Characterization of `P.maxBagSize ≤ w` via per-bag cardinality. -/
theorem maxBagSize_le_iff {w : ℕ} : P.maxBagSize ≤ w ↔ ∀ i : Fin (m + 1), (P.bag i).card ≤ w := by
  simp only [maxBagSize, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- On a nonempty vertex type, every path decomposition has maximum bag size at least `1`. -/
theorem one_le_maxBagSize [Nonempty V] : 1 ≤ P.maxBagSize := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i, hi⟩ := P.exists_mem_bag v
  exact (Finset.card_pos.2 ⟨v, hi⟩).trans_le (P.card_bag_le_maxBagSize i)

/-- The width of a path decomposition: the largest bag size minus one. -/
def width : ℕ :=
  P.maxBagSize - 1

/-- Width equals `maxBagSize - 1`. -/
theorem width_eq_maxBagSize_sub_one : P.width = P.maxBagSize - 1 := by
  rfl

/-- Width characterization via per-bag cardinality. -/
theorem width_le_iff {k : ℕ} : P.width ≤ k ↔ ∀ i : Fin (m + 1), (P.bag i).card ≤ k + 1 := by
  rw [width, Nat.sub_le_iff_le_add, P.maxBagSize_le_iff]

/-- Every bag of a path decomposition has size at most `P.width + 1`. -/
theorem card_bag_le (i : Fin (m + 1)) : (P.bag i).card ≤ P.width + 1 :=
  P.width_le_iff.mp le_rfl i

/-- On a nonempty vertex type, `P.width + 1 = P.maxBagSize`. -/
theorem width_add_one_eq_maxBagSize [Nonempty V] : P.width + 1 = P.maxBagSize := by
  have := P.one_le_maxBagSize
  rw [width_eq_maxBagSize_sub_one]
  omega

/-- The canonical linear-chain rooted tree decomposition underlying a path decomposition, with
parent `i ↦ i - 1` for `i ≠ 0`. -/
def toRootedTreeDecomposition : G.RootedTreeDecomposition m where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := Fin.ext (by simp)
  parent_lt i hi := by
    change i.val - 1 < i.val
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    omega
  bag := P.bag
  exists_mem_bag := P.exists_mem_bag
  exists_adj_mem_bag := P.exists_adj_mem_bag
  top_unique v i j hi hti hj htj := by
    have hlt_absurd : ∀ {a b : Fin (m + 1)}, a < b → v ∈ P.bag a → v ∈ P.bag b →
        (b = 0 ∨ v ∉ P.bag ⟨b.val - 1, by omega⟩) → False := by
      intro a b hab ha hb htb
      have hb0 : b ≠ 0 := fun h => by rw [h] at hab; exact Nat.not_lt_zero _ hab
      have hnot : v ∉ P.bag ⟨b.val - 1, by omega⟩ := htb.resolve_left hb0
      have hap : a ≤ (⟨b.val - 1, by omega⟩ : Fin (m + 1)) := by
        change a.val ≤ b.val - 1
        have : a.val < b.val := hab
        omega
      have hbp : (⟨b.val - 1, by omega⟩ : Fin (m + 1)) ≤ b := by
        change b.val - 1 ≤ b.val; omega
      exact hnot (P.mem_bag_of_le hap hbp ha hb)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_absurd hlt hi hj htj
    · exact hlt_absurd hgt hj hi hti

/-- Converting a path decomposition to a rooted tree decomposition preserves bags. -/
@[simp]
theorem toRootedTreeDecomposition_bag : P.toRootedTreeDecomposition.bag = P.bag := by
  rfl

/-- The parent map of `P.toRootedTreeDecomposition` is predecessor `i ↦ i - 1`. -/
@[simp]
theorem toRootedTreeDecomposition_parent (i : Fin (m + 1)) :
    P.toRootedTreeDecomposition.parent i = ⟨i.val - 1, by omega⟩ := by
  rfl

/-- Converting a path decomposition to a rooted tree decomposition preserves width. -/
@[simp]
theorem width_toRootedTreeDecomposition : P.toRootedTreeDecomposition.width = P.width := by
  refine le_antisymm ?_ ?_
  · rw [RootedTreeDecomposition.width_le_iff]
    intro i
    exact P.card_bag_le i
  · rw [P.width_le_iff]
    intro i
    exact P.toRootedTreeDecomposition.card_bag_le i

/-- Every node in `P.toRootedTreeDecomposition` has at most one child. -/
theorem card_children_toRootedTreeDecomposition_le_one (i : Fin (m + 1)) :
    (P.toRootedTreeDecomposition.children i).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [mem_children] at ha hb
  have ha' := congrArg Fin.val ha.2
  have hb' := congrArg Fin.val hb.2
  simp only [toRootedTreeDecomposition_parent] at ha' hb'
  have hav : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
  have hbv : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
  exact Fin.ext (by omega)

/-- The `SimpleGraph.TreeDecomposition` associated to a path decomposition. -/
def toTreeDecomposition : G.TreeDecomposition (Fin (m + 1)) :=
  P.toRootedTreeDecomposition.toTreeDecomposition

/-- Converting a path decomposition to a tree decomposition preserves bags. -/
@[simp]
theorem toTreeDecomposition_bag : P.toTreeDecomposition.bag = P.bag := by
  simp [toTreeDecomposition]

/-- Converting a path decomposition to a tree decomposition preserves width. -/
@[simp]
theorem width_toTreeDecomposition : P.toTreeDecomposition.width = P.width := by
  simp [toTreeDecomposition]

/-- Every path decomposition of a graph upper-bounds its treewidth. -/
theorem treewidth_le_width : G.treewidth ≤ P.width := by
  have := P.toTreeDecomposition.finite
  rw [← P.width_toTreeDecomposition]
  exact _root_.SimpleGraph.treewidth_le_width P.toTreeDecomposition

/-- A single-bag path decomposition containing all vertices of a finite graph (length `1`,
width `card V - 1`). -/
def singleBag [Fintype V] (G : SimpleGraph V) : PathDecomposition G 0 where
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  exists_adj_mem_bag _ _ _ := ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  mem_bag_of_le _ _ _ _ := Finset.mem_univ _

/-- The single-bag path decomposition has maximum bag size `card V`. -/
@[simp]
theorem maxBagSize_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).maxBagSize = Fintype.card V := by
  simp [maxBagSize, singleBag]

/-- The single-bag path decomposition has width `card V - 1`. -/
@[simp]
theorem width_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).width = Fintype.card V - 1 := by
  simp [width]

/-- Pull back a path decomposition along an injective graph homomorphism `f : H →g G`. -/
noncomputable def comap (f : H →g G) (hf : Function.Injective f) : PathDecomposition H m where
  bag i := (P.bag i).preimage f hf.injOn
  exists_mem_bag v := let ⟨i, hi⟩ := P.exists_mem_bag (f v); ⟨i, by simpa using hi⟩
  exists_adj_mem_bag u v huv :=
    let ⟨i, hu, hv⟩ := P.exists_adj_mem_bag (f.map_rel huv)
    ⟨i, by simpa using hu, by simpa using hv⟩
  mem_bag_of_le hab hbc ha hc :=
    Finset.mem_preimage.2 (P.mem_bag_of_le hab hbc (Finset.mem_preimage.1 ha)
      (Finset.mem_preimage.1 hc))

/-- Bags of `P.comap f hf` are preimages of bags of `P`. -/
@[simp]
theorem comap_bag (f : H →g G) (hf : Function.Injective f) (i : Fin (m + 1)) :
    (P.comap f hf).bag i = (P.bag i).preimage f hf.injOn := by
  rfl

/-- Pulling back along an injective homomorphism does not increase maximum bag size. -/
theorem maxBagSize_comap_le (f : H →g G) (hf : Function.Injective f) :
    (P.comap f hf).maxBagSize ≤ P.maxBagSize :=
  (P.comap f hf).maxBagSize_le_iff.2 fun i => by
    have hcard : ((P.bag i).preimage f hf.injOn).card ≤ (P.bag i).card :=
      Finset.card_le_card_of_injOn f (fun _ hx => Finset.mem_preimage.1 hx) hf.injOn
    exact hcard.trans (P.card_bag_le_maxBagSize i)

/-- Pulling back along an injective homomorphism does not increase width. -/
theorem width_comap_le (f : H →g G) (hf : Function.Injective f) :
    (P.comap f hf).width ≤ P.width :=
  Nat.sub_le_sub_right (P.maxBagSize_comap_le f hf) 1

end PathDecomposition

end Cslib.SimpleGraph
