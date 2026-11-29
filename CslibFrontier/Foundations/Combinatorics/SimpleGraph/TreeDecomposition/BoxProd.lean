/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

/-!
# Treewidth Upper Bounds for Cartesian Products of Simple Graphs

This module lifts a tree decomposition of a simple graph `G` to a tree decomposition of the
Cartesian product `G □ H` with a finite graph `H`, yielding the standard product treewidth bound
`treewidth (G □ H) ≤ (treewidth G + 1) * |V(H)| - 1` and the specialization `≤ 2 * |V(H)| - 1`
when `G` is a tree.

## Main definitions

* `Cslib.SimpleGraph.treeDecompositionBoxProdRight`: lifts a tree decomposition of `G`
  to `G □ H` by replacing each bag `B` with `B × V(H)`.

## Main results

* `Cslib.SimpleGraph.width_treeDecompositionBoxProdRight_le`: width bound for the lifted
  decomposition.
* `Cslib.SimpleGraph.treewidth_boxProd_le`:
  `(G □ H).treewidth ≤ (G.treewidth + 1) * Fintype.card W - 1`.
* `Cslib.SimpleGraph.treewidth_boxProd_of_isTree_le`:
  when `G` is a tree, `(G □ H).treewidth ≤ 2 * Fintype.card W - 1`.
-/

public section

namespace Cslib.SimpleGraph

open _root_.SimpleGraph

/-- Lift a tree decomposition `D` of `G` to a tree decomposition of the Cartesian product `G □ H`
by replacing each bag `B` with `B × V(H)`. -/
def treeDecompositionBoxProdRight {V W ι : Type*} [Fintype W]
    {G : SimpleGraph V} (H : SimpleGraph W) (D : G.TreeDecomposition ι) :
    (G □ H).TreeDecomposition ι where
  tree := D.tree
  isTree := D.isTree
  bag t := D.bag t ×ˢ Finset.univ
  exists_mem_bag := fun ⟨v, w⟩ => by
    obtain ⟨t, ht⟩ := D.exists_mem_bag v
    exact ⟨t, Finset.mem_product.mpr ⟨ht, Finset.mem_univ w⟩⟩
  exists_adj_mem_bag := fun ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ huv => by
    rcases huv with ⟨hG, _⟩ | ⟨_, hu⟩
    · obtain ⟨t, hu₁, hu₂⟩ := D.exists_adj_mem_bag hG
      exact ⟨t, Finset.mem_product.mpr ⟨hu₁, Finset.mem_univ w₁⟩,
        Finset.mem_product.mpr ⟨hu₂, Finset.mem_univ w₂⟩⟩
    · obtain ⟨t, ht⟩ := D.exists_mem_bag u₁
      exact ⟨t, Finset.mem_product.mpr ⟨ht, Finset.mem_univ w₁⟩,
        Finset.mem_product.mpr ⟨hu ▸ ht, Finset.mem_univ w₂⟩⟩
  preconnected_bag := fun ⟨v, w⟩ => by
    have hset : {t | (v, w) ∈ D.bag t ×ˢ (Finset.univ : Finset W)} = {t | v ∈ D.bag t} := by
      ext t
      simp
    rw [hset]
    exact D.preconnected_bag v

/-- Width bound for `treeDecompositionBoxProdRight`. -/
theorem width_treeDecompositionBoxProdRight_le {V W ι : Type*} [Fintype W] [Fintype ι]
    {G : SimpleGraph V} (H : SimpleGraph W) (D : G.TreeDecomposition ι) :
    (treeDecompositionBoxProdRight H D).width ≤ (D.width + 1) * Fintype.card W - 1 := by
  rw [TreeDecomposition.width_le_iff]
  intro t
  have hcard : ((treeDecompositionBoxProdRight H D).bag t).card =
      (D.bag t).card * Fintype.card W := by
    simp [treeDecompositionBoxProdRight]
  rw [hcard]
  have hle : (D.bag t).card * Fintype.card W ≤ (D.width + 1) * Fintype.card W :=
    Nat.mul_le_mul_right _ (D.card_bag_le t)
  omega

/-- General treewidth upper bound for the Cartesian product `G □ H`:
`(G □ H).treewidth ≤ (G.treewidth + 1) * |V(H)| - 1`. -/
theorem treewidth_boxProd_le {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).treewidth ≤ (G.treewidth + 1) * Fintype.card W - 1 := by
  obtain ⟨n, D, hD⟩ := _root_.SimpleGraph.exists_width_eq_treewidth (G := G)
  have hle := _root_.SimpleGraph.treewidth_le_width (treeDecompositionBoxProdRight H D)
  have hw := width_treeDecompositionBoxProdRight_le H D
  rw [hD] at hw
  exact hle.trans hw

/-- The Cartesian product of any finite tree `G` with a finite graph `H` has treewidth at most
`2 * |V(H)| - 1`. -/
theorem treewidth_boxProd_of_isTree_le {V W : Type*} [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : G.IsTree) (H : SimpleGraph W) :
    (G □ H).treewidth ≤ 2 * Fintype.card W - 1 := by
  have htw : G.treewidth ≤ 1 := hG.treewidth_le_one
  have hprod := treewidth_boxProd_le G H
  have hmul : (G.treewidth + 1) * Fintype.card W ≤ 2 * Fintype.card W :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Cslib.SimpleGraph
