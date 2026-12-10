/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph

/-! Checked `module` client tests for
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`:
1. Weighted triangle `K₃` (`Fin 3`, distinct weights `10, 20, 30`): nonvacuous instantiations of
   `existsUnique_isMST_of_injOn`, `IsMOE.mem_edgeSet_of_isMST_of_injOn`,
   `isMST_of_forall_isMOE_of_connected_of_injOn`, and agreement with sequential
   `Kruskal.kruskalGraph`.
2. Equal-weight `K₃` witness (`w _ = 1`, dropping `Set.InjOn w G.edgeSet`) exhibiting two distinct
   MSTs `k3TreeA ≠ k3TreeB` and instantiating `IsMST.exists_sup_edge_of_isMOE`
   ([GallagerHumbletSpira1983], §2 Property 1 without distinct weights).
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree

open _root_.SimpleGraph Cslib

def k3Weight : Sym2 (Fin 3) → ℕ := fun e =>
  if e = s(0, 1) then 10
  else if e = s(1, 2) then 20
  else if e = s(0, 2) then 30
  else 100

def k3TreeA : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2)} : Set (Sym2 (Fin 3)))

def k3TreeB : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet ({s(0, 2), s(1, 2)} : Set (Sym2 (Fin 3)))

instance : DecidableRel k3TreeA.Adj := by
  unfold k3TreeA
  infer_instance

instance : DecidableRel k3TreeB.Adj := by
  unfold k3TreeB
  infer_instance

theorem k3_connected : (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · exact huv ▸ ⟨Walk.nil⟩
  · exact ⟨Walk.cons huv Walk.nil⟩

theorem k3_injOn : Set.InjOn k3Weight (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  rw [← mem_edgeFinset] at he₁ he₂
  revert e₁ e₂
  decide

theorem k3_card_edgeSet_eq (H : SimpleGraph (Fin 3)) [DecidableRel H.Adj] :
    Fintype.card H.edgeSet = H.edgeFinset.card := by
  rw [← Fintype.card_coe H.edgeFinset]
  exact Fintype.card_congr
    ⟨fun x => ⟨x.val, Finset.mem_coe.mpr (mem_edgeFinset.mpr x.property)⟩,
     fun x => ⟨x.val, mem_edgeFinset.mp (Finset.mem_coe.mp x.property)⟩,
     fun _ => rfl, fun _ => rfl⟩

theorem k3TreeA_isSpanningTree : IsSpanningTree (⊤ : SimpleGraph (Fin 3)) k3TreeA := by
  refine ⟨le_top, ?_⟩
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    k3_card_edgeSet_eq k3TreeA]
  refine ⟨⟨fun u v => ?_⟩, by decide⟩
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 0 1) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 0 1)
      (Walk.cons (by decide : k3TreeA.Adj 1 2) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 1 0) Walk.nil⟩
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 1 2) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 2 1)
      (Walk.cons (by decide : k3TreeA.Adj 1 0) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : k3TreeA.Adj 2 1) Walk.nil⟩
  · exact ⟨Walk.nil⟩

theorem k3TreeB_isSpanningTree : IsSpanningTree (⊤ : SimpleGraph (Fin 3)) k3TreeB := by
  refine ⟨le_top, ?_⟩
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    k3_card_edgeSet_eq k3TreeB]
  refine ⟨⟨fun u v => ?_⟩, by decide⟩
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 0 2)
      (Walk.cons (by decide : k3TreeB.Adj 2 1) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 0 2) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 1 2)
      (Walk.cons (by decide : k3TreeB.Adj 2 0) Walk.nil)⟩
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 1 2) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 2 0) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : k3TreeB.Adj 2 1) Walk.nil⟩
  · exact ⟨Walk.nil⟩

/-- Nonvacuous instantiation of `existsUnique_isMST_of_injOn`,
`IsMOE.mem_edgeSet_of_isMST_of_injOn`, `isMST_of_forall_isMOE_of_connected_of_injOn`, and agreement
with sequential `Kruskal.kruskalGraph` on `(K₃, k3Weight)`. -/
theorem k3_distinct_weight_unique_mst_and_blue_rule :
    (∃! T, IsMST (⊤ : SimpleGraph (Fin 3)) k3Weight T) ∧
    IsMST (⊤ : SimpleGraph (Fin 3)) k3Weight k3TreeA ∧
    k3TreeA =
      Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (⊤ : SimpleGraph (Fin 3)) k3Weight) ∧
    edgeWeightSum k3TreeA k3Weight = 30 ∧
    s(0, 1) ∈ k3TreeA.edgeSet ∧
    s(0, 2) ∉ k3TreeA.edgeSet := by
  have hMOE0 : IsMOE (⊤ : SimpleGraph (Fin 3)) k3Weight {0} s(0, 1) := by
    refine ⟨⟨by decide, 0, Finset.mem_singleton_self 0, 1, by decide, rfl⟩, ?_⟩
    intro e he
    obtain ⟨_, u, hu, v, hv, rfl⟩ := he
    revert u v
    decide
  have hMOE2 : IsMOE (⊤ : SimpleGraph (Fin 3)) k3Weight {2} s(1, 2) := by
    refine ⟨⟨by decide, 2, Finset.mem_singleton_self 2, 1, by decide, Sym2.eq_swap⟩, ?_⟩
    intro e he
    obtain ⟨_, u, hu, v, hv, rfl⟩ := he
    revert u v
    decide
  have hMST : IsMST (⊤ : SimpleGraph (Fin 3)) k3Weight k3TreeA := by
    refine isMST_of_forall_isMOE_of_connected_of_injOn k3_connected k3_injOn
      k3TreeA_isSpanningTree.2.connected ?_
    intro e he
    have heF : e ∈ k3TreeA.edgeFinset := mem_edgeFinset.mpr he
    have hor : e = s(0, 1) ∨ e = s(1, 2) := by
      revert e heF
      decide
    rcases hor with rfl | rfl
    · exact ⟨{0}, hMOE0⟩
    · exact ⟨{2}, hMOE2⟩
  have hkruskal :
      k3TreeA =
        Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
          (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (⊤ : SimpleGraph (Fin 3)) k3Weight) :=
    (Cslib.Algorithms.Lean.Kruskal.isMST_iff_eq_toSimpleGraph_kruskalGraph_of_injOn
      k3_connected k3Weight k3_injOn).mp hMST
  have hsum : edgeWeightSum k3TreeA k3Weight = 30 := by
    rw [edgeWeightSum_eq_sum_edgeFinset]
    decide
  have hmem01 : s(0, 1) ∈ k3TreeA.edgeSet :=
    hMOE0.mem_edgeSet_of_isMST_of_injOn k3_injOn hMST
  have hnot02 : s(0, 2) ∉ k3TreeA.edgeSet := by
    intro h
    have hF : s(0, 2) ∈ k3TreeA.edgeFinset := mem_edgeFinset.mpr h
    exact absurd hF (by decide)
  exact ⟨existsUnique_isMST_of_injOn k3_connected k3_injOn, hMST, hkruskal, hsum, hmem01, hnot02⟩

/-- Equal-weight `K₃` witness (`w _ = 1`, dropping `Set.InjOn w G.edgeSet`): exhibits two distinct
MSTs `k3TreeA ≠ k3TreeB` and instantiates `IsMST.exists_sup_edge_of_isMOE` (Property 1 without
distinct weights). -/
theorem k3_equal_weight_two_distinct_msts_and_property1 :
    let wUnif : Sym2 (Fin 3) → ℕ := fun _ => 1
    k3TreeA ≠ k3TreeB ∧
    IsMST (⊤ : SimpleGraph (Fin 3)) wUnif k3TreeA ∧
    IsMST (⊤ : SimpleGraph (Fin 3)) wUnif k3TreeB ∧
    ∃ T', IsMST (⊤ : SimpleGraph (Fin 3)) wUnif T' ∧
      (⊥ : SimpleGraph (Fin 3)) ⊔ SimpleGraph.edge 0 2 ≤ T' := by
  intro wUnif
  have hne : k3TreeA ≠ k3TreeB := by
    intro h
    have hadj : k3TreeA.Adj 0 1 := by decide
    have hadjB : k3TreeB.Adj 0 1 := h ▸ hadj
    exact absurd hadjB (by decide)
  have hMin : ∀ T : SimpleGraph (Fin 3), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T →
      edgeWeightSum T wUnif = 2 := by
    intro T hT
    classical
    rw [edgeWeightSum_eq_sum_edgeFinset]
    have hc := hT.2.card_edgeFinset
    simp only [wUnif, Finset.sum_const, smul_eq_mul, mul_one]
    have hfin : Fintype.card (Fin 3) = 3 := rfl
    omega
  have hMSTA : IsMST (⊤ : SimpleGraph (Fin 3)) wUnif k3TreeA :=
    ⟨k3TreeA_isSpanningTree, fun T' hT' => by rw [hMin k3TreeA k3TreeA_isSpanningTree, hMin T' hT']⟩
  have hMSTB : IsMST (⊤ : SimpleGraph (Fin 3)) wUnif k3TreeB :=
    ⟨k3TreeB_isSpanningTree, fun T' hT' => by rw [hMin k3TreeB k3TreeB_isSpanningTree, hMin T' hT']⟩
  have hMOE : IsMOE (⊤ : SimpleGraph (Fin 3)) wUnif {0} s(0, 2) :=
    ⟨⟨by decide, 0, Finset.mem_singleton_self 0, 2, by decide, rfl⟩, fun _ _ => le_rfl⟩
  have hExt := hMSTA.exists_sup_edge_of_isMOE bot_le (fun _ _ h => False.elim h) hMOE
  exact ⟨hne, hMSTA, hMSTB, hExt⟩

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
