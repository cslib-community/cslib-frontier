/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.PropertyTesting.DenseGraph.TriangleFree
import CslibFrontier.Computability.PropertyTesting.DenseGraph.Bipartite
import CslibFrontier.Computability.PropertyTesting.DenseGraph.Canonical

/-! Concrete edit-distance and negative-boundary witnesses for dense-graph testing:
triangle-freeness, bipartiteness, and canonical testers (including failure without invariance). -/

namespace CslibFrontierTests.DenseGraphTesting

open Cslib.DenseGraphTesting SimpleGraph Finset

-- Edit distance concrete checks.
example : editDist (⊤ : SimpleGraph (Fin 3)) ⊥ = 3 := by
  rw [editDist_eq_card]
  decide

example : editDist (⊥ : SimpleGraph (Fin 2)) ⊤ ≠ 0 := by
  rw [Ne, editDist_eq_zero]
  intro h
  exact (SimpleGraph.bot_adj 0 1).1 (h ▸ (SimpleGraph.top_adj 0 1).2 (by decide))

private theorem top_not_cliqueFree : ¬ (⊤ : SimpleGraph (Fin 3)).CliqueFree 3 := fun h =>
  h univ ⟨fun _ _ _ _ huv => huv, by simp⟩

private theorem card_cliqueFinset_top : #((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) = 1 := by
  decide

private theorem isFar_top_cliqueFree :
    IsFar (⊤ : SimpleGraph (Fin 3)) (fun H => H.CliqueFree 3) (1 / 10) := by
  refine isFar_of_deleteFar (r := 1) (fun H H' hle hH' => hH'.anti hle) (fun s _ hs => ?_)
    (by norm_num)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [coe_empty, deleteEdges_empty] at hs
    exact absurd hs top_not_cliqueFree
  · exact_mod_cast hne.card_pos

-- One trial is too few for triangle-freeness (`7 / 9 > 1 / 3`).
example : ¬ IsOneSidedTester (triangleTester 3 1) (fun G => G.CliqueFree 3) (1 / 10) 3 :=
  fun h => by
    have h₁ := h.reject ⊤ isFar_top_cliqueFree
    rw [acceptProb_triangleTester (by decide), card_cliqueFinset_top] at h₁
    norm_num at h₁

-- With no samples, the bipartiteness tester accepts every graph and fails soundness on `K₃`.
private theorem isFar_top_bipartite :
    IsFar (⊤ : SimpleGraph (Fin 3)) (fun H => H.IsBipartite) (1 / 10) := by
  refine isFar_iff.mpr fun H ⟨C⟩ => ?_
  obtain ⟨a, b, hab, hC⟩ := Fintype.exists_ne_map_eq_of_card_lt C (by simp)
  have hnadj : ¬ H.Adj a b := fun h => C.valid h hC
  classical
  have hmem : s(a, b) ∈ symmDiff (⊤ : SimpleGraph (Fin 3)).edgeFinset H.edgeFinset := by
    rw [Finset.mem_symmDiff]
    exact Or.inl ⟨by simpa using hab, by simpa using hnadj⟩
  have h1 : (1 : ℝ) ≤ #(symmDiff (⊤ : SimpleGraph (Fin 3)).edgeFinset H.edgeFinset) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  rw [editDist_eq_card, Fintype.card_fin]
  push_cast
  linarith

private theorem acceptProb_bipartiteTester_zero_zero (G : SimpleGraph (Fin 3)) :
    acceptProb (bipartiteTester 3 0 0) G = 1 := by
  classical
  rw [bipartiteTester_succ 2, acceptProb_bipartiteRun]
  have hacc : ∀ u x y : Fin 0 → Fin 3, bipAccept (fun k i => decide (G.Adj (x k) (u i)))
      (fun k i => decide (G.Adj (y k) (u i))) (fun k => decide (G.Adj (x k) (y k))) = true :=
    fun u x y => (bipAccept_eq_true_iff _ _ _).mpr
      ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  simp [hacc]

example : ¬ IsOneSidedTester (bipartiteTester 3 0 0) (fun G => G.IsBipartite) (1 / 10) 0 :=
  fun h => by
    have h₁ := h.reject ⊤ isFar_top_bipartite
    rw [acceptProb_bipartiteTester_zero_zero] at h₁
    norm_num at h₁

-- Canonical tester boundaries: rejecting everything breaks completeness; two sample vertices are
-- too few for triangle-freeness; and a non-invariant labelled property breaks canonical testing.
example :
    ¬ ∀ G : SimpleGraph (Fin 3), G.CliqueFree 3 →
      acceptProb (canonicalTester 3 3 le_rfl fun _ => False) G = 1 := by
  rw [acceptProb_canonicalTester_eq_one_iff]
  intro h
  exact h ⊥ ⟨⊥, cliqueFree_bot (by norm_num), ⟨⟨Fin.castLEEmb le_rfl, by simp⟩⟩⟩

open Classical in
example :
    ¬ IsOneSidedTester
      (canonicalTester 3 2 (by norm_num)
        (InducedOf fun G : SimpleGraph (Fin 3) => G.CliqueFree 3))
      (fun G => G.CliqueFree 3) (1 / 10) 1 := by
  intro hT
  have h₁ := hT.reject ⊤ isFar_top_cliqueFree
  have h₂ : acceptProb (canonicalTester 3 2 (by norm_num)
      (InducedOf fun G : SimpleGraph (Fin 3) => G.CliqueFree 3)) ⊤ = 1 := by
    rw [acceptProb_canonicalTester, ENNReal.toReal_eq_one_iff,
      PMF.toOuterMeasure_apply_eq_one_iff]
    intro σ _
    simp only [Set.mem_ofPred_eq]
    have hK : ((⊤ : SimpleGraph (Fin 3)).comap
        fun i : Fin 2 => σ (Fin.castLE (by norm_num) i)) = ⊤ := by
      ext i j
      simp only [comap_adj, top_adj, ne_eq]
      exact (σ.injective.comp (Fin.castLE_injective _)).ne_iff
    rw [hK]
    refine ⟨(⊤ : SimpleGraph (Fin 2)).map (Fin.castLEEmb (by norm_num)), ?_,
      ⟨Embedding.map _ _⟩⟩
    exact cliqueFree_map_iff.mpr (cliqueFree_of_card_lt (by simp))
  rw [h₂] at h₁
  norm_num at h₁

example : ¬ IsInvariant (fun G : SimpleGraph (Fin 3) => G.Adj 0 1) := by
  intro h
  have := h (Equiv.swap 1 2) (edge 0 1) (by simp [edge_adj])
  simp [edge_adj, Equiv.swap_apply_of_ne_of_ne] at this

open Classical in
example :
    ¬ IsOneSidedTester
      (canonicalTester 3 (min (2 * 1) 3) (min_le_right _ _)
        (InducedOf fun G : SimpleGraph (Fin 3) => G.Adj 0 1))
      (fun G => G.Adj 0 1) (1 / 10) ((2 * 1).choose 2) := by
  intro hT
  have hfar : IsFar (⊥ : SimpleGraph (Fin 3)) (fun G => G.Adj 0 1) (1 / 10) := by
    rw [isFar_iff]
    intro H hH
    rw [editDist_eq_card, Fintype.card_fin]
    refine lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨s(0, 1), ?_⟩))
    simp [Finset.mem_symmDiff, hH]
  have h₁ := hT.reject ⊥ hfar
  have h₂ : acceptProb (canonicalTester 3 (min (2 * 1) 3) (min_le_right _ _)
      (InducedOf fun G : SimpleGraph (Fin 3) => G.Adj 0 1)) ⊥ = 1 := by
    rw [acceptProb_canonicalTester, ENNReal.toReal_eq_one_iff,
      PMF.toOuterMeasure_apply_eq_one_iff]
    intro σ _
    simp only [Set.mem_ofPred_eq, comap_bot]
    refine ⟨edge 0 1, by simp [edge_adj], ⟨⟨(Fin.castLEEmb (by norm_num)).trans
      (Fin.succEmb 2), ?_⟩⟩⟩
    intro a b
    simp only [Function.Embedding.trans_apply, Fin.castLEEmb_apply, Fin.coe_succEmb,
      edge_adj, bot_adj, Fin.succ_ne_zero, false_and, and_false, or_self]
  rw [h₂] at h₁
  norm_num at h₁

end CslibFrontierTests.DenseGraphTesting
