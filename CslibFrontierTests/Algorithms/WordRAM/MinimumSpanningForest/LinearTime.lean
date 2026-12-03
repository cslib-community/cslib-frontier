/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: local-only (tests for linear-time Word-RAM MSF/MST)

import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.LinearTime
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Tests for Linear-Time Word-Sized Natural-Weight Word-RAM MSF/MST

Exercises the word-sized natural-weight Word-RAM endpoints (weighted edge inputs `WeightedEdge n ℕ`
fitting `24`-bit words toward #8624, rather than an opaque-key comparison-only interface) of
`CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.LinearTime`:

1. `linearMSF_wordRAM_spec` on a disconnected multigraph (`n = 4`, `m = 4`) with self-loops,
   parallel heavier edge, and isolated vertex (`O(m + n + 1)`).
2. `linearMSF_connected_multigraph_wordRAM_spec` on a connected multigraph (`n = 3`, `m = 5`) with
   self-loop, parallel heavier edge, and cycle (`O(m + 1)` and `SimpleGraph.IsTree`).
3. `linearMSF_simpleGraph_isMST_spec` on connected `K₃` with tied natural edge weights, certifying
   both `IsMinSpanningForest` and `SimpleGraph.IsMST` in `O(m + 1)` instructions.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.LinearTime

open Cslib.WordRAM Cslib.DataStructure
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Algorithms.WordRAM.MinimumSpanningForest

private theorem fits24_of_le {x : ℕ} (hx : x ≤ 1000000) : Fits 24 x :=
  (by decide : Fits 24 1000000).of_le hx

private theorem fits24_wordBound {n m : ℕ} (hn : n ≤ 5) (hm : m ≤ 10) :
    Fits 24 (optimalMSFWordBound n m) := by
  unfold optimalMSFWordBound
  have hlog : Nat.iterLog 3 n ≤ n := Nat.iterLog_le_self 3 n
  have h1 : m * max 1 (Nat.iterLog 3 n) ≤ 10 * 5 := Nat.mul_le_mul hm (by omega)
  have hmul : 2 * m * max 1 (Nat.iterLog 3 n) ≤ 2 * 10 * 5 := by
    rw [Nat.mul_assoc]; omega
  exact fits24_of_le (by omega)

private def disconnMultiEs : List (WeightedEdge 4 ℕ) :=
  [⟨0, 0, 1⟩, ⟨0, 1, 8⟩, ⟨0, 1, 3⟩, ⟨2, 2, 2⟩]

private def disconnMultiRef : List (WeightedEdge 4 ℕ) :=
  [⟨0, 1, 3⟩]

private theorem disconnMultiRef_isSF : IsSpanningForest disconnMultiEs disconnMultiRef := by
  have hsub : disconnMultiRef.Subperm disconnMultiEs :=
    (List.Sublist.cons _ (.cons _ (.cons_cons _ (.cons _ .slnil)))).subperm
  have hperm :
      disconnMultiEs.Perm (disconnMultiRef ++ [⟨0, 0, 1⟩, ⟨0, 1, 8⟩, ⟨2, 2, 2⟩]) := by
    simpa only [disconnMultiEs, disconnMultiRef, List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := [⟨0, 0, 1⟩, ⟨0, 1, 8⟩])
        (l₂ := disconnMultiRef)).append_right [⟨2, 2, 2⟩]
  have hpart : edgePartition disconnMultiRef = edgePartition disconnMultiEs := by
    rw [Perm.edgePartition_eq hperm]
    dsimp only [edgePartition]
    rw [edgePartitionFrom_append]
    simp only [edgePartitionFrom_cons, edgePartitionFrom_nil]
    rw [DisjointSet.Partition.merge_of_rel (by decide),
      DisjointSet.Partition.merge_of_rel (by decide),
      DisjointSet.Partition.merge_of_rel (by decide)]
  exact ⟨hsub, by rw [isAcyclic_iff]; decide, hpart⟩

private theorem disconnected_multigraph_linear_witness :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge 4 ℕ),
        ExecutesList 24 prog (State.init (encode disconnMultiEs)) (encodeEdges msfEs) steps ∧
        IsMinSpanningForest disconnMultiEs msfEs ∧
        msfEs.length = 1 ∧
        totalWeight msfEs = 3 ∧
        steps ≤ C * (4 + 4 + 1) := by
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := linearMSF_wordRAM_spec
  have hw_fit : ∀ e ∈ disconnMultiEs, Fits 24 e.weight := fun e he => by
    simp only [disconnMultiEs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact fits24_of_le (by decide)
  have hfit : Fits 24 (optimalMSFWordBound 4 disconnMultiEs.length) :=
    fits24_wordBound (by omega) (by simp [disconnMultiEs])
  obtain ⟨steps, msfEs, hex, hmsf, hsteps⟩ := hspec 4 disconnMultiEs 24 hw_fit hfit
  have hlen1 : msfEs.length = 1 := hmsf.1.length_eq disconnMultiRef_isSF
  have htot_le : totalWeight msfEs ≤ 3 :=
    hmsf.2 disconnMultiRef disconnMultiRef_isSF
  have htot_ge : 3 ≤ totalWeight msfEs := by
    cases msfEs with
    | nil => simp at hlen1
    | cons a t =>
      cases t with
      | cons _ _ => simp at hlen1
      | nil =>
        have hm := hmsf.1.1.subset List.mem_cons_self
        have ha := (isAcyclic_iff_toSimpleGraph [a]).mp hmsf.1.2.1 |>.2.2 a List.mem_cons_self
        simp only [disconnMultiEs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd rfl ha
        · simp [totalWeight]
        · simp [totalWeight]
        · exact absurd rfl ha
  refine ⟨r, C, prog, hnw, hrf, steps, msfEs, hex, hmsf, hlen1, by omega, ?_⟩
  simpa [disconnMultiEs] using hsteps

private def connMultiEs : List (WeightedEdge 3 ℕ) :=
  [⟨0, 0, 1⟩, ⟨0, 1, 9⟩, ⟨0, 1, 2⟩, ⟨1, 2, 4⟩, ⟨0, 2, 6⟩]

private def connMultiRef : List (WeightedEdge 3 ℕ) :=
  [⟨0, 1, 2⟩, ⟨1, 2, 4⟩]

private theorem connMultiRef_isSF : IsSpanningForest connMultiEs connMultiRef := by
  have hsub : connMultiRef.Subperm connMultiEs :=
    (List.Sublist.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil))))).subperm
  have hperm :
      connMultiEs.Perm (connMultiRef ++ [⟨0, 0, 1⟩, ⟨0, 1, 9⟩, ⟨0, 2, 6⟩]) := by
    simpa only [connMultiEs, connMultiRef, List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := [⟨0, 0, 1⟩, ⟨0, 1, 9⟩])
        (l₂ := connMultiRef)).append_right [⟨0, 2, 6⟩]
  have hpart : edgePartition connMultiRef = edgePartition connMultiEs := by
    rw [Perm.edgePartition_eq hperm]
    dsimp only [edgePartition]
    rw [edgePartitionFrom_append]
    simp only [edgePartitionFrom_cons, edgePartitionFrom_nil]
    rw [DisjointSet.Partition.merge_of_rel (by decide),
      DisjointSet.Partition.merge_of_rel (by decide),
      DisjointSet.Partition.merge_of_rel (by decide)]
  exact ⟨hsub, by rw [isAcyclic_iff]; decide, hpart⟩

private theorem connected_multigraph_linear_witness :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge 3 ℕ),
        ExecutesList 24 prog (State.init (encode connMultiEs)) (encodeEdges msfEs) steps ∧
        IsMinSpanningForest connMultiEs msfEs ∧
        (toSimpleGraph msfEs).IsTree ∧
        msfEs.length = 2 ∧
        totalWeight msfEs ≤ 6 ∧
        steps ≤ C * (5 + 1) := by
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := linearMSF_connected_multigraph_wordRAM_spec
  have hconn : (toSimpleGraph connMultiEs).Connected :=
    (numComponents_edgePartition_eq_one_iff_connected connMultiEs).mp (by decide)
  have hw_fit : ∀ e ∈ connMultiEs, Fits 24 e.weight := fun e he => by
    simp only [connMultiEs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact fits24_of_le (by decide)
  have hfit : Fits 24 (optimalMSFWordBound 3 connMultiEs.length) :=
    fits24_wordBound (by omega) (by simp [connMultiEs])
  obtain ⟨steps, msfEs, hex, hmsf, htree, hsteps⟩ := hspec 3 connMultiEs 24 hconn hw_fit hfit
  have hlen2 : msfEs.length = 2 := hmsf.1.length_eq connMultiRef_isSF
  have htot_le : totalWeight msfEs ≤ 6 := hmsf.2 connMultiRef connMultiRef_isSF
  refine ⟨r, C, prog, hnw, hrf, steps, msfEs, hex, hmsf, htree, hlen2, htot_le, ?_⟩
  simpa [connMultiEs] using hsteps

private def k3Wt (z : Sym2 (Fin 3)) : ℕ :=
  if z = s(0, 1) then 1 else 2

private theorem k3_connected : (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  all_goals exact SimpleGraph.Adj.reachable (by decide)

private theorem k3Wt_fit :
    ∀ e ∈ graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt, Fits 24 e.weight := fun e he => by
  rw [((mem_graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt e).mp he).2.2]
  exact fits24_of_le (by dsimp only [k3Wt]; split_ifs <;> decide)

private def k3Ref : List (WeightedEdge 3 ℕ) :=
  [⟨0, 1, 1⟩, ⟨0, 2, 2⟩]

private theorem k3Ref_isSF :
    IsSpanningForest (graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt) k3Ref := by
  have hsub : k3Ref.Subperm (graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt) := by
    refine List.subperm_of_subset (by decide) fun e he => ?_
    simp only [k3Ref, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [mem_graphEdges] <;> decide
  have hconn_part :
      (edgePartition (graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt)).numComponents = 1 :=
    (numComponents_edgePartition_eq_one_iff_connected _).mpr
      (by rw [toSimpleGraph_graphEdges]; exact k3_connected)
  exact (isSpanningTree_iff_isSpanningForest_of_connected hconn_part).mp
    ⟨hsub, by rw [isAcyclic_iff]; decide, by decide⟩

private theorem k3_simpleGraph_linear_isMST_witness :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge 3 ℕ),
        ExecutesList 24 prog (State.init (encode (graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt)))
          (encodeEdges msfEs) steps ∧
        IsMinSpanningForest (graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt) msfEs ∧
        (⊤ : SimpleGraph (Fin 3)).IsMST k3Wt (toSimpleGraph msfEs) ∧
        msfEs.length = 2 ∧
        totalWeight msfEs = 3 ∧
        steps ≤ C * (3 + 1) := by
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := linearMSF_simpleGraph_isMST_spec
  have hfit : Fits 24 (optimalMSFWordBound 3 (⊤ : SimpleGraph (Fin 3)).edgeFinset.card) := by
    rw [show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide]
    exact fits24_wordBound (by omega) (by decide)
  obtain ⟨steps, msfEs, hex, hmsf, hmst, hsteps⟩ :=
    hspec 3 (⊤ : SimpleGraph (Fin 3)) k3Wt 24 k3_connected k3Wt_fit hfit
  have hlen2 : msfEs.length = 2 := hmsf.1.length_eq k3Ref_isSF
  have htot_le : totalWeight msfEs ≤ 3 := hmsf.2 k3Ref k3Ref_isSF
  have hwt1 : ∀ e ∈ msfEs, e.weight = 1 ∨ e.weight = 2 := fun e he => by
    rw [((mem_graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt e).mp (hmsf.1.1.subset he)).2.2]
    dsimp only [k3Wt]; split_ifs <;> simp
  have huniq : ∀ e₁ ∈ msfEs, ∀ e₂ ∈ msfEs, e₁.weight = 1 → e₂.weight = 1 → e₁.sym2 = e₂.sym2 := by
    intro e₁ he₁ e₂ he₂ hw₁ hw₂
    have hm1 := (mem_graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt e₁).mp (hmsf.1.1.subset he₁)
    have hm2 := (mem_graphEdges (⊤ : SimpleGraph (Fin 3)) k3Wt e₂).mp (hmsf.1.1.subset he₂)
    rcases e₁ with ⟨u₁, v₁, w₁⟩
    rcases e₂ with ⟨u₂, v₂, w₂⟩
    dsimp only at hm1 hm2 hw₁ hw₂
    rw [hm1.2.2] at hw₁; rw [hm2.2.2] at hw₂
    have h1 : k3Wt (s(u₁, v₁)) = 1 := hw₁
    have h2 : k3Wt (s(u₂, v₂)) = 1 := hw₂
    have hs1 : s(u₁, v₁) = s(0, 1) := by
      dsimp only [k3Wt] at h1; split_ifs at h1 <;> first | assumption | omega
    have hs2 : s(u₂, v₂) = s(0, 1) := by
      dsimp only [k3Wt] at h2; split_ifs at h2 <;> first | assumption | omega
    change s(u₁, v₁) = s(u₂, v₂); rw [hs1, hs2]
  have htot_ge : 3 ≤ totalWeight msfEs := by
    cases msfEs with
    | nil => simp at hlen2
    | cons a t =>
      cases t with
      | nil => simp at hlen2
      | cons b t' =>
        cases t' with
        | cons _ _ => simp at hlen2
        | nil =>
          have hnd := (isAcyclic_iff_toSimpleGraph [a, b]).mp hmsf.1.2.1 |>.2.1
          have hab_sym : a.sym2 ≠ b.sym2 := by simpa using hnd
          rcases hwt1 a (by simp) with ha | ha <;> rcases hwt1 b (by simp) with hb | hb
          · exact absurd (huniq a (by simp) b (by simp) ha hb) hab_sym
          · simp [totalWeight, ha, hb]
          · simp [totalWeight, ha, hb]
          · simp [totalWeight, ha, hb]
  refine ⟨r, C, prog, hnw, hrf, steps, msfEs, hex, hmsf, hmst, hlen2, by omega, ?_⟩
  rwa [show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide] at hsteps

end CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.LinearTime
