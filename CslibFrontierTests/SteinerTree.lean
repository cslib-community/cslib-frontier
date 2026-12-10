/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
import CslibFrontier.Algorithms.Lean.SteinerTree.Hardness
import CslibFrontier.Algorithms.Lean.SteinerTree.KMB
import CslibFrontier.Algorithms.Lean.SteinerTree.Zelikovsky
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.FinCases

/-!
# Worked examples for Steiner tree: MST heuristic, KMB, Zelikovsky 11/6, and Vertex Cover hardness

Kernel-checked (zero `native_decide`) witnesses and counterexamples:
1. Tight star metric (`|R| · MST = 2 (|R| - 1) · OPT`) and Zelikovsky beating MST (`3 < 4`).
2. Counterexamples showing necessity of the triangle inequality (`δFar`) and distinct terminals
   (`δFive`), plus empty/singleton terminal edge cases.
3. Graph KMB on `K_{1,3}` and heavy-edge triangle detour; non-terminal leaf pruning (`4 → 2`) and
   tight `2 (1 - 1/ℓ)` leaf bound on a 3-terminal path.
4. Vertex Cover → Unit-Weight Steiner Tree reduction on `K₃` (`OPT = 5`, YES `k = 2`, NO `k = 1`),
   plus disconnected-graph `ℕ∞` boundary witnesses (`metricCompletion` and `graphSteinerOpt`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SteinerTree

open Cslib.Algorithms.Lean.SteinerTree Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Euler
  Cslib.Algorithms.Lean.TSP Cslib.DataStructure.DisjointSet SimpleGraph

/-! ### 1. Star metric: tight MST bound and Zelikovsky beating MST -/

private def δStar (i j : Fin 4) : ℕ := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2
private theorem δStar_symm : ∀ x y, δStar x y = δStar y x := by decide
private theorem δStar_tri : ∀ x y z, δStar x z ≤ δStar x y + δStar y z := by decide

private theorem sortedTerminalEdges_star :
    sortedTerminalEdges δStar [1, 2, 3] =
      [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩,
        ⟨2, 1, 2⟩] := by
  rw [sortedTerminalEdges, show completeEdges (terminalCost δStar [1, 2, 3]) =
      [⟨0, 0, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩,
        ⟨2, 2, 0⟩] by decide +kernel]
  simp [sortEdges_cons_cons]

private theorem steinerMST_star : steinerMST δStar [1, 2, 3] = [(1, 2), (1, 3)] := by
  rw [steinerMST, kruskalEdges, ← sortedTerminalEdges, sortedTerminalEdges_star]
  decide +kernel

private theorem edgeCost_steinerMST_star : edgeCost δStar (steinerMST δStar [1, 2, 3]) = 4 := by
  rw [steinerMST_star]; decide

private theorem connects_star : Connects [(0, 1), (0, 2), (0, 3)] ([1, 2, 3] : List (Fin 4)) :=
  connects_of_forall_eqvGen (c := 0) fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact .symm _ _ (.rel _ _ (by decide))

private theorem steinerOpt_star : steinerOpt δStar [1, 2, 3] = 3 := by
  refine le_antisymm ((steinerOpt_le connects_star).trans_eq (by decide)) ?_
  have := length_mul_edgeCost_steinerMST_le_steinerOpt δStar_symm δStar_tri
    (R := [1, 2, 3]) (by decide)
  rw [edgeCost_steinerMST_star] at this
  change 3 * 4 ≤ 2 * (3 - 1) * _ at this
  omega

example : [1, 2, 3].length * edgeCost δStar (steinerMST δStar [1, 2, 3]) =
    2 * ([1, 2, 3].length - 1) * steinerOpt δStar [1, 2, 3] := by
  rw [edgeCost_steinerMST_star, steinerOpt_star]; rfl

private theorem zelikovskySteiner_star :
    zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3] = [(0, 1), (0, 2), (0, 3)] := by
  have hwin : ∀ (p : Partition 3) (s : ThreeStarIdx 3 (Fin 4)),
      win δStar [1, 2, 3] p s =
        (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩,
            ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
          totalWeight (kruskalScan (ThreeStarIdx.contract p s)
            [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
              ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - s.cost δStar [1, 2, 3] := by
    intro p s; simp only [win, save, mstCost, sortedTerminalEdges_star]
  have hpick : ∀ p : Partition 3,
      pickBestThreeStar δStar [1, 2, 3] p =
        fun best s =>
          let w := (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩,
              ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
            totalWeight (kruskalScan (ThreeStarIdx.contract p s)
              [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
                ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - s.cost δStar [1, 2, 3]
          if 0 < w then
            match best with
            | none => some s
            | some b =>
              let wb := (totalWeight (kruskalScan p [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩,
                  ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩]) -
                totalWeight (kruskalScan (ThreeStarIdx.contract p b)
                  [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨1, 0, 2⟩, ⟨1, 2, 2⟩,
                    ⟨2, 0, 2⟩, ⟨2, 1, 2⟩])) - b.cost δStar [1, 2, 3]
              if wb < w then some s else some b
          else best := by
    intro p; funext best s; cases best <;> simp only [pickBestThreeStar, hwin]
  let s0 : ThreeStarIdx ([1, 2, 3] : List (Fin 4)).length (Fin 4) := ⟨0, 1, 2, 0⟩
  have hstep1 : bestThreeStar δStar [0, 1, 2, 3] [1, 2, 3]
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) = some s0 := by
    rw [bestThreeStar, hpick]; rfl
  have hstep2 : bestThreeStar δStar [0, 1, 2, 3] [1, 2, 3]
      (ThreeStarIdx.contract (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) s0) = none := by
    rw [bestThreeStar, hpick]; rfl
  have hloop : zelikovskyLoop δStar [0, 1, 2, 3] [1, 2, 3] ([1, 2, 3] : List (Fin 4)).length
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) [] =
      (ThreeStarIdx.contract (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) s0, [s0]) := by
    change zelikovskyLoop δStar [0, 1, 2, 3] [1, 2, 3] 3
      (Partition.discrete ([1, 2, 3] : List (Fin 4)).length) [] = _
    rw [zelikovskyLoop.eq_def]; dsimp only; rw [hstep1]; dsimp only
    rw [zelikovskyLoop.eq_def]; dsimp only; rw [hstep2]
  rw [zelikovskySteiner, hloop, sortedTerminalEdges_star]; rfl

example : edgeCost δStar (zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3]) = 3 ∧
    edgeCost δStar (zelikovskySteiner δStar [0, 1, 2, 3] [1, 2, 3]) <
      edgeCost δStar (steinerMST δStar [1, 2, 3]) := by
  rw [zelikovskySteiner_star, edgeCost_steinerMST_star]; decide

example : zelikovskySteiner δStar [0, 1, 2, 3] [] = [] := by
  have h0 : sortedTerminalEdges δStar [] = [] := by
    rw [sortedTerminalEdges, show completeEdges (terminalCost δStar []) = [] by decide +kernel]
    simp [sortEdges]
  simp [zelikovskySteiner, zelikovskyLoop, h0]

/-! ### 2. Counterexamples: triangle inequality, repeated terminals, empty/singleton edge cases -/

private def δFar (i j : Fin 4) : ℕ := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 10

example : (¬ ∀ x y z, δFar x z ≤ δFar x y + δFar y z) ∧
    ¬ edgeCost δFar (steinerMST δFar [1, 2, 3]) ≤ 2 * steinerOpt δFar [1, 2, 3] := by
  refine ⟨by decide, ?_⟩
  have hmst : steinerMST δFar [1, 2, 3] = [(1, 2), (1, 3)] := by
    have hs : sortEdges (completeEdges (terminalCost δFar [1, 2, 3])) =
        [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 10⟩, ⟨0, 2, 10⟩, ⟨1, 0, 10⟩, ⟨1, 2, 10⟩,
          ⟨2, 0, 10⟩, ⟨2, 1, 10⟩] := by
      rw [show completeEdges (terminalCost δFar [1, 2, 3]) =
          [⟨0, 0, 0⟩, ⟨0, 1, 10⟩, ⟨0, 2, 10⟩, ⟨1, 0, 10⟩, ⟨1, 1, 0⟩, ⟨1, 2, 10⟩, ⟨2, 0, 10⟩,
            ⟨2, 1, 10⟩, ⟨2, 2, 0⟩] by decide +kernel]
      simp [sortEdges_cons_cons]
    rw [steinerMST, kruskalEdges, hs]; decide +kernel
  have h := steinerOpt_le (δ := δFar) connects_star
  rw [hmst]; change ¬ 20 ≤ _; change _ ≤ 3 at h; omega

private def δFive (_ _ : Fin 4) : ℕ := 5

example : ¬ edgeCost δFive (steinerMST δFive [1, 1]) ≤ 2 * steinerOpt δFive [1, 1] := by
  have h : steinerOpt δFive [1, 1] = 0 := Nat.le_zero.1 (steinerOpt_le (T := []) fun a ha b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb
    subst ha hb; exact .refl _)
  have hs : sortEdges (completeEdges (terminalCost δFive [1, 1])) =
      [⟨0, 0, 5⟩, ⟨0, 1, 5⟩, ⟨1, 0, 5⟩, ⟨1, 1, 5⟩] := by
    rw [show completeEdges (terminalCost δFive [1, 1]) =
        [⟨0, 0, 5⟩, ⟨0, 1, 5⟩, ⟨1, 0, 5⟩, ⟨1, 1, 5⟩] by decide +kernel]
    simp [sortEdges_cons_cons]
  rw [h, steinerMST, kruskalEdges, hs]; decide +kernel

example (δ : Fin 4 → Fin 4 → ℕ) (a : Fin 4) : steinerMST δ [] = [] ∧ steinerMST δ [a] = [] := by
  refine ⟨by simp [steinerMST, kruskalEdges, completeEdges], ?_⟩
  have h := (kruskalEdges_isAcyclic (completeEdges (terminalCost δ [a]))).length_le_pred
    Nat.zero_lt_one
  rw [steinerMST, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (Nat.le_of_succ_le_succ h))]
  rfl

/-! ### 3. Graph KMB, non-terminal leaf pruning, and `2 (1 - 1/ℓ)` tightness -/

private def starEdges : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
private def starGraph : SimpleGraph (Fin 4) := fromEdgeSet (↑starEdges : Set (Sym2 (Fin 4)))
private def unitWeight (_ : Sym2 (Fin 4)) : ℕ := 1

private theorem edgeSet_starGraph : starGraph.edgeSet = (↑starEdges : Set (Sym2 (Fin 4))) := by
  rw [starGraph, edgeSet_fromEdgeSet]; ext e
  exact ⟨fun h => h.1, fun h => ⟨h, by revert e; decide⟩⟩

private theorem eq_zero_of_mem_starEdges {i x : Fin 4} (hi : i ∈ [1, 2, 3])
    (h : s(i, x) ∈ starEdges) : x = 0 := by
  revert i x hi h
  decide

private theorem starEdges_subset {F : Finset (Sym2 (Fin 4))}
    (hF : IsSteinerSubgraph starGraph [1, 2, 3] F) : starEdges ⊆ F := by
  have hmem : ∀ {i j : Fin 4}, i ∈ [1, 2, 3] → j ∈ [1, 2, 3] → i ≠ j → s(0, i) ∈ F := by
    intro i j hi hj hij
    obtain ⟨p⟩ := hF.2 i hi j hj
    have hadj := p.adj_snd (Walk.not_nil_of_ne hij)
    rw [fromEdgeSet_adj] at hadj
    have hG : s(i, p.snd) ∈ starEdges := by
      rw [← Finset.mem_coe, ← edgeSet_starGraph]; exact hF.1 hadj.1
    rw [Sym2.eq_swap, ← eq_zero_of_mem_starEdges hi hG]; exact hadj.1
  intro e he
  simp only [starEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hmem (j := 2) (by decide) (by decide) (by decide)
  · exact hmem (j := 1) (by decide) (by decide) (by decide)
  · exact hmem (j := 1) (by decide) (by decide) (by decide)

example (P : ∀ u v : Fin 4, starGraph.Walk u v) :
    kmbEdges unitWeight P [1, 2, 3] = starEdges := by
  have hF := isSteinerSubgraph_kmbEdges (w := unitWeight) P [1, 2, 3]
  refine Finset.Subset.antisymm (fun e he => ?_) (starEdges_subset hF)
  rw [← Finset.mem_coe, ← edgeSet_starGraph]; exact hF.1 he

private def triWeight (e : Sym2 (Fin 3)) : ℕ := if e = s(0, 1) then 10 else 1

example (P : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Walk u v)
    (hP : IsShortestWalkOracle triWeight ⊤ P) : s(0, 1) ∉ kmbEdges triWeight P [0, 1] := by
  have hsub : IsSteinerSubgraph (⊤ : SimpleGraph (Fin 3)) [0, 1] {s(0, 2), s(2, 1)} := by
    have hadj : ∀ x y : Fin 3, s(x, y) ∈ ({s(0, 2), s(2, 1)} : Finset (Sym2 (Fin 3))) → x ≠ y →
        (fromEdgeSet (↑({s(0, 2), s(2, 1)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Adj
          x y := fun x y h hne => (fromEdgeSet_adj _).2 ⟨h, hne⟩
    refine ⟨fun e he => by simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he; rcases he with rfl | rfl <;> simp, fun a ha b hb => ?_⟩
    have h02 := (hadj 0 2 (by decide) (by decide)).reachable
    have h21 := (hadj 2 1 (by decide) (by decide)).reachable
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .refl _
    · exact h02.trans h21
    · exact (h02.trans h21).symm
    · exact .refl _
  intro h
  have hle := sum_kmbEdges_le_two_mul hP [0, 1] hsub
  have : triWeight s(0, 1) ≤ (kmbEdges triWeight P [0, 1]).sum triWeight :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h
  have h10 : triWeight s(0, 1) = 10 := by decide
  have h2 : ({s(0, 2), s(2, 1)} : Finset (Sym2 (Fin 3))).sum triWeight = 2 := by decide
  omega

-- Non-terminal leaf pruning (`4 → 2`) and tight `2 (1 - 1/ℓ)` bound on 3-terminal path.
private def δUnit5 (i j : Fin 5) : ℕ := if i = j then 0 else 1
private def danglingTree : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (1, 3), (3, 4)]
private def δPath3 (i j : Fin 3) : ℕ := if i.val ≤ j.val then j.val - i.val else i.val - j.val
private def pathTree3 : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

example :
    pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree = [(0, 1), (1, 2)] ∧
    edgeCost δUnit5 (pruneNonTerminalLeaves ([0, 2] : List (Fin 5)) danglingTree) <
      edgeCost δUnit5 danglingTree ∧
    leafCount pathTree3 = 2 := by
  decide

example : leafCount pathTree3 * edgeCost δPath3 (steinerMST δPath3 [0, 1, 2]) =
    2 * (leafCount pathTree3 - 1) * edgeCost δPath3 pathTree3 := by
  have hs : sortEdges (completeEdges (terminalCost δPath3 [0, 1, 2])) =
      [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨0, 2, 2⟩,
        ⟨2, 0, 2⟩] := by
    rw [show completeEdges (terminalCost δPath3 [0, 1, 2]) =
        [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩,
          ⟨2, 2, 0⟩] by decide +kernel]
    simp [sortEdges_cons_cons]
  have hm : steinerMST δPath3 [0, 1, 2] = [(0, 1), (1, 2)] := by
    rw [steinerMST, kruskalEdges, hs]; decide +kernel
  rw [hm]; decide

/-! ### 4. Vertex Cover → Unit-Weight Steiner Tree reduction on `K₃` -/

example {R : List (VCVertex (⊤ : SimpleGraph (Fin 3)))}
    (hR : IsVCTerminalList (⊤ : SimpleGraph (Fin 3)) R) :
    graphSteinerOpt (fun _ => 1) (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R = 5 := by
  have hcardK3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hyes : ∃ E : Finset (Sym2 (VCVertex (⊤ : SimpleGraph (Fin 3)))),
      IsSteinerSubgraph (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R E ∧ E.card ≤ 5 := by
    rw [show (5 : ℕ) = (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 2 by rw [hcardK3]]
    exact (exists_isVertexCover_iff_exists_isSteinerSubgraph hR 2).mp
      ⟨{0, 1}, fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all, by decide⟩
  have hno : ¬ ∃ E : Finset (Sym2 (VCVertex (⊤ : SimpleGraph (Fin 3)))),
      IsSteinerSubgraph (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R E ∧ E.card ≤ 4 := by
    rw [show (4 : ℕ) = (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 1 by rw [hcardK3],
      ← exists_isVertexCover_iff_exists_isSteinerSubgraph hR 1]
    rintro ⟨S, hS, hcard⟩
    have h01 : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S := hS (by decide)
    have h02 : (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := hS (by decide)
    have h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := hS (by decide)
    have hle : ∀ a b : Fin 3, a ≠ b → a ∈ S → b ∈ S → False := fun a b hab ha hb => by
      have h2 : ({a, b} : Finset (Fin 3)).card ≤ S.card :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
      rw [Finset.card_pair hab] at h2; omega
    rcases h01 with h0 | h1
    · rcases h12 with h1 | h2
      · exact hle 0 1 (by decide) h0 h1
      · exact hle 0 2 (by decide) h0 h2
    · rcases h02 with h0 | h2
      · exact hle 0 1 (by decide) h0 h1
      · exact hle 1 2 (by decide) h1 h2
  have hle5 : graphSteinerOpt (fun _ => 1) (vcReductionGraph (⊤ : SimpleGraph (Fin 3))) R ≤ 5 := by
    obtain ⟨E, hE, hcard⟩ := hyes
    have h1 := graphSteinerOpt_le (w := fun _ => 1) hE
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.trans (by exact_mod_cast hcard)
  obtain ⟨E, hE, hsum⟩ :=
    exists_isSteinerSubgraph_sum_eq_graphSteinerOpt (w := fun _ => 1)
      (let ⟨E₀, hE₀, _⟩ := hyes; ⟨E₀, hE₀⟩)
  have hge5 : 5 ≤ E.sum (fun _ => 1) := by
    by_contra hlt
    have hcard : E.card ≤ 4 := by
      have : E.card = ∑ _e ∈ E, 1 := by simp
      omega
    exact hno ⟨E, hE, hcard⟩
  exact le_antisymm hle5 (hsum ▸ by exact_mod_cast hge5)

/-- Disconnected-graph boundary witnesses (#12393): on an isolated vertex `2` in a 3-vertex graph
with a single weight-`5` edge `0 - 1`, `metricCompletion` evaluates to `5` on `(0, 1)` and `⊤` for
unreachable pairs (preserving the triangle inequality `5 ≤ ⊤ + ⊤`) and `graphSteinerOpt` evaluates
to `⊤` on an infeasible disconnected terminal pair rather than returning `0`. -/
example :
    let G : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))}
    metricCompletion (fun _ => 5) G 0 1 = 5 ∧
    metricCompletion (fun _ => 5) G 0 2 = ⊤ ∧
    metricCompletion (fun _ => 5) G 2 1 = ⊤ ∧
    graphSteinerOpt (fun _ => 1) (⊥ : SimpleGraph (Fin 2)) [0, 1] = ⊤ := by
  intro G
  have h01 : metricCompletion (fun _ => 5) G 0 1 = 5 := by
    have hadj : G.Adj 0 1 := (fromEdgeSet_adj _).mpr (by decide)
    refine le_antisymm
      ((metricCompletion_le (Walk.cons hadj Walk.nil)).trans_eq (by simp [walkWeight_cons_nil]))
      (le_metricCompletion_iff.mpr fun p => ?_)
    cases p with
    | cons h q =>
      have hge : 5 ≤ walkWeight (fun _ => 5) (Walk.cons h q) := by simp [walkWeight]
      exact_mod_cast hge
  have hisol : ∀ {u v : Fin 3}, G.Walk u v → (u = 2 ↔ v = 2) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using ih
  have hno02 : ¬ G.Reachable 0 2 := fun ⟨p⟩ => by
    have := (hisol p).mpr rfl
    omega
  have hno21 : ¬ G.Reachable 2 1 := fun ⟨p⟩ => by
    have := (hisol p).mp rfl
    omega
  have hnoSteiner : ¬ ∃ F : Finset (Sym2 (Fin 2)),
      IsSteinerSubgraph (⊥ : SimpleGraph (Fin 2)) [0, 1] F := by
    rintro ⟨F, hsub, hconn⟩
    have hFempty : F = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      exact absurd (hsub (Finset.mem_coe.mpr he)) (by simp)
    obtain ⟨p⟩ := hconn 0 (by simp) 1 (by simp)
    cases p with
    | cons hadj _ =>
      rw [hFempty, Finset.coe_empty, fromEdgeSet_adj] at hadj
      exact hadj.1
  exact ⟨h01, metricCompletion_eq_top_iff.mpr hno02, metricCompletion_eq_top_iff.mpr hno21,
    graphSteinerOpt_eq_top_iff.mpr hnoSteiner⟩

end CslibFrontierTests.SteinerTree
