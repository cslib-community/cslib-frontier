/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL

set_option linter.privateModule false

/-!
# Tests for Holm–de Lichtenberg–Thorup Dynamic Connectivity (Part 1/3: Spec, Arena, AVL Trees)

Concrete non-vacuity witnesses (both abstract graph dynamics and concrete `Memory.State` runs of
`joinP_spec`, `findRootP_spec`, `findFlaggedP_spec`, and `splitAtP_spec`) for
`CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL`.
-/

namespace CslibFrontierTests.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL

open Cslib.DataStructure
open Cslib.DataStructure.DynamicGraph.HolmConnectivity

/-! ### 1. Concrete 4-Vertex Dynamic Graph Reachability Witnesses -/

/-- Empty 4-vertex graph with 4 edge handles. -/
private def g0 : ConnectivityState 4 4 := ConnectivityState.empty 4 4

/-- Insert edge `0` between vertices `0` and `1`. -/
private def g1 : ConnectivityState 4 4 := (connectivityStep g0 (.insertEdge 0 0 1)).1

/-- Insert edge `1` between vertices `1` and `2`. -/
private def g2 : ConnectivityState 4 4 := (connectivityStep g1 (.insertEdge 1 1 2)).1

/-- Insert edge `2` between vertices `2` and `3`, forming a 4-vertex path `0 — 1 — 2 — 3`. -/
private def g3 : ConnectivityState 4 4 := (connectivityStep g2 (.insertEdge 2 2 3)).1

/-- Delete bridge edge `1` (`(1, 2)`), splitting the path into `{0, 1}` and `{2, 3}`. -/
private def g4 : ConnectivityState 4 4 := (connectivityStep g3 (.deleteEdge 1)).1

/-- Insert replacement edge `3` (`(0, 3)`), reconnecting all four vertices. -/
private def g5 : ConnectivityState 4 4 := (connectivityStep g4 (.insertEdge 3 0 3)).1

/-- Concrete BFS reachability and admissibility checks across the 4-vertex dynamic sequence. -/
theorem test_dynamic_graph_sequence :
    reachBool g0 0 0 = true ∧
    reachBool g0 0 3 = false ∧
    reachBool g3 0 3 = true ∧
    reachBool g4 0 1 = true ∧
    reachBool g4 2 3 = true ∧
    reachBool g4 0 3 = false ∧
    reachBool g5 0 3 = true ∧
    reachBool g5 1 2 = true ∧
    ¬connectivityValid g0 (.insertEdge 0 1 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  simp [connectivityValid]

/-- Soundness/completeness witness linking `reachBool` to `ReachRel` on `g3` and `g4`. -/
theorem test_reachBool_bridge :
    ReachRel g3 0 3 ∧ ¬ReachRel g4 0 3 := by
  exact ⟨(reachBool_eq_true_iff g3 0 3).mp (by decide),
    fun h => by
      have ht := (reachBool_eq_true_iff g4 0 3).mpr h
      exact absurd ht (by decide)⟩

/-! ### 2. Arena Layout and Balanced AVL Tree Witnesses -/

/-- Concrete space and layout offset checks at `n = 8`, `mCap = 16`, `base = 0`. -/
theorem test_arena_layout :
    holmSpace 8 16 = 1088 ∧
    nodeCount 8 = 25 ∧
    levelStride 8 = 183 ∧
    slotBase 0 8 = 748 ∧
    edgeBase 0 8 = 764 ∧
    edgeBase 0 8 + 10 * 16 ≤ 0 + holmSpace 8 16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    edgeBase_add_edges_le_space (base := 0) (n := 8) (mCap := 16)⟩

/-- Concrete balanced 4-node AVL tree witnessing `NodeTree.Balanced` and
`NodeTree.ht_le_two_log_add_five`. -/
private def sampleTree : NodeTree :=
  .node 2 (.node 1 .nil .nil) (.node 3 .nil (.node 4 .nil .nil))

theorem test_sample_avl_tree :
    sampleTree.Balanced ∧
    sampleTree.size = 4 ∧
    sampleTree.ht = 3 ∧
    sampleTree.ht ≤ 2 * Nat.log 2 sampleTree.size + 5 := by
  have hb : sampleTree.Balanced := by
    simp [sampleTree, NodeTree.Balanced, NodeTree.ht]
  exact ⟨hb, rfl, rfl, NodeTree.ht_le_two_log_add_five hb (by decide)⟩

/-! ### 3. Concrete `Memory.State` Execution Witnesses (`joinP`, `findRootP`, `findFlaggedP`,
`splitAtP`) -/

/-- Concrete level-0 memory array for `n = 2` (`levelBase 0 2 0 = 16`, `nodeCount 2 = 7`,
`levelStride 2 = 51`) containing two singleton AVL vertex trees `tA = {1}` (`ownMask = 2`) and
`tB = {2}` (`ownMask = 1`) plus isolated half-edge node `3` (`ownMask = 0`). -/
private def sampleMem : ℕ → ℕ
  | 38 => 1  -- height[1] = 1 (16 + 3 * 7 + 1)
  | 39 => 1  -- height[2] = 1 (16 + 3 * 7 + 2)
  | 45 => 1  -- sz[1] = 1     (16 + 4 * 7 + 1)
  | 46 => 1  -- sz[2] = 1     (16 + 4 * 7 + 2)
  | 52 => 2  -- mask[1] = 2   (16 + 5 * 7 + 1)
  | 53 => 1  -- mask[2] = 1   (16 + 5 * 7 + 2)
  | 59 => 2  -- ownMask[1] = 2 (16 + 6 * 7 + 1)
  | 60 => 1  -- ownMask[2] = 1 (16 + 6 * 7 + 2)
  | _ => 0

private def sampleState : Memory.State := ⟨sampleMem, levelBase 0 2 0 + levelStride 2⟩

private theorem sampleState_nilZero :
    (LevelMem.ofMem 2 0 0 sampleState.mem).NilZero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sampleState_own_le :
    ∀ i, (LevelMem.ofMem 2 0 0 sampleState.mem).ownMask i ≤ 3 := by
  intro i
  dsimp only [LevelMem.ofMem, levelBase, nodeCount, sampleState]
  by_cases hi : i < 3 * 2 + 1
  · simp only [hi, ↓reduceIte]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [hi, ↓reduceIte]
    exact Nat.zero_le 3

private theorem sampleState_matches_1 :
    (NodeTree.node 1 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 sampleState.mem) 0 := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

private theorem sampleState_matches_2 :
    (NodeTree.node 2 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 sampleState.mem) 0 := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

/-- Concrete non-vacuity chain instantiating `joinP_spec`, `findRootP_spec`, `findFlaggedP_spec`,
and `splitAtP_spec` on `sampleState` (`w = 64, n = 2`): joins `{1}` and `{2}` around `3` into a
balanced tree `t'` with inorder `[1, 3, 2]`, locates its root from `1`, locates the bit-`1`
flagged node `2`, and splits back at `3` into `[1]` and `[2]`. -/
theorem test_concrete_memory_specs :
    let pJoin := joinP ![levelBase 0 2 0, nodeCount 2, 2, 1, 3, 2]
    let s1 := (Memory.spec 64).clientState sampleState pJoin
    let r1 := (Memory.spec 64).clientResult sampleState pJoin
    Memory.Triple 64 sampleState pJoin 105 (fun res s' =>
      s'.frontier = sampleState.frontier ∧
      ∃ t' : NodeTree,
        t'.Balanced ∧ t'.inorder = [1, 3, 2] ∧ t'.root = res ∧
        t'.Matches 2 (LevelMem.ofMem 2 0 0 s'.mem) 0) ∧
    Memory.Triple 64 s1 (findRootP ![levelBase 0 2 0, nodeCount 2, 2, 1]) 3
      (fun res s' => s' = s1 ∧ res = r1) ∧
    Memory.Triple 64 s1 (findFlaggedP ![levelBase 0 2 0, nodeCount 2, 2, r1, 1]) 8
      (fun res s' => s' = s1 ∧ res = 2) ∧
    Memory.Triple 64 s1 (splitAtP ![levelBase 0 2 0, nodeCount 2, 2, 3]) 890
      (fun _ s2 =>
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.inorder = [1] ∧ Rf.inorder = [2] ∧
          Lf.Matches 2 (LevelMem.ofMem 2 0 0 s2.mem) 0 ∧
          Rf.Matches 2 (LevelMem.ofMem 2 0 0 s2.mem) 0) := by
  intro pJoin s1 r1
  have hJoin := joinP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (m := 3)
    (tA := .node 1 .nil .nil) (tB := .node 2 .nil .nil) (s := sampleState)
    (by decide) (by decide) sampleState_nilZero sampleState_own_le
    (by decide) (by decide)
    ⟨trivial, trivial, by decide, by decide⟩ ⟨trivial, trivial, by decide, by decide⟩
    (by decide) sampleState_matches_1 sampleState_matches_2
  obtain ⟨_, _, hfr1, hmod1, t', hbt', hin', hrt', _, hht', hmt'⟩ := Memory.triple_iff.mp hJoin
  have hin132 : t'.inorder = [1, 3, 2] := by
    simpa only [NodeTree.inorder, List.append_nil, List.nil_append, List.cons_append] using hin'
  have hht2 : t'.ht ≤ 2 := hht'
  have hS_lt : ∀ i ∈ [1, 3, 2], i < nodeCount 2 := by decide
  have h0_not : 0 ∉ ([1, 3, 2] : List ℕ) := by decide
  have hnil1 : (LevelMem.ofMem 2 0 0 s1.mem).NilZero :=
    hmod1.preserves_nilZero hS_lt h0_not sampleState_nilZero
  have hown1_eq : (LevelMem.ofMem 2 0 0 s1.mem).ownMask =
      (LevelMem.ofMem 2 0 0 sampleState.mem).ownMask :=
    hmod1.preserves_ownMask hS_lt
  have hown1 : ∀ i, (LevelMem.ofMem 2 0 0 s1.mem).ownMask i ≤ 3 := by
    rw [hown1_eq]
    exact sampleState_own_le
  have hfr1' : levelBase 0 2 0 + levelStride 2 ≤ s1.frontier := by
    change s1.frontier = sampleState.frontier at hfr1
    rw [hfr1]
    decide
  have hRoot := findRootP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (x := 1)
    hfr1' hmt' (by rw [hin132]; decide)
  have hagg_bit : ∀ u : NodeTree, ∀ own : ℕ → ℕ,
      (∃ y ∈ u.inorder, 0 < (own y &&& 1)) → 0 < (u.aggMask own &&& 1) := by
    intro u own
    induction u with
    | nil =>
      rintro ⟨_, h, _⟩
      cases h
    | node z l r ihl ihr =>
      rintro ⟨y, hy, hpos⟩
      simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hy
      simp only [NodeTree.aggMask]
      rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1]
      rcases hy with (hl | rfl) | hr
      · have h1 := ihl ⟨y, hl, hpos⟩
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 Nat.left_le_or) Nat.left_le_or
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpos Nat.right_le_or) Nat.left_le_or
      · exact Nat.lt_of_lt_of_le (ihr ⟨y, hr, hpos⟩) Nat.right_le_or
  have hmask1 : 0 < (t'.aggMask (LevelMem.ofMem 2 0 0 s1.mem).ownMask &&& 1) := by
    refine hagg_bit t' _ ⟨2, by rw [hin132]; decide, ?_⟩
    rw [hown1_eq]
    decide
  have hFlag := findFlaggedP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (bit := 1)
    hfr1' hnil1 hmt' hmask1
  have hSplit := splitAtP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (x := 3)
    hfr1' (by decide) hnil1 hown1 hbt' (by rw [hin132]; decide)
    (by rw [hin132]; decide) hmt'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hJoin.mono (by decide) (fun _ _ ⟨hfr, _, t, hb, hi, hr, _, _, hm⟩ =>
      ⟨hfr, t, hb, hi, hr, hm⟩)
  · exact hRoot.mono (by omega) (fun res s' ⟨hs, hr⟩ => ⟨hs, hr.trans hrt'⟩)
  · rw [hrt'] at hFlag
    refine hFlag.mono (by omega) (fun res s' ⟨hs, hmem, hbit⟩ => ⟨hs, ?_⟩)
    rw [hin132] at hmem
    rw [hown1_eq] at hbit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd hbit (by decide)
    · exact absurd hbit (by decide)
    · rfl
  · refine hSplit.mono (by omega)
      (fun _ s2 ⟨_, _, Lf, Rf, hbL, hbR, _, _, _, _, hin_sp, hmL, hmR⟩ => ?_)
    have hLR : Lf.inorder = [1] ∧ Rf.inorder = [2] := by
      rw [hin132] at hin_sp
      cases hL : Lf.inorder with
      | nil => simp [hL] at hin_sp
      | cons a lrest =>
        cases lrest with
        | nil =>
          rw [hL] at hin_sp
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hin_sp
          exact ⟨congrArg (fun x => [x]) hin_sp.1, hin_sp.2⟩
        | cons b lrest2 =>
          cases lrest2 with
          | nil => simp [hL] at hin_sp
          | cons c lrest3 => simp [hL] at hin_sp
    exact ⟨Lf, Rf, hbL, hbR, hLR.1, hLR.2, hmL, hmR⟩

end CslibFrontierTests.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL
