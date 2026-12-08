/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase3Mem
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Phase 4a: Amortized Failure-Link Transition Step (`stepCode`)

Verifies `stepCode` (`Algorithm 1` of `[AhoCorasick1975]`): follows failure links using the
failure-depth potential `depth[u]` (`Theorem 2`) to compute the next automaton state in amortized
constant time (`17 * (depth[u] - depth[u']) + 20` instructions, independent of `σ`).

## Main results

* `Cslib.Algorithms.WordRAM.AhoCorasick.exec_stepCode`: execution and amortized potential proof
  for one character transition of `scanCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.AhoCorasick

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Reg

/-! ## Phase 4: Amortized text scanning (`scanCode`) -/

private theorem exec_computeFailCond (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound)
    {T : PTrie} {B : PBFS} {x : Data 26}
    (hL : LayoutInv inp x) (hM : BFSMem inp T B x.mem)
    (hu : x.regs rState < inp.maxS) (ha : x.regs r5 < inp.alphabetSize) :
    ∃ y, ExecWithin w computeFailCond x y 9 ∧
      y.mem = x.mem ∧
      y.regs r7 =
        (if 0 < x.regs rState ∧ T.trie (x.regs rState) (x.regs r5) = 0 then 1 else 0) := by
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  have hrm : x.regs rState * inp.alphabetSize + x.regs r5 < inp.maxS * inp.alphabetSize :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu ha
  have ht_read : x.mem (inp.trieBase + (x.regs rState * inp.alphabetSize + x.regs r5)) =
      T.trie (x.regs rState) (x.regs r5) := by
    rw [← Nat.add_assoc]; exact hM.trie_cell _ hu _ ha
  refine WP.exists_execWithin ?_
  unfold computeFailCond
  by_cases hupos : 0 < x.regs rState
  · wram_exec * [hupos, ht_read]
    all_goals exact ⟨rfl, by wram_simp; split_ifs <;> omega⟩
  · wram_exec * [hupos]
    exact ⟨rfl, by wram_simp [hupos, false_and]⟩

private theorem wp_exists_wit {w : ℕ} {c : Code .standard 26} {x : Data 26}
    {T : ℕ → ℕ} {Q : ℕ → Prop} {P : ℕ → Data 26 → Prop}
    (h : WP w c x fun y t => ∃ u, Q u ∧ t ≤ T u ∧ P u y) :
    ∃ y, ∃ u, Q u ∧ ExecWithin w c x y (T u) ∧ P u y :=
  let ⟨y, _, he, u, hQ, ht, hP⟩ := h
  ⟨y, u, hQ, he.mono ht, hP⟩

private theorem exec_failLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∀ (d : ℕ) (x : Data 26),
      LayoutInv inp x →
      BFSMem inp inp.trie inp.bfs x.mem →
      x.regs rState < inp.trie.numStates →
      inp.trie.depth (x.regs rState) = d →
      x.regs r5 < inp.alphabetSize →
      x.regs r7 =
        (if 0 < x.regs rState ∧ inp.trie.trie (x.regs rState) (x.regs r5) = 0 then 1 else 0) →
      ∃ u_exit < inp.trie.numStates, ∃ y,
        ExecWithin w
          (.loop (.lt zero r7)
            (.seq (ram[ r6 ← failBase + rState; rState ← *r6 ]) computeFailCond))
          x y (13 * (d - inp.trie.depth u_exit) + 2) ∧
        y.mem = x.mem ∧
        y.regs rState = u_exit ∧
        inp.trie.depth u_exit ≤ d ∧
        ¬(0 < u_exit ∧ inp.trie.trie u_exit (x.regs r5) = 0) ∧
        nextMove inp.patterns (inp.trie.strOf u_exit) (x.regs r5) =
          nextMove inp.patterns (inp.trie.strOf (x.regs rState)) (x.regs r5) := by
  intro d
  obtain ⟨hT, hT_maxS, _, _, _⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  have hB := inp.bfs_spec hvalid
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hL hM hu_lt hd_eq ha_lt hr7
    by_cases hgo : 0 < x.regs rState ∧ inp.trie.trie (x.regs rState) (x.regs r5) = 0
    · obtain ⟨hupos, ht0⟩ := hgo
      have hc : (Cond.lt zero r7).Holds x := by
        simp [Cond.holds_lt, hL.h_zero, hr7, hupos, ht0]
      obtain ⟨hfu_lt, hfu_str, hfu_depth⟩ := hB.fail_spec (x.regs rState) hu_lt hupos
      have hu_maxS : x.regs rState < inp.maxS := lt_of_lt_of_le hu_lt hT_maxS
      have hfu_maxS : inp.bfs.fail (x.regs rState) < inp.maxS := lt_of_lt_of_le hfu_lt hT_maxS
      have hf_read : x.mem (inp.failBase + x.regs rState) = inp.bfs.fail (x.regs rState) :=
        hM.fail_cell _ hu_maxS
      have hfu_d_lt : inp.trie.depth (inp.bfs.fail (x.regs rState)) < d := by rwa [← hd_eq]
      have hnot_node : ¬IsNode inp.patterns (inp.trie.strOf (x.regs rState) ++ [x.regs r5]) :=
        fun his => absurd ((hchar _ hu_lt _ ha_lt).1 his) (by omega)
      have hnm_step :
          nextMove inp.patterns (inp.trie.strOf (x.regs rState)) (x.regs r5) =
            nextMove inp.patterns (inp.trie.strOf (inp.bfs.fail (x.regs rState))) (x.regs r5) :=
        hfu_str ▸ nextMove_of_not_isNode hnot_node (hT.str_ne_nil _ hupos hu_lt)
      refine (fun ⟨y, u, hQ, he, hP⟩ => ⟨u, hQ, y, he, hP⟩) (wp_exists_wit ?_)
      refine WP.loop_iter hc ?_
      apply WP.seq
      wram_exec * [hf_read]
      wram_call (exec_computeFailCond (T := inp.trie) (B := inp.bfs) inp w hw (by regs_frame) hM
          (by wram_simp [hfu_maxS]) (by wram_simp [ha_lt])) framed with v₁ m₁ ⟨hm₁, hr7₁⟩
      obtain ⟨u_exit, hu_ex_lt, htl⟩ :=
        ih (inp.trie.depth (inp.bfs.fail (x.regs rState))) hfu_d_lt
          (((x.set r6 (inp.failBase + x.regs rState)).set rState
            (inp.bfs.fail (x.regs rState))).havoc computeFailCond v₁ m₁)
          (by regs_frame) (by wram_simp [hm₁, hM]) (by wram_simp [hfu_lt])
          (by wram_simp) (by wram_simp [ha_lt]) (by wram_simp [hr7₁])
      wram_call htl framed with v₂ m₂ ⟨hmy, hsy, hd_ex, hstop_ex, hnm_ex⟩
      exact ⟨u_exit, hu_ex_lt, by omega, hmy.trans hm₁, hsy, by omega, hstop_ex,
        hnm_ex.trans hnm_step.symm⟩
    · have hstop : ¬(Cond.lt zero r7).Holds x := by
        simp only [Cond.holds_lt, hL.h_zero, hr7, hgo, ↓reduceIte]
        omega
      exact ⟨x.regs rState, hu_lt, x,
        (ExecWithin.loop_exit hstop).mono (by rw [hd_eq, Nat.sub_self]),
        rfl, rfl, le_of_eq hd_eq, hgo, rfl⟩

theorem exec_stepCode (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 26)
    (hL : LayoutInv inp x)
    (hM : BFSMem inp inp.trie inp.bfs x.mem)
    (hu_lt : x.regs rState < inp.trie.numStates)
    (ha_lt : x.regs r5 < inp.alphabetSize) :
    ∃ y, ∃ u' < inp.trie.numStates,
      ExecWithin w stepCode x y
        (13 * (inp.trie.depth (x.regs rState) + 1 - inp.trie.depth u') + 15) ∧
      LayoutInv inp y ∧
      y.mem = x.mem ∧
      y.regs rState = u' ∧
      inp.trie.strOf u' = nextMove inp.patterns (inp.trie.strOf (x.regs rState)) (x.regs r5) ∧
      inp.trie.depth u' ≤ inp.trie.depth (x.regs rState) + 1 ∧
      y.regs r1 = x.regs r1 ∧
      y.regs r2 = x.regs r2 ∧
      y.regs r3 = x.regs r3 ∧
      y.regs r5 = x.regs r5 := by
  obtain ⟨hT, hT_maxS, hnode, _, _⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  refine wp_exists_wit ?_
  unfold stepCode
  apply WP.seq
  wram_call (exec_computeFailCond inp w hw hL hM (lt_of_lt_of_le hu_lt hT_maxS) ha_lt)
    framed with v₁ m₁ ⟨hm₁, hr7₁⟩
  apply WP.seq
  obtain ⟨u_ex, hu_ex_lt, hfl⟩ := exec_failLoop inp w hvalid hw
    (inp.trie.depth (x.regs rState)) (x.havoc computeFailCond v₁ m₁) (by regs_frame)
    (by wram_simp [hm₁, hM]) (by wram_simp [hu_lt]) (by wram_simp) (by wram_simp [ha_lt])
    (by wram_simp [hr7₁])
  wram_call hfl framed with v₂ m₂ ⟨hm₂, hs₂, hd_ex, hstop_ex, hnm_ex⟩
  set a := x.regs r5
  set u' := inp.trie.trie u_ex a
  have hu'_lt : u' < inp.trie.numStates := hT.trie_lt u_ex hu_ex_lt a ha_lt
  have hu_ex_maxS : u_ex < inp.maxS := lt_of_lt_of_le hu_ex_lt hT_maxS
  have hrm : u_ex * inp.alphabetSize + a < inp.maxS * inp.alphabetSize :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu_ex_maxS ha_lt
  have ht_read : m₂ (inp.trieBase + (u_ex * inp.alphabetSize + a)) = u' := by
    rw [hm₂, hm₁, ← Nat.add_assoc]
    exact hM.trie_cell u_ex hu_ex_maxS a ha_lt
  wram_exec * [hs₂, ht_read]
  obtain ⟨hu'_str, hu'_depth⟩ :
      inp.trie.strOf u' = nextMove inp.patterns (inp.trie.strOf u_ex) a ∧
        inp.trie.depth u' ≤ inp.trie.depth u_ex + 1 := by
    rcases hT.trie_spec u_ex hu_ex_lt a ha_lt with h0 | ⟨_, hstr⟩
    · obtain rfl : u_ex = 0 := by omega
      have hnot_node : ¬IsNode inp.patterns ([] ++ [a]) := fun his =>
        absurd ((hchar 0 hT.one_le a ha_lt).1 (by rwa [hT.str_zero])) (by omega)
      simp only [u', h0, hT.str_zero, hT.depth_zero,
        nextMove_of_not_isNode_of_eq_nil hnot_node rfl, Nat.zero_le, and_self]
    · refine ⟨hstr.trans (nextMove_of_isNode (hstr ▸ hnode u' hu'_lt)).symm, ?_⟩
      rw [hT.depth_eq u' hu'_lt, hstr, List.length_append, List.length_singleton,
        ← hT.depth_eq u_ex hu_ex_lt]
  exact ⟨u', hu'_lt, by omega, by regs_frame, by wram_simp [hm₂, hm₁],
    by wram_simp [a, ht_read], hu'_str.trans hnm_ex, by omega, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp [a]⟩

end Cslib.Algorithms.WordRAM.AhoCorasick
