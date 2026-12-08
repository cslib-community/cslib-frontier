/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase3Mem
import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase4Step
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Phase 4b: Output Emission and Full Text Scan (`scanCode`)

Verifies `emitCode`, the full text-scanning loop `scanStepCode`, and `scanCode`, establishing that
the length-prefixed word list written at `Reg.out` equals
`encodeOccurrences (occurrences inp.patterns inp.text)` in at most
`38 * inp.text.length + 10 * (occurrences inp.patterns inp.text).length + 8` instructions.

## Main results

* `Cslib.Algorithms.WordRAM.AhoCorasick.exec_scanCode`: end-to-end execution proof for Phase 4.
-/

public section

namespace Cslib.Algorithms.WordRAM.AhoCorasick

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Reg

private theorem flatMap_length_eq_encodeOccurrences (pos : ℕ) (ys : List (List ℕ)) :
    (ys.map List.length).flatMap (fun len => [pos, len]) =
      encodeOccurrences (ys.map fun y => (pos, y)) := by
  rw [encodeOccurrences, List.flatMap_map, List.flatMap_map]

private theorem exec_emitLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∀ (fuel : ℕ) (acc : List ℕ) (x : Data 26),
      LayoutInv inp x →
      BFSMem inp inp.trie inp.bfs x.mem →
      x.regs r4 < inp.trie.numStates →
      (x.regs r4 = 0 ∨ inp.trie.depth (x.regs r4) < fuel) →
      x.regs r2 = inp.outBase + 1 + acc.length →
      Block.HoldsList (inp.outBase + 1) acc x.mem →
      acc.length + 2 * (followOut inp.trie.depth inp.bfs.outNext fuel (x.regs r4)).length ≤
        2 * (occurrences inp.patterns inp.text).length →
      ∃ y, ExecWithin w (.loop (.lt zero r4) emitStepCode) x y
          (10 * (followOut inp.trie.depth inp.bfs.outNext fuel (x.regs r4)).length + 2) ∧
        BFSMem inp inp.trie inp.bfs y.mem ∧
        Block.HoldsList (inp.outBase + 1)
          (acc ++ (followOut inp.trie.depth inp.bfs.outNext fuel (x.regs r4)).flatMap
            fun len => [x.regs r3, len])
          y.mem ∧
        y.regs r2 = inp.outBase + 1 + acc.length +
          2 * (followOut inp.trie.depth inp.bfs.outNext fuel (x.regs r4)).length := by
  intro fuel
  obtain ⟨_, hT_maxS, _, _, _⟩ := inp.trie_spec hvalid
  have hB := inp.bfs_spec hvalid
  have hlo := layout_order inp
  have hwb := wordBound_eq_outBase inp
  induction fuel <;> intro acc x hL hM hq_lt hfuel hr2 hhold hbud <;>
    rcases Nat.eq_zero_or_pos (x.regs r4) with hq0 | hqpos
  case zero.inr => omega
  case zero.inl | succ.inl =>
    have hstop : ¬(Cond.lt zero r4).Holds x := by simp [Cond.holds_lt, hL.h_zero, hq0]
    rw [hq0, followOut_zero_right]
    simp only [List.flatMap_nil, List.append_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨x, ExecWithin.loop_exit hstop, hM, hhold, hr2⟩
  case succ.inr fuel ih =>
    have hc : (Cond.lt zero r4).Holds x := by simpa [Cond.holds_lt, hL.h_zero] using hqpos
    rw [followOut_pos _ _ hqpos] at hbud ⊢
    simp only [List.length_cons] at hbud ⊢
    have hq_maxS : x.regs r4 < inp.maxS := lt_of_lt_of_le hq_lt hT_maxS
    obtain ⟨hqn_lt, hqn_dec⟩ := hB.outNext_spec (x.regs r4) hq_lt hqpos
    have hdq : inp.trie.depth (x.regs r4) < fuel + 1 := hfuel.resolve_left (by omega)
    have hlen_acc : (acc ++ [x.regs r3, inp.trie.depth (x.regs r4)]).length = acc.length + 2 := by
      simp
    have hqn_dec' : inp.bfs.outNext (x.regs r4) = 0 ∨
        inp.trie.depth (inp.bfs.outNext (x.regs r4)) < fuel :=
      hqn_dec.imp_right fun _ => by omega
    refine WP.exists_execWithin ?_
    refine WP.loop_iter hc ?_
    wram_exec * [emitStepCode, hr2, hM.depth_cell _ hq_maxS, hM.outNext_cell _ hq_maxS]
    wram_call (ih (acc ++ [x.regs r3, inp.trie.depth (x.regs r4)]) _ (by regs_frame)
        (bfsMem_of_eq_below_outBase hM fun addr hlt_ob => by mem_frame)
        (by wram_simp [hqn_lt]) (by wram_simp [hqn_dec'])
        (by
          wram_simp [hlen_acc]
          omega)
        (by
          wram_simp
          simpa only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append, Nat.add_assoc] using
            (hhold.append_one (x.regs r3)).append_one (inp.trie.depth (x.regs r4)))
        (by
          wram_simp [hlen_acc]
          omega))
      framed with v m ⟨hMy, hholdy, hy_r2⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at hholdy ⊢
    rw [hlen_acc] at hy_r2
    exact ⟨by omega, hMy, hholdy, by omega⟩

private theorem exec_emitCode (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (acc : List ℕ) (x : Data 26)
    (hL : LayoutInv inp x)
    (hM : BFSMem inp inp.trie inp.bfs x.mem)
    (hu_lt : x.regs rState < inp.trie.numStates)
    (hr2 : x.regs r2 = inp.outBase + 1 + acc.length)
    (hhold : Block.HoldsList (inp.outBase + 1) acc x.mem)
    (hbud : acc.length + 2 * (output inp.patterns (inp.trie.strOf (x.regs rState))).length ≤
      2 * (occurrences inp.patterns inp.text).length) :
    ∃ y, ExecWithin w emitCode x y
        (10 * (output inp.patterns (inp.trie.strOf (x.regs rState))).length + 4) ∧
      BFSMem inp inp.trie inp.bfs y.mem ∧
      Block.HoldsList (inp.outBase + 1)
        (acc ++ encodeOccurrences
          ((output inp.patterns (inp.trie.strOf (x.regs rState))).map fun p => (x.regs r3, p)))
        y.mem ∧
      y.regs r2 = inp.outBase + 1 + acc.length +
        2 * (output inp.patterns (inp.trie.strOf (x.regs rState))).length := by
  obtain ⟨hT, hT_maxS, _, _, _⟩ := inp.trie_spec hvalid
  have hB := inp.bfs_spec hvalid
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  have hu_maxS : x.regs rState < inp.maxS := lt_of_lt_of_le hu_lt hT_maxS
  obtain ⟨hoh_lt, _⟩ := hB.outHead_spec (x.regs rState) hu_lt
  have hoh_depth_lt : inp.trie.depth (inp.bfs.outHead (x.regs rState)) < inp.trie.numStates :=
    lt_of_le_of_lt (depth_le_self hT _ hoh_lt) hoh_lt
  have hfol_eq := hB.follow_spec (x.regs rState) hu_lt
  have hfol_len := (congrArg List.length hfol_eq).trans (List.length_map _)
  refine WP.exists_execWithin ?_
  unfold emitCode
  wram_exec * [hM.outHead_cell _ hu_maxS]
  wram_call (exec_emitLoop inp w hvalid hw inp.trie.numStates acc _ (by regs_frame) hM
      (by wram_simp [hoh_lt]) (Or.inr (by wram_simp [hoh_depth_lt])) (by wram_simp [hr2]) hhold
      (by wram_simp [hfol_len, hbud])) framed with v m ⟨hMy, hholdy, hy_r2⟩
  rw [hfol_eq, flatMap_length_eq_encodeOccurrences] at hholdy
  rw [hfol_len] at hy_r2
  exact ⟨by rw [hfol_len], hMy, hholdy, hy_r2⟩

private theorem exec_scanLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∀ (ts pref : List ℕ) (x : Data 26),
      pref ++ ts = inp.text →
      LayoutInv inp x →
      BFSMem inp inp.trie inp.bfs x.mem →
      x.regs rState < inp.trie.numStates →
      inp.trie.strOf (x.regs rState) = longestNodeSuffix inp.patterns pref →
      x.regs r1 = pref.length →
      x.regs r2 = inp.outBase + 1 + 2 * (occurrences inp.patterns pref).length →
      Block.HoldsList (inp.outBase + 1) (encodeOccurrences (occurrences inp.patterns pref)) x.mem →
      ∃ y, ExecWithin w (.loop (.lt r1 textLen) scanStepCode) x y
          (13 * inp.trie.depth (x.regs rState) + 38 * ts.length +
            10 * ((occurrences inp.patterns inp.text).length -
              (occurrences inp.patterns pref).length) + 2) ∧
        BFSMem inp inp.trie inp.bfs y.mem ∧
        Block.HoldsList (inp.outBase + 1)
          (encodeOccurrences (occurrences inp.patterns inp.text)) y.mem ∧
        y.regs r2 = inp.outBase + 1 + 2 * (occurrences inp.patterns inp.text).length := by
  intro ts
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  induction ts with
  | nil =>
    intro pref x hpt hL hM _ _ hr1 hr2 hhold
    obtain rfl : pref = inp.text := by simpa using hpt
    have hstop : ¬(Cond.lt r1 textLen).Holds x := by simp [Cond.holds_lt, hr1, hL.h_textLen]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hM, hhold, hr2⟩
  | cons a ts ih =>
    intro pref x hpt hL hM hu_lt hu_str hr1 hr2 hhold
    have ht_len : pref.length + (ts.length + 1) = inp.text.length := by
      simpa using congrArg List.length hpt
    have hc : (Cond.lt r1 textLen).Holds x := by simp [Cond.holds_lt, hr1, hL.h_textLen]; omega
    have ha_lt : a < inp.alphabetSize :=
      hvalid.2 a (hpt ▸ List.mem_append_right _ List.mem_cons_self)
    have ht_hold : Block.HoldsList inp.textBase (pref ++ a :: ts) x.mem := hpt ▸ hM.txt
    have ht_read : x.mem (inp.textBase + pref.length) = a :=
      (Block.holdsList_cons_iff.mp (Block.holdsList_append_iff.mp ht_hold).2).1
    have hocc_pref_le : (occurrences inp.patterns (pref ++ [a])).length ≤
        (occurrences inp.patterns inp.text).length := by
      simpa [List.append_assoc, hpt] using
        (occurrences_prefix_append inp.patterns (pref ++ [a]) ts).length_le
    have hocc_next_len : (occurrences inp.patterns (pref ++ [a])).length =
        (occurrences inp.patterns pref).length + (output inp.patterns (pref ++ [a])).length := by
      simp [occurrences_append_singleton]
    refine WP.exists_execWithin ?_
    refine WP.loop_iter hc ?_
    unfold scanStepCode
    wram_exec * [hr1, ht_read]
    let x₁ := ((x.set r6 (inp.textBase + pref.length)).set r5 a).set r3 (pref.length + 1)
    obtain ⟨x₂, u', hu'_lt, he_st, hL₂, hm2, hs2, hu'_str, hu'_depth, h12, h22, h32, _⟩ :=
      exec_stepCode inp w hvalid hw x₁ (by regs_frame) hM
        (by wram_simp [x₁, hu_lt]) (by wram_simp [x₁, ha_lt])
    wram_simp [x₁] at hm2 hu'_str hu'_depth h22 h32
    have hu'_lns : inp.trie.strOf u' = longestNodeSuffix inp.patterns (pref ++ [a]) := by
      rw [hu'_str, hu_str, ← longestNodeSuffix_append_singleton_eq_nextMove]
    have hout_eq : output inp.patterns (inp.trie.strOf u') = output inp.patterns (pref ++ [a]) := by
      rw [hu'_lns, output_longestNodeSuffix]
    wram_call he_st with x₂' hx₂'
    subst x₂'
    apply WP.seq
    wram_call (exec_emitCode inp w hvalid hw (encodeOccurrences (occurrences inp.patterns pref)) x₂
        hL₂ (by rwa [hm2]) (by rwa [hs2])
        (by rw [h22, hr2, length_encodeOccurrences]) (by rwa [hm2])
        (by
          rw [hs2, hout_eq, length_encodeOccurrences]
          omega))
      framed with v₃ m₃ ⟨hM₃, hhold₃, hr2₃⟩
    rw [hs2, hout_eq] at hhold₃ hr2₃
    rw [h32, ← encodeOccurrences_append, ← occurrences_append_singleton] at hhold₃
    rw [length_encodeOccurrences] at hr2₃
    wram_exec * [h32]
    wram_call (ih (pref ++ [a]) _ (by rw [List.append_assoc, List.singleton_append, hpt])
        (by regs_frame) (by wram_simp [hM₃]) (by wram_simp [hs2, hu'_lt])
        (by wram_simp [hs2, hu'_lns]) (by wram_simp [List.length_append, List.length_singleton])
        (by
          wram_simp [hr2₃, hocc_next_len]
          omega)
        (by wram_simp [hhold₃]))
      framed with v₄ m₄ ⟨hMy, hholdy, hy_r2⟩
    refine ⟨?_, hMy, hholdy, hy_r2⟩
    wram_simp [x₁, hs2, hout_eq]
    simp only [List.length_cons]
    omega

theorem exec_scanCode (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 26)
    (hL : LayoutInv inp x)
    (hM : BFSMem inp inp.trie inp.bfs x.mem) :
    ∃ y, ExecWithin w scanCode x y
        (38 * inp.text.length + 10 * (occurrences inp.patterns inp.text).length + 8) ∧
      LayoutInv inp y ∧
      outputList y.mem (y.regs out) =
        encodeOccurrences (occurrences inp.patterns inp.text) := by
  obtain ⟨hT, _, _, _, _⟩ := inp.trie_spec hvalid
  have hlo := layout_order inp
  have hwb := wordBound_eq_outBase inp
  refine WP.exists_execWithin ?_
  unfold scanCode
  wram_exec *
  wram_call (exec_scanLoop inp w hvalid hw inp.text [] _ (List.nil_append _) (by regs_frame) hM
      (by wram_simp; exact hT.one_le) (by wram_simp [hT.str_zero, longestNodeSuffix_nil])
      (by wram_simp; rfl) (by wram_simp [occurrences_nil]; rfl)
      (by rw [occurrences_nil, encodeOccurrences_nil]; exact Block.holdsList_nil _ _))
    framed with v₁ m₁ ⟨_, hhold₁, hr2₁⟩
  wram_exec * [hr2₁]
  refine ⟨by rw [hT.depth_zero, occurrences_nil]; omega, by regs_frame, ?_⟩
  rw [outputList_eq_iff]
  exact ⟨by wram_simp [hL.h_out, length_encodeOccurrences],
    by wram_simp [hL.h_out]; exact hhold₁.frame fun a ha _ => by mem_frame⟩

end Cslib.Algorithms.WordRAM.AhoCorasick
