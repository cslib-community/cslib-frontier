/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase1Setup
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Phase 2: Flat Array-Trie Construction (`buildTrieCode`)

Verifies `buildTrieCode`: iterates over the serialized pattern words `encodePatterns inp.patterns`
and builds the flat `maxS × σ` array trie representing `inp.trie = PTrie.build inp.patterns` in
`19 * inp.maxS + 11 * inp.patterns.length + 5` instructions (`Algorithm 2` of `[AhoCorasick1975]`).

## Main results

* `Cslib.Algorithms.WordRAM.AhoCorasick.exec_buildTrie`: execution proof for Phase 2 (`TrieMem`
  from `PTrie.init` to `inp.trie`).
-/

public section

namespace Cslib.Algorithms.WordRAM.AhoCorasick

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Reg

/-! ## Phase 2: Array-trie construction (`buildTrieCode`) -/

private theorem trieMem_stepChar_new {inp : Input} {T : PTrie} {mem : ℕ → ℕ}
    {u₀ a : ℕ} (hu₀ : u₀ < inp.maxS) (ha : a < inp.alphabetSize)
    (hs : T.numStates < inp.maxS) (h0 : T.trie u₀ a = 0)
    (hM : TrieMem inp T mem) :
    TrieMem inp (T.stepChar u₀ a).1
      (Function.update
        (Function.update mem (inp.trieBase + u₀ * inp.alphabetSize + a) T.numStates)
        (inp.depthBase + T.numStates) (T.depth u₀ + 1)) := by
  have hlo := layout_order inp
  have hrm₀ := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu₀ ha
  have hlen := length_encodePatterns inp.patterns
  dsimp only [PTrie.stepChar]
  simp only [h0, ↓reduceIte]
  refine
    { pats := hM.pats.frame fun _ _ _ => by mem_frame
      txt := hM.txt.frame fun _ _ _ => by mem_frame
      trie_cell := fun u hu c hc => by
        have huc_lt := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc
        dsimp only
        rw [Function.update_of_ne (by lia), Nat.add_assoc inp.trieBase (u₀ * inp.alphabetSize)]
        exact read_update_matrix_cell hc ha (hM.trie_cell u hu c hc)
      depth_cell := fun u hu => read_update_array_cell (by mem_frame [hM.depth_cell u hu])
      term_cell := fun u hu => by mem_frame [hM.term_cell u hu]
      zero_df := fun addr ha1 ha2 => by mem_frame [hM.zero_df addr ha1 ha2]
      zero_rest := fun addr ha1 ha2 => by mem_frame [hM.zero_rest addr ha1 ha2] }

private theorem trieMem_insertPat_pos {inp : Input} {T : PTrie} {mem : ℕ → ℕ}
    {u₁ : ℕ} (hu₁ : u₁ < inp.maxS) (hM : TrieMem inp T mem) :
    TrieMem inp { T with isTerm := Function.update T.isTerm u₁ 1 }
      (Function.update mem (inp.termBase + u₁) 1) := by
  have hlo := layout_order inp
  have hlen := length_encodePatterns inp.patterns
  refine
    { pats := hM.pats.frame fun _ _ _ => by mem_frame
      txt := hM.txt.frame fun _ _ _ => by mem_frame
      trie_cell := fun u hu c hc => by
        have huc_lt := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc
        mem_frame [hM.trie_cell u hu c hc]
      depth_cell := fun u hu => by mem_frame [hM.depth_cell u hu]
      term_cell := fun u hu => read_update_array_cell (hM.term_cell u hu)
      zero_df := fun addr ha1 ha2 => by mem_frame [hM.zero_df addr ha1 ha2]
      zero_rest := fun addr ha1 ha2 => by mem_frame [hM.zero_rest addr ha1 ha2] }

private theorem exec_trieCharLoop (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∀ (chars rest : List ℕ) (T : PTrie) (x : Data 26),
      LayoutInv inp x →
      TrieMem inp T x.mem →
      TreeInv inp.alphabetSize T →
      T.numStates + chars.length ≤ inp.maxS →
      x.regs rState = T.numStates →
      x.regs r4 < T.numStates →
      x.regs r3 = chars.length →
      x.regs r2 + (chars ++ rest).length ≤ inp.textBase →
      Block.HoldsList (x.regs r2) (chars ++ rest) x.mem →
      (∀ a ∈ chars, a < inp.alphabetSize) →
      ∃ y, ExecWithin w (.loop (.lt zero r3) trieCharStepCode) x y (19 * chars.length + 2) ∧
        TrieMem inp (T.insertChars (x.regs r4) chars).1 y.mem ∧
        y.regs rState = (T.insertChars (x.regs r4) chars).1.numStates ∧
        y.regs r4 = (T.insertChars (x.regs r4) chars).2 ∧
        y.regs r2 = x.regs r2 + chars.length ∧
        Block.HoldsList (y.regs r2) rest y.mem := by
  intro chars
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  induction chars with
  | nil =>
    intro rest T x hL hM _ _ hrS _ hr3 _ hhold _
    have hstop : ¬(Cond.lt zero r3).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr3, List.length_nil]; omega
    refine ⟨x, ExecWithin.loop_exit hstop, hM, hrS, rfl, by simp, ?_⟩
    simpa only [List.nil_append, Nat.add_zero] using hhold
  | cons a as ih =>
    intro rest T x hL hM hT hbud hrS hu_lt hr3 hptr_ub hhold hchars
    simp only [List.cons_append, List.length_cons, List.length_append] at hbud hr3 hptr_ub ⊢
    have hc : (Cond.lt zero r3).Holds x := by simp only [Cond.holds_lt, hL.h_zero, hr3]; omega
    have ha_lt : a < inp.alphabetSize := hchars a List.mem_cons_self
    obtain ⟨hm_a, hhold_tail⟩ := Block.holdsList_cons_iff.mp hhold
    simp only [List.append_eq] at hhold_tail
    have hu_maxS : x.regs r4 < inp.maxS := by omega
    have hrm_lt : x.regs r4 * inp.alphabetSize + a < inp.maxS * inp.alphabetSize :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu_maxS ha_lt
    have htrie_read :
        x.mem (inp.trieBase + (x.regs r4 * inp.alphabetSize + a)) = T.trie (x.regs r4) a := by
      rw [← Nat.add_assoc]; exact hM.trie_cell (x.regs r4) hu_maxS a ha_lt
    obtain ⟨hT_step, _, hub_step, _, hs_lt_step, _, _⟩ := stepChar_spec hT hu_lt ha_lt
    refine WP.exists_execWithin ?_
    refine WP.loop_iter hc ?_
    refine WP.cut (fun x₂ t₁ => t₁ ≤ 17 ∧
        LayoutInv inp x₂ ∧
        TrieMem inp (T.stepChar (x.regs r4) a).1 x₂.mem ∧
        x₂.regs rState = (T.stepChar (x.regs r4) a).1.numStates ∧
        x₂.regs r4 = (T.stepChar (x.regs r4) a).2 ∧
        x₂.regs r2 = x.regs r2 + 1 ∧ x₂.regs r3 = as.length ∧
        Block.HoldsList (x.regs r2 + 1) (as ++ rest) x₂.mem) ?_ ?_
    · unfold trieCharStepCode trieCharBranchCode
      by_cases h0 : T.trie (x.regs r4) a = 0
      · have hdu_le : T.depth (x.regs r4) < T.numStates :=
          lt_of_le_of_lt (depth_le_self hT _ hu_lt) hu_lt
        have hd_read : x.mem (inp.depthBase + x.regs r4) = T.depth (x.regs r4) :=
          hM.depth_cell (x.regs r4) hu_maxS
        wram_exec * [hm_a, htrie_read, h0, hrS, hd_read]
        have hM' := trieMem_stepChar_new hu_maxS ha_lt (by omega) h0 hM
        simp only [PTrie.stepChar, h0, ↓reduceIte] at hM' ⊢
        refine ⟨by regs_frame, by wram_simp; rw [← Nat.add_assoc]; exact hM', by wram_simp,
          by wram_simp, by wram_simp, by wram_simp [hr3], hhold_tail.frame fun addr ha1 ha2 => ?_⟩
        rw [List.length_append] at ha2
        mem_frame
      · wram_exec * [hm_a, htrie_read, h0]
        simp only [PTrie.stepChar, h0, ↓reduceIte]
        exact ⟨by regs_frame, hM, by wram_simp [hrS], by wram_simp, by wram_simp,
          by wram_simp [hr3], hhold_tail⟩
    · rintro x₂ t₁ ⟨ht₁, hL₂, hM₂, hx₂_rS, hx₂_r4, hx₂_r2, hx₂_r3, hhold₂⟩
      wram_call (ih rest _ x₂ hL₂ hM₂ hT_step (by omega) hx₂_rS (hx₂_r4 ▸ hs_lt_step)
          hx₂_r3 (by rw [hx₂_r2, List.length_append]; omega) (hx₂_r2 ▸ hhold₂)
          fun b hb => hchars b (List.mem_cons_of_mem a hb))
        with y ⟨hMy, hy_rS, hy_r4, hy_r2, hholdy⟩
      rw [hx₂_r4] at hMy hy_rS hy_r4
      exact ⟨by omega, hMy, hy_rS, hy_r4, by omega, hholdy⟩

private theorem exec_triePatLoop (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∀ (ps : List (List ℕ)) (T : PTrie) (x : Data 26),
      LayoutInv inp x →
      TrieMem inp T x.mem →
      TreeInv inp.alphabetSize T →
      T.numStates + totalPatternLen ps ≤ inp.maxS →
      x.regs rState = T.numStates →
      x.regs r1 = ps.length →
      x.regs r2 + (encodePatterns ps).length ≤ inp.textBase →
      Block.HoldsList (x.regs r2) (encodePatterns ps) x.mem →
      (∀ p ∈ ps, ∀ a ∈ p, a < inp.alphabetSize) →
      ∃ y, ExecWithin w (.loop (.lt zero r1) triePatStepCode) x y
          (19 * totalPatternLen ps + 11 * ps.length + 2) ∧
        TrieMem inp (ps.foldl PTrie.insertPat T) y.mem ∧
        y.regs rState = (ps.foldl PTrie.insertPat T).numStates
  | [], T, x, hL, hM, _, _, hrS, hr1, _, _, _ => by
    have hstop : ¬(Cond.lt zero r1).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr1, List.length_nil]; omega
    exact ⟨x, ExecWithin.loop_exit hstop, hM, hrS⟩
  | p :: ps, T, x, hL, hM, hT, hbud, hrS, hr1, hptr_ub, hhold, hps => by
    have hlo := layout_order inp
    have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
    dsimp only [encodePatterns] at hhold hptr_ub
    simp only [totalPatternLen_cons, List.length_cons, List.length_append, length_encodePatterns]
      at hbud hr1 hptr_ub ⊢
    have hc : (Cond.lt zero r1).Holds x := by simp only [Cond.holds_lt, hL.h_zero, hr1]; omega
    have hp_val : ∀ a ∈ p, a < inp.alphabetSize := hps p List.mem_cons_self
    obtain ⟨hm_plen, hhold_body⟩ := Block.holdsList_cons_iff.mp hhold
    obtain ⟨hT₁_inv, _, hub₁, hu₁_lt, _, _, _, _, _⟩ := insertChars_spec p T 0 hT hT.one_le hp_val
    have hu₁_maxS : (T.insertChars 0 p).2 < inp.maxS := by omega
    have hT₂_inv : TreeInv inp.alphabetSize (T.insertPat p) := by
      dsimp only [PTrie.insertPat]
      split_ifs with hp0
      · exact { hT₁_inv with
          term_zero := (Function.update_of_ne (by omega) _ _).trans hT₁_inv.term_zero
          term_oob := fun z hz =>
            (Function.update_of_ne (by dsimp only at hz; omega) _ _).trans
              (hT₁_inv.term_oob z hz) }
      · exact hT₁_inv
    refine WP.exists_execWithin ?_
    refine WP.loop_iter hc ?_
    unfold triePatStepCode
    wram_exec * [hm_plen]
    wram_call (exec_trieCharLoop inp w hw p (encodePatterns ps) T _ (by regs_frame)
        hM hT (by omega) (by wram_simp [hrS]) (Data.set_regs_self _ _ _ ▸ hT.one_le)
        (by wram_simp)
        (by
          wram_simp [List.length_append, length_encodePatterns]
          omega)
        (by wram_simp [hhold_body]) hp_val)
      framed with v₁ m₁ ⟨hM₂, hx₂_rS, hx₂_r4, hx₂_r2, hhold₂⟩
    rw [hx₂_r2] at hhold₂
    refine WP.cut (fun x₃ t₃ => t₃ ≤ 4 ∧
        LayoutInv inp x₃ ∧ TrieMem inp (T.insertPat p) x₃.mem ∧
        x₃.regs rState = (T.insertPat p).numStates ∧ x₃.regs r1 = ps.length ∧
        x₃.regs r2 = x.regs r2 + 1 + p.length ∧
        Block.HoldsList (x.regs r2 + 1 + p.length) (encodePatterns ps) x₃.mem) ?_ ?_
    · wram_exec * [triePatBranchCode, hx₂_r4, hr1]
      · simp only [PTrie.insertPat, hc, ↓reduceIte]
        refine ⟨by regs_frame, ?_, by wram_simp [hx₂_rS], by wram_simp, by wram_simp [hx₂_r2],
          hhold₂.frame fun addr ha1 ha2 => ?_⟩
        · wram_simp
          exact trieMem_insertPat_pos hu₁_maxS hM₂
        · rw [length_encodePatterns] at ha2
          mem_frame
      · simp only [PTrie.insertPat, hc, ↓reduceIte]
        exact ⟨by regs_frame, by wram_simp [hM₂], by wram_simp [hx₂_rS], by wram_simp,
          by wram_simp [hx₂_r2], by wram_simp [hhold₂]⟩
    · rintro x₃ t₃ ⟨ht₃, hL₃, hM₃, hx₃_rS, hx₃_r1, hx₃_r2, hhold₃⟩
      have hptr_ps : x.regs r2 + 1 + p.length + (encodePatterns ps).length ≤ inp.textBase := by
        rw [length_encodePatterns]
        omega
      wram_call (exec_triePatLoop inp w hw ps _ x₃ hL₃ hM₃ hT₂_inv
          (by
            dsimp only [PTrie.insertPat]
            split_ifs <;> (try dsimp only) <;> omega)
          hx₃_rS hx₃_r1 (hx₃_r2 ▸ hptr_ps) (hx₃_r2 ▸ hhold₃)
          fun q hq => hps q (List.mem_cons_of_mem p hq))
        with y ⟨hMy, hy_rS⟩
      exact ⟨by omega, hMy, hy_rS⟩

theorem exec_buildTrie (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 26)
    (hL : LayoutInv inp x) (hM : TrieMem inp PTrie.init x.mem) :
    ∃ y, ExecWithin w buildTrieCode x y
        (19 * inp.maxS + 11 * inp.patterns.length + 5) ∧
      LayoutInv inp y ∧
      TrieMem inp inp.trie y.mem := by
  have hlo := layout_order inp
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  refine WP.exists_execWithin ?_
  unfold buildTrieCode
  wram_exec *
  wram_call (exec_triePatLoop inp w hw inp.patterns PTrie.init _ (by regs_frame) hM
      (treeInv_init _) (by dsimp only [PTrie.init]; omega) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp [length_encodePatterns]; omega) (by wram_simp [hM.pats]) hvalid.1)
    framed with v m ⟨hMy, _⟩
  exact ⟨by omega, by regs_frame, by rwa [Input.trie_eq]⟩

end Cslib.Algorithms.WordRAM.AhoCorasick
