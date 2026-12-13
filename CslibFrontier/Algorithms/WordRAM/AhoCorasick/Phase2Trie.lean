/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase1Setup
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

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

private theorem layout_le (inp : Input) :
    5 + (encodePatterns inp.patterns).length ≤ inp.textBase ∧
    inp.textBase + inp.text.length ≤ inp.trieBase ∧
    inp.trieBase + inp.maxS * inp.alphabetSize ≤ inp.deltaBase ∧
    inp.deltaBase ≤ inp.depthBase ∧
    inp.depthBase + inp.maxS ≤ inp.termBase ∧
    inp.termBase + inp.maxS ≤ inp.outHeadBase ∧
    inp.outHeadBase ≤ inp.outBase := by
  obtain ⟨_, h_text, h_trie, h_delta, h_fail, h_depth, h_term, h_outHead, h_outNext, h_queue,
    h_out⟩ := layout_order inp
  exact ⟨Nat.le_of_eq (by rw [length_encodePatterns, ← Nat.add_assoc, h_text]),
    Nat.le_of_eq h_trie.symm, Nat.le_of_eq h_delta.symm,
    (h_fail ▸ Nat.le_add_right _ _).trans (h_depth ▸ Nat.le_add_right _ _),
    Nat.le_of_eq h_term.symm, Nat.le_of_eq h_outHead.symm,
    (h_outNext ▸ Nat.le_add_right _ _).trans
      ((h_queue ▸ Nat.le_add_right _ _).trans (h_out ▸ Nat.le_add_right _ _))⟩

private theorem trie_cell_lt_delta {inp : Input} {u c : ℕ}
    (hu : u < inp.maxS) (hc : c < inp.alphabetSize) :
    inp.trieBase + u * inp.alphabetSize + c < inp.deltaBase := by
  rw [Nat.add_assoc]
  exact (Nat.add_lt_add_left (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc) _).trans_le
    (layout_le inp).2.2.1

private theorem trieMem_of_eq {inp : Input} {T T' : PTrie} {mem mem' : ℕ → ℕ}
    (hM : TrieMem inp T mem) (hp : ∀ a < inp.trieBase, mem' a = mem a)
    (htr : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
      mem' (inp.trieBase + u * inp.alphabetSize + c) = T'.trie u c)
    (hd : ∀ u < inp.maxS, mem' (inp.depthBase + u) = T'.depth u)
    (htm : ∀ u < inp.maxS, mem' (inp.termBase + u) = T'.isTerm u)
    (hz1 : ∀ a, inp.deltaBase ≤ a → a < inp.depthBase → mem' a = mem a)
    (hz2 : ∀ a, inp.outHeadBase ≤ a → a < inp.outBase → mem' a = mem a) :
    TrieMem inp T' mem' := by
  obtain ⟨h_pt, h_tt, _, _, _, _, _⟩ := layout_le inp
  exact
    { pats := hM.pats.frame fun _ _ h2 =>
        hp _ (Nat.lt_of_lt_of_le h2 (h_pt.trans ((Nat.le_add_right _ _).trans h_tt)))
      txt := hM.txt.frame fun _ _ h2 => hp _ (Nat.lt_of_lt_of_le h2 h_tt)
      trie_cell := htr, depth_cell := hd, term_cell := htm
      zero_df := fun a h1 h2 => (hz1 a h1 h2).trans (hM.zero_df a h1 h2)
      zero_rest := fun a h1 h2 => (hz2 a h1 h2).trans (hM.zero_rest a h1 h2) }

private theorem trieMem_stepChar_new {inp : Input} {T : PTrie} {mem : ℕ → ℕ}
    {u₀ a : ℕ} (hu₀ : u₀ < inp.maxS) (ha : a < inp.alphabetSize)
    (hs : T.numStates < inp.maxS) (h0 : T.trie u₀ a = 0) (hM : TrieMem inp T mem) :
    TrieMem inp (T.stepChar u₀ a).1
      (Function.update
        (Function.update mem (inp.trieBase + u₀ * inp.alphabetSize + a) T.numStates)
        (inp.depthBase + T.numStates) (T.depth u₀ + 1)) := by
  obtain ⟨_, _, h_td_le, h_dd, h_dt_le, h_to_le, _⟩ := layout_le inp
  have h_td := trie_cell_lt_delta hu₀ ha
  have h_dt : inp.depthBase + T.numStates < inp.termBase :=
    (Nat.add_lt_add_left hs _).trans_le h_dt_le
  have h_tr_d : inp.trieBase ≤ inp.depthBase := ((Nat.le_add_right _ _).trans h_td_le).trans h_dd
  have h_ad : inp.depthBase ≤ inp.depthBase + T.numStates := Nat.le_add_right _ _
  have hupd {x : ℕ} (h1 : x ≠ inp.depthBase + T.numStates)
      (h2 : x ≠ inp.trieBase + u₀ * inp.alphabetSize + a) :
      Function.update (Function.update mem (inp.trieBase + u₀ * inp.alphabetSize + a) T.numStates)
        (inp.depthBase + T.numStates) (T.depth u₀ + 1) x = mem x := by
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  have hgt_tb {x : ℕ} (h : inp.termBase ≤ x) :=
    hupd (Nat.ne_of_gt (Nat.lt_of_lt_of_le h_dt h))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le h_td
        (h_dd.trans ((Nat.le_add_right _ _).trans (h_dt_le.trans h)))))
  dsimp only [PTrie.stepChar]
  simp only [h0, ↓reduceIte]
  exact trieMem_of_eq hM
    (fun _ h => hupd (Nat.ne_of_lt (Nat.lt_of_lt_of_le h (h_tr_d.trans h_ad)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
    (fun u hu c hc => by
      dsimp only
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (trie_cell_lt_delta hu hc)
        (h_dd.trans h_ad))), Nat.add_assoc inp.trieBase (u₀ * inp.alphabetSize)]
      exact read_update_matrix_cell hc ha (hM.trie_cell u hu c hc))
    (fun u hu => read_update_array_cell <| by
      rw [Function.update_of_ne
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le h_td (h_dd.trans (Nat.le_add_right _ _))))]
      exact hM.depth_cell u hu)
    (fun u hu => (hgt_tb (Nat.le_add_right _ _)).trans (hM.term_cell u hu))
    (fun _ h1 h2 => hupd (Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 h_ad))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le h_td h1)))
    (fun _ h1 _ => hgt_tb (((Nat.le_add_right _ _).trans h_to_le).trans h1))

private theorem trieMem_insertPat_pos {inp : Input} {T : PTrie} {mem : ℕ → ℕ}
    {u₁ : ℕ} (hu₁ : u₁ < inp.maxS) (hM : TrieMem inp T mem) :
    TrieMem inp { T with isTerm := Function.update T.isTerm u₁ 1 }
      (Function.update mem (inp.termBase + u₁) 1) := by
  obtain ⟨_, _, h_td, h_dd, h_dt, h_to, _⟩ := layout_le inp
  have hd : inp.depthBase ≤ inp.termBase + u₁ :=
    ((Nat.le_add_right _ _).trans h_dt).trans (Nat.le_add_right _ _)
  have hlt {x : ℕ} (h : x < inp.termBase + u₁) := Function.update_of_ne (Nat.ne_of_lt h) 1 mem
  exact trieMem_of_eq hM
    (fun _ h => hlt (Nat.lt_of_lt_of_le h
      ((((Nat.le_add_right _ _).trans h_td).trans h_dd).trans hd)))
    (fun u hu c hc => (hlt (Nat.lt_of_lt_of_le (trie_cell_lt_delta hu hc)
      (h_dd.trans hd))).trans (hM.trie_cell u hu c hc))
    (fun u hu => (hlt (Nat.lt_of_lt_of_le ((Nat.add_lt_add_left hu _).trans_le h_dt)
      (Nat.le_add_right _ _))).trans (hM.depth_cell u hu))
    (fun u hu => read_update_array_cell (hM.term_cell u hu))
    (fun _ _ h2 => hlt (Nat.lt_of_lt_of_le h2 hd))
    (fun _ h1 _ => Function.update_of_ne
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le ((Nat.add_lt_add_left hu₁ _).trans_le h_to) h1)) 1 mem)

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
        LayoutInv inp y ∧
        TrieMem inp (T.insertChars (x.regs r4) chars).1 y.mem ∧
        y.regs rState = (T.insertChars (x.regs r4) chars).1.numStates ∧
        y.regs r4 = (T.insertChars (x.regs r4) chars).2 ∧
        y.regs r2 = x.regs r2 + chars.length ∧
        y.regs r1 = x.regs r1 ∧
        Block.HoldsList (y.regs r2) rest y.mem := by
  intro chars
  have ⟨h_text_out, h_trie_out, h_depth_out, h_text_trie, h_trie_depth⟩ :
      inp.textBase ≤ inp.outBase ∧ inp.trieBase + inp.maxS * inp.alphabetSize ≤ inp.outBase ∧
      inp.depthBase + inp.maxS ≤ inp.outBase ∧ inp.textBase ≤ inp.trieBase ∧
      inp.trieBase + inp.maxS * inp.alphabetSize ≤ inp.depthBase := by
    obtain ⟨_, h_tt, h_td, h_dd, h_dt, h_to, h_oo⟩ := layout_le inp
    have h_d_o := h_dt.trans ((Nat.le_add_right _ _).trans (h_to.trans h_oo))
    have h_t_d := h_td.trans h_dd
    have h_tr_o := h_t_d.trans ((Nat.le_add_right _ _).trans h_d_o)
    exact ⟨((Nat.le_add_right _ _).trans h_tt).trans ((Nat.le_add_right _ _).trans h_tr_o),
      h_tr_o, h_d_o, (Nat.le_add_right _ _).trans h_tt, h_t_d⟩
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  induction chars with
  | nil =>
    intro rest T x hL hM _ _ hrS _ hr3 _ hhold _
    have hstop : ¬(Cond.lt zero r3).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr3, List.length_nil]; omega
    refine ⟨x, ExecWithin.loop_exit hstop, hL, hM, hrS, rfl, by simp, rfl, ?_⟩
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
        x₂.regs r2 = x.regs r2 + 1 ∧ x₂.regs r3 = as.length ∧ x₂.regs r1 = x.regs r1 ∧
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
          by wram_simp, by wram_simp, by wram_simp [hr3], by wram_simp,
          hhold_tail.frame fun addr ha1 ha2 => ?_⟩
        rw [List.length_append] at ha2
        wram_simp
      · wram_exec * [hm_a, htrie_read, h0]
        simp only [PTrie.stepChar, h0, ↓reduceIte]
        exact ⟨by regs_frame, hM, by wram_simp [hrS], by wram_simp, by wram_simp,
          by wram_simp [hr3], by wram_simp, hhold_tail⟩
    · rintro x₂ t₁ ⟨ht₁, hL₂, hM₂, hx₂_rS, hx₂_r4, hx₂_r2, hx₂_r3, hx₂_r1, hhold₂⟩
      wram_call (ih rest _ x₂ hL₂ hM₂ hT_step (by omega) hx₂_rS (hx₂_r4 ▸ hs_lt_step)
          hx₂_r3 (by rw [hx₂_r2, List.length_append]; omega) (hx₂_r2 ▸ hhold₂)
          fun b hb => hchars b (List.mem_cons_of_mem a hb))
        with y ⟨hLy, hMy, hy_rS, hy_r4, hy_r2, hy_r1, hholdy⟩
      rw [hx₂_r4] at hMy hy_rS hy_r4
      exact ⟨by omega, hLy, hMy, hy_rS, hy_r4, by omega, hy_r1.trans hx₂_r1, hholdy⟩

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
        LayoutInv inp y ∧
        TrieMem inp (ps.foldl PTrie.insertPat T) y.mem ∧
        y.regs rState = (ps.foldl PTrie.insertPat T).numStates
  | [], T, x, hL, hM, _, _, hrS, hr1, _, _, _ =>
    ⟨x, ExecWithin.loop_exit (by
      simp only [Cond.holds_lt, hL.h_zero, hr1, List.length_nil, Nat.not_lt_zero,
        not_false_eq_true]),
      hL, hM, hrS⟩
  | p :: ps, T, x, hL, hM, hT, hbud, hrS, hr1, hptr_ub, hhold, hps => by
    obtain ⟨_, h_tt, h_td, h_dd, h_dt, h_to, h_oo⟩ := layout_le inp
    have h_text_term : inp.textBase ≤ inp.termBase := ((Nat.le_add_right _ _).trans h_tt).trans
      ((((Nat.le_add_right _ _).trans h_td).trans h_dd).trans ((Nat.le_add_right _ _).trans h_dt))
    have h_term_out : inp.termBase + inp.maxS ≤ inp.outBase := h_to.trans h_oo
    have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
    dsimp only [encodePatterns] at hhold hptr_ub
    simp only [totalPatternLen_cons, List.length_cons, List.length_append, length_encodePatterns]
      at hbud hr1 hptr_ub ⊢
    have hc : (Cond.lt zero r1).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr1, Nat.zero_lt_succ]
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
            (Function.update_of_ne (Nat.ne_of_gt (lt_of_lt_of_le hu₁_lt hz)) _ _).trans
              (hT₁_inv.term_oob z hz) }
      · exact hT₁_inv
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    unfold triePatStepCode
    wram_exec * [hm_plen]
    wram_call (exec_trieCharLoop inp w hw p (encodePatterns ps) T _ (by regs_frame)
        hM hT (by omega) (by wram_simp [hrS]) (Data.set_regs_self _ _ _ ▸ hT.one_le)
        (by wram_simp)
        (by
          wram_simp [List.length_append, length_encodePatterns]
          omega)
        (by wram_simp [hhold_body]) hp_val)
      with x₂ ⟨hL₂, hM₂, hx₂_rS, hx₂_r4, hx₂_r2, hx₂_r1, hhold₂⟩
    wram_simp at hM₂ hx₂_rS hx₂_r4 hx₂_r2 hx₂_r1
    rw [hr1] at hx₂_r1
    rw [hx₂_r2] at hhold₂
    refine WP.cut (fun x₃ t₃ => t₃ ≤ 4 ∧ LayoutInv inp x₃ ∧ TrieMem inp (T.insertPat p) x₃.mem ∧
        x₃.regs rState = (T.insertPat p).numStates ∧ x₃.regs r1 = ps.length ∧
        x₃.regs r2 = x.regs r2 + 1 + p.length ∧
        Block.HoldsList (x.regs r2 + 1 + p.length) (encodePatterns ps) x₃.mem) ?_ ?_
    · wram_exec * [triePatBranchCode, hx₂_r4, hx₂_r1]
      · simp only [PTrie.insertPat, hc, ↓reduceIte]
        refine ⟨by regs_frame, ?_, by wram_simp [hx₂_rS], by wram_simp, by wram_simp [hx₂_r2],
          hhold₂.frame fun addr ha1 ha2 => ?_⟩
        · wram_simp
          exact trieMem_insertPat_pos hu₁_maxS hM₂
        · rw [length_encodePatterns] at ha2
          wram_simp
      · simp only [PTrie.insertPat, hc, ↓reduceIte]
        exact ⟨by regs_frame, by wram_simp [hM₂], by wram_simp [hx₂_rS], by wram_simp,
          by wram_simp [hx₂_r2], by wram_simp [hhold₂]⟩
    · rintro x₃ t₃ ⟨ht₃, hL₃, hM₃, hx₃_rS, hx₃_r1, hx₃_r2, hhold₃⟩
      have hnum : (T.insertPat p).numStates = (T.insertChars 0 p).1.numStates := by
        dsimp only [PTrie.insertPat]
        split_ifs <;> rfl
      wram_call (exec_triePatLoop inp w hw ps _ x₃ hL₃ hM₃ hT₂_inv (by omega)
          hx₃_rS hx₃_r1
          (hx₃_r2 ▸ by
            rw [length_encodePatterns]
            omega)
          (hx₃_r2 ▸ hhold₃)
          fun q hq => hps q (List.mem_cons_of_mem p hq))
        with y ⟨hLy, hMy, hy_rS⟩
      exact ⟨by omega, hLy, hMy, hy_rS⟩

theorem exec_buildTrie (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 26)
    (hL : LayoutInv inp x) (hM : TrieMem inp PTrie.init x.mem) :
    ∃ y, ExecWithin w buildTrieCode x y
        (19 * inp.maxS + 11 * inp.patterns.length + 5) ∧
      LayoutInv inp y ∧
      TrieMem inp inp.trie y.mem := by
  have hmaxS : inp.maxS = totalPatternLen inp.patterns + 1 := (layout_order inp).1
  have ⟨h_pt, h_1_out⟩ :
      5 + (encodePatterns inp.patterns).length ≤ inp.textBase ∧ 1 ≤ inp.outBase := by
    obtain ⟨h_pt, h_tt, h_td, h_dd, h_dt, h_to, h_oo⟩ := layout_le inp
    exact ⟨h_pt, (((Nat.le_add_left 1 4).trans (Nat.le_add_right 5 _)).trans h_pt).trans
      (((Nat.le_add_right _ _).trans h_tt).trans (((Nat.le_add_right _ _).trans h_td).trans
        (h_dd.trans (((Nat.le_add_right _ _).trans h_dt).trans
          (((Nat.le_add_right _ _).trans h_to).trans h_oo)))))⟩
  have hf_ob : Fits w inp.outBase := fits_of_le_outBase hw (Nat.le_refl _)
  unfold buildTrieCode
  wram_exec *
  wram_call (exec_triePatLoop inp w hw inp.patterns PTrie.init _ (by regs_frame) hM
      (treeInv_init _) (by dsimp only [PTrie.init]; omega) (by wram_simp [PTrie.init])
      (by wram_simp)
      (by
        wram_simp
        exact h_pt)
      (by wram_simp [hM.pats]) hvalid.1)
    with y ⟨hLy, hMy, _⟩
  exact ⟨by omega, hLy, by rwa [Input.trie_eq]⟩

end Cslib.Algorithms.WordRAM.AhoCorasick
