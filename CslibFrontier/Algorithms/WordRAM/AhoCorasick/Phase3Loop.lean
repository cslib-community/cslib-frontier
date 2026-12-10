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
# Phase 3b: BFS Inner/Outer Loops (`bfsBuildCode`)

Verifies `bfsBuildCode` (`Algorithm 3` and Section 6 of `[AhoCorasick1975]`): inner failure /
next-move / output-link expansion loops and the outer FIFO queue sweep from `PBFS.init` to
`inp.bfs`, running in at most `52 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7` instructions.

## Main results

* `Cslib.Algorithms.WordRAM.AhoCorasick.exec_bfsBuild`: end-to-end execution proof for Phase 3.
-/

public section

namespace Cslib.Algorithms.WordRAM.AhoCorasick

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Reg

private theorem fits_outBase_le {inp : Input} {w : ℕ} (hw : Fits w inp.wordBound) :
    Fits w inp.outBase ∧
    inp.trieBase + inp.maxS * inp.alphabetSize ≤ inp.outBase ∧
    inp.deltaBase + inp.maxS * inp.alphabetSize ≤ inp.outBase ∧
    inp.failBase + inp.maxS ≤ inp.outBase ∧
    inp.termBase + inp.maxS ≤ inp.outBase ∧
    inp.outHeadBase + inp.maxS ≤ inp.outBase ∧
    inp.outNextBase + inp.maxS ≤ inp.outBase ∧
    inp.queueBase + inp.maxS ≤ inp.outBase ∧
    inp.maxS ≤ inp.outBase ∧
    inp.maxS * inp.alphabetSize ≤ inp.outBase := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ := layout_order inp
  have hq : inp.queueBase + inp.maxS ≤ inp.outBase := h8.ge
  have hon : inp.outNextBase + inp.maxS ≤ inp.outBase :=
    h7.ge.trans ((Nat.le_add_right _ _).trans hq)
  have hoh : inp.outHeadBase + inp.maxS ≤ inp.outBase :=
    h6.ge.trans ((Nat.le_add_right _ _).trans hon)
  have htm : inp.termBase + inp.maxS ≤ inp.outBase :=
    h5.ge.trans ((Nat.le_add_right _ _).trans hoh)
  have hdp : inp.depthBase + inp.maxS ≤ inp.outBase :=
    h4.ge.trans ((Nat.le_add_right _ _).trans htm)
  have hf : inp.failBase + inp.maxS ≤ inp.outBase :=
    h3.ge.trans ((Nat.le_add_right _ _).trans hdp)
  have hd : inp.deltaBase + inp.maxS * inp.alphabetSize ≤ inp.outBase :=
    h2.ge.trans ((Nat.le_add_right _ _).trans hf)
  have ht : inp.trieBase + inp.maxS * inp.alphabetSize ≤ inp.outBase :=
    h1.ge.trans ((Nat.le_add_right _ _).trans hd)
  exact ⟨fits_of_le_outBase hw le_rfl, ht, hd, hf, htm, hoh, hon, hq,
    (Nat.le_add_left _ _).trans hq, (Nat.le_add_left _ _).trans hd⟩

private theorem exec_bfsInnerStore (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound)
    {r a s df qt : ℕ} {x₀ : Data 26}
    (ha : a < inp.alphabetSize) (hr_maxS : r < inp.maxS)
    (hs_maxS : s < inp.maxS) (hqt_maxS : qt < inp.maxS)
    (hL₀ : LayoutInv inp x₀)
    (hx₀_r2 : x₀.regs r2 = qt) (hx₀_r3 : x₀.regs r3 = r)
    (hx₀_r5 : x₀.regs r5 = a) (hx₀_r6 : x₀.regs r6 = s) (hx₀_r7 : x₀.regs r7 = df) :
    ∃ x_s, ExecWithin w bfsInnerStoreCode x₀ x_s 9 ∧
      x_s.regs r2 = qt + 1 ∧
      x_s.mem = Function.update
        (Function.update
          (Function.update x₀.mem (inp.deltaBase + (r * inp.alphabetSize + a)) s)
          (inp.failBase + s) df)
        (inp.queueBase + qt) s := by
  obtain ⟨hf_ob, _, hd_le, hf_le, _, _, _, hq_le, hm_le, _⟩ := fits_outBase_le hw
  obtain ⟨hf_m1, hf_m2, hf_m3⟩ := fits_matrix_cell hw hr_maxS ha hd_le
  have hf_f : Fits w (inp.failBase + s) := hf_ob.of_le (by omega)
  have hf_q : Fits w (inp.queueBase + qt) := hf_ob.of_le (by omega)
  have hf_qt1 : Fits w (qt + 1) := hf_ob.of_le (by omega)
  wram_exec * (disch := first | assumption | decide)
    [bfsInnerStoreCode, hx₀_r3, hx₀_r5, hx₀_r6, hx₀_r7, hx₀_r2]
  exact ⟨by wram_simp, by wram_simp⟩

private theorem exec_bfsInnerLink (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound)
    {s df ohdf tms : ℕ} {x_s : Data 26}
    (hdf_maxS : df < inp.maxS) (hs_maxS : s < inp.maxS)
    (hL_s : LayoutInv inp x_s)
    (hxs_r6 : x_s.regs r6 = s) (hxs_r7 : x_s.regs r7 = df)
    (hoh_xs : x_s.mem (inp.outHeadBase + df) = ohdf)
    (htm_xs : x_s.mem (inp.termBase + s) = tms) :
    ∃ x_m, ExecWithin w bfsInnerLinkCode x_s x_m 6 ∧
      x_m.regs rState = tms ∧ x_m.regs r7 = ohdf ∧
      x_m.mem = Function.update x_s.mem (inp.outNextBase + s) ohdf := by
  obtain ⟨hf_ob, _, _, _, htm_le, hoh_le, hon_le, _, _, _⟩ := fits_outBase_le hw
  have hne_tm_on : inp.termBase + s ≠ inp.outNextBase + s := by
    have := layout_order inp
    omega
  have hf_oh : Fits w (inp.outHeadBase + df) := hf_ob.of_le (by omega)
  have hf_on : Fits w (inp.outNextBase + s) := hf_ob.of_le (by omega)
  have hf_tm : Fits w (inp.termBase + s) := hf_ob.of_le (by omega)
  wram_exec * (disch := first | assumption | decide)
    [bfsInnerLinkCode, hxs_r6, hxs_r7, hoh_xs, htm_xs, hne_tm_on]
  exact ⟨by wram_simp, by wram_simp, by wram_simp⟩

private theorem exec_bfsInnerStep (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) {qh r fr a : ℕ} {B : PBFS} {x : Data 26}
    (ha : a < inp.alphabetSize) (hL : LayoutInv inp x) (hM : BFSMem inp inp.trie B x.mem)
    (hinv : InnerLoopInv inp.patterns inp.alphabetSize inp.trie qh r fr a B)
    (hr2 : x.regs r2 = B.qTail) (hr3 : x.regs r3 = r)
    (hr4 : x.regs r4 = fr) (hr5 : x.regs r5 = a) :
    ∃ x₁, ExecWithin w bfsInnerStepCode x x₁ 29 ∧
      BFSMem inp inp.trie (PBFS.innerStep inp.trie r fr B a) x₁.mem ∧
      x₁.regs r2 = (PBFS.innerStep inp.trie r fr B a).qTail ∧
      x₁.regs r5 = a + 1 := by
  obtain ⟨hT, hT_maxS, _, _, _⟩ := inp.trie_spec hvalid
  obtain ⟨hf_ob, ht_le, hd_le, _, _, hoh_le, _, _, _, hma_le⟩ := fits_outBase_le hw
  have hqh_lt : qh < B.qTail := by linarith [hinv.qHead_eq, hinv.qHead_le]
  have hr_lt : r < inp.trie.numStates := hinv.r_eq ▸ (hinv.q_bounds qh hqh_lt).2
  have hr_maxS : r < inp.maxS := lt_of_lt_of_le hr_lt hT_maxS
  have hfr_lt : fr < inp.trie.numStates := by
    have hfexp := hinv.fr_mem
    simp only [PBFS.expAt, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hfexp
    rcases hfexp with rfl | ⟨i, hi, rfl⟩
    · exact hT.one_le
    · exact (hinv.q_bounds i (lt_trans hi hqh_lt)).2
  have hfr_maxS : fr < inp.maxS := lt_of_lt_of_le hfr_lt hT_maxS
  have ht_read : x.mem (inp.trieBase + (r * inp.alphabetSize + a)) = inp.trie.trie r a := by
    rw [← Nat.add_assoc]; exact hM.trie_cell r hr_maxS a ha
  have hd_read : x.mem (inp.deltaBase + (fr * inp.alphabetSize + a)) = B.delta fr a := by
    rw [← Nat.add_assoc]; exact hM.delta_cell fr hfr_maxS a ha
  have hdf_lt : B.delta fr a < inp.trie.numStates :=
    mem_disc_lt hT.one_le hinv.q_bounds (hinv.delta_exp fr hinv.fr_mem a ha).1
  have hdf_maxS : B.delta fr a < inp.maxS := lt_of_lt_of_le hdf_lt hT_maxS
  obtain ⟨hf_t1, hf_t2, hf_t3⟩ := fits_matrix_cell hw hr_maxS ha ht_le
  obtain ⟨hf_d1, hf_d2, hf_d3⟩ := fits_matrix_cell hw hfr_maxS ha hd_le
  obtain ⟨_, _, hf_rd3⟩ := fits_matrix_cell hw hr_maxS ha hd_le
  have hf_a1 : Fits w (a + 1) := hf_ob.of_le <|
    (Nat.le_mul_of_pos_left inp.alphabetSize (Nat.zero_lt_of_lt hr_maxS)).trans' ha |>.trans hma_le
  unfold bfsInnerStepCode
  set s := inp.trie.trie r a with hs
  set df := B.delta fr a with hdf
  wram_exec * (disch := first | assumption | decide) [hr3, hr4, hr5, ht_read, hd_read]
  · have hs_maxS : s < inp.maxS := lt_of_lt_of_le (hT.trie_lt r hr_lt a ha) hT_maxS
    have hqt_maxS : B.qTail < inp.maxS :=
      lt_of_lt_of_le (qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj) hT_maxS
    wram_call (exec_bfsInnerStore (s := s) (df := df) inp w hw ha hr_maxS hs_maxS hqt_maxS
        (by regs_frame) (by wram_simp [hr2]) (by wram_simp [hr3]) (by wram_simp [hr5])
        (by wram_simp) (by wram_simp)) framed with v_s m_s ⟨hxs_r2, hxs_mem⟩
    have hlo := layout_order inp
    have hrm_r := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hr_maxS ha
    have hoh_xs : m_s (inp.outHeadBase + df) = B.outHead df := by
      simpa (disch := omega) only [hxs_mem, Function.update_of_ne] using
        hM.outHead_cell df hdf_maxS
    have htm_xs : m_s (inp.termBase + s) = inp.trie.isTerm s := by
      simpa (disch := omega) only [hxs_mem, Function.update_of_ne] using
        hM.term_cell s hs_maxS
    wram_call (exec_bfsInnerLink (ohdf := B.outHead df) (tms := inp.trie.isTerm s)
        inp w hw hdf_maxS hs_maxS (by regs_frame)
        (by wram_simp) (by wram_simp) (by wram_simp [hoh_xs]) (by wram_simp [htm_xs]))
      framed with v_m m_m ⟨hxm_rS, hxm_r7, hxm_mem⟩
    have hf_ohs : Fits w (inp.outHeadBase + s) := hf_ob.of_le (by omega)
    have hs_pos : 0 < s := hc
    clear hc hlo
    wram_exec * (disch := first | assumption | decide) [hxm_rS, hxm_r7, hr5]
    all_goals
      have hM' := bfsMem_of_enqueue (fval := df) (onval := B.outHead df)
        (ohval := if 0 < inp.trie.isTerm s then s else B.outHead df) hr_maxS ha hs_maxS hM
      simp only [PBFS.innerStep, ← hs, ← hdf, hs_pos, hc, ↓reduceIte] at hM' ⊢
      exact ⟨by wram_simp [hxm_mem, hxs_mem, hM'], by wram_simp [hxs_r2], by wram_simp⟩
  · simp only [PBFS.innerStep, ← hs, ← hdf, hc, ↓reduceIte]
    exact ⟨by wram_simp [bfsMem_of_set_delta hr_maxS ha hM], by wram_simp [hr2], by wram_simp [hr5]⟩

private theorem exec_bfsInnerLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∀ (qh r fr k a : ℕ) (B : PBFS) (x : Data 26),
      a + k = inp.alphabetSize →
      LayoutInv inp x →
      BFSMem inp inp.trie B x.mem →
      InnerLoopInv inp.patterns inp.alphabetSize inp.trie qh r fr a B →
      x.regs r1 = B.qHead →
      x.regs r2 = B.qTail →
      x.regs r3 = r →
      x.regs r4 = fr →
      x.regs r5 = a →
      ∃ y, ExecWithin w (.loop (.lt r5 sigma) bfsInnerStepCode) x y (31 * k + 2) ∧
        BFSMem inp inp.trie (PBFS.innerLoop inp.trie r fr k a B) y.mem ∧
        y.regs r1 = (PBFS.innerLoop inp.trie r fr k a B).qHead ∧
        y.regs r2 = (PBFS.innerLoop inp.trie r fr k a B).qTail := by
  intro qh r fr k
  obtain ⟨hT, _, _, _, hterm⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  induction k with
  | zero =>
    intro a B x hak hL hM _ hr1 hr2 _ _ hr5
    have hstop : ¬(Cond.lt r5 sigma).Holds x := by
      simp only [Cond.holds_lt, hr5, hL.h_sigma]; omega
    exact ⟨x, ExecWithin.loop_exit hstop, hM, hr1, hr2⟩
  | succ k ih =>
    intro a B x hak hL hM hinv hr1 hr2 hr3 hr4 hr5
    have ha : a < inp.alphabetSize := by omega
    have hc : (Cond.lt r5 sigma).Holds x := by simpa only [Cond.holds_lt, hr5, hL.h_sigma] using ha
    have hinv_next := innerStep_spec hT hchar hterm ha hinv
    have hqh_step : (PBFS.innerStep inp.trie r fr B a).qHead = B.qHead := by
      dsimp only [PBFS.innerStep]; split_ifs <;> rfl
    refine WP.exists_execWithin ?_
    refine WP.loop_iter hc ?_
    wram_call (exec_bfsInnerStep inp w hvalid hw ha hL hM hinv hr2 hr3 hr4 hr5)
      framed with v₁ m₁ ⟨hM₁, hx₁_r2, hx₁_r5⟩
    wram_call (ih (a + 1) (PBFS.innerStep inp.trie r fr B a) _ (by omega) (by regs_frame)
        (by wram_simp [hM₁]) hinv_next (by wram_simp [hr1, hqh_step]) (by wram_simp [hx₁_r2])
        (by wram_simp [hr3]) (by wram_simp [hr4]) (by wram_simp [hx₁_r5]))
      framed with v₂ m₂ ⟨hMy, hy_r1, hy_r2⟩
    exact ⟨by omega, hMy, hy_r1, hy_r2⟩

private theorem exec_bfsOuterLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∀ (fuel : ℕ) (B : PBFS) (x : Data 26),
      LayoutInv inp x →
      BFSMem inp inp.trie B x.mem →
      BFSInv inp.patterns inp.alphabetSize inp.trie B →
      inp.trie.numStates ≤ B.qHead + fuel →
      x.regs r1 = B.qHead →
      x.regs r2 = B.qTail →
      ∃ y, ExecWithin w (.loop (.lt r1 r2) bfsOuterStepCode) x y
          ((31 * inp.alphabetSize + 10) * fuel + 2) ∧
        BFSMem inp inp.trie (PBFS.outerLoop inp.trie inp.alphabetSize fuel B) y.mem := by
  intro fuel
  obtain ⟨hT, hT_maxS, _, _, hterm⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  obtain ⟨hf_ob, _, _, hf_le, _, _, _, hq_le, hm_le, _⟩ := fits_outBase_le hw
  induction fuel with
  | zero =>
    intro B x hL hM hinv hfuel hr1 hr2
    have hqt : B.qTail < inp.trie.numStates := qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj
    have hstop : ¬(Cond.lt r1 r2).Holds x := by
      simp only [Cond.holds_lt, hr1, hr2]; omega
    exact ⟨x, ExecWithin.loop_exit hstop, hM⟩
  | succ fuel ih =>
    intro B x hL hM hinv hfuel hr1 hr2
    dsimp only [PBFS.outerLoop]
    by_cases hlt : B.qHead < B.qTail
    · simp only [hlt, ↓reduceIte]
      have hc : (Cond.lt r1 r2).Holds x := by simpa only [Cond.holds_lt, hr1, hr2] using hlt
      set qh := B.qHead
      set r := B.queue qh
      set fr := B.fail r
      obtain ⟨_, hr_lt⟩ := hinv.q_bounds qh hlt
      have hr_maxS : r < inp.maxS := lt_of_lt_of_le hr_lt hT_maxS
      have hqt_lt : B.qTail < inp.trie.numStates :=
        qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj
      have hqh_maxS : qh < inp.maxS := lt_of_lt_of_le (lt_trans hlt hqt_lt) hT_maxS
      have hInner₀ := innerLoopInv_of_bfsInv hT hinv hlt
      have hq_read : x.mem (inp.queueBase + qh) = r := hM.queue_cell qh hqh_maxS
      have hf_read : x.mem (inp.failBase + r) = fr := hM.fail_cell r hr_maxS
      obtain ⟨hinv₂, hqh₂⟩ := outerStep_spec hT hchar hterm hinv hlt
      refine WP.exists_execWithin ?_
      refine WP.loop_iter hc ?_
      have hf_q : Fits w (inp.queueBase + qh) := hf_ob.of_le (by omega)
      have hf_qh1 : Fits w (qh + 1) := hf_ob.of_le (by omega)
      have hf_f : Fits w (inp.failBase + r) := hf_ob.of_le (by omega)
      have hf_0 : Fits w 0 := hf_ob.of_le (Nat.zero_le _)
      unfold bfsOuterStepCode
      wram_exec * (disch := first | assumption | decide) [hr1, hq_read, hf_read]
      set B₁ : PBFS := { B with qHead := qh + 1 }
      wram_call (exec_bfsInnerLoop inp w hvalid hw qh r fr inp.alphabetSize 0 B₁ _ (Nat.zero_add _)
          (by regs_frame) { hM with } hInner₀
          (by wram_simp [B₁]) (by wram_simp [hr2, B₁])
          (by wram_simp) (by wram_simp) (by wram_simp))
        framed with v₂ m₂ ⟨hM₂, hx₂_r1, hx₂_r2⟩
      wram_call (ih _ _ (by regs_frame) (by wram_simp [hM₂, r, fr, qh]) hinv₂ (by linarith [hqh₂])
          (by wram_simp [hx₂_r1, r, fr, qh]) (by wram_simp [hx₂_r2, r, fr, qh]))
        framed with v₃ m₃ hMy
      refine ⟨?_, hMy⟩
      rw [Nat.mul_succ]
      omega
    · simp only [hlt, ↓reduceIte]
      have hstop : ¬(Cond.lt r1 r2).Holds x := by
        simpa only [Cond.holds_lt, hr1, hr2] using hlt
      exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hM⟩

theorem exec_bfsBuild (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 26)
    (hL : LayoutInv inp x) (hM : TrieMem inp inp.trie x.mem) :
    ∃ y, ExecWithin w bfsBuildCode x y
        (52 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7) ∧
      LayoutInv inp y ∧
      BFSMem inp inp.trie inp.bfs y.mem := by
  obtain ⟨hT, hT_maxS, _, _, hterm⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  have h1_maxS : 1 ≤ inp.maxS := by
    have := (layout_order inp).1
    omega
  obtain ⟨hBFS₀, hqh₀⟩ := bfsInv_rootLoop hT hchar hterm
  have hf_0 : Fits w 0 := fits_of_le_outBase hw (Nat.zero_le _)
  unfold bfsBuildCode
  wram_exec * (disch := first | assumption | decide)
  wram_call (exec_bfsRootLoop inp w hvalid hw inp.alphabetSize 0 PBFS.init _ (Nat.zero_add _)
      (by regs_frame) (bfsMem_init hM) (rootLoopInv_init hT)
      (by wram_simp) (by wram_simp; rfl) (by wram_simp))
    framed with v₁ m₁ ⟨hL₁, hM₁, hx₁_r2⟩
  wram_call (exec_bfsOuterLoop inp w hvalid hw inp.trie.numStates _ _ (by regs_frame)
      (by wram_simp [hM₁]) hBFS₀ (by rw [hqh₀]; omega) (by wram_simp [hqh₀])
      (by wram_simp [hx₁_r2]))
    framed with v₂ m₂ hMy
  rw [Input.bfs_eq]
  exact ⟨by
    linarith [Nat.mul_le_mul_left inp.alphabetSize hT_maxS,
      Nat.mul_le_mul_right inp.alphabetSize h1_maxS], by regs_frame, hMy⟩

end Cslib.Algorithms.WordRAM.AhoCorasick
