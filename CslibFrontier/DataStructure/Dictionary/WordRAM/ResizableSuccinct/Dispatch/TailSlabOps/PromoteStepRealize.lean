/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.PromoteRead
import CslibFrontier.Tactic.ValidProg

/-!
# `RealizesBounded` and `ValidProg` Certificates for `compPromoteStepGenProg`

Certifies `realizesBounded_compPromoteStep` and `validProg_compPromoteStep` for a single promotion
step.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind prog_runClient_state_bind prog_clientResult_pure
attribute [local simp] prog_runClient_state_pure
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_runClient_state_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_runClient_state_write
attribute [local simp] prog_memoryCost_write
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

private def CompPromoteReadGMPre (w : ℕ) :
    ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, metaBase), b), k), s =>
    ∃ U V N m_cap itemBase s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      PromoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix ∧
      compGmAt metaBase U w N s.mem =
        gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem

private theorem compPromoteMoveItems_meta_frame
    {metaBase itemBase U V w N : ℕ}
    (hw : 0 < w) (h_order : metaBase + offCompItems U w N ≤ itemBase)
    (b d_u d_top d_last : ℕ)
    (s sm : Memory.State) (hsm : sm = (Memory.spec 0).clientState s
      (compPromoteMoveItemsProg (((mkCompParams U V w N, itemBase), b), (d_u, (d_top, d_last))))) :
    sm.frontier = s.frontier ∧
    compGmAt metaBase U w N sm.mem = compGmAt metaBase U w N s.mem ∧
    compTDAt metaBase U w N sm.mem = compTDAt metaBase U w N s.mem ∧
    compDTAt metaBase U w N sm.mem = compDTAt metaBase U w N s.mem := by
  let s1 := (Memory.spec 0).clientState s
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_top, d_u)))
  let s2 := (Memory.spec 0).clientState s1
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_last, d_top)))
  have hsm_eq : sm = (Memory.spec 0).clientState s2
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b, d_last))) := by
    rw [hsm]; dsimp only [compPromoteMoveItemsProg]
    rw [StateTransitionSpec.clientState_bind, clientState_readCompQuotGenProg,
      StateTransitionSpec.clientState_bind, clientState_readCompValGenProg,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  obtain ⟨hf1, _, hg1, htd1, hdt1⟩ := copyCompItem_meta_frame (V := V) hw h_order d_top d_u s
  obtain ⟨hf2, _, hg2, htd2, hdt2⟩ := copyCompItem_meta_frame (V := V) hw h_order d_last d_top s1
  obtain ⟨hf3, _, hg3, htd3, hdt3⟩ := copyCompItem_meta_frame (V := V) hw h_order b d_last s2
  rw [hsm_eq]
  exact ⟨hf3.trans (hf2.trans hf1), hg3.trans (hg2.trans hg1),
    htd3.trans (htd2.trans htd1), hdt3.trans (hdt2.trans hdt1)⟩

private theorem realizesBounded_compPromoteReadPtrs :
    RealizesBounded .exact compPromoteReadPtrsProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompPromoteReadGMPre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  have haux : ∀ w (d : ((CompParams × ℕ) × ℕ) × ℕ) s, CompPromoteReadGMPre w d s →
      let (((cp, metaBase), b), k) := d
      let u := cpSlabSizeSubOne cp - k
      let ptr_u := cpGmTailPtrBase cp + (b * cpTailCap cp + u)
      let ptr_top := cpGmTailPtrBase cp + (b * cpTailCap cp + (cpSlabSize cp + u))
      k ≤ cpSlabSizeSubOne cp ∧
      Fits w ptr_u ∧
      CompGMPre w ((cp, metaBase), ptr_u) s ∧
      Fits w ptr_top ∧
      CompGMPre w ((cp, metaBase), ptr_top)
        ((Memory.spec 0).clientState s (readCompGMGenProg ((cp, metaBase), ptr_u))) := by
    rintro w ⟨⟨⟨cp, metaBase⟩, b⟩, k⟩ s
      ⟨U, V, N, _, _, _, rfl, henv, hb_pos, ⟨hb, hk_lt, _, _, _, _⟩, _⟩
    have hK_pos : 0 < slabSize N := slabSize_pos N
    have hTcap : tailCapPerBucket N = 2 * slabSize N := by
      unfold tailCapPerBucket; rw [ite_eq_right hb_pos.ne']
    have hptr_u_lt : gmTailPtrBase N + (b * tailCapPerBucket N + ((slabSize N - 1) - k)) <
        globalMetaLen N := gmTailPtrIdx_lt hb_pos hb (by omega)
    have hptr_top_lt : gmTailPtrBase N +
        (b * tailCapPerBucket N + (slabSize N + ((slabSize N - 1) - k))) <
        globalMetaLen N := gmTailPtrIdx_lt hb_pos hb (by omega)
    have hfit (x : ℕ) (hx : x ≤ globalMetaLen N) : Fits w x :=
      fits_of_le_globalMetaLen_comp hb_pos henv.pos_w henv.le_U henv.lt_pow_U hx
    simp only [cpSlabSizeSubOne_mk, cpSlabSize_mk, cpGmTailPtrBase_mk, cpTailCap_mk,
      StateTransitionSpec.clientState, runClient_state_readCompGMGenProg]
    exact ⟨by omega, hfit _ (by omega), ⟨henv.compMetaEnv, by simp only [cpN_mk]; exact hptr_u_lt⟩,
      hfit _ (by omega), ⟨henv.compMetaEnv, by simp only [cpN_mk]; exact hptr_top_lt⟩⟩
  realize
  · exact (haux w d s h).1
  · exact (haux w d s h).2.1
  · exact (haux w d s h).2.2.1
  · exact (haux w d s h).2.2.2.1
  · exact (haux w d s h).2.2.2.2

private def CompPromoteReadCountsPre (w : ℕ) :
    (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), k), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      compGmAt metaBase U w N s.mem 0 * slabSize N + k ≤ N ∧
      1 ≤ compGmAt metaBase U w N s.mem 1

private theorem realizesBounded_compPromoteReadCounts :
    RealizesBounded .exact compPromoteReadCountsProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompPromoteReadCountsPre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  have haux : ∀ w (d : (CompParams × ℕ) × ℕ) s, CompPromoteReadCountsPre w d s →
      Fits w s.frontier →
      let ((cp, metaBase), k) := d
      let s1 := (Memory.spec 0).clientState s (readCompGMGenProg ((cp, metaBase), 0))
      let p_new := (Memory.spec 0).clientResult s (readCompGMGenProg ((cp, metaBase), 0))
      let n_tails := (Memory.spec 0).clientResult s1 (readCompGMGenProg ((cp, metaBase), 1))
      CompGMPre w ((cp, metaBase), 0) s ∧
      Fits w 1 ∧
      CompGMPre w ((cp, metaBase), 1) s1 ∧
      1 ≤ n_tails ∧
      Fits w (p_new * cpSlabSize cp + k) := by
    rintro w ⟨⟨cp, metaBase⟩, k⟩ s ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, htot, hnt_pos⟩ hff
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
    have h1_lt : 1 < globalMetaLen N := by unfold globalMetaLen; omega
    have hfit_meta : Fits w (metaBase + offCompItems U w N) := lt_of_le_of_lt hfr hff
    have hmeta : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
    simp only [StateTransitionSpec.clientState, runClient_state_readCompGMGenProg,
      clientResult_readCompGMGenProg h0_lt, clientResult_readCompGMGenProg h1_lt, cpSlabSize_mk]
    exact ⟨⟨hmeta, by simp only [cpN_mk]; exact h0_lt⟩,
      fits_const_of_offCompItems hfit_meta (by omega),
      ⟨hmeta, by simp only [cpN_mk]; exact h1_lt⟩, hnt_pos, Fits.of_le hU (by omega)⟩
  realize
  · exact (haux w d s h hmem.frontier_fits).1
  · exact (haux w d s h hmem.frontier_fits).2.1
  · exact (haux w d s h hmem.frontier_fits).2.2.1
  · exact (haux w d s h hmem.frontier_fits).2.2.2.1
  · exact (haux w d s h hmem.frontier_fits).2.2.2.2

private structure WMap {α β : Type} [WordEncoding α] [WordEncoding β] (f : α → β) where
  ix : Fin (WordEncoding.width β) → Fin (WordEncoding.width α)
  hw : ∀ a i, WordEncoding.encode (f a) i = WordEncoding.encode a (ix i)

private def WMap.fst {α β : Type} [WordEncoding α] [WordEncoding β] :
    WMap (Prod.fst : α × β → α) :=
  ⟨Fin.castAdd _, fun _ i => (Fin.append_left _ _ i).symm⟩

private def WMap.snd {α β : Type} [WordEncoding α] [WordEncoding β] :
    WMap (Prod.snd : α × β → β) :=
  ⟨Fin.natAdd _, fun _ j => (Fin.append_right _ _ j).symm⟩

private def WMap.comp {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {g : β → γ} {f : α → β} (wg : WMap g) (wf : WMap f) : WMap (fun a => g (f a)) :=
  ⟨wf.ix ∘ wg.ix, fun a i => (wg.hw (f a) i).trans (wf.hw a (wg.ix i))⟩

private def WMap.pair {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {f : α → β} {g : α → γ} (wf : WMap f) (wg : WMap g) : WMap (fun a => (f a, g a)) :=
  ⟨Fin.addCases wf.ix wg.ix, fun a =>
    Fin.addCases
      (fun i => (Fin.append_left _ _ i).trans ((wf.hw a i).trans (by rw [Fin.addCases_left])))
      (fun j => (Fin.append_right _ _ j).trans ((wg.hw a j).trans (by rw [Fin.addCases_right])))⟩

private theorem WMap.rb {α β γ : Type} [WordEncoding α] [WordEncoding β]
    {m : ℕ} {f : α → β} {p : β → Memory.Prog γ} {output : γ ↪ (Fin m → ℕ)}
    {safe : ℕ → β → Memory.State → Prop} {work : β → Memory.State → ℕ}
    (w : WMap f) (h : RealizesBounded .exact p WordEncoding.encode output safe work) :
    RealizesBounded .exact (fun a => p (f a)) WordEncoding.encode output
      (fun width a s => safe width (f a) s) (fun a s => work (f a) s) :=
  h.reindex f WordEncoding.encode w.ix w.hw

private theorem rb_seq₀ {δ β : Type} {k m : ℕ}
    {p : δ → Memory.Prog Unit} {q : δ → Memory.Prog β}
    {input : δ ↪ (Fin k → ℕ)} {output : β ↪ (Fin m → ℕ)}
    {safeP safeQ : ℕ → δ → Memory.State → Prop}
    (hP : RealizesBounded .exact p input (WordEncoding.encode (α := Unit)) safeP (fun _ _ => 0))
    (hQ : RealizesBounded .exact q input output safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun d => do p d; q d) input output
      (fun w d s => safeP w d s ∧ safeQ w d ((Memory.spec 0).clientState s (p d)))
      (fun _ _ => 0) :=
  hP.bind₀ (hQ.reindex Prod.fst _ (Fin.cast (Nat.add_zero k)) fun ⟨d, _⟩ i => by
    change input d i = Fin.append (input d) _ (Fin.castAdd 0 i)
    exact (Fin.append_left _ _ i).symm)

private theorem rb_pure2 : RealizesBounded .exact (fun x : ℕ × ℕ => pure x)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem rb_pure3 : RealizesBounded .exact (fun x : ℕ × (ℕ × ℕ) => pure x)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem rb_pure4 : RealizesBounded .exact (fun x : (ℕ × ℕ) × (ℕ × ℕ) => pure x)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem rb_succ : RealizesBounded .exact (fun k : ℕ => pure (k + 1))
    WordEncoding.encode WordEncoding.encode (fun w k _ => Fits w (k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem rb_triple {α β : Type} [WordEncoding α] [WordEncoding β]
    {p : α × β → Memory.Prog ℕ} {safe : ℕ → α × β → Memory.State → Prop}
    (hp : RealizesBounded .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    RealizesBounded .exact
      (fun d : α × (β × (β × β)) => do
        let a ← p (d.1, d.2.1); let b ← p (d.1, d.2.2.1); let c ← p (d.1, d.2.2.2)
        pure (a, (b, c)))
      WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        let s1 := (Memory.spec 0).clientState s (p (d.1, d.2.1))
        let s2 := (Memory.spec 0).clientState s1 (p (d.1, d.2.2.1))
        safe w (d.1, d.2.1) s ∧ safe w (d.1, d.2.2.1) s1 ∧ safe w (d.1, d.2.2.2) s2)
      (fun _ _ => 0) := by
  let D0 := α × (β × (β × β))
  have h1 := ((WMap.fst : WMap (Prod.fst : D0 → α)).pair
    (WMap.fst.comp (WMap.snd : WMap (Prod.snd : D0 → _)))).rb hp
  let wD1 : WMap (Prod.fst : D0 × ℕ → D0) := .fst
  have h2 := ((WMap.fst.comp wD1).pair
    (WMap.fst.comp (WMap.snd.comp (WMap.snd.comp wD1)))).rb hp
  let wD2 : WMap (Prod.fst : (D0 × ℕ) × ℕ → D0 × ℕ) := .fst
  have h3 := ((WMap.fst.comp (WMap.fst.comp wD2)).pair
    (WMap.snd.comp (WMap.snd.comp (WMap.snd.comp (WMap.fst.comp wD2))))).rb hp
  let wD3 : WMap (Prod.fst : ((D0 × ℕ) × ℕ) × ℕ → (D0 × ℕ) × ℕ) := .fst
  have h4 := ((WMap.snd.comp (WMap.fst.comp wD3)).pair
    ((WMap.snd.comp wD3).pair WMap.snd)).rb rb_pure3
  exact (h1.bind₀ (h2.bind₀ (h3.bind₀ h4))).consequence_valid fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3, trivial⟩

private theorem realizesBounded_compPromoteReadGM :
    RealizesBounded .exact compPromoteReadGMProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      CompPromoteReadGMPre (fun _ _ => 0) := by
  let D := ((CompParams × ℕ) × ℕ) × ℕ
  let wD1 : WMap (Prod.fst : D × (ℕ × ℕ) → D) := .fst
  have h2 := ((WMap.fst.comp (WMap.fst.comp wD1)).pair (WMap.snd.comp wD1)).rb
    realizesBounded_compPromoteReadCounts
  let wD2 : WMap (Prod.fst : (D × (ℕ × ℕ)) × (ℕ × ℕ) → D × (ℕ × ℕ)) := .fst
  have h3 := (WMap.snd.pair (WMap.snd.comp wD2)).rb rb_pure4
  refine ((realizesBounded_compPromoteReadPtrs.bind₀ (h2.bind₀ h3)).congr
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl).consequence_valid ?_
  intro w ⟨⟨⟨cp, metaBase⟩, b⟩, k⟩ s _ _ _ h
  refine ⟨h, ?_, trivial⟩
  obtain ⟨U, V, N, _m_cap, _itemBase, _s_fix, rfl, henv, hb_pos,
    ⟨hb, hk_lt, htail_fix, _, hrb_fix, htot_fix⟩, hgm_eq⟩ := h
  have hK_pos : 0 < slabSize N := slabSize_pos N
  have htail : TailBijection N (compGmAt metaBase U w N s.mem)
      (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
      (compGmAt metaBase U w N s.mem 1) :=
    tailBijection_of_gm_eq hgm_eq htail_fix
  have hrb : compGmAt metaBase U w N s.mem (gmRIdx b) = 2 * slabSize N - k :=
    (congrFun hgm_eq (gmRIdx b)).trans hrb_fix
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have htot : compGmAt metaBase U w N s.mem 0 * slabSize N + k +
      compGmAt metaBase U w N s.mem 1 ≤ N := by
    rw [hgm_eq]; exact htot_fix
  have hst_pt : (Memory.spec 0).clientState s
      (compPromoteReadPtrsProg (((mkCompParams U V w N, metaBase), b), k)) = s := by
    dsimp only [compPromoteReadPtrsProg]
    rw [StateTransitionSpec.clientState_bind, clientState_readCompGMGenProg,
      StateTransitionSpec.clientState_bind, clientState_readCompGMGenProg,
      StateTransitionSpec.clientState_pure]
  dsimp only
  rw [hst_pt]
  exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
    henv.meta_le_frontier, by omega, by omega⟩

private def CompPromoteReadTDPre (w : ℕ) :
    (CompParams × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | ((cp, metaBase), (n', (t_u, t_top))), s =>
    CompMetaEnv w cp metaBase s ∧ t_u < cpMaxTail cp ∧ t_top < cpMaxTail cp ∧ n' < cpMaxTail cp

private theorem realizesBounded_compPromoteReadTD :
    RealizesBounded .exact compPromoteReadTDProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      CompPromoteReadTDPre (fun _ _ => 0) := by
  let D := (CompParams × ℕ) × (ℕ × (ℕ × ℕ))
  let wS : WMap (Prod.snd : D → ℕ × (ℕ × ℕ)) := .snd
  have h := ((WMap.fst : WMap (Prod.fst : D → _)).pair
    ((WMap.fst.comp (WMap.snd.comp wS)).pair
      ((WMap.snd.comp (WMap.snd.comp wS)).pair (WMap.fst.comp wS)))).rb
    (rb_triple realizesBounded_readCompTDGen)
  refine (h.congr fun ⟨⟨_, _⟩, _, _, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨cp, metaBase⟩, ⟨n', ⟨t_u, t_top⟩⟩⟩ s _ _ _ ⟨hmeta, htu, httop, hn'⟩
  dsimp only
  simp only [StateTransitionSpec.clientState, runClient_state_readCompTDGenProg]
  exact ⟨⟨hmeta, htu⟩, ⟨hmeta, httop⟩, ⟨hmeta, hn'⟩⟩

private def CompPromoteCalcDensePre (w : ℕ) :
    (CompParams × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | ((cp, b_win), (c_u, (c_top, c_last))), _s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      b_win ≤ N ∧
      (0 < maxTailItems N →
        c_u < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c_u ≤ N ∧
        c_top < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c_top ≤ N ∧
        c_last < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c_last ≤ N)

private theorem realizesBounded_compPromoteCalcDense :
    RealizesBounded .exact compPromoteCalcDenseProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      CompPromoteCalcDensePre (fun _ _ => 0) := by
  let wOne : WMap (fun x : (CompParams × ℕ) × ℕ => (x.1.1, (x.1.2, x.2))) :=
    (WMap.fst.comp WMap.fst).pair ((WMap.snd.comp WMap.fst).pair WMap.snd)
  refine ((rb_triple (wOne.rb realizesBounded_denseOfCircGen)).congr
    fun ⟨⟨_, _⟩, _, _, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨cp, b_win⟩, ⟨c_u, ⟨c_top, c_last⟩⟩⟩ s _ _ _
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le, hcond⟩
  exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le, fun hb => ⟨(hcond hb).1, (hcond hb).2.1⟩⟩,
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le, fun hb => ⟨(hcond hb).2.2.1, (hcond hb).2.2.2.1⟩⟩,
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le,
      fun hb => ⟨(hcond hb).2.2.2.2.1, (hcond hb).2.2.2.2.2⟩⟩⟩

private theorem realizesBounded_compPromoteReadDense :
    RealizesBounded .exact compPromoteReadDenseProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      CompPromoteReadDensePre (fun _ _ => 0) := by
  let D := (CompParams × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  let wS : WMap (Prod.snd : D → (ℕ × ℕ) × (ℕ × ℕ)) := .snd
  have h1 := ((WMap.fst : WMap (Prod.fst : D → _)).pair
    ((WMap.snd.comp (WMap.fst.comp wS)).pair (WMap.snd.comp wS))).rb
    realizesBounded_compPromoteReadTD
  let wD1 : WMap (Prod.fst : D × (ℕ × (ℕ × ℕ)) → D) := .fst
  have h2 := (((WMap.fst.comp (WMap.fst.comp wD1)).pair
    (WMap.fst.comp (WMap.fst.comp (WMap.snd.comp wD1)))).pair WMap.snd).rb
    realizesBounded_compPromoteCalcDense
  refine ((h1.bind₀ h2).congr fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨cp, metaBase⟩, ⟨⟨b_win, n'⟩, ⟨t_u, t_top⟩⟩⟩ s _ _ _
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hbn_N, htu_lt, httop_lt, hM_le, hwin⟩
  have htu_max : t_u < maxTailItems N := lt_of_lt_of_le htu_lt hM_le
  have httop_max : t_top < maxTailItems N := lt_of_lt_of_le httop_lt hM_le
  have hn'_max : n' < maxTailItems N := lt_of_lt_of_le (Nat.lt_succ_self n') hM_le
  refine ⟨⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩,
    by simp only [cpMaxTail_mk]; exact htu_max,
    by simp only [cpMaxTail_mk]; exact httop_max,
    by simp only [cpMaxTail_mk]; exact hn'_max⟩, ?_⟩
  have htd_r : (Memory.spec 0).clientResult s
      (compPromoteReadTDProg ((mkCompParams U V w N, metaBase), (n', (t_u, t_top)))) =
      (compTDAt metaBase U w N s.mem t_u,
       (compTDAt metaBase U w N s.mem t_top, compTDAt metaBase U w N s.mem n')) := by
    dsimp only [compPromoteReadTDProg]
    rw [StateTransitionSpec.clientResult_bind, clientResult_readCompTDGenProg htu_max,
      clientState_readCompTDGenProg, StateTransitionSpec.clientResult_bind,
      clientResult_readCompTDGenProg httop_max, clientState_readCompTDGenProg,
      StateTransitionSpec.clientResult_bind, clientResult_readCompTDGenProg hn'_max,
      clientState_readCompTDGenProg]; rfl
  dsimp only
  rw [htd_r]
  exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, le_trans (Nat.le_add_right _ _) hbn_N,
    fun _ => ⟨hwin.td_lt _ htu_lt, le_trans (le_of_lt (hwin.dense_lt _ htu_lt)) hbn_N,
      hwin.td_lt _ httop_lt, le_trans (le_of_lt (hwin.dense_lt _ httop_lt)) hbn_N,
      hwin.td_lt _ (Nat.lt_succ_self n'),
      le_trans (le_of_lt (hwin.dense_lt _ (Nat.lt_succ_self n'))) hbn_N⟩⟩

private theorem realizesBounded_compPromoteMoveItems :
    RealizesBounded .exact compPromoteMoveItemsProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompPromoteMoveItemsPre (fun _ _ => 0) := by
  let D := ((CompParams × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))
  let wD0 : WMap (Prod.fst : D → (CompParams × ℕ) × ℕ) := .fst
  have h1 := ((WMap.fst.comp wD0).pair (WMap.fst.comp (WMap.snd : WMap (Prod.snd : D → _)))).rb
    realizesBounded_readCompQuotGen
  let wD1 : WMap (Prod.fst : D × ℕ → D) := .fst
  have h2 := ((WMap.fst.comp (WMap.fst.comp wD1)).pair (WMap.fst.comp (WMap.snd.comp wD1))).rb
    realizesBounded_readCompValGen
  let D2 := (D × ℕ) × ℕ
  let wD2 : WMap (Prod.fst : D2 → D × ℕ) := .fst
  let wBase := WMap.fst.comp (WMap.fst.comp (WMap.fst.comp wD2))
  let wBw := WMap.snd.comp (WMap.fst.comp (WMap.fst.comp wD2))
  let wDs := WMap.snd.comp (WMap.fst.comp wD2)
  let wDu := WMap.fst.comp wDs
  let wDtop := WMap.fst.comp (WMap.snd.comp wDs)
  let wDlast := WMap.snd.comp (WMap.snd.comp wDs)
  have h3 := (wBase.pair (wDtop.pair wDu)).rb realizesBounded_copyCompItemGen
  have h4 := (wBase.pair (wDlast.pair wDtop)).rb realizesBounded_copyCompItemGen
  have h5 := (wBase.pair (wBw.pair wDlast)).rb realizesBounded_copyCompItemGen
  have h6 := ((WMap.snd.comp wD2).pair WMap.snd).rb rb_pure2
  refine ((h1.bind₀ (h2.bind₀ (rb_seq₀ h3 (rb_seq₀ h4 (rb_seq₀ h5 h6))))).congr
    fun ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨⟨cp, itemBase⟩, b_win⟩, ⟨d_u, ⟨d_top, d_last⟩⟩⟩ s _ _ _
    ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb_lt, hdu, hdtop, hdlast⟩
  dsimp only
  refine ⟨⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdu⟩, ?_, ?_, ?_, ?_, trivial⟩
  · rw [clientState_readCompQuotGenProg]
    exact ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdu⟩
  · rw [clientState_readCompValGenProg, clientState_readCompQuotGenProg]
    exact ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdtop, hdu⟩
  · rw [clientState_readCompValGenProg, clientState_readCompQuotGenProg,
      clientState_copyCompItemGenProg hdtop]
    exact ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdlast, hdtop⟩
  · rw [clientState_readCompValGenProg, clientState_readCompQuotGenProg]
    set s1 := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_top, d_u)))
    have hs2 := clientState_copyCompItemGenProg (U := U) (V := V) (w := w) (N := N)
      (m_items := m_cap) (itemBase := itemBase) (dst := d_top) hdlast s1
    have hs1 := clientState_copyCompItemGenProg (U := U) (V := V) (w := w) (N := N)
      (m_items := m_cap) (itemBase := itemBase) (dst := d_u) hdtop s
    exact ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl,
      by rw [hs2]; dsimp only [s1]; rw [hs1]; exact hfr⟩, hb_lt, hdlast⟩

private theorem compPromoteFinishStep_tailGMPre
    {metaBase itemBase U V w N m_cap b b_win n' q_u v_u : ℕ} {s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hn'_max : n' < maxTailItems N)
    (hdt_lt : compDTAt metaBase U w N s.mem (b_win % maxTailItems N) < maxTailItems N)
    (htd_lt : compTDAt metaBase U w N s.mem n' < maxTailItems N)
    (htail : TailBijection N (compGmAt metaBase U w N s.mem)
      (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
      (compGmAt metaBase U w N s.mem 1))
    (hr_pos : 1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b)) :
    let s1 := (Memory.spec 0).clientState s
      (winShrinkLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
    let s2 := (Memory.spec 0).clientState s1
      (writeCompItemGenProg (((mkCompParams U V w N, itemBase), b_win), (q_u, v_u)))
    s1.frontier = s.frontier ∧
    CompRemoveTailGMOnlyPre w ((mkCompParams U V w N, metaBase), b) s2 := by
  intro s1 s2
  obtain ⟨hf1, _, _, _, hgm1, _, _, _⟩ :=
    winShrinkLeftGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n')
      henv.pos_w henv.meta_le_item hn'_max s hdt_lt htd_lt
  have hf2 : s2.frontier = s.frontier := by
    dsimp only [s2]; rw [clientState_writeCompItemGenProg, hf1]
  have hgm2 : compGmAt metaBase U w N s2.mem = compGmAt metaBase U w N s.mem := by
    dsimp only [s2]; rw [clientState_writeCompItemGenProg]
    exact (writeCompItem_meta_frame (V := V) (d := b_win) (q := q_u) (v := v_u) henv.pos_w
      henv.meta_le_item s1.mem).2.1.trans hgm1
  exact ⟨hf1, U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V,
    rfl, by rw [hf2]; exact henv.meta_le_frontier, hb_pos, hb,
    tailBijection_of_gm_eq hgm2 htail, by rw [hgm2]; exact hr_pos⟩

private theorem realizesBounded_compPromoteFinishStep :
    RealizesBounded .exact compPromoteFinishStepProg
      (WordEncoding.encode (α := (((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      CompPromoteFinishStepPre (fun _ _ => 0) := by
  let D := (((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  let wL : WMap (Prod.fst : D → _) := .fst
  let wBase := WMap.fst.comp (WMap.fst.comp wL)
  let wCp := WMap.fst.comp wBase
  let wMeta := WMap.fst.comp (WMap.snd.comp wBase)
  let wItem := WMap.snd.comp (WMap.snd.comp wBase)
  let wB := WMap.snd.comp (WMap.fst.comp wL)
  let wWn := WMap.snd.comp wL
  have h1 := ((wCp.pair wMeta).pair wWn).rb realizesBounded_winShrinkLeftGen
  have h2 := (((wCp.pair wItem).pair (WMap.fst.comp wWn)).pair WMap.snd).rb
    realizesBounded_writeCompItemGen
  have h3 := ((wCp.pair wMeta).pair wB).rb realizesBounded_compRemoveTailGMOnlyGen
  refine ((rb_seq₀ h1 (rb_seq₀ h2 h3)).congr
    fun ⟨⟨⟨⟨_, _, _⟩, _⟩, _, _⟩, _, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨b_win, n'⟩⟩, ⟨q_u, v_u⟩⟩ s _ _ _
    ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, hb_N, hb_cap, hn'_max, hdt_lt, htd_lt, htail, hr_pos⟩
  obtain ⟨hf1, hrm⟩ := compPromoteFinishStep_tailGMPre (q_u := q_u) (v_u := v_u)
    henv hb_pos hb hn'_max hdt_lt htd_lt htail hr_pos
  exact ⟨⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      henv.meta_le_frontier, hn'_max, hb_N, hdt_lt, htd_lt⟩,
    ⟨m_cap, (henv.of_mem_eq (by rw [hf1])).compItemEnv, hb_cap⟩, hrm⟩

private theorem compPromoteStep_sub_pre
    {metaBase itemBase U V w N m_cap b k : ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hstep : PromoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix)
    (hcpl : WindowCoupled metaBase itemBase U V w N
      (compGmAt metaBase U w N s.mem 0 * slabSize N + k)
      (compGmAt metaBase U w N s.mem 1)
      ((compGmAt metaBase U w N s.mem 0 * slabSize N + k) + compGmAt metaBase U w N s.mem 1)
      s_fix s)
    (hm_cap : (compGmAt metaBase U w N s.mem 0 * slabSize N + k) +
      compGmAt metaBase U w N s.mem 1 ≤ m_cap) :
    let b_win := compGmAt metaBase U w N s.mem 0 * slabSize N + k
    let n' := compGmAt metaBase U w N s.mem 1 - 1
    let d_u := denseOfCirc (maxTailItems N) b_win
      (compTDAt metaBase U w N s.mem
        (compGmAt metaBase U w N s.mem (gmTailPtrIdx N b ((slabSize N - 1) - k))))
    let d_top := denseOfCirc (maxTailItems N) b_win
      (compTDAt metaBase U w N s.mem
        (compGmAt metaBase U w N s.mem
          (gmTailPtrIdx N b (slabSize N + ((slabSize N - 1) - k)))))
    let d_last := denseOfCirc (maxTailItems N) b_win (compTDAt metaBase U w N s.mem n')
    CompPromoteMoveItemsPre w
      (((mkCompParams U V w N, itemBase), b_win), (d_u, (d_top, d_last))) s ∧
    ∀ qv sm,
      sm = (Memory.spec 0).clientState s
        (compPromoteMoveItemsProg
          (((mkCompParams U V w N, itemBase), b_win), (d_u, (d_top, d_last)))) →
      CompPromoteFinishStepPre w
        ((((mkCompParams U V w N, (metaBase, itemBase)), b), (b_win, n')), qv) sm := by
  intro b_win n' d_u d_top d_last
  rcases hstep with ⟨hb, hk_lt, htail_fix, _, hrb_fix, htot_fix⟩
  have htail : TailBijection N (compGmAt metaBase U w N s.mem)
      (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
      (compGmAt metaBase U w N s.mem 1) :=
    tailBijection_of_gm_eq hcpl.gm_eq htail_fix
  have hrb : compGmAt metaBase U w N s.mem (gmRIdx b) = 2 * slabSize N - k :=
    (congrFun hcpl.gm_eq (gmRIdx b)).trans hrb_fix
  have htot_N : (compGmAt metaBase U w N s.mem 0 * slabSize N + k) +
      compGmAt metaBase U w N s.mem 1 ≤ N := by
    rw [hcpl.gm_eq]; exact htot_fix
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have hK_pos : 0 < slabSize N := slabSize_pos N
  have hM_pos : 0 < maxTailItems N := maxTailItems_pos_of_bucketBits_pos hb_pos
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N := Nat.max_eq_left hM_pos
  have htu_lt := htail.ptr_lt b hb ((slabSize N - 1) - k) (by omega)
  have httop_lt := htail.ptr_lt b hb (slabSize N + ((slabSize N - 1) - k)) (by omega)
  have hd_u : d_u < m_cap := lt_of_lt_of_le (hcpl.win_inv.dense_lt _ htu_lt) hm_cap
  have hd_top : d_top < m_cap := lt_of_lt_of_le (hcpl.win_inv.dense_lt _ httop_lt) hm_cap
  have hd_last : d_last < m_cap := lt_of_lt_of_le (hcpl.win_inv.dense_lt n' (by omega)) hm_cap
  have hb_cap : b_win < m_cap := by dsimp only [b_win]; omega
  refine ⟨⟨m_cap, henv.compItemEnv, hb_cap, hd_u, hd_top, hd_last⟩, fun qv sm hsm => ?_⟩
  obtain ⟨hsm_fr, hsm_gm, hsm_td, hsm_dt⟩ := compPromoteMoveItems_meta_frame
    (metaBase := metaBase) (V := V) henv.pos_w henv.meta_le_item b_win d_u d_top d_last
    s sm hsm
  have hn'_max : n' < maxTailItems N := lt_of_lt_of_le (by dsimp only [n']; omega) htail.ntails_le
  exact ⟨U, V, N, m_cap, rfl, henv.of_mem_eq (by rw [hsm_fr]), hb_pos, hb,
    by dsimp only [b_win]; omega, hb_cap, hn'_max,
    by rw [hsm_dt, ← hmax_eq]; exact hcpl.dt_lt _,
    by rw [hsm_td, ← hmax_eq]; exact hcpl.td_lt _,
    tailBijection_of_gm_eq hsm_gm htail, by rw [hsm_gm]; omega⟩

theorem realizesBounded_compPromoteStep :
    RealizesBounded .exact compPromoteStepGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CompPromoteStepPre (fun _ _ => 0) := by
  let D := ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ
  let wD0 : WMap (Prod.fst : D → _) := .fst
  have h1 := ((((WMap.fst.comp (WMap.fst.comp wD0)).pair
    (WMap.fst.comp (WMap.snd.comp (WMap.fst.comp wD0)))).pair (WMap.snd.comp wD0)).pair WMap.snd).rb
    realizesBounded_compPromoteReadGM
  let D1 := D × ((ℕ × ℕ) × (ℕ × ℕ))
  let wD1 : WMap (Prod.fst : D1 → D) := .fst
  have h2 := (((WMap.fst.comp (WMap.fst.comp (WMap.fst.comp wD1))).pair
    (WMap.fst.comp (WMap.snd.comp (WMap.fst.comp (WMap.fst.comp wD1))))).pair WMap.snd).rb
    realizesBounded_compPromoteReadDense
  let D2 := D1 × (ℕ × (ℕ × ℕ))
  let wD2 : WMap (Prod.fst : D2 → D1) := .fst
  let wB2 := WMap.fst.comp (WMap.fst.comp (WMap.fst.comp wD2))
  have h3 := ((((WMap.fst.comp wB2).pair (WMap.snd.comp (WMap.snd.comp wB2))).pair
    (WMap.fst.comp (WMap.fst.comp (WMap.snd.comp wD2)))).pair WMap.snd).rb
    realizesBounded_compPromoteMoveItems
  let D3 := D2 × (ℕ × ℕ)
  let wD3 : WMap (Prod.fst : D3 → D2) := .fst
  let wD13 := WMap.fst.comp wD3
  have h4 := ((((WMap.fst.comp (WMap.fst.comp wD13)).pair
    (WMap.fst.comp (WMap.snd.comp wD13))).pair WMap.snd)).rb realizesBounded_compPromoteFinishStep
  have h5 := (WMap.snd.comp (WMap.fst.comp wD13)).rb rb_succ
  refine ((h1.bind₀ (h2.bind₀ (h3.bind₀ (rb_seq₀ h4 h5)))).congr
    fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => rfl).consequence_valid ?_
  rintro w ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, k⟩ s _ _ _
    ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hstep, hcpl, hm_cap⟩
  obtain ⟨hst_gm, hres_gm, hst_ds, hres_ds, _⟩ := compPromoteStep_read_spec henv hb_pos hstep hcpl
  have hsub := compPromoteStep_sub_pre henv hb_pos hstep hcpl hm_cap
  have hK_le := slabSize_le_max_n_one N
  have hk_lt := hstep.2.1
  dsimp only
  refine ⟨⟨U, V, N, m_cap, itemBase, s_fix, rfl, henv, hb_pos, hstep, hcpl.gm_eq⟩, ?_, ?_, ?_,
    fits_of_le_max_N_one henv.pos_w henv.le_U henv.lt_pow_U (by omega)⟩
  · rcases hstep with ⟨hb, hk_lt, htail_fix, _, hrb_fix, htot_fix⟩
    have htail := tailBijection_of_gm_eq hcpl.gm_eq htail_fix
    have hrb : compGmAt metaBase U w N s.mem (gmRIdx b) = 2 * slabSize N - k :=
      (congrFun hcpl.gm_eq (gmRIdx b)).trans hrb_fix
    have htot_N : (compGmAt metaBase U w N s.mem 0 * slabSize N + k) +
        compGmAt metaBase U w N s.mem 1 ≤ N := by rw [hcpl.gm_eq]; exact htot_fix
    have hr_le_nt := r_le_ntails_of_tailBijection htail hb
    have hK_pos : 0 < slabSize N := slabSize_pos N
    have hn1_eq : compGmAt metaBase U w N s.mem 1 - 1 + 1 = compGmAt metaBase U w N s.mem 1 := by
      omega
    have htu_lt := htail.ptr_lt b hb ((slabSize N - 1) - k) (by omega)
    have httop_lt := htail.ptr_lt b hb (slabSize N + ((slabSize N - 1) - k)) (by omega)
    rw [hst_gm, hres_gm]
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      henv.meta_le_frontier, hb_pos, by omega, by omega, by omega,
      by rw [hn1_eq]; exact htail.ntails_le, by rw [hn1_eq]; exact hcpl.win_inv⟩
  · rw [hst_gm, hres_gm, hst_ds, hres_ds]
    exact hsub.1
  · rw [hst_gm, hres_gm, hst_ds, hres_ds]
    exact hsub.2 _ _ rfl

private theorem validProg_compPromoteMoveItems {w : ℕ}
    {d : ((CompParams × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))} {s : Memory.State}
    (h : CompPromoteMoveItemsPre w d s) :
    ValidProg w 0 s (compPromoteMoveItemsProg d) := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, b_win⟩, ⟨d_u, ⟨d_top, d_last⟩⟩⟩
  obtain ⟨m_cap, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb_cap, hdu, hdtop, hdlast⟩ := h
  have mkIt : ∀ s' : Memory.State, s'.frontier = s.frontier →
      CompItemEnv w (mkCompParams U V w N) itemBase m_cap s' :=
    fun s' hs' => ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hs' ▸ hfr⟩
  dsimp only [compPromoteMoveItemsProg]
  valid_prog with [clientState_readCompQuotGenProg, clientState_readCompValGenProg]
  · exact validProg_readCompQuotGen ⟨m_cap, mkIt s rfl, hdu⟩
  · exact validProg_readCompValGen ⟨m_cap, mkIt s rfl, hdu⟩
  · exact validProg_copyCompItemGen ⟨m_cap, mkIt s rfl, hdtop, hdu⟩
  · exact validProg_copyCompItemGen
      ⟨m_cap, mkIt _ (by rw [clientState_copyCompItemGenProg hdtop]), hdlast, hdtop⟩
  · exact validProg_copyCompItemGen
      ⟨m_cap, mkIt _ (by rw [clientState_copyCompItemGenProg hdlast,
        clientState_copyCompItemGenProg hdtop]), hb_cap, hdlast⟩

private theorem validProg_compPromoteFinishStep {w : ℕ}
    {d : (((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)} {s : Memory.State}
    (h : CompPromoteFinishStepPre w d s) :
    ValidProg w 0 s (compPromoteFinishStepProg d) := by
  rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨b_win, n'⟩⟩, ⟨q_u, v_u⟩⟩
  obtain ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, hb_N, hb_cap, hn'_max, hdt_lt, htd_lt,
    htail, hr_pos⟩ := h
  obtain ⟨hf1, hrm_pre⟩ := compPromoteFinishStep_tailGMPre (q_u := q_u) (v_u := v_u)
    henv hb_pos hb hn'_max hdt_lt htd_lt htail hr_pos
  dsimp only [compPromoteFinishStepProg]
  valid_prog
  · exact validProg_winShrinkLeftGen ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U,
      henv.le_pow_V, rfl, henv.meta_le_frontier, hn'_max, hb_N, hdt_lt, htd_lt⟩
  · exact validProg_writeCompItemGen ⟨m_cap, (henv.of_mem_eq (by rw [hf1])).compItemEnv, hb_cap⟩
  · exact validProg_compRemoveTailGMOnlyGen hrm_pre

theorem validProg_compPromoteStep {w : ℕ}
    {x : ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ} {s : Memory.State}
    (h : CompPromoteStepPre w x s) :
    ValidProg w 0 s (compPromoteStepGenProg x) := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, k⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hstep, hcpl, hm_cap⟩ := h
  obtain ⟨hst_gm, hres_gm, hst_ds, hres_ds, hv_gm, hv_ds⟩ :=
    compPromoteStep_read_spec henv hb_pos hstep hcpl
  obtain ⟨hmv_pre, hfin_pre⟩ := compPromoteStep_sub_pre henv hb_pos hstep hcpl hm_cap
  dsimp only [compPromoteStepGenProg]
  valid_prog [hv_gm, hv_ds, validProg_compPromoteMoveItems hmv_pre,
    validProg_compPromoteFinishStep (hfin_pre _ _ rfl)]
    with [hst_gm, hres_gm, hst_ds, hres_ds]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
