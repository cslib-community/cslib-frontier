/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Top-Boundary Cleaning Metadata Program for `BlockPoolState`

Implements `topCleanOneMetaProg`, compiling `BlockPoolState.topCleanOne` (`Memory.Prog` memory
cost `≤ 98`, returning an `encOptSwap` optional swap descriptor) with
`topCleanOneMetaProg_framedTriple` and `realizesBounded_topCleanOneMeta` (`work = 0`).
Intermediate Word-RAM realization building block supporting the external hash-table dictionary
targets (`#3167`, `#5356`), adapting `BlockPoolState` to `BlockPoolLayout`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem ft_rdHdr {w j : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hfr : L.inFrontier s₀.frontier) (hj : j < 8) :
    Memory.FramedTriple w s₀ (Memory.read (L.hdrBase + j)) 1 ∅ fun r t =>
      r = s₀.mem (L.hdrBase + j) ∧ t = s₀ :=
  Memory.FramedTriple.read (by
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    omega) ⟨rfl, rfl⟩

private theorem findTopSwapIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull
    (if g 0 then 0 else if g 1 then 1 else 2) = bp.findTopSwapIdx := by
  dsimp only
  by_cases h0 : 0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull
  · exact (ite_eq_left h0).trans
      (bp.findTopSwapIdx_eq_of_first (i := 0) (by decide) h0 fun _ h => by omega).symm
  rw [ite_eq_right h0]
  by_cases h1 : 1 < bp.unresLen ∧ bp.unresStack 1 + 3 ≤ bp.bFull
  · exact (ite_eq_left h1).trans
      (bp.findTopSwapIdx_eq_of_first (i := 1) (by decide) h1 fun j hj =>
        (Nat.lt_one_iff.mp hj).symm ▸ h0).symm
  rw [ite_eq_right h1]
  by_cases h2 : 2 < bp.unresLen ∧ bp.unresStack 2 + 3 ≤ bp.bFull
  · exact (bp.findTopSwapIdx_eq_of_first (i := 2) (by decide) h2 fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact h0
      · exact h1).symm
  · exact (bp.findTopSwapIdx_eq_fallback fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2).symm

private def findTopSwapIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (bFull, ulen)) => do
    let p0 ← rdBlkArrProg (L, 3)
    if 0 < ulen ∧ 3 ≤ bFull ∧ p0 ≤ bFull - 3 then pure 0
    else
      let p1 ← rdBlkArrProg (L, 7)
      if 1 < ulen ∧ 3 ≤ bFull ∧ p1 ≤ bFull - 3 then pure 1 else pure 2

private theorem findTopSwapIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h3 : 3 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen))) 4 ∅ fun r t =>
      r = bp.findTopSwapIdx ∧ t = s₀ := by
  have hle : 3 ≤ L.maxBlks :=
    (h3.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hr0 := ft_rdBlk hval hfr (show 3 < 4 * L.maxBlks by omega)
  have hr1 := ft_rdBlk hval hfr (show 7 < 4 * L.maxBlks by omega)
  rw [show readPacked L.blkBase L.ptrBits L.w s₀.mem 3 = bp.unresStack 0 from
    hrep.unresStack 0 (by omega)] at hr0
  rw [show readPacked L.blkBase L.ptrBits L.w s₀.mem 7 = bp.unresStack 1 from
    hrep.unresStack 1 (by omega)] at hr1
  unfold findTopSwapIdxProg
  refine (show Memory.FramedTriple w s₀ _ (2 + (2 + 0)) ∅ _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hr0 Set.Subset.rfl ?_
  refine Memory.FramedTriple.ite
    (fun h0 => (Memory.FramedTriple.pure (c := 0) ⟨by
      have hh : 0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull := ⟨h0.1, by omega⟩
      rw [← findTopSwapIdx_of_cases bp, ite_eq_left hh], rfl⟩).mono (by decide)
      fun _ _ h => h)
    fun h0 => ?_
  refine Memory.FramedTriple.call_eq hr1 Set.Subset.rfl ?_
  refine Memory.FramedTriple.ite
    (fun h1 => Memory.FramedTriple.pure (c := 0) ⟨by
      have hn0 : ¬(0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull) := fun h =>
        h0 ⟨h.1, by omega, by omega⟩
      rw [← findTopSwapIdx_of_cases bp, ite_eq_right hn0, ite_eq_left ⟨h1.1, by omega⟩], rfl⟩)
    fun h1 => Memory.FramedTriple.pure (c := 0) ⟨by
      have hn0 : ¬(0 < bp.unresLen ∧ bp.unresStack 0 + 3 ≤ bp.bFull) := fun h =>
        h0 ⟨h.1, by omega, by omega⟩
      have hn1 : ¬(1 < bp.unresLen ∧ bp.unresStack 1 + 3 ≤ bp.bFull) := fun h =>
        h1 ⟨h.1, by omega, by omega⟩
      rw [← findTopSwapIdx_of_cases bp, ite_eq_right hn0, ite_eq_right hn1], rfl⟩

private theorem realizesBounded_findTopSwapIdx :
    RealizesBounded .exact findTopSwapIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, ulen)) _ => L.Valid w ∧ 3 ≤ L.maxBlks ∧ Fits w bFull ∧ Fits w ulen)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ulen⟩⟩
    dsimp only at *
    obtain ⟨hval, h3, hbf, hu⟩ := h
    have := hval.bounds_for_omega
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    try rw [clientState_rdBlkArrProg] at *
    try rw [clientResult_rdBlkArrProg] at *
    have h0 : Fits w (readPacked L.blkBase L.ptrBits L.w s.mem 3) := hval.fits_readPacked_ptr
    have h1 : Fits w (readPacked L.blkBase L.ptrBits L.w s.mem 7) := hval.fits_readPacked_ptr
    have hfb := hval.hfitBlk
    unfold Fits at *
    first | exact hval | omega

private theorem rep_of_hdr_modifies_tail {w act src dst cur : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hm : Memory.Modifies L.hdrReg s₀ t) :
    let bp' :=
      { bp with topSwapAct := act, topSwapSrc := src, topSwapDst := dst, topSwapCur := cur }
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) ∧
    (∀ t₁, bp'.LiveTail t₁ → L.rdTailOwnerBkt t.mem t₁ = bp'.tailOwnerBkt t₁) ∧
    (∀ t₁, bp'.LiveTail t₁ → L.rdTailOwnerRing t.mem t₁ = bp'.tailOwnerRing t₁) := by
  have hd := hval.disj_pairs
  have hrd : ∀ {base N idx : ℕ}, L.reg base N ⊆ L.footprint → Disjoint L.hdrReg (L.reg base N) →
      idx < N → readPacked base L.ptrBits L.w t.mem idx =
        readPacked base L.ptrBits L.w s₀.mem idx :=
    fun hsub hdj hi => rdPacked_eq_of_modifies_disj hval hfr hsub hdj hi hm
  have hmk : ∀ {t₁}, bp.LiveTail t₁ → 2 * t₁ + 1 < 16 * L.M * L.K := fun hu =>
    (BlockPoolLayout.tailOwner_idx_lt
      ((hcv.liveTail_lt hu).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))).2
  refine
    ⟨fun i hi => (hrd L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt
        (hrep.M_eq ▸ hi.trans_le hcv.freeTbTop_le_max)).1).trans (hrep.freeTbStack i hi),
      fun P hP ht => (hrd L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt
        (hrep.M_eq ▸ ((hcv.tbAlloc.tb_fwd P hP ht).1.trans_le
          hcv.tbAlloc.tbHighWater_le_max))).2).trans (hrep.tbPhysBlk P hP ht),
      fun u hu => (hrd L.reg_sub_fp.2.2.2.2.2 hd.1.2.2.2.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (hmk hu).le)).trans (hrep.tailOwnerBkt u hu),
      fun u hu => (hrd L.reg_sub_fp.2.2.2.2.2 hd.1.2.2.2.2 (hmk hu)).trans
        (hrep.tailOwnerRing u hu)⟩

private theorem rep_of_hdr_modifies {w act src dst cur : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hm : Memory.Modifies L.hdrReg s₀ t)
    (h0 : t.mem (L.hdrBase + 0) = s₀.mem (L.hdrBase + 0))
    (h1 : t.mem (L.hdrBase + 1) = s₀.mem (L.hdrBase + 1))
    (h2 : t.mem (L.hdrBase + 2) = s₀.mem (L.hdrBase + 2))
    (h3 : t.mem (L.hdrBase + 3) = s₀.mem (L.hdrBase + 3))
    (h4' : t.mem (L.hdrBase + 4) = act) (h5 : t.mem (L.hdrBase + 5) = src)
    (h6 : t.mem (L.hdrBase + 6) = dst) (h7 : t.mem (L.hdrBase + 7) = cur) :
    BlockPoolRep L
      { bp with topSwapAct := act, topSwapSrc := src, topSwapDst := dst, topSwapCur := cur }
      t.mem := by
  have hd := hval.disj_pairs
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hUnres_le := hcv.unresLen_le_bFull.trans hBf_lt.le
  have htl := rep_of_hdr_modifies_tail (act := act) (src := src) (dst := dst) (cur := cur)
    hval hfr hrep hcv hm
  have hbkt : ∀ {b j}, b < L.M → j < 5 → L.rdBktMeta t.mem (L.bktStride * b + j) =
      L.rdBktMeta s₀.mem (L.bktStride * b + j) := fun hb hj =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1 hd.1.1
      (BlockPoolLayout.bktMeta_idx_lt hval hb hj) hm
  have hbk : ∀ (idx : ℕ), idx < 4 * L.maxBlks → readPacked L.blkBase L.ptrBits L.w t.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 hi hm
  have h4 : ∀ k < 4, ∀ Q < L.maxBlks, 4 * Q + k < 4 * L.maxBlks := fun k hk Q hQ => by omega
  refine
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
      hdr_nSide := h0.trans hrep.hdr_nSide, hdr_unresLen := h1.trans hrep.hdr_unresLen
      hdr_tbHighWater := h2.trans hrep.hdr_tbHighWater, hdr_freeTbTop := h3.trans hrep.hdr_freeTbTop
      hdr_topSwapAct := h4', hdr_topSwapSrc := h5, hdr_topSwapDst := h6, hdr_topSwapCur := h7
      bkt_q := fun b hb => (hbkt hb (by decide)).trans (hrep.bkt_q b hb)
      bkt_r := fun b hb => (hbkt hb (by decide)).trans (hrep.bkt_r b hb)
      bkt_head := fun b hb => (hbkt hb (by decide)).trans (hrep.bkt_head b hb)
      bkt_actCode := fun b hb => (hbkt hb (by decide)).trans (hrep.bkt_actCode b hb)
      bkt_actBlk := fun b hb hc => (hbkt hb (by decide)).trans (hrep.bkt_actBlk b hb hc)
      bkt_slabOf := fun b hb vp hvp => (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
        hd.1.2.1 (BlockPoolLayout.slabOf_idx_lt hb (hrep.maxSlabs_eq ▸
          hvp.trans_le (hcv.bkt_bounds b (hrep.M_eq.symm ▸ hb)).1)) hm).trans
        (hrep.bkt_slabOf b hb vp hvp)
      bkt_tailRing := fun b hb k hk1 hk2 => (rdPacked_eq_of_modifies_disj hval hfr
        L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 (BlockPoolLayout.tailRing_idx_lt hb
          (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))) hm).trans
        (hrep.bkt_tailRing b hb k hk1 hk2)
      blkTag := fun P hP =>
        (hbk (4 * P) (h4 0 (by decide) P (lt_of_le_of_lt hP hBf_lt))).trans (hrep.blkTag P hP)
      blkMeta1 := fun P hP =>
        (hbk (4 * P + 1) (h4 1 (by decide) P (lt_trans hP hBf_lt))).trans (hrep.blkMeta1 P hP)
      blkMeta2 := fun P hP =>
        (hbk (4 * P + 2) (h4 2 (by decide) P (lt_of_le_of_lt hP hBf_lt))).trans (hrep.blkMeta2 P hP)
      unresStack := fun i hi =>
        (hbk (4 * i + 3) (h4 3 (by decide) i (lt_of_lt_of_le hi hUnres_le))).trans
          (hrep.unresStack i hi)
      freeTbStack := htl.1, tbPhysBlk := htl.2.1
      tailOwnerBkt := htl.2.2.1, tailOwnerRing := htl.2.2.2 }

private def startTopSwapProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (S, D)) => do
    Memory.write (L.hdrBase + 4) 1
    Memory.write (L.hdrBase + 5) S
    Memory.write (L.hdrBase + 6) D
    Memory.write (L.hdrBase + 7) 0

private theorem startTopSwapProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hS : S < L.maxBlks) (hD : D < L.maxBlks) :
    Memory.FramedTriple w s₀ (startTopSwapProg (L, (S, D))) 4 L.hdrReg fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.startTopSwap S D) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have h01 : Fits w 0 ∧ Fits w 1 := ⟨hval.hwEq ▸ Nat.two_pow_pos _,
    (by decide : 1 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hval.eleven_le_w)⟩
  unfold startTopSwapProg
  refine (show Memory.FramedTriple w s₀ _ (1 + (1 + (1 + 1))) L.hdrReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (ft_wrHdr hwf hfr (by decide : 4 < 8) h01.2) le_rfl
    fun _ s₁ ⟨_, f₁, hw₁, e4, o4⟩ hm1 => ?_
  refine Memory.FramedTriple.call
    (ft_wrHdr hw₁ (f₁ ▸ hfr) (by decide : 5 < 8) (hS.trans hval.fits_maxBlks)) le_rfl
    fun _ s₂ ⟨_, f₂, hw₂, e5, o5⟩ hm2 => ?_
  refine Memory.FramedTriple.call
    (ft_wrHdr hw₂ (f₂ ▸ f₁ ▸ hfr) (by decide : 6 < 8) (hD.trans hval.fits_maxBlks)) le_rfl
    fun _ s₃ ⟨_, f₃, hw₃, e6, o6⟩ hm3 => ?_
  refine (ft_wrHdr hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by decide : 7 < 8) h01.1).weaken le_rfl
    fun _ t ⟨_, f₄, hwt, e7, o7⟩ hm4 => ?_
  have hs0 : ∀ {j}, j < 4 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) := fun hj =>
    (o7 _ (by omega)).trans ((o6 _ (by omega)).trans ((o5 _ (by omega)).trans (o4 _ (by omega))))
  exact ⟨rfl, f₄.trans (f₃.trans (f₂.trans f₁)), hwt, rep_of_hdr_modifies hval hfr hrep hcv
      (hm1.trans (hm2.trans (hm3.trans hm4))) (hs0 (by decide)) (hs0 (by decide)) (hs0 (by decide))
      (hs0 (by decide)) ((o7 _ (by omega)).trans ((o6 _ (by omega)).trans ((o5 _ (by omega)).trans
        e4))) ((o7 _ (by omega)).trans ((o6 _ (by omega)).trans e5)) ((o7 _ (by omega)).trans e6)
      e7, BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hval.disj_pairs.1.1
      (hm1.trans (hm2.trans (hm3.trans hm4)))⟩

private theorem realizesBounded_startTopSwap :
    RealizesBounded .exact startTopSwapProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (S, D)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ Fits w S ∧ Fits w D)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨L, ⟨S, D⟩⟩
    dsimp only at *
    obtain ⟨hval, hfr, hS, hD⟩ := h
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    unfold Fits at *
    omega

private structure CommitTopSwapArgs where
  src : ℕ
  dst : ℕ
  tagS : ℕ
  m1S : ℕ
  m2S : ℕ
  posD : ℕ
  tbD : ℕ
  deriving DecidableEq

private word_enc_structure commitTopSwapArgsWords : CommitTopSwapArgs where
  src : wordWords, dst : wordWords, tagS : wordWords, m1S : wordWords,
  m2S : wordWords, posD : wordWords, tbD : wordWords

private instance : WordEncoding CommitTopSwapArgs := ⟨7, commitTopSwapArgsWords⟩

private def commitTopSwapBlk6Prog : BlockPoolLayout × CommitTopSwapArgs → Memory.Prog Unit
  | (L, a) => do
    (do wrBlkArrProg (L, (4 * a.dst, a.tagS))
        wrBlkArrProg (L, (4 * a.src, 0)))
    (do wrBlkArrProg (L, (4 * a.dst + 1, a.m1S))
        wrBlkArrProg (L, (4 * a.src + 1, a.posD)))
    (do wrBlkArrProg (L, (4 * a.dst + 2, a.m2S))
        wrBlkArrProg (L, (4 * a.src + 2, a.tbD)))

private theorem wrBlkPair_update_eq {m₀ m₁ : ℕ → ℕ} {D S vD vS off P : ℕ}
    (hD : m₁ (4 * D + off) = vD) (hS : m₁ (4 * S + off) = vS)
    (ho : P ≠ D → P ≠ S → m₁ (4 * P + off) = m₀ (4 * P + off)) :
    m₁ (4 * P + off) =
      Function.update (Function.update (fun Q => m₀ (4 * Q + off)) D vD) S vS P := by
  by_cases hPS : P = S
  · rw [hPS, Function.update_self, hS]
  · rw [Function.update_of_ne hPS]
    by_cases hPD : P = D
    · rw [hPD, Function.update_self, hD]
    · rw [Function.update_of_ne hPD]
      exact ho hPD hPS

private theorem wrBlkPair_chain_ft {w off D S vD vS : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hoff : off < 3) (hD : D < L.maxBlks) (hS : S < L.maxBlks) (hSD : S ≠ D)
    (hvD : vD < 2 ^ L.ptrBits) (hvS : vS < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (do wrBlkArrProg (L, (4 * D + off, vD))
          wrBlkArrProg (L, (4 * S + off, vS))) 8 L.blkReg fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      readPacked L.blkBase L.ptrBits L.w t.mem (4 * D + off) = vD ∧
      readPacked L.blkBase L.ptrBits L.w t.mem (4 * S + off) = vS ∧
      ∀ idx, idx ≠ 4 * D + off → idx ≠ 4 * S + off →
        readPacked L.blkBase L.ptrBits L.w t.mem idx =
          readPacked L.blkBase L.ptrBits L.w s₀.mem idx := by
  have w1 := ft_wrBlk hval hwf hfr (by omega : 4 * D + off < 4 * L.maxBlks) hvD
  refine (show Memory.FramedTriple w s₀ _ (4 + 4) L.blkReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call w1 le_rfl fun _ s₁ ⟨_, f₁, hw₁, e1, o1⟩ _ => ?_
  refine (ft_wrBlk hval hw₁ (f₁ ▸ hfr) (by omega : 4 * S + off < 4 * L.maxBlks) hvS).weaken
    le_rfl fun _ t ⟨_, f₂, hwt, e2, o2⟩ _ => ?_
  exact ⟨rfl, f₂.trans f₁, hwt, (o2 _ (by omega)).trans e1, e2,
    fun idx h1 h2 => (o2 idx h2).trans (o1 idx h1)⟩

private abbrev Blk6Post (L : BlockPoolLayout) (S D tagS m1S m2S posD tbD : ℕ)
    (m₀ m₁ : ℕ → ℕ) : Prop :=
  (∀ P < L.maxBlks, L.rdBlkTag m₁ P =
    Function.update (Function.update (L.rdBlkTag m₀) D tagS) S 0 P) ∧
  (∀ P < L.maxBlks, L.rdBlkMeta1 m₁ P =
    Function.update (Function.update (L.rdBlkMeta1 m₀) D m1S) S posD P) ∧
  (∀ P < L.maxBlks, L.rdBlkMeta2 m₁ P =
    Function.update (Function.update (L.rdBlkMeta2 m₀) D m2S) S tbD P) ∧
  (∀ i < L.maxBlks, L.rdUnresStack m₁ i = L.rdUnresStack m₀ i)

private theorem commitTopSwapBlk6_ft {w S D tagS m1S m2S posD tbD : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hD : D < L.maxBlks) (hS : S < L.maxBlks) (hSD : S ≠ D)
    (hvs : tagS < 2 ^ L.ptrBits ∧ m1S < 2 ^ L.ptrBits ∧ m2S < 2 ^ L.ptrBits ∧
      posD < 2 ^ L.ptrBits ∧ tbD < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (commitTopSwapBlk6Prog (L, ⟨S, D, tagS, m1S, m2S, posD, tbD⟩)) 24 L.blkReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        Blk6Post L S D tagS m1S m2S posD tbD s₀.mem t.mem := by
  have h0 := wrBlkPair_chain_ft hval hwf hfr (by decide : 0 < 3) hD hS hSD hvs.1
    (Nat.two_pow_pos _)
  simp only [Nat.add_zero] at h0
  unfold commitTopSwapBlk6Prog
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (8 + (8 + 8)) L.blkReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call h0 le_rfl fun _ s₁ ⟨_, f₁, hw₁, a0, b0, o0⟩ _ => ?_
  refine Memory.FramedTriple.call
    (wrBlkPair_chain_ft hval hw₁ (f₁ ▸ hfr) (by decide : 1 < 3) hD hS hSD hvs.2.1 hvs.2.2.2.1)
    le_rfl fun _ s₂ ⟨_, f₂, hw₂, a1, b1, o1⟩ _ => ?_
  refine (wrBlkPair_chain_ft hval hw₂ (f₂ ▸ f₁ ▸ hfr) (by decide : 2 < 3) hD hS hSD hvs.2.2.1
    hvs.2.2.2.2).weaken le_rfl fun _ t ⟨_, f₃, hwt, a2, b2, o2⟩ _ => ?_
  have hblk_unres : ∀ i < L.maxBlks, L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i := fun i _ =>
    (o2 _ (by omega) (by omega)).trans
      ((o1 _ (by omega) (by omega)).trans (o0 _ (by omega) (by omega)))
  refine ⟨rfl, f₃.trans (f₂.trans f₁), hwt,
    fun P _ => wrBlkPair_update_eq (off := 0)
      ((o2 _ (by omega) (by omega)).trans ((o1 _ (by omega) (by omega)).trans a0))
      ((o2 _ (by omega) (by omega)).trans ((o1 _ (by omega) (by omega)).trans b0))
      fun hPD hPS => (o2 _ (by omega) (by omega)).trans
        ((o1 _ (by omega) (by omega)).trans (o0 _ (by omega) (by omega))),
    fun P _ => wrBlkPair_update_eq (off := 1) ((o2 _ (by omega) (by omega)).trans a1)
      ((o2 _ (by omega) (by omega)).trans b1) fun hPD hPS => (o2 _ (by omega) (by omega)).trans
        ((o1 _ (by omega) (by omega)).trans (o0 _ (by omega) (by omega))),
    fun P _ => wrBlkPair_update_eq (off := 2) a2 b2 fun hPD hPS =>
      (o2 _ (by omega) (by omega)).trans
        ((o1 _ (by omega) (by omega)).trans (o0 _ (by omega) (by omega))),
    hblk_unres⟩

private theorem realizesBounded_commitTopSwapBlk6 :
    RealizesBounded .exact commitTopSwapBlk6Prog
      (WordEncoding.encode (α := BlockPoolLayout × CommitTopSwapArgs))
      (WordEncoding.encode (α := Unit))
      (fun w (L, a) _ =>
        L.Valid w ∧ a.dst < L.maxBlks ∧ a.src < L.maxBlks ∧ Fits w a.tagS ∧ Fits w a.m1S ∧
        Fits w a.m2S ∧ Fits w a.posD ∧ Fits w a.tbD) (fun _ _ => 0) := by
  have hbk := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, a⟩
    dsimp only at *
    obtain ⟨hval, hD, hS, htg, hm1, hm2, hpD, htbD⟩ := h
    have := hval.bounds_for_omega
    have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
    have hfb := hval.hfitBlk
    unfold Fits at *
    first
    | exact hval | exact htg | exact h0 | exact hm1 | exact hpD | exact hm2 | exact htbD
    | omega

private def commitTopSwapBranchProg : BlockPoolLayout × CommitTopSwapArgs → Memory.Prog Unit
  | (L, a) => do
    (if a.tagS = 0 then wrBlkArrProg (L, (4 * a.m1S + 3, a.dst))
     else if a.tagS = 1 then wrSlabOfIdxProg (L, (a.m1S * L.maxSlabs + a.m2S, a.dst))
     else wrBktMetaProg (L, (L.bktStride * a.m1S + 4, a.dst)))
    wrBlkArrProg (L, (4 * a.posD + 3, a.src))
    wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * a.tbD + 1, a.src))
    if a.tagS ≠ 1 then wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * a.m2S + 1, a.dst))
    else pure ()

private structure CommitBranchPost (L : BlockPoolLayout) (S D tagS m1S m2S posD tbD : ℕ)
    (m₀ m₁ : ℕ → ℕ) : Prop where
  hdr : ∀ j < 8, m₁ (L.hdrBase + j) = m₀ (L.hdrBase + j)
  blk : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w m₁ idx =
    if tagS = 0 ∧ idx = 4 * m1S + 3 then D
    else if idx = 4 * posD + 3 then S
    else readPacked L.blkBase L.ptrBits L.w m₀ idx
  tr : ∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w m₁ idx =
    if tagS ≠ 1 ∧ idx = 6 * L.M * L.K + 2 * m2S + 1 then D
    else if idx = 6 * L.M * L.K + 2 * tbD + 1 then S
    else readPacked L.tailRingBase L.ptrBits L.w m₀ idx
  bm : ∀ idx < L.bktStride * L.M, L.rdBktMeta m₁ idx =
    if tagS ≠ 0 ∧ tagS ≠ 1 ∧ idx = L.bktStride * m1S + 4 then D
    else L.rdBktMeta m₀ idx
  sb : ∀ idx < L.M * L.maxSlabs, readPacked L.slabOfBase L.ptrBits L.w m₁ idx =
    if tagS = 1 ∧ idx = m1S * L.maxSlabs + m2S then D
    else readPacked L.slabOfBase L.ptrBits L.w m₀ idx
  to_ : ∀ idx < 16 * L.M * L.K, readPacked L.tailOwnerBase L.ptrBits L.w m₁ idx =
    readPacked L.tailOwnerBase L.ptrBits L.w m₀ idx

private abbrev BranchPost (L : BlockPoolLayout) (bp : BlockPoolState) (m₀ m₁ : ℕ → ℕ) : Prop :=
  CommitBranchPost L bp.topSwapSrc bp.topSwapDst (bp.blkTag bp.topSwapSrc)
    (bp.blkMeta1 bp.topSwapSrc) (bp.blkMeta2 bp.topSwapSrc)
    (bp.blkMeta1 bp.topSwapDst) (bp.blkMeta2 bp.topSwapDst) m₀ m₁

private abbrev HeadPost (L : BlockPoolLayout) (tagS m1S m2S D : ℕ) (m₂ m₃ : ℕ → ℕ) : Prop :=
  (∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w m₃ idx =
    if tagS = 0 ∧ idx = 4 * m1S + 3 then D else readPacked L.blkBase L.ptrBits L.w m₂ idx) ∧
  (∀ idx < L.M * L.maxSlabs, readPacked L.slabOfBase L.ptrBits L.w m₃ idx =
    if tagS = 1 ∧ idx = m1S * L.maxSlabs + m2S then D
    else readPacked L.slabOfBase L.ptrBits L.w m₂ idx) ∧
  (∀ idx < L.bktStride * L.M, L.rdBktMeta m₃ idx =
    if tagS ≠ 0 ∧ tagS ≠ 1 ∧ idx = L.bktStride * m1S + 4 then D else L.rdBktMeta m₂ idx) ∧
  L.BktMetaOtherFrame m₂ m₃

private theorem commitTopSwapHead_tag2 {w D tagS m1S m2S : ℕ} {L : BlockPoolLayout}
    {s₂ : Memory.State} (hval : L.Valid w) (hw₂ : Memory.WellFormed w s₂)
    (hfr₂ : L.inFrontier s₂.frontier) (hD : D < 2 ^ L.ptrBits) (h0 : tagS ≠ 0) (h1 : tagS ≠ 1)
    (hm1 : m1S < L.M) :
    Memory.FramedTriple w s₂ (wrBktMetaProg (L, (L.bktStride * m1S + 4, D))) 4
      (L.blkReg ∪ L.slabOfReg ∪ L.bktMetaReg) fun r s₃ =>
      r = () ∧ s₃.frontier = s₂.frontier ∧ Memory.WellFormed w s₃ ∧
      HeadPost L tagS m1S m2S D s₂.mem s₃.mem := by
  have hd := hval.disj_pairs
  refine (ft_wrBktMeta hval hw₂ hfr₂ (BlockPoolLayout.bktMeta_idx_lt hval hm1 (by omega)) hD).weaken
    Set.subset_union_right fun _ t ⟨_, ft, hwt, e1, o1⟩ hm =>
    ⟨rfl, ft, hwt, fun idx hi => by
      rw [ite_eq_right (fun h => h0 h.1)]
      exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hi hm,
    fun idx hi => by
      rw [ite_eq_right (fun h => h1 h.1)]
      exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.1 hd.2.1.1 hi hm,
    fun idx hi => by
      simp only [ne_eq, h0, h1, not_false_eq_true, true_and]
      split_ifs with he
      · exact he ▸ e1
      · exact o1 idx he,
    bktMetaOtherFrame_of_bktMeta_slot hm1 (by omega : 4 < 5) (fun _ _ hn => o1 _ hn)⟩

private theorem commitTopSwapHead_ft {w D tagS m1S m2S : ℕ} {L : BlockPoolLayout}
    {s₂ : Memory.State} (hval : L.Valid w) (hw₂ : Memory.WellFormed w s₂)
    (hfr₂ : L.inFrontier s₂.frontier) (hD : D < 2 ^ L.ptrBits)
    (ht0 : tagS = 0 → m1S < L.maxBlks) (ht1 : tagS = 1 → m1S < L.M ∧ m2S < L.maxSlabs)
    (ht2 : tagS ≠ 0 → tagS ≠ 1 → m1S < L.M) :
    Memory.FramedTriple w s₂
      (if tagS = 0 then wrBlkArrProg (L, (4 * m1S + 3, D))
       else if tagS = 1 then wrSlabOfIdxProg (L, (m1S * L.maxSlabs + m2S, D))
       else wrBktMetaProg (L, (L.bktStride * m1S + 4, D)))
      4 (L.blkReg ∪ L.slabOfReg ∪ L.bktMetaReg) fun r s₃ =>
      r = () ∧ s₃.frontier = s₂.frontier ∧ Memory.WellFormed w s₃ ∧
      HeadPost L tagS m1S m2S D s₂.mem s₃.mem := by
  have hd := hval.disj_pairs
  by_cases h0 : tagS = 0
  · rw [ite_eq_left h0]
    have ht0' := ht0 h0
    refine (ft_wrBlk hval hw₂ hfr₂ (by omega) hD).weaken
      (Set.subset_union_left.trans Set.subset_union_left) fun _ t ⟨_, ft, hwt, e1, o1⟩ hm =>
      ⟨rfl, ft, hwt, fun idx hi => by
        simp only [h0, true_and]
        split_ifs with he
        · exact he ▸ e1
        · exact o1 idx he,
      fun idx hi => by
        rw [ite_eq_right (fun h => by omega)]
        exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.1 hd.2.2.1.2.1.symm hi hm,
      fun idx hi => by
        rw [ite_eq_right (fun h => h.1 h0)]
        exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.1 hd.2.1.2.2.1.symm hi hm,
      BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr₂ hd.2.1.2.2.1.symm hm⟩
  · rw [ite_eq_right h0]
    by_cases h1 : tagS = 1
    · rw [ite_eq_left h1]
      refine (ft_wrSlabOf hval hw₂ hfr₂
        (BlockPoolLayout.slabOf_idx_lt (ht1 h1).1 (ht1 h1).2) hD).weaken
        (Set.subset_union_right.trans Set.subset_union_left)
        fun _ t ⟨_, ft, hwt, e1, o1⟩ hm =>
        ⟨rfl, ft, hwt, fun idx hi => by
          rw [ite_eq_right (fun h => h0 h.1)]
          exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.2.2.1 hd.2.2.1.2.1 hi hm,
        fun idx hi => by
          simp only [h1, true_and]
          split_ifs with he
          · exact he ▸ e1
          · exact o1 idx he,
        fun idx hi => by
          rw [ite_eq_right (fun h => h.2.1 h1)]
          exact rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.1 hd.2.1.1.symm hi hm,
        BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr₂ hd.2.1.1.symm hm⟩
    · rw [ite_eq_right h1]
      exact commitTopSwapHead_tag2 hval hw₂ hfr₂ hD h0 h1 (ht2 h0 h1)

private theorem commitTopSwapTail_ft {w posD tbD m2S tagS S D : ℕ} {L : BlockPoolLayout}
    {s₃ : Memory.State} (hval : L.Valid w) (hw₃ : Memory.WellFormed w s₃)
    (hfr₃ : L.inFrontier s₃.frontier) (hpD : posD < L.maxBlks) (htbD : tbD < 8 * L.M)
    (hm2S : tagS ≠ 1 → m2S < 8 * L.M) (hm2_ne : tagS ≠ 1 → m2S ≠ tbD)
    (hS : S < 2 ^ L.ptrBits) (hD : D < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₃
      (do wrBlkArrProg (L, (4 * posD + 3, S))
          wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tbD + 1, S))
          if tagS ≠ 1 then wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * m2S + 1, D))
          else pure ())
      12 (L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₃.frontier ∧ Memory.WellFormed w t ∧
      (∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w t.mem idx =
        if idx = 4 * posD + 3 then S else readPacked L.blkBase L.ptrBits L.w s₃.mem idx) ∧
      (∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w t.mem idx =
        if tagS ≠ 1 ∧ idx = 6 * L.M * L.K + 2 * tbD + 1 then S
        else if tagS ≠ 1 ∧ idx = 6 * L.M * L.K + 2 * m2S + 1 then D
        else if tagS = 1 ∧ idx = 6 * L.M * L.K + 2 * tbD + 1 then S
        else readPacked L.tailRingBase L.ptrBits L.w s₃.mem idx) := by
  have hd := hval.disj_pairs
  refine (show Memory.FramedTriple w s₃ _ (4 + (4 + 4)) (L.blkReg ∪ L.tailRingReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call
    (ft_wrBlk hval hw₃ hfr₃ (by omega : 4 * posD + 3 < 4 * L.maxBlks) hS)
    Set.subset_union_left fun _ s₄ ⟨_, f₄, hw₄, e1, o1⟩ hm1 => ?_
  refine Memory.FramedTriple.call
    (ft_wrTailRing hval hw₄ (f₄ ▸ hfr₃) (BlockPoolLayout.tb_idx_lt htbD).2 hS)
    Set.subset_union_right fun _ s₅ ⟨_, f₅, hw₅, e2, o2⟩ hm2 => ?_
  have hfr₅ : L.inFrontier s₅.frontier := f₅ ▸ f₄ ▸ hfr₃
  have hbk5 : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₅.mem idx =
      if idx = 4 * posD + 3 then S else readPacked L.blkBase L.ptrBits L.w s₃.mem idx :=
    fun idx hi => by
      rw [rdPacked_eq_of_modifies_disj hval (f₄ ▸ hfr₃) L.reg_sub_fp.2.2.2.2.1 hd.2.2.2.1.1 hi hm2]
      split_ifs with h
      · exact h ▸ e1
      · exact o1 idx h
  have htr5 : ∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w s₅.mem idx =
      if idx = 6 * L.M * L.K + 2 * tbD + 1 then S
      else readPacked L.tailRingBase L.ptrBits L.w s₃.mem idx := fun idx hi => by
    split_ifs with h
    · exact h ▸ e2
    · exact (o2 idx h).trans
        (rdPacked_eq_of_modifies_disj hval hfr₃ L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm hi hm1)
  refine Memory.FramedTriple.ite (fun hnt1 => (ft_wrTailRing hval hw₅ hfr₅
      (BlockPoolLayout.tb_idx_lt (hm2S hnt1)).2 hD).weaken Set.subset_union_right
      fun _ t ⟨_, f₆, hwt, e3, o3⟩ hm3 => ⟨rfl, f₆.trans (f₅.trans f₄), hwt, fun idx hi =>
        (rdPacked_eq_of_modifies_disj hval hfr₅ L.reg_sub_fp.2.2.2.2.1 hd.2.2.2.1.1 hi hm3).trans
          (hbk5 idx hi), fun idx hi => by
        simp only [ne_eq, hnt1, not_false_eq_true, true_and, false_and, ↓reduceIte]
        by_cases htb : idx = 6 * L.M * L.K + 2 * tbD + 1
        · have hne := hm2_ne hnt1
          rw [o3 idx (by omega), htr5 idx hi, ite_eq_left htb, ite_eq_left htb]
        · rw [ite_eq_right htb]
          by_cases hm2 : idx = 6 * L.M * L.K + 2 * m2S + 1
          · rw [hm2, ite_eq_left rfl, e3]
          · rw [ite_eq_right hm2, o3 idx hm2, htr5 idx hi, ite_eq_right htb]⟩)
    fun hnt1 => (Memory.FramedTriple.pure (c := 0) ⟨rfl, f₅.trans f₄, hw₅, hbk5, fun idx hi => by
      simp only [ne_eq, not_not.mp hnt1, not_true_eq_false, false_and, ↓reduceIte, true_and]
      exact htr5 idx hi⟩).mono (by decide) fun _ _ h => h

private theorem commitTopSwap_branch_tail_pres {w : ℕ} {L : BlockPoolLayout}
    {s₂ s₃ t : Memory.State} (hval : L.Valid w) (hfr₂ : L.inFrontier s₂.frontier)
    (hfr₃ : L.inFrontier s₃.frontier)
    (hm1 : Memory.Modifies (L.blkReg ∪ L.slabOfReg ∪ L.bktMetaReg) s₂ s₃)
    (hm2 : Memory.Modifies (L.blkReg ∪ L.tailRingReg) s₃ t) :
    (∀ j < 8, t.mem (L.hdrBase + j) = s₂.mem (L.hdrBase + j)) ∧
    (∀ idx < L.M * L.maxSlabs, readPacked L.slabOfBase L.ptrBits L.w t.mem idx =
      readPacked L.slabOfBase L.ptrBits L.w s₃.mem idx) ∧
    (∀ idx < L.bktStride * L.M, L.rdBktMeta t.mem idx = L.rdBktMeta s₃.mem idx) ∧
    (∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w s₃.mem idx =
      readPacked L.tailRingBase L.ptrBits L.w s₂.mem idx) ∧
    (∀ idx < 16 * L.M * L.K, readPacked L.tailOwnerBase L.ptrBits L.w t.mem idx =
      readPacked L.tailOwnerBase L.ptrBits L.w s₂.mem idx) ∧
    L.BktMetaOtherFrame s₃.mem t.mem := by
  have hd := hval.disj_pairs
  have h2bm := Disjoint.union_left hd.2.1.2.2.1.symm hd.2.1.2.1.symm
  exact
    ⟨fun j hj => (hdr_eq_of_modifies_disj hfr₃ hj
        (Disjoint.union_left hd.1.2.2.2.1.symm hd.1.2.2.1.symm) hm2).trans
        (hdr_eq_of_modifies_disj hfr₂ hj
          ((Disjoint.union_left hd.1.2.2.2.1.symm hd.1.2.1.symm).union_left hd.1.1.symm) hm1),
      fun i hi => rdPacked_eq_of_modifies_disj hval hfr₃ L.reg_sub_fp.2.2.1
        (Disjoint.union_left hd.2.2.1.2.1.symm hd.2.2.1.1.symm) hi hm2,
      fun i hi => rdPacked_eq_of_modifies_disj hval hfr₃ L.reg_sub_fp.2.1 h2bm hi hm2,
      fun i hi => rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.2.1
        ((Disjoint.union_left hd.2.2.2.1.1.symm hd.2.2.1.1).union_left hd.2.1.2.1) hi hm1,
      fun i hi => (rdPacked_eq_of_modifies_disj hval hfr₃ L.reg_sub_fp.2.2.2.2.2
        (Disjoint.union_left hd.2.2.2.2 hd.2.2.2.1.2) hi hm2).trans
        (rdPacked_eq_of_modifies_disj hval hfr₂ L.reg_sub_fp.2.2.2.2.2
          ((Disjoint.union_left hd.2.2.2.2 hd.2.2.1.2.2).union_left hd.2.1.2.2.2) hi hm1),
      BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr₃ h2bm hm2⟩

private theorem commitTopSwapBranch_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₂ : Memory.State} (hval : L.Valid w) (hw₂ : Memory.WellFormed w s₂)
    (hfr₂ : L.inFrontier s₂.frontier) (hM : bp.M = L.M) (hms : bp.maxSlabs = L.maxSlabs)
    (hBf_lt : bp.bFull < L.maxBlks) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    let S := bp.topSwapSrc
    let D := bp.topSwapDst
    Memory.FramedTriple w s₂
      (commitTopSwapBranchProg (L,
        ⟨S, D, bp.blkTag S, bp.blkMeta1 S, bp.blkMeta2 S, bp.blkMeta1 D, bp.blkMeta2 D⟩))
      16 L.footprint fun r t =>
      r = () ∧ t.frontier = s₂.frontier ∧ Memory.WellFormed w t ∧
      BranchPost L bp s₂.mem t.mem ∧ L.BktMetaOtherFrame s₂.mem t.mem := by
  have htv := hcv.topSwap_valid ha1
  have hpb := ptr_bounds hval
  have htag := hcv.blkTag_lt _ htv.2.1
  have htbD := hcv.tbAlloc.tb_fwd _ htv.2.2.1.le (Or.inl htv.2.2.2.1)
  unfold commitTopSwapBranchProg
  dsimp only
  refine (show Memory.FramedTriple w s₂ _ (4 + 12) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (commitTopSwapHead_ft (m1S := bp.blkMeta1 bp.topSwapSrc)
      (m2S := bp.blkMeta2 bp.topSwapSrc) hval hw₂ hfr₂
      ((htv.2.2.1.trans hBf_lt).trans_le hpb.2.2.2.2.2.2.1)
      (fun ht0 => (hcv.unres_bwd _ htv.2.1 ht0).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le))
      (fun ht1 => let hs := hcv.slab_bwd _ htv.2.1 ht1
        ⟨hM ▸ hs.1, hms ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1⟩)
      (fun _ _ => hM ▸ (hcv.act_bwd _ htv.2.1 (by omega)).1))
    (Set.union_subset (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.2.1) L.reg_sub_fp.2.1)
    fun _ s₃ ⟨_, f₃, hw₃, hbk₃, hsb₃, hbm₃, hbmo₁⟩ hm1 =>
    (commitTopSwapTail_ft hval hw₃ (f₃ ▸ hfr₂)
      ((hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le))
      (hM ▸ htbD.1.trans_le hcv.tbAlloc.tbHighWater_le_max)
      (fun h1 => hM ▸ (hcv.tbAlloc.tb_fwd _ htv.2.1.le (by omega)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max)
      (fun h1 heq => htv.2.2.2.2 ((hcv.tbAlloc.tb_fwd _ htv.2.1.le (by omega)).2.symm.trans
        ((congrArg bp.tbPhysBlk heq).trans htbD.2)))
      ((htv.2.1.trans hBf_lt).trans_le hpb.2.2.2.2.2.2.1)
      ((htv.2.2.1.trans hBf_lt).trans_le hpb.2.2.2.2.2.2.1)).weaken
      (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.2.2.1)
      fun _ t ⟨_, f₄, hwt, hbk4, htr4⟩ hm2 => by
    have hp := commitTopSwap_branch_tail_pres hval hfr₂ (f₃ ▸ hfr₂) hm1 hm2
    refine ⟨rfl, f₄.trans f₃, hwt, ⟨hp.1, fun idx hi => ?_, fun idx hi => ?_,
      fun idx hi => (hp.2.2.1 idx hi).trans (hbm₃ idx hi),
      fun idx hi => (hp.2.1 idx hi).trans (hsb₃ idx hi), hp.2.2.2.2.1⟩, hbmo₁.trans hp.2.2.2.2.2⟩
    · rw [hbk4 idx hi, hbk₃ idx hi]
      split_ifs with hD hS
      · exact absurd (htv.2.2.2.2 ((hcv.unres_bwd _ htv.2.1 hS.1).2.symm.trans
          ((congrArg bp.unresStack (by omega)).trans (hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).2)))
          False.elim
      all_goals rfl
    · rw [htr4 idx hi, hp.2.2.2.1 idx hi]
      have hne : bp.blkTag bp.topSwapSrc ≠ 1 →
          bp.blkMeta2 bp.topSwapSrc ≠ bp.blkMeta2 bp.topSwapDst := fun h1 heq => htv.2.2.2.2
        ((hcv.tbAlloc.tb_fwd _ htv.2.1.le (by omega)).2.symm.trans
          ((congrArg bp.tbPhysBlk heq).trans htbD.2))
      by_cases ht1 : bp.blkTag bp.topSwapSrc = 1
      all_goals simp only [ht1, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        not_false_eq_true, true_and]
      have hne' := hne ht1
      split_ifs
      all_goals first | rfl | omega

private theorem realizesBounded_commitTopSwapBranch :
    RealizesBounded .exact commitTopSwapBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × CommitTopSwapArgs))
      (WordEncoding.encode (α := Unit))
      (fun w (L, a) _ =>
        L.Valid w ∧ Fits w a.src ∧ Fits w a.dst ∧ a.posD < L.maxBlks ∧ a.tbD < 8 * L.M ∧
        (a.tagS = 0 → a.m1S < L.maxBlks ∧ a.m2S < 8 * L.M) ∧
        (a.tagS = 1 → a.m1S < L.M ∧ a.m2S < L.maxSlabs) ∧
        (a.tagS ≠ 0 → a.tagS ≠ 1 → a.m1S < L.M ∧ a.m2S < 8 * L.M)) (fun _ _ => 0) := by
  have hbk := realizesBounded_wrBlkArr
  have hsb := realizesBounded_wrSlabOfIdx
  have hbm := realizesBounded_wrBktMeta
  have htr := realizesBounded_wrTailRingIdx
  realize
  all_goals
    rcases d with ⟨L, a⟩
    dsimp only at *
    obtain ⟨hval, hS, hD, hpD, htbD, ht0, ht1, ht2⟩ := h
    have := hval.bounds_for_omega
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have htc := hval.fits_tailRingCap
    have hm2_of_ne1 : a.tagS ≠ 1 → a.m2S < 8 * L.M := fun h1 =>
      if h0 : a.tagS = 0 then (ht0 h0).2 else (ht2 h0 h1).2
    try (have h0 := ht0 (by assumption))
    try (have h1' := ht1 (by assumption))
    try (have h2' := ht2 (by assumption) (by assumption))
    first
    | exact hval | exact hS | exact hD
    | exact BlockPoolLayout.slabOf_idx_lt h1'.1 h1'.2
    | exact (BlockPoolLayout.slabOf_idx_lt h1'.1 h1'.2).trans hval.hfitSlabOf
    | exact BlockPoolLayout.bktMeta_idx_lt hval h2'.1 (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval h2'.1 (by omega)
    | exact (BlockPoolLayout.tb_idx_lt htbD).2
    | exact (BlockPoolLayout.tb_idx_lt htbD).2.trans htc
    | exact (BlockPoolLayout.tb_idx_lt (hm2_of_ne1 (by assumption))).2
    | exact (BlockPoolLayout.tb_idx_lt (hm2_of_ne1 (by assumption))).2.trans htc
    | (unfold Fits at *
       omega)

private def commitTopSwapAtProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (S, D)) => do
    let tagS ← rdBlkArrProg (L, 4 * S)
    let m1S ← rdBlkArrProg (L, 4 * S + 1)
    let m2S ← rdBlkArrProg (L, 4 * S + 2)
    let posD ← rdBlkArrProg (L, 4 * D + 1)
    let tbD ← rdBlkArrProg (L, 4 * D + 2)
    Memory.write (L.hdrBase + 4) 0
    Memory.write (L.hdrBase + 7) 0
    let args : CommitTopSwapArgs := ⟨S, D, tagS, m1S, m2S, posD, tbD⟩
    commitTopSwapBlk6Prog (L, args)
    commitTopSwapBranchProg (L, args)

private theorem commitTopSwap_rep_bkt_meta {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂) (hp : BranchPost L bp s₂.mem t.mem) :
    let bp' := bp.commitTopSwap
    ∀ b < L.M,
      L.rdBktMeta t.mem (L.bktStride * b + 0) = bp'.q b ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = bp'.r b ∧
      L.rdBktMeta t.mem (L.bktStride * b + 2) = bp'.head b ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = bp'.actCode b ∧
      (bp'.actCode b ≠ 0 → L.rdBktMeta t.mem (L.bktStride * b + 4) = bp'.actBlk b) := by
  dsimp only
  have hd := hval.disj_pairs
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hb_s2 : ∀ idx < L.bktStride * L.M, L.rdBktMeta s₂.mem idx = L.rdBktMeta s₀.mem idx :=
    fun idx hi => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hi hm
  intro b hb
  have hlt4 : ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b + j) =
      L.rdBktMeta s₀.mem (L.bktStride * b + j) := fun j hj => by
    have hbl := BlockPoolLayout.bktMeta_idx_lt hval hb (by omega : j < 5)
    rw [hp.bm _ hbl, ite_eq_right (fun h =>
      BlockPoolLayout.bktMeta_idx_inj hval (by omega) (by omega) (Or.inr (by omega)) h.2.2),
      hb_s2 _ hbl]
  refine ⟨(hlt4 0 (by decide)).trans ((hrep.bkt_q b hb).trans (congrFun hf.q b).symm),
    (hlt4 1 (by decide)).trans ((hrep.bkt_r b hb).trans (congrFun hf.r b).symm),
    (hlt4 2 (by decide)).trans ((hrep.bkt_head b hb).trans (congrFun hf.head b).symm),
    (hlt4 3 (by decide)).trans ((hrep.bkt_actCode b hb).trans (congrFun hf.actCode b).symm),
    fun hac => ?_⟩
  have hac0 : bp.actCode b ≠ 0 := (congrFun hf.actCode b) ▸ hac
  have hbl4 := BlockPoolLayout.bktMeta_idx_lt hval hb (by decide : 4 < 5)
  rw [hp.bm _ hbl4]
  unfold BlockPoolState.commitTopSwap
  dsimp only
  by_cases ht01 : bp.blkTag bp.topSwapSrc = 0 ∨ bp.blkTag bp.topSwapSrc = 1
  · rw [ite_eq_right (fun h => ht01.elim h.1 h.2.1), hb_s2 _ hbl4, hrep.bkt_actBlk b hb hac0]
    rcases ht01 with h | h
    · rw [ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (fun h => ht01 (Or.inl h)), ite_eq_right (fun h => ht01 (Or.inr h))]
    dsimp only
    by_cases hbm : b = bp.blkMeta1 bp.topSwapSrc
    · rw [hbm, ite_eq_left ⟨fun h => ht01 (Or.inl h), fun h => ht01 (Or.inr h), rfl⟩,
        Function.update_self]
    · rw [ite_eq_right fun h => absurd h.2.2 (BlockPoolLayout.bktMeta_idx_inj hval (by decide)
          (by decide) (Or.inl hbm)), Function.update_of_ne hbm, hb_s2 _ hbl4,
        hrep.bkt_actBlk b hb hac0]

private theorem commitTopSwap_rep_slab {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂) (hp : BranchPost L bp s₂.mem t.mem) :
    ∀ b < L.M, ∀ vp < bp.commitTopSwap.q b,
      L.rdSlabOf t.mem b vp = bp.commitTopSwap.slabOf b vp := by
  have hd := hval.disj_pairs
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hs_s2 : ∀ idx < L.M * L.maxSlabs, readPacked L.slabOfBase L.ptrBits L.w s₂.mem idx =
      readPacked L.slabOfBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      (Disjoint.union_left hd.1.2.1 hd.2.2.1.2.1.symm) hi hm12
  intro b hb vp hvp
  have hvp0 : vp < bp.q b := (congrFun hf.q b) ▸ hvp
  have hvpm : vp < L.maxSlabs :=
    hrep.maxSlabs_eq ▸ hvp0.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
  rw [BlockPoolLayout.rdSlabOf, hp.sb _ (BlockPoolLayout.slabOf_idx_lt hb hvpm)]
  by_cases ht1 : bp.blkTag bp.topSwapSrc = 1
  · have hsb := hcv.slab_bwd bp.topSwapSrc (hcv.topSwap_valid ha1).2.1 ht1
    have hm2p : bp.blkMeta2 bp.topSwapSrc < L.maxSlabs :=
      hrep.maxSlabs_eq ▸ hsb.2.1.trans_le (hcv.bkt_bounds _ hsb.1).1
    unfold BlockPoolState.commitTopSwap
    dsimp only
    rw [ite_eq_right (fun (h : bp.blkTag bp.topSwapSrc = 0) => by omega), ite_eq_left ht1]
    dsimp only
    by_cases hmatch : b = bp.blkMeta1 bp.topSwapSrc ∧ vp = bp.blkMeta2 bp.topSwapSrc
    · rw [hmatch.1, hmatch.2, ite_eq_left ⟨ht1, rfl⟩, Function.update_self, Function.update_self]
    · rw [ite_eq_right fun ⟨_, heq⟩ =>
          BlockPoolLayout.slabOf_idx_inj hvpm hm2p (not_and_or.mp hmatch) heq,
        hs_s2 _ (BlockPoolLayout.slabOf_idx_lt hb hvpm)]
      by_cases hbm : b = bp.blkMeta1 bp.topSwapSrc
      · rw [hbm, Function.update_self, Function.update_of_ne (fun hv => hmatch ⟨hbm, hv⟩)]
        exact hbm ▸ hrep.bkt_slabOf b hb vp hvp0
      · rw [Function.update_of_ne hbm]
        exact hrep.bkt_slabOf b hb vp hvp0
  · rw [ite_eq_right (fun h => ht1 h.1), hs_s2 _ (BlockPoolLayout.slabOf_idx_lt hb hvpm)]
    unfold BlockPoolState.commitTopSwap
    dsimp only
    split_ifs
    all_goals exact hrep.bkt_slabOf b hb vp hvp0

private theorem commitTopSwap_rep_tail {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂) (hp : BranchPost L bp s₂.mem t.mem) :
    let bp' := bp.commitTopSwap
    ∀ b < L.M, ∀ k, bp'.actCur b ≤ k → k < bp'.r b →
      L.rdTailRing t.mem b ((bp'.head b + k) % (6 * L.K)) =
        bp'.tailRing b ((bp'.head b + k) % (6 * L.K)) := by
  dsimp only
  have hd := hval.disj_pairs
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have htr_s2 : ∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w s₂.mem idx =
      readPacked L.tailRingBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hi hm12
  intro b hb k hk1 hk2
  have hcur' : bp.commitTopSwap.actCur b = bp.actCur b := by
    simp only [BlockPoolState.actCur, hf.K, congrFun hf.actCode b]
  rw [BlockPoolLayout.rdTailRing, congrFun hf.head b]
  have hk_mod : (bp.head b + k) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
  have hidx := BlockPoolLayout.tailRing_idx_lt hb hk_mod
  have hne1 := BlockPoolLayout.tailRing_slot_ne_tb hb hk_mod
    (i := 2 * bp.blkMeta2 bp.topSwapSrc + 1)
  have hne2 := BlockPoolLayout.tailRing_slot_ne_tb hb hk_mod
    (i := 2 * bp.blkMeta2 bp.topSwapDst + 1)
  rw [hp.tr _ hidx, ite_eq_right (fun h => hne1 (by omega)), ite_eq_right (by omega), htr_s2 _ hidx]
  have hold := hrep.bkt_tailRing b hb k (hcur' ▸ hk1) ((congrFun hf.r b) ▸ hk2)
  rw [BlockPoolLayout.rdTailRing] at hold
  rw [congrFun hf.tailRing b]
  exact hold

private abbrev CommitBlk6Post (L : BlockPoolLayout) (bp : BlockPoolState) (m₀ m₁ : ℕ → ℕ) : Prop :=
  Blk6Post L bp.topSwapSrc bp.topSwapDst (bp.blkTag bp.topSwapSrc) (bp.blkMeta1 bp.topSwapSrc)
    (bp.blkMeta2 bp.topSwapSrc) (bp.blkMeta1 bp.topSwapDst) (bp.blkMeta2 bp.topSwapDst) m₀ m₁

private theorem commitTopSwap_rep_blk_entries {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (h_s1_bk : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₁.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx)
    (hb6 : CommitBlk6Post L bp s₁.mem s₂.mem) (hp : BranchPost L bp s₂.mem t.mem) :
    let bp' := bp.commitTopSwap
    ∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P := by
  dsimp only
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hf_bFull : bp.commitTopSwap.bFull = bp.bFull := by
    simp only [BlockPoolState.bFull, hf.nSide, hf.K]
  have hP_max : ∀ {P}, P ≤ bp.commitTopSwap.bFull → P < L.maxBlks := fun hP =>
    (hf_bFull ▸ hP).trans_lt (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt))
  have hfield : ∀ (P : ℕ) (f : BlockPoolState → ℕ → ℕ) (vD vS off : ℕ), off < 3 →
      P ≤ bp.commitTopSwap.bFull → (∀ Q < L.maxBlks,
        readPacked L.blkBase L.ptrBits L.w s₂.mem (4 * Q + off) = Function.update
          (Function.update (fun R => readPacked L.blkBase L.ptrBits L.w s₁.mem (4 * R + off))
            bp.topSwapDst vD) bp.topSwapSrc vS Q) →
      (P ≤ bp.bFull → readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P + off) = f bp P) →
      f bp.commitTopSwap P = Function.update (Function.update (f bp) bp.topSwapDst vD)
        bp.topSwapSrc vS P → readPacked L.blkBase L.ptrBits L.w t.mem (4 * P + off) =
          f bp.commitTopSwap P := fun P f vD vS off hoff hP hs2 hs0 hf_eq => by
      have hp4 : 4 * P + off < 4 * L.maxBlks := by
        have := hP_max hP
        omega
      rw [hp.blk _ hp4, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
        hs2 P (hP_max hP), hf_eq]
      by_cases hPS : P = bp.topSwapSrc
      · rw [hPS, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hPS, Function.update_of_ne hPS]
        by_cases hPD : P = bp.topSwapDst
        · rw [hPD, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hPD, Function.update_of_ne hPD, h_s1_bk _ hp4,
            hs0 (hf_bFull ▸ hP)]
  intro P hP
  refine ⟨hfield P _ _ 0 0 (by decide) hP hb6.1 (fun h => hrep.blkTag P h) ?_,
    fun hPlt => hfield P _ _ _ 1 (by decide) hP hb6.2.1
      (fun _ => hrep.blkMeta1 P (hf_bFull ▸ hPlt)) ?_,
    hfield P _ _ _ 2 (by decide) hP hb6.2.2.1 (fun h => hrep.blkMeta2 P h) ?_⟩
  all_goals
    unfold BlockPoolState.commitTopSwap
    dsimp only
    split_ifs
    all_goals rfl

private theorem commitTopSwap_rep_unres {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (h_s1_bk : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₁.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx)
    (hu_2 : ∀ i < L.maxBlks, L.rdUnresStack s₂.mem i = L.rdUnresStack s₁.mem i)
    (hp : BranchPost L bp s₂.mem t.mem) :
    ∀ i < bp.commitTopSwap.unresLen, L.rdUnresStack t.mem i = bp.commitTopSwap.unresStack i := by
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  intro i hi
  have hi0 : i < bp.unresLen := hf.unresLen ▸ hi
  have him : i < L.maxBlks := hi0.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le)
  have hu2' := hu_2 i him
  unfold BlockPoolLayout.rdUnresStack at hu2' ⊢
  rw [hp.blk _ (by omega), hu2', h_s1_bk _ (by omega)]
  simp only [show ∀ a b : ℕ, (4 * a + 3 = 4 * b + 3) = (a = b) from fun a b => propext (by omega)]
  have hD : ∀ (f : ℕ → ℕ), (i ≠ bp.blkMeta1 bp.topSwapDst → f i = bp.unresStack i) →
      (if i = bp.blkMeta1 bp.topSwapDst then bp.topSwapSrc
       else readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * i + 3)) =
      Function.update f (bp.blkMeta1 bp.topSwapDst) bp.topSwapSrc i := fun f hne => by
    by_cases hiD : i = bp.blkMeta1 bp.topSwapDst
    · rw [ite_eq_left hiD, hiD, Function.update_self]
    · rw [ite_eq_right hiD, Function.update_of_ne hiD, hne hiD]
      exact hrep.unresStack i hi0
  by_cases ht0 : bp.blkTag bp.topSwapSrc = 0
  · unfold BlockPoolState.commitTopSwap
    dsimp only
    rw [ite_eq_left ht0]
    dsimp only
    by_cases hiS : i = bp.blkMeta1 bp.topSwapSrc
    · rw [hiS, ite_eq_left ⟨ht0, rfl⟩, Function.update_self]
    · rw [ite_eq_right (fun h => hiS h.2), Function.update_of_ne hiS]
      exact hD _ fun _ => rfl
  · unfold BlockPoolState.commitTopSwap
    dsimp only
    rw [ite_eq_right ht0]
    by_cases ht1 : bp.blkTag bp.topSwapSrc = 1
    all_goals
      first | rw [ite_eq_left ht1] | rw [ite_eq_right ht1]
      dsimp only
      rw [ite_eq_right (fun h => ht0 h.1)]
      exact hD _ fun _ => rfl

private theorem commitTopSwap_rep_freeTb {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂) (hp : BranchPost L bp s₂.mem t.mem) :
    ∀ i < bp.commitTopSwap.freeTbTop, L.rdFreeTbStack t.mem i = bp.commitTopSwap.freeTbStack i := by
  have hd := hval.disj_pairs
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  intro i hi
  have hi0 : i < bp.freeTbTop := hf.freeTbTop ▸ hi
  have hidx := (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸ hi0.trans_le hcv.freeTbTop_le_max)).1
  rw [BlockPoolLayout.rdFreeTbStack, hp.tr _ hidx, ite_eq_right (by omega),
    ite_eq_right (by omega), rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hidx hm12,
    congrFun hf.freeTbStack i]
  exact hrep.freeTbStack i hi0

private theorem commitTopSwap_tbPhys_eq (bp : BlockPoolState) :
    bp.commitTopSwap.tbPhysBlk =
      if bp.blkTag bp.topSwapSrc = 1 then
        Function.update bp.tbPhysBlk (bp.blkMeta2 bp.topSwapDst) bp.topSwapSrc
      else
        Function.update (Function.update bp.tbPhysBlk (bp.blkMeta2 bp.topSwapDst) bp.topSwapSrc)
          (bp.blkMeta2 bp.topSwapSrc) bp.topSwapDst := by
  by_cases ht1 : bp.blkTag bp.topSwapSrc = 1
  · unfold BlockPoolState.commitTopSwap
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left ht1, ite_eq_left ht1]
  · unfold BlockPoolState.commitTopSwap
    dsimp only
    rw [ite_eq_right ht1]
    split_ifs
    all_goals rfl

private theorem commitTopSwap_rep_tbPhys {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂) (hp : BranchPost L bp s₂.mem t.mem) :
    let bp' := bp.commitTopSwap
    ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P) := by
  dsimp only
  have hd := hval.disj_pairs
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have htv := hcv.topSwap_valid ha1
  intro P hP ht
  have hQ_le : Equiv.swap bp.topSwapSrc bp.topSwapDst P ≤ bp.bFull := by
    rw [Equiv.swap_apply_def]
    split_ifs
    all_goals first | exact htv.2.1.le | exact htv.2.2.1.le |
      simpa only [BlockPoolState.bFull, hf.nSide, hf.K] using hP
  have hQ_ht : bp.blkTag (Equiv.swap bp.topSwapSrc bp.topSwapDst P) = 0 ∨
      bp.blkTag (Equiv.swap bp.topSwapSrc bp.topSwapDst P) = 2 := by rwa [← hf.blkTag P]
  have hidx := (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸ (hf.blkMeta2 P ▸
    (hcv.tbAlloc.tb_fwd _ hQ_le hQ_ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max))).2
  have htr_s2 := rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
    (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hidx hm12
  have htb_s0 : readPacked L.tailRingBase L.ptrBits L.w s₀.mem
      (6 * L.M * L.K + 2 * bp.commitTopSwap.blkMeta2 P + 1) =
      bp.tbPhysBlk (bp.commitTopSwap.blkMeta2 P) :=
    (hf.blkMeta2 P).symm ▸ hrep.tbPhysBlk _ hQ_le hQ_ht
  have hD : ∀ m : ℕ → ℕ,
      (bp.blkTag bp.topSwapSrc ≠ 1 → bp.commitTopSwap.blkMeta2 P ≠ bp.blkMeta2 bp.topSwapSrc) →
      readPacked L.tailRingBase L.ptrBits L.w s₀.mem
        (6 * L.M * L.K + 2 * bp.commitTopSwap.blkMeta2 P + 1) = m (bp.commitTopSwap.blkMeta2 P) →
      (if bp.blkTag bp.topSwapSrc ≠ 1 ∧ 2 * bp.commitTopSwap.blkMeta2 P =
            2 * bp.blkMeta2 bp.topSwapSrc then bp.topSwapDst
        else if 2 * bp.commitTopSwap.blkMeta2 P = 2 * bp.blkMeta2 bp.topSwapDst then bp.topSwapSrc
        else readPacked L.tailRingBase L.ptrBits L.w s₂.mem
          (6 * L.M * L.K + 2 * bp.commitTopSwap.blkMeta2 P + 1)) = Function.update m
            (bp.blkMeta2 bp.topSwapDst) bp.topSwapSrc (bp.commitTopSwap.blkMeta2 P) :=
    fun m hns hs => by
      rw [ite_eq_right (fun h => hns h.1 (by omega))]
      by_cases hmD : bp.commitTopSwap.blkMeta2 P = bp.blkMeta2 bp.topSwapDst
      · rw [ite_eq_left (by omega), hmD, Function.update_self]
      · rw [ite_eq_right (fun h => hmD (by omega)), Function.update_of_ne hmD, htr_s2, hs]
  rw [BlockPoolLayout.rdTbPhysBlk, hp.tr _ hidx, commitTopSwap_tbPhys_eq]
  simp only [show ∀ a b : ℕ, (6 * L.M * L.K + 2 * a + 1 = 6 * L.M * L.K + 2 * b + 1) =
    (2 * a = 2 * b) from fun a b => propext (by omega)]
  by_cases ht1 : bp.blkTag bp.topSwapSrc = 1
  · exact (ite_eq_left ht1).symm ▸ hD _ (fun h => absurd ht1 h) htb_s0
  · rw [ite_eq_right ht1]
    by_cases hmS : bp.commitTopSwap.blkMeta2 P = bp.blkMeta2 bp.topSwapSrc
    · rw [ite_eq_left ⟨ht1, by omega⟩, hmS, Function.update_self]
    · rw [Function.update_of_ne hmS]
      exact hD _ (fun _ => hmS) htb_s0

private theorem commitTopSwap_rep_hdr_to {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm1 : Memory.Modifies L.hdrReg s₀ s₁) (hm2 : Memory.Modifies L.blkReg s₁ s₂)
    (hh1 : s₁.mem (L.hdrBase + 4) = 0 ∧ s₁.mem (L.hdrBase + 7) = 0 ∧
      ∀ j < 8, j ≠ 4 → j ≠ 7 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j))
    (hp : BranchPost L bp s₂.mem t.mem) :
    let bp' := bp.commitTopSwap
    (∀ j, j ∈ ({0, 1, 2, 3, 5, 6} : Finset ℕ) → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
    t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur ∧
    (∀ u, bp'.LiveTail u → L.rdTailOwnerBkt t.mem u = bp'.tailOwnerBkt u) ∧
    (∀ u, bp'.LiveTail u → L.rdTailOwnerRing t.mem u = bp'.tailOwnerRing u) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := fun a ha => (hfr a ha).trans_le hm1.1
  have hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂ :=
    (hm1.mono Set.subset_union_left).trans (hm2.mono Set.subset_union_right)
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hh_t : ∀ j < 8, t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j) := fun j hj =>
    (hp.hdr j hj).trans (hdr_eq_of_modifies_disj hfr1 hj hd.1.2.2.2.1.symm hm2)
  have hto : ∀ idx < 16 * L.M * L.K, readPacked L.tailOwnerBase L.ptrBits L.w t.mem idx =
      readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    (hp.to_ idx hi).trans (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2
      (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.2) hi hm12)
  have hlt16 : ∀ {u}, bp.commitTopSwap.LiveTail u →
      bp.LiveTail u ∧ 2 * u + 1 < 16 * L.M * L.K := fun {u} hu => by
    have ht0 : bp.LiveTail u := by
      simpa only [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.actCode,
        BlockPoolState.LiveTail, BlockPoolState.actCur] using hu
    exact ⟨ht0, (BlockPoolLayout.tailOwner_idx_lt
      ((hcv.liveTail_lt ht0).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))).2⟩
  refine ⟨fun j hj => by
      fin_cases hj
      all_goals exact (hh_t _ (by decide)).trans (hh1.2.2 _ (by decide) (by decide) (by decide)),
    (hh_t 4 (by decide)).trans (hh1.1.trans hf.topSwapAct.symm),
    (hh_t 7 (by decide)).trans (hh1.2.1.trans (by
      unfold BlockPoolState.commitTopSwap
      dsimp only
      split_ifs
      all_goals rfl)),
    fun u hu => (hto (2 * u) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hlt16 hu).2.le)).trans
      ((hrep.tailOwnerBkt u (hlt16 hu).1).trans (congrFun hf.tailOwnerBkt u).symm),
    fun u hu => (hto (2 * u + 1) (hlt16 hu).2).trans
      ((hrep.tailOwnerRing u (hlt16 hu).1).trans (congrFun hf.tailOwnerRing u).symm)⟩

private theorem commitTopSwap_rep_assemble {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hm1 : Memory.Modifies L.hdrReg s₀ s₁) (hm2 : Memory.Modifies L.blkReg s₁ s₂)
    (h_s1_bk : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₁.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx)
    (hh1 : s₁.mem (L.hdrBase + 4) = 0 ∧ s₁.mem (L.hdrBase + 7) = 0 ∧
      ∀ j < 8, j ≠ 4 → j ≠ 7 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j))
    (hb6 : CommitBlk6Post L bp s₁.mem s₂.mem) (hp : BranchPost L bp s₂.mem t.mem) :
    BlockPoolRep L bp.commitTopSwap t.mem := by
  have hm12 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₀ s₂ :=
    (hm1.mono Set.subset_union_left).trans (hm2.mono Set.subset_union_right)
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have hht := commitTopSwap_rep_hdr_to hval hfr hrep hcv ha1 hm1 hm2 hh1 hp
  have hbm := commitTopSwap_rep_bkt_meta hval hfr hrep hcv ha1 hm12 hp
  have hblk := commitTopSwap_rep_blk_entries hrep hcv ha1 h_s1_bk hb6 hp
  have hsd : bp.commitTopSwap.topSwapSrc = bp.topSwapSrc ∧
      bp.commitTopSwap.topSwapDst = bp.topSwapDst := by
    unfold BlockPoolState.commitTopSwap
    dsimp only
    split_ifs
    all_goals exact ⟨rfl, rfl⟩
  exact
    { M_eq := hf.M.trans hrep.M_eq, K_eq := hf.K.trans hrep.K_eq
      maxSlabs_eq := hf.maxSlabs.trans hrep.maxSlabs_eq
      nSide_lt := hf.nSide ▸ hrep.nSide_lt, nSide_fits := hf.nSide ▸ hrep.nSide_fits
      hdr_nSide := (hht.1 0 (by decide)).trans (hrep.hdr_nSide.trans hf.nSide.symm)
      hdr_unresLen := (hht.1 1 (by decide)).trans (hrep.hdr_unresLen.trans hf.unresLen.symm)
      hdr_tbHighWater :=
        (hht.1 2 (by decide)).trans (hrep.hdr_tbHighWater.trans hf.tbHighWater.symm)
      hdr_freeTbTop := (hht.1 3 (by decide)).trans (hrep.hdr_freeTbTop.trans hf.freeTbTop.symm)
      hdr_topSwapAct := hht.2.1, hdr_topSwapCur := hht.2.2.1
      hdr_topSwapSrc := (hht.1 5 (by decide)).trans (hrep.hdr_topSwapSrc.trans hsd.1.symm)
      hdr_topSwapDst := (hht.1 6 (by decide)).trans (hrep.hdr_topSwapDst.trans hsd.2.symm)
      bkt_q := fun b hb => (hbm b hb).1, bkt_r := fun b hb => (hbm b hb).2.1
      bkt_head := fun b hb => (hbm b hb).2.2.1, bkt_actCode := fun b hb => (hbm b hb).2.2.2.1
      bkt_actBlk := fun b hb => (hbm b hb).2.2.2.2
      bkt_slabOf := commitTopSwap_rep_slab hval hfr hrep hcv ha1 hm12 hp
      bkt_tailRing := commitTopSwap_rep_tail hval hfr hrep hcv ha1 hm12 hp
      blkTag := fun P hP => (hblk P hP).1, blkMeta1 := fun P hP => (hblk P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hblk P hP).2.2
      unresStack := commitTopSwap_rep_unres hrep hcv ha1 h_s1_bk hb6.2.2.2 hp
      freeTbStack := commitTopSwap_rep_freeTb hval hfr hrep hcv ha1 hm12 hp
      tbPhysBlk := commitTopSwap_rep_tbPhys hval hfr hrep hcv ha1 hm12 hp
      tailOwnerBkt := hht.2.2.2.1, tailOwnerRing := hht.2.2.2.2 }

private theorem commitTopSwap_write_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let S := bp.topSwapSrc
    let D := bp.topSwapDst
    let args : CommitTopSwapArgs :=
      ⟨S, D, bp.blkTag S, bp.blkMeta1 S, bp.blkMeta2 S, bp.blkMeta1 D, bp.blkMeta2 D⟩
    Memory.FramedTriple w s₀
      (do Memory.write (L.hdrBase + 4) 0
          Memory.write (L.hdrBase + 7) 0
          commitTopSwapBlk6Prog (L, args)
          commitTopSwapBranchProg (L, args))
      42 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hpb := ptr_bounds hval
  have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
  refine (show Memory.FramedTriple w s₀ _ (1 + (1 + (24 + 16))) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (ft_wrHdr hwf hfr (by decide : 4 < 8) h0) L.reg_sub_fp.1
    fun _ s₁ ⟨_, f₁, hw₁, e4, o4⟩ hm1a => ?_
  refine Memory.FramedTriple.call (ft_wrHdr hw₁ (f₁ ▸ hfr) (by decide : 7 < 8) h0) L.reg_sub_fp.1
    fun _ s₂ ⟨_, f₂, hw₂, e7, o7⟩ hm1b => ?_
  have hm1 : Memory.Modifies L.hdrReg s₀ s₂ := hm1a.trans hm1b
  have hfr1 : L.inFrontier s₂.frontier := f₂ ▸ f₁ ▸ hfr
  refine Memory.FramedTriple.call (commitTopSwapBlk6_ft hval hw₂ hfr1 (htv.2.2.1.trans hBf_lt)
    (htv.2.1.trans hBf_lt) htv.2.2.2.2 ⟨(hcv.blkTag_lt _ htv.2.1).trans_le hpb.1,
      (hrep.blkMeta1 _ htv.2.1) ▸ (readPacked_lt ..),
      (hrep.blkMeta2 _ htv.2.1.le) ▸ (readPacked_lt ..),
      ((hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).1.trans_le
        (hcv.unresLen_le_bFull.trans hBf_lt.le)).trans_le hpb.2.2.2.2.2.2.1,
      (hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ htv.2.2.1.le
        (Or.inl htv.2.2.2.1)).1.trans_le hcv.tbAlloc.tbHighWater_le_max).trans_le hpb.2.2.2.1⟩)
    L.reg_sub_fp.2.2.2.2.1 fun _ s₃ ⟨_, f₃, hw₃, hb6⟩ hm2 =>
    (commitTopSwapBranch_ft hval hw₃ (f₃ ▸ hfr1) hrep.M_eq hrep.maxSlabs_eq hBf_lt hcv
      ha1).weaken le_rfl fun _ t ⟨_, f₄, hwt, hp, hbmo3⟩ _ =>
      ⟨rfl, f₄.trans (f₃.trans (f₂.trans f₁)), hwt,
        commitTopSwap_rep_assemble hval hfr hrep hcv ha1 hm1 hm2
          (fun idx hi => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1
            hi hm1) ⟨(o7 _ (by omega)).trans e4, e7, fun _ _ _ _ =>
              (o7 _ (by omega)).trans (o4 _ (by omega))⟩ hb6 hp,
        (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hd.1.1 hm1).trans
          ((BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj
            hval hfr1 hd.2.1.2.2.1.symm hm2).trans hbmo3)⟩

private theorem commitTopSwapAtProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) (hS : S = bp.topSwapSrc) (hD : D = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (commitTopSwapAtProg (L, (S, D))) 52 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  subst hS hD
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have rbk : ∀ {idx v}, idx < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx = v →
      Memory.FramedTriple w s₀ (rdBlkArrProg (L, idx)) 2 ∅ fun r t => r = v ∧ t = s₀ :=
    fun hi hv => hv ▸ ft_rdBlk hval hfr hi
  unfold commitTopSwapAtProg
  refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (2 + (2 + (2 + 42)))))
    L.footprint _ from ?_).mono (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq
    (rbk (by omega) (hrep.blkTag _ htv.2.1.le)) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq
    (rbk (by omega) (hrep.blkMeta1 _ htv.2.1)) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq
    (rbk (by omega) (hrep.blkMeta2 _ htv.2.1.le)) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq
    (rbk (by omega) (hrep.blkMeta1 _ htv.2.2.1)) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq
    (rbk (by omega) (hrep.blkMeta2 _ htv.2.2.1.le)) (Set.empty_subset _) ?_
  exact commitTopSwap_write_ft hval hwf hfr hrep hcv ha1

private theorem commitTopSwap_branch_pre {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    L.Valid w ∧ Fits w bp.topSwapSrc ∧ Fits w bp.topSwapDst ∧
    bp.blkMeta1 bp.topSwapDst < L.maxBlks ∧ bp.blkMeta2 bp.topSwapDst < 8 * L.M ∧
    (bp.blkTag bp.topSwapSrc = 0 →
      bp.blkMeta1 bp.topSwapSrc < L.maxBlks ∧ bp.blkMeta2 bp.topSwapSrc < 8 * L.M) ∧
    (bp.blkTag bp.topSwapSrc = 1 →
      bp.blkMeta1 bp.topSwapSrc < L.M ∧ bp.blkMeta2 bp.topSwapSrc < L.maxSlabs) ∧
    (bp.blkTag bp.topSwapSrc ≠ 0 → bp.blkTag bp.topSwapSrc ≠ 1 →
      bp.blkMeta1 bp.topSwapSrc < L.M ∧ bp.blkMeta2 bp.topSwapSrc < 8 * L.M) := by
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine ⟨hval, (htv.2.1.trans hBf_lt).trans hval.fits_maxBlks,
    (htv.2.2.1.trans hBf_lt).trans hval.fits_maxBlks,
    (hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le),
    hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ htv.2.2.1.le (Or.inl htv.2.2.2.1)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max,
    fun ht0 => ⟨(hcv.unres_bwd _ htv.2.1 ht0).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le),
      hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ htv.2.1.le (Or.inl ht0)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max⟩,
    fun ht1 => let hs := hcv.slab_bwd _ htv.2.1 ht1
      ⟨hrep.M_eq ▸ hs.1, hrep.maxSlabs_eq ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1⟩,
    fun hn0 hn1 =>
      let ht2 : bp.blkTag bp.topSwapSrc = 2 := by
        have := hcv.blkTag_lt _ htv.2.1
        omega
      ⟨hrep.M_eq ▸ (hcv.act_bwd _ htv.2.1 ht2).1, hrep.M_eq ▸
        (hcv.tbAlloc.tb_fwd _ htv.2.1.le (Or.inr ht2)).1.trans_le hcv.tbAlloc.tbHighWater_le_max⟩⟩

private theorem realizesBounded_commitTopSwapAt :
    RealizesBounded .exact commitTopSwapAtProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (S, D)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        S = bp.topSwapSrc ∧ D = bp.topSwapDst) (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  have hb6 := realizesBounded_commitTopSwapBlk6
  have hbr := realizesBounded_commitTopSwapBranch
  realize
  all_goals
    rcases d with ⟨L, ⟨S, D⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ := h
    have htv := hcv.topSwap_valid ha1
    have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
    have hS_m : bp.topSwapSrc < L.maxBlks := htv.2.1.trans hBf_lt
    have hD_m : bp.topSwapDst < L.maxBlks := htv.2.2.1.trans hBf_lt
    have := hval.bounds_for_omega
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have htg_eq := hrep.blkTag _ htv.2.1.le
    have hm1S_eq := hrep.blkMeta1 _ htv.2.1
    have hm2S_eq := hrep.blkMeta2 _ htv.2.1.le
    have hpD_eq := hrep.blkMeta1 _ htv.2.2.1
    have htbD_eq := hrep.blkMeta2 _ htv.2.2.1.le
    dsimp only [BlockPoolLayout.rdBlkTag, BlockPoolLayout.rdBlkMeta1,
      BlockPoolLayout.rdBlkMeta2] at htg_eq hm1S_eq hm2S_eq hpD_eq htbD_eq
    repeat
      first
      | rw [clientState_rdBlkArrProg] at * | rw [clientResult_rdBlkArrProg] at *
      | rw [htg_eq] | rw [hm1S_eq] | rw [hm2S_eq] | rw [hpD_eq] | rw [htbD_eq]
    have hbp := commitTopSwap_branch_pre hval hrep hcv ha1
    first
    | exact hval
    | exact htg_eq ▸ hval.fits_readPacked_ptr | exact hm1S_eq ▸ hval.fits_readPacked_ptr
    | exact hm2S_eq ▸ hval.fits_readPacked_ptr | exact hpD_eq ▸ hval.fits_readPacked_ptr
    | exact htbD_eq ▸ hval.fits_readPacked_ptr
    | exact hbp.2.2.2.1 | exact hbp.2.2.2.2.1 | exact hbp.2.2.2.2.2.1
    | exact hbp.2.2.2.2.2.2.1 | exact hbp.2.2.2.2.2.2.2
    | (unfold Fits at *
       omega)

private def topSwapStepOneAtProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (src, dst)) => do
    let cur ← Memory.read (L.hdrBase + 7)
    let sw := (src * L.K + cur, dst * L.K + cur)
    if cur + 1 < L.K then
      Memory.write (L.hdrBase + 7) (cur + 1)
      pure (1, sw)
    else
      commitTopSwapAtProg (L, (src, dst))
      pure (1, sw)

private theorem topSwapStepOneAtProg_framedTriple {w src dst : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) (hsrc : src = bp.topSwapSrc) (hdst : dst = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (topSwapStepOneAtProg (L, (src, dst))) 53 L.footprint fun r t =>
      r = encOptSwap bp.topSwapStepOne.2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L bp.topSwapStepOne.1 t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  subst hsrc hdst
  have hK := hrep.K_eq
  have ha0 : bp.topSwapAct ≠ 0 := by omega
  unfold topSwapStepOneAtProg
  refine (show Memory.FramedTriple w s₀ _ (1 + 52) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (ft_rdHdr hfr (by decide : 7 < 8)) (Set.empty_subset _) ?_
  rw [hrep.hdr_topSwapCur]
  refine Memory.FramedTriple.ite (fun hmid => ?_) (fun hmid => ?_)
  · have hmid' : bp.topSwapCur + 1 < bp.K := hK ▸ hmid
    refine (show Memory.FramedTriple w s₀ _ (1 + 0) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call (ft_wrHdr hwf hfr (by decide : 7 < 8)
      (hmid'.trans (hK ▸ hval.fits_K))) L.reg_sub_fp.1 fun _ t ⟨_, ft, hwt, e7, o7⟩ hm => ?_
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_left hmid']
    have hs0 : ∀ {j}, j < 7 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) := fun hj =>
      o7 _ (by omega)
    refine Memory.FramedTriple.pure (c := 0) ⟨by simp [encOptSwap, hK], ft, hwt,
      rep_of_hdr_modifies hval hfr hrep hcv hm (hs0 (by decide)) (hs0 (by decide))
        (hs0 (by decide)) (hs0 (by decide)) ((hs0 (by decide)).trans hrep.hdr_topSwapAct)
        ((hs0 (by decide)).trans hrep.hdr_topSwapSrc)
        ((hs0 (by decide)).trans hrep.hdr_topSwapDst) e7,
      BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hval.disj_pairs.1.1 hm⟩
  · refine (show Memory.FramedTriple w s₀ _ (52 + 0) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call
      (commitTopSwapAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl)
      le_rfl fun _ t ⟨_, ft, hwt, hrep', hbmo⟩ _ => ?_
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_right (fun h => hmid (hK ▸ h))]
    exact Memory.FramedTriple.pure (c := 0) ⟨by simp [encOptSwap, hK], ft, hwt, hrep', hbmo⟩

private theorem realizesBounded_topSwapStepOneAt :
    RealizesBounded .exact topSwapStepOneAtProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (src, dst)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        src = bp.topSwapSrc ∧ dst = bp.topSwapDst) (fun _ _ => 0) := by
  have hcm := realizesBounded_commitTopSwapAt
  realize
  all_goals
    rcases d with ⟨L, ⟨src, dst⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ := h
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have := hval.bounds_for_omega
    try rw [hrep.hdr_topSwapCur] at *
    have htv := hcv.topSwap_valid ha1
    have hcur_lt : bp.topSwapCur < L.K := hrep.K_eq ▸ htv.1
    have hns_fit : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
    have hns := bp.nSide_eq
    have hlt : ∀ {x}, x < bp.bFull → x * L.K + bp.topSwapCur < 2 ^ w := fun {x} hx =>
      (hrep.K_eq ▸ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hx htv.1).trans_le
        (by omega : bp.bFull * bp.K ≤ bp.nSide)).trans hns_fit
    first
    | exact hlt htv.2.1 | exact hlt htv.2.2.1
    | exact ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩
    | (unfold Fits at *
       omega)

private def topCleanActiveBranchProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (P, tagP)) => do
    let src ← Memory.read (L.hdrBase + 5)
    let dst ← Memory.read (L.hdrBase + 6)
    if src = P ∨ dst = P ∨ tagP ≠ 0 then
      topSwapStepOneAtProg (L, (src, dst))
    else
      pure (0, (0, 0))

private def topCleanStartBranchProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, bFull) => do
    let P := bFull - 2
    let ulen ← Memory.read (L.hdrBase + 1)
    if 3 ≤ ulen then
      let idx ← findTopSwapIdxProg (L, (bFull, ulen))
      let D ← rdBlkArrProg (L, 4 * idx + 3)
      startTopSwapProg (L, (P, D))
      topSwapStepOneAtProg (L, (P, D))
    else
      pure (0, (0, 0))

private def topCleanBodyProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, bFull) => do
    let P := bFull - 2
    let act ← Memory.read (L.hdrBase + 4)
    let tagP ← rdBlkArrProg (L, 4 * P)
    if act = 1 then
      topCleanActiveBranchProg (L, (P, tagP))
    else if tagP = 0 then
      pure (0, (0, 0))
    else if tagP = 2 then
      let m1P ← rdBlkArrProg (L, 4 * P + 1)
      actStepOneProg (L, m1P)
    else
      topCleanStartBranchProg (L, bFull)

/-- Compiled metadata program for `BlockPoolState.topCleanOne` (`≤ 1` physical swap). -/
def topCleanOneMetaProg : BlockPoolLayout → Memory.Prog (ℕ × (ℕ × ℕ))
  | L => do
    let nSide ← readNSideProg L
    let bFull := nSide / L.K
    if bFull < 2 then
      pure (0, (0, 0))
    else
      topCleanBodyProg (L, bFull)

/-- WordRAM precondition for `realizesBounded_topCleanOneMeta`. -/
@[expose] def TopCleanOneMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K

private theorem topCleanOne_start_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hge2 : ¬bp.bFull < 2) (ha1 : bp.topSwapAct ≠ 1)
    (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0) (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2) :
    Memory.FramedTriple w s₀ (topCleanStartBranchProg (L, bp.bFull)) 64 L.footprint fun r t =>
      r = encOptSwap bp.topCleanOne.2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.topCleanOne.1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  unfold topCleanStartBranchProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (1 + 63) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (ft_rdHdr hfr (by decide : 1 < 8)) (Set.empty_subset _) ?_
  rw [hrep.hdr_unresLen]
  refine Memory.FramedTriple.ite (fun h3 => by
    have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
    rw [hs.2.2.2.2.2.2.2.2.2.2]
    refine (show Memory.FramedTriple w s₀ _ (4 + (2 + (4 + 53))) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call_eq (findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3)
      (Set.empty_subset _) ?_
    have hur : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.findTopSwapIdx + 3) =
        bp.unresStack bp.findTopSwapIdx := by
      simpa only [BlockPoolLayout.rdUnresStack] using hrep.unresStack _ hs.1
    have := hcv.unresLen_le_bFull
    have hu_le := hcv.unresLen_le_bFull.trans hBf_lt.le
    refine Memory.FramedTriple.call_eq (hur ▸ ft_rdBlk hval hfr (by omega)) (Set.empty_subset _) ?_
    refine Memory.FramedTriple.call (startTopSwapProg_framedTriple hval hwf hfr hrep hcv
      (by omega : bp.bFull - 2 < L.maxBlks) (hs.2.1.trans hBf_lt)) L.reg_sub_fp.1
      fun _ s₁ ⟨_, f₁, hw₁, hrep₁, hbmo₁⟩ _ =>
      (topSwapStepOneAtProg_framedTriple hval hw₁ (f₁ ▸ hfr) hrep₁ hs.2.2.2.2.1
        rfl rfl rfl).mono le_rfl
        fun _ t ⟨hr, ft, hwt, hrep₂, hbmo₂⟩ => ⟨hr, ft.trans f₁, hwt, hrep₂, hbmo₁.trans hbmo₂⟩)
    fun h3 => by
      unfold BlockPoolState.topCleanOne
      rw [ite_eq_right hge2, ite_eq_right ha1, ite_eq_right ht0, ite_eq_right ht2, ite_eq_right h3]
      exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
        BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h

private theorem topCleanOne_act_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcap : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K)
    (hge2 : ¬bp.bFull < 2) (ha1 : bp.topSwapAct ≠ 1) (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0)
    (ht2 : bp.blkTag (bp.bFull - 2) = 2) :
    let P := bp.bFull - 2
    Memory.FramedTriple w s₀
      (do let m1P ← rdBlkArrProg (L, 4 * P + 1)
          actStepOneProg (L, m1P))
      94 L.footprint fun r t =>
      r = encOptSwap bp.topCleanOne.2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.topCleanOne.1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hac := hcv.act_bwd (bp.bFull - 2) (by omega) ht2
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  unfold BlockPoolState.topCleanOne
  rw [ite_eq_right hge2, ite_eq_right ha1, ite_eq_right ht0, ite_eq_left ht2]
  refine (show Memory.FramedTriple w s₀ _ (2 + 92) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  have hm1 : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * (bp.bFull - 2) + 1) =
      bp.blkMeta1 (bp.bFull - 2) := by
    simpa only [BlockPoolLayout.rdBlkMeta1] using hrep.blkMeta1 (bp.bFull - 2) (by omega)
  refine Memory.FramedTriple.call_eq
    (hm1 ▸ ft_rdBlk hval hfr (by omega : 4 * (bp.bFull - 2) + 1 < 4 * L.maxBlks))
    (Set.empty_subset _) ?_
  exact actStepOneProg_framedTriple hval hwf hfr hrep hcv (hrep.M_eq ▸ hac.1) fun hcK =>
    hrep.maxSlabs_eq ▸ hcv.prom_q_lt_of_bktCount_le hac.1 (hcap _ hac.1) (Or.inr (hrep.K_eq ▸ hcK))

private theorem topCleanOneMetaProg_after_hdr {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcap : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) (hge2 : ¬bp.bFull < 2) :
    Memory.FramedTriple w s₀ (topCleanBodyProg (L, bp.bFull))
      97 L.footprint fun r t =>
      r = encOptSwap bp.topCleanOne.2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.topCleanOne.1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  set P := bp.bFull - 2
  unfold topCleanBodyProg
  refine (show Memory.FramedTriple w s₀ _ (1 + (2 + 94)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (ft_rdHdr hfr (by decide : 4 < 8)) (Set.empty_subset _) ?_
  rw [hrep.hdr_topSwapAct]
  have htg : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P) = bp.blkTag P := by
    simpa only [BlockPoolLayout.rdBlkTag] using hrep.blkTag P (by omega : P ≤ bp.bFull)
  refine Memory.FramedTriple.call_eq
    (htg ▸ ft_rdBlk hval hfr (by omega : 4 * P < 4 * L.maxBlks)) (Set.empty_subset _) ?_
  have hpure : ∀ c, bp.topCleanOne = (bp, none) →
      Memory.FramedTriple w s₀ (pure (0, (0, 0))) c L.footprint fun r t =>
        r = encOptSwap bp.topCleanOne.2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        BlockPoolRep L bp.topCleanOne.1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := fun c h =>
    (Memory.FramedTriple.pure (c := 0) (h ▸ ⟨rfl, rfl, hwf, hrep,
      BlockPoolLayout.BktMetaOtherFrame.refl L _⟩)).mono (Nat.zero_le c) fun _ _ x => x
  refine Memory.FramedTriple.ite (fun ha1 => ?_) fun ha1 => Memory.FramedTriple.ite (fun ht0 =>
      hpure 94 (by
        unfold BlockPoolState.topCleanOne
        rw [ite_eq_right hge2, ite_eq_right ha1, ite_eq_left ht0]))
      fun ht0 => Memory.FramedTriple.ite
        (fun ht2 => topCleanOne_act_ft hval hwf hfr hrep hcv hcap hge2 ha1 ht0 ht2)
        fun ht2 => (topCleanOne_start_ft hval hwf hfr hrep hcv hge2 ha1 ht0 ht2).mono
          (by decide) fun _ _ h => h
  refine (show Memory.FramedTriple w s₀ _ (1 + (1 + 92)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  unfold topCleanActiveBranchProg
  dsimp only
  refine Memory.FramedTriple.call_eq (ft_rdHdr hfr (by decide : 5 < 8)) (Set.empty_subset _) ?_
  rw [hrep.hdr_topSwapSrc]
  refine Memory.FramedTriple.call_eq (ft_rdHdr hfr (by decide : 6 < 8)) (Set.empty_subset _) ?_
  rw [hrep.hdr_topSwapDst]
  refine Memory.FramedTriple.ite (fun hc => by
    unfold BlockPoolState.topCleanOne
    rw [ite_eq_right hge2, ite_eq_left ha1, ite_eq_left hc]
    exact (topSwapStepOneAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).mono
      (by decide) fun _ _ h => h)
    fun hc => hpure 92 (by
      unfold BlockPoolState.topCleanOne
      rw [ite_eq_right hge2, ite_eq_left ha1, ite_eq_right hc])

/-- Framed triple for `topCleanOneMetaProg` (`Memory.Prog` memory cost `≤ 98`, frame
`L.footprint`). -/
theorem topCleanOneMetaProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcap : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) :
    Memory.FramedTriple w s₀ (topCleanOneMetaProg L) 98 L.footprint fun r t' =>
      r = encOptSwap bp.topCleanOne.2 ∧ t'.frontier = s₀.frontier ∧
      Memory.WellFormed w t' ∧ BlockPoolRep L bp.topCleanOne.1 t'.mem ∧
      L.BktMetaOtherFrame s₀.mem t'.mem := by
  have hK := hrep.K_eq
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold topCleanOneMetaProg
  refine (show Memory.FramedTriple w s₀ _ (1 + 97) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq
    (readNSideProg_framedTriple (by omega))
    (Set.empty_subset _) ?_
  rw [show s₀.mem L.hdrBase = bp.nSide from by simpa only [Nat.add_zero] using hrep.hdr_nSide]
  change Memory.FramedTriple w s₀
    (if bp.nSide / L.K < 2 then pure (0, (0, 0)) else topCleanBodyProg (L, bp.nSide / L.K))
    97 L.footprint _
  rw [← hK]
  refine Memory.FramedTriple.ite (fun hlt2 => ?_) fun hge2 =>
    topCleanOneMetaProg_after_hdr hval hwf hfr hrep hcv hcap hge2
  unfold BlockPoolState.topCleanOne
  rw [ite_eq_left (show bp.bFull < 2 from by simpa only [BlockPoolState.bFull, hK] using hlt2)]
  exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
    BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h

private theorem topClean_start_realize_obligs {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hm : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hge2 : ¬bp.bFull < 2) (ha1 : bp.topSwapAct ≠ 1) (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0)
    (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2) (h3 : 3 ≤ bp.unresLen) :
    let P := bp.bFull - 2
    let s₁ := (Memory.spec 0).clientState s (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen)))
    let idx := (Memory.spec 0).clientResult s (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen)))
    let D := readPacked L.blkBase L.ptrBits L.w s₁.mem (4 * idx + 3)
    4 * idx + 3 < 4 * L.maxBlks ∧ Fits w (4 * idx + 3) ∧
    (L.Valid w ∧ L.inFrontier s₁.frontier ∧ Fits w P ∧ Fits w D) ∧
    ∃ bp', L.Valid w ∧
      L.inFrontier ((Memory.spec 0).clientState s₁ (startTopSwapProg (L, (P, D)))).frontier ∧
      BlockPoolRep L bp'
        ((Memory.spec 0).clientState s₁ (startTopSwapProg (L, (P, D)))).mem ∧
      bp'.CoreValid ∧ bp'.topSwapAct = 1 ∧ P = bp'.topSwapSrc ∧ D = bp'.topSwapDst := by
  have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨_, _, _, hidx_r, hidx_s⟩ := framedTriple_iff_realization.mp
    (findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3)
  dsimp only at *
  have hur : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.findTopSwapIdx + 3) =
      bp.unresStack bp.findTopSwapIdx := by
    simpa only [BlockPoolLayout.rdUnresStack] using hrep.unresStack _ hs.1
  rw [hidx_s, hidx_r, hur]
  have hft := framedTriple_iff_realization.mp (startTopSwapProg_framedTriple hval hm hfr hrep hcv
    (by omega : bp.bFull - 2 < L.maxBlks) (hs.2.1.trans hBf_lt))
  have := hcv.unresLen_le_bFull
  exact ⟨by omega, (by omega : 4 * bp.findTopSwapIdx + 3 < 4 * L.maxBlks).trans hval.hfitBlk,
    ⟨hval, hfr, (by omega : bp.bFull - 2 < L.maxBlks).trans hval.fits_maxBlks,
      (hs.2.1.trans hBf_lt).trans hval.fits_maxBlks⟩,
    bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx),
      hval, hft.2.2.2.2.1 ▸ hfr, hft.2.2.2.2.2.2.1, hs.2.2.2.2.1, rfl, rfl, rfl⟩

private theorem realizesBounded_topCleanActiveBranch :
    RealizesBounded .exact topCleanActiveBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (P, tagP)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        P = bp.bFull - 2 ∧ tagP = bp.blkTag P ∧ ¬bp.bFull < 2)
      (fun _ _ => 0) := by
  have hts := realizesBounded_topSwapStepOneAt
  realize
  all_goals
    rcases d with ⟨L, ⟨P, tagP⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl, hge2⟩ := h
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have := hval.bounds_for_omega
    have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
    try simp only [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst] at *
    first
    | exact ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩
    | (unfold Fits at *
       omega)

private theorem realizesBounded_topCleanStartBranch :
    RealizesBounded .exact topCleanStartBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, bFull) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ ¬bp.bFull < 2 ∧ bp.topSwapAct ≠ 1 ∧
        bp.blkTag (bp.bFull - 2) ≠ 0 ∧ bp.blkTag (bp.bFull - 2) ≠ 2 ∧ bFull = bp.bFull)
      (fun _ _ => 0) := by
  have hfi := realizesBounded_findTopSwapIdx
  have hbk := realizesBounded_rdBlkArr
  have hst := realizesBounded_startTopSwap
  have hts := realizesBounded_topSwapStepOneAt
  realize
  all_goals
    rcases d with ⟨L, bFull⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hge2, ha1, ht0, ht2, rfl⟩ := h
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have := hval.bounds_for_omega
    have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
    have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
    try simp only [hrep.hdr_unresLen] at *
    first
    | exact hval | (unfold Fits at *
                    omega)
    | exact hrep.hdr_unresLen ▸ hmem.mem_fits _
    | (have hob := topClean_start_realize_obligs hval hmem hfr hrep hcv hge2 ha1 ht0 ht2
           (by omega)
       first
       | exact hob.1 | exact hob.2.1 | exact hob.2.2.1.2.1
       | exact hob.2.2.1.2.2.2 | exact hob.2.2.2)

private theorem realizesBounded_topCleanBody :
    RealizesBounded .exact topCleanBodyProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, bFull) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
        (∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) ∧ bFull = bp.bFull ∧ ¬bp.bFull < 2)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  have hact := realizesBounded_topCleanActiveBranch
  have hac := realizesBounded_actStepOne
  have hstr := realizesBounded_topCleanStartBranch
  realize
  all_goals
    rcases d with ⟨L, bFull⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap, rfl, hge2⟩ := h
    have hf := hval.hfitRegs.1
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have he := hval.fits_encode
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have := hval.bounds_for_omega
    have hK := hrep.K_eq
    have hBf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    have hP_lt : bp.bFull - 2 < bp.bFull := by omega
    have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
    repeat rw [clientState_rdBlkArrProg] at *
    try simp only [clientResult_rdBlkArrProg, hrep.hdr_topSwapAct] at *
    first
    | exact hval | (unfold Fits at *
                    omega)
    | (have htg_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * (bp.bFull - 2)) =
           bp.blkTag (bp.bFull - 2) := by
         simpa only [BlockPoolLayout.rdBlkTag] using hrep.blkTag (bp.bFull - 2) hP_lt.le
       simp only [htg_eq] at *
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, by assumption, rfl, rfl, hge2⟩
       | (have hac_bwd := hcv.act_bwd (bp.bFull - 2) hP_lt (by assumption)
          have hm1P : readPacked L.blkBase L.ptrBits L.w s.mem (4 * (bp.bFull - 2) + 1) =
              bp.blkMeta1 (bp.bFull - 2) := by
            simpa only [BlockPoolLayout.rdBlkMeta1] using hrep.blkMeta1 (bp.bFull - 2) hP_lt
          rw [hm1P]
          exact ⟨bp, hval, hfr, hrep, hcv, hrep.M_eq ▸ hac_bwd.1, fun hcK =>
            hrep.maxSlabs_eq ▸ hcv.prom_q_lt_of_bktCount_le hac_bwd.1 (hcap _ hac_bwd.1)
              (Or.inr (hK ▸ hcK))⟩)
       | exact ⟨bp, hval, hfr, hrep, hcv, hge2, by assumption, by assumption, by assumption, rfl⟩)

/-- Exact bounded realization for `topCleanOneMetaProg`. -/
theorem realizesBounded_topCleanOneMeta :
    RealizesBounded .exact topCleanOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      TopCleanOneMetaPre (fun _ _ => 0) := by
  have hrns := realizesBounded_readNSide
  have hbod := realizesBounded_topCleanBody
  realize
  all_goals
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap⟩ := h
    have hb : d.hdrBase < s.frontier := by
      have := (BlockPoolLayout.inFrontier_bounds hfr).1
      omega
    have hns_hdr : s.mem d.hdrBase = bp.nSide := by simpa only [Nat.add_zero] using hrep.hdr_nSide
    obtain ⟨_, _, _, hns_r, hns_s⟩ :=
      framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 0) hb)
    simp only [hns_s, hns_r, hns_hdr] at *
    have hK := hrep.K_eq
    have hBf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    have hns_div_lt : bp.nSide / d.K < d.maxBlks := by
      simpa only [BlockPoolState.bFull, hK] using hBf_lt
    have h0 : Fits w 0 := hval.hwEq ▸ Nat.two_pow_pos _
    have h2w : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
    have := hval.bounds_for_omega
    first
    | (unfold Fits at *
       omega)
    | exact ⟨bp, hval, hfr, hrep, hcv, hcap, by rw [BlockPoolState.bFull, hK],
        by simpa only [BlockPoolState.bFull, ← hK] using ‹¬bp.nSide / d.K < 2›⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
