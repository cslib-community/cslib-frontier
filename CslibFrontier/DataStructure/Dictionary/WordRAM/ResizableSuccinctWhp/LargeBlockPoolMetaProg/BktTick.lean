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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Ring

/-!
# Bucket-Tick Metadata Program for `BlockPoolState`

Implements `bktTickOneMetaProg`, compiling `BlockPoolState.bktTickOne` (`maybeStartBktJob`
followed by `actStepOne`) into Word-RAM metadata operations over `BlockPoolLayout` (`cost ≤ 156`),
together with `Memory.FramedTriple` (`bktTickOneMetaProg_framedTriple`, preserving
`BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact` (`work = 0`) certificates
(`realizesBounded_bktTickOneMeta`).

This module is an intermediate Word-RAM realization building block supporting the external
hash-table dictionary targets (`#3167`, `#5356`), adapting the abstract `BlockPoolState`
specification directly to the packed six-region `BlockPoolLayout` representation.

## Main definitions & results

- `bktTickOneMetaProg`: compiles `BlockPoolState.bktTickOne` (`cost ≤ 156`).
- `memoryCost_bktTickOneMetaProg`: unconditional lower bound `1 ≤ memoryCost`.
- `BktTickOneMetaPre`: safety precondition for `bktTickOneMetaProg` realization.
- `bktTickOneMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_bktTickOneMeta`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem findPromoteIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
    (if g 0 then 0 else if g 1 then 1 else if g 2 then 2 else if g 3 then 3 else 4) =
      bp.findPromoteIdx := by
  intro g
  by_cases h0 : g 0
  · exact (ite_eq_left h0).trans (bp.findPromoteIdx_eq_of_first (by decide) h0 (by omega)).symm
  rw [ite_eq_right h0]
  by_cases h1 : g 1
  · exact (ite_eq_left h1).trans (bp.findPromoteIdx_eq_of_first (by decide) h1 fun j hj => by
      rcases Nat.lt_one_iff.mp hj with rfl
      exact h0).symm
  rw [ite_eq_right h1]
  by_cases h2 : g 2
  · exact (ite_eq_left h2).trans (bp.findPromoteIdx_eq_of_first (by decide) h2 fun j hj =>
      by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption).symm
  rw [ite_eq_right h2]
  by_cases h3 : g 3
  · exact (ite_eq_left h3).trans (bp.findPromoteIdx_eq_of_first (by decide) h3 fun j hj =>
      by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption).symm
  rw [ite_eq_right h3]
  have hlt4 : ∀ j < 4, ¬g j := fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> assumption
  by_cases h4 : g 4
  · exact (bp.findPromoteIdx_eq_of_first (by decide) h4 hlt4).symm
  · exact (bp.findPromoteIdx_eq_fallback fun j hj =>
      if hj4 : j < 4 then hlt4 j hj4 else (by omega : j = 4) ▸ h4).symm

private def findPromoteHdrProg : BlockPoolLayout → Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
  | L => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let ulen ← Memory.read (L.hdrBase + 1)
    let tsAct ← Memory.read (L.hdrBase + 4)
    let tsSrc ← Memory.read (L.hdrBase + 5)
    let tsDst ← Memory.read (L.hdrBase + 6)
    pure (nSide / L.K, (ulen, (tsAct, (tsSrc, tsDst))))

private def findPromoteCandProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i)))))) => do
    let p ← rdBlkArrProg (L, 4 * i + 3)
    if i < ulen ∧ (3 ≤ bFull ∧ p ≤ bFull - 3) ∧
        (tsAct = 0 ∨ (p ≠ tsDst ∧ p ≠ tsSrc)) then
      pure 1
    else
      pure 0

private def findPromoteTail23Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c2 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 2))))))
    if c2 = 1 then pure 2
    else
      let c3 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 3))))))
      if c3 = 1 then pure 3 else pure 4

private def findPromoteBodyProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c0 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 0))))))
    if c0 = 1 then pure 0
    else
      let c1 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 1))))))
      if c1 = 1 then pure 1 else findPromoteTail23Prog (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst)))))

private def findPromoteIdxProg : BlockPoolLayout → Memory.Prog ℕ
  | L => do
    let st ← findPromoteHdrProg L
    findPromoteBodyProg (L, st)

private theorem findPromoteCand_ft {w bFull ulen tsAct tsSrc tsDst i : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hi : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i))))))) 2 ∅ fun r t =>
      r = (if i < ulen ∧ L.rdUnresStack s₀.mem i + 3 ≤ bFull ∧
        (tsAct = 0 ∨ (L.rdUnresStack s₀.mem i ≠ tsDst ∧ L.rdUnresStack s₀.mem i ≠ tsSrc))
        then 1 else 0) ∧ t = s₀ := by
  have hrd := ft_rdBlk hval hfr hi
  unfold findPromoteCandProg
  framed_triple
  · rename_i hcond
    exact ⟨(ite_eq_left (by
      rcases hcond with ⟨h1, ⟨h2a, h2b⟩, h3⟩
      refine ⟨h1, ?_, h3⟩
      dsimp [BlockPoolLayout.rdUnresStack]
      omega)).symm, rfl⟩
  · rename_i hcond
    exact ⟨(ite_eq_right (fun ⟨h1, h2, h3⟩ => by
      dsimp [BlockPoolLayout.rdUnresStack] at h2
      exact hcond ⟨h1, ⟨by omega, by omega⟩, h3⟩)).symm, rfl⟩

private theorem findPromoteCand_guard_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) {i : ℕ} (hi_u : i < bp.unresLen)
    (hi_m : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bp.bFull, (bp.unresLen,
        (bp.topSwapAct, (bp.topSwapSrc, (bp.topSwapDst, i))))))) 2 ∅ fun r t =>
      r = (if i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
        (bp.topSwapAct = 0 ∨ (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
        then 1 else 0) ∧ t = s₀ := by
  simpa only [hrep.unresStack i hi_u] using findPromoteCand_ft hval hfr hi_m

private theorem findPromoteHdr_ft {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (_hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (findPromoteHdrProg L) 5 ∅ fun r t =>
      r = (s₀.mem (L.hdrBase + 0) / L.K, (s₀.mem (L.hdrBase + 1),
        (s₀.mem (L.hdrBase + 4), (s₀.mem (L.hdrBase + 5), s₀.mem (L.hdrBase + 6))))) ∧
      t = s₀ := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold findPromoteHdrProg
  framed_triple

private theorem findPromoteIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findPromoteIdxProg L) 13 ∅ fun r t =>
      r = bp.findPromoteIdx ∧ t = s₀ := by
  have hle : 5 ≤ L.maxBlks :=
    (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hbf : s₀.mem (L.hdrBase + 0) / L.K = bp.bFull := by
    rw [hrep.hdr_nSide, ← hrep.K_eq, BlockPoolState.bFull]
  have hhdr := findPromoteHdr_ft hval hfr
  have hc0 := findPromoteCand_guard_ft hval hfr hrep (i := 0) (by omega) (by omega)
  have hc1 := findPromoteCand_guard_ft hval hfr hrep (i := 1) (by omega) (by omega)
  have hc2 := findPromoteCand_guard_ft hval hfr hrep (i := 2) (by omega) (by omega)
  have hc3 := findPromoteCand_guard_ft hval hfr hrep (i := 3) (by omega) (by omega)
  have hpos {P : Prop} [Decidable P] (h : (if P then 1 else 0) = 1) : P := by
    by_contra hc
    rw [ite_eq_right hc] at h
    exact absurd h (by decide)
  have hneg {P : Prop} [Decidable P] (h : ¬(if P then 1 else 0) = 1) : ¬P :=
    fun hp => h (ite_eq_left hp)
  unfold findPromoteIdxProg findPromoteBodyProg findPromoteTail23Prog
  framed_triple [hbf, hrep.hdr_unresLen, hrep.hdr_topSwapAct, hrep.hdr_topSwapSrc,
    hrep.hdr_topSwapDst]
  all_goals
    refine ⟨?_, rfl⟩
    rw [← findPromoteIdx_of_cases bp]
    repeat first | rw [ite_eq_left (hpos ‹_›)] | rw [ite_eq_right (hneg ‹_›)]

private theorem realizesBounded_findPromoteHdr :
    RealizesBounded .exact findPromoteHdrProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hhf := hval.hfitRegs.1
    have := hval.bounds_for_omega
    first | omega | fits

private theorem realizesBounded_findPromoteCand :
    RealizesBounded .exact findPromoteCandProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, (_, (_, (_, (_, i)))))) _ =>
        L.Valid w ∧ 4 * i + 3 < 4 * L.maxBlks ∧ Fits w bFull)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, ⟨tsDst, i⟩⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hi, hbf_fit⟩ := h
    have := hval.bounds_for_omega
    first
    | exact hval
    | exact hi
    | omega | fits

private theorem realizesBounded_findPromoteTail23 :
    RealizesBounded .exact findPromoteTail23Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  have hc := realizesBounded_findPromoteCand
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have h11 := lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w
    have : 4 < 2 ^ w := lt_of_lt_of_le (by decide : 4 < 2048) (Nat.pow_le_pow_right
      (by decide : 1 ≤ 2) hval.eleven_le_w)
    first | omega | fits

private theorem realizesBounded_findPromoteBody :
    RealizesBounded .exact findPromoteBodyProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  have hc := realizesBounded_findPromoteCand
  have ht := realizesBounded_findPromoteTail23
  realize
  all_goals
    rcases d with ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have h11 := lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt h11)
    first | omega | fits

private def FindPromoteIdxMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ 5 ≤ bp.unresLen

private theorem findPromoteHdr_res {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s.frontier)
    (hrep : BlockPoolRep L bp s.mem) :
    Fits w ((Memory.spec 0).clientResult s (findPromoteHdrProg L)).1 := by
  have hhd := (framedTriple_iff_realization.mp (findPromoteHdr_ft hval hfr)).2.2.2.1
  exact hhd ▸ hrep.hdr_nSide ▸ ((Nat.div_le_self bp.nSide L.K).trans_lt
    (hrep.nSide_fits.trans_eq (by rw [hval.hwEq])))

private theorem realizesBounded_findPromoteIdx :
    RealizesBounded .exact findPromoteIdxProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ)) FindPromoteIdxMetaPre (fun _ _ => 0) := by
  have hh := realizesBounded_findPromoteHdr
  have hb := realizesBounded_findPromoteBody
  realize
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, h5⟩ := h
    have hle : 5 ≤ d.maxBlks :=
      (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
    first
    | exact hval
    | exact hfr
    | omega
    | exact findPromoteHdr_res hval hfr hrep

private def startJobWrBkt2Prog : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (b, (pAct, code))) => do
    wrBktMetaProg (L, (L.bktStride * b + 4, pAct))
    wrBktMetaProg (L, (L.bktStride * b + 3, code))

private def maybeStartPromoteWritesProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (b, pAct)) => do
    wrBlkArrProg (L, (4 * pAct + 0, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))
    startJobWrBkt2Prog (L, (b, (pAct, 1)))

private def maybeStartPromoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let idx ← findPromoteIdxProg L
    let pAct ← rdBlkArrProg (L, 4 * idx + 3)
    unresRemoveAtProg (L, idx)
    maybeStartPromoteWritesProg (L, (b, pAct))

private abbrev startJobWrBlk2Upd (g : BlockPoolCell → ℕ) (b pAct : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update g (.blk (4 * pAct)) 2) (.blk (4 * pAct + 1)) b

private abbrev startJobWrBkt2Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b pAct code : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update g (.bktMeta (L.bktStride * b + 4)) pAct)
    (.bktMeta (L.bktStride * b + 3)) code

private abbrev maybeStartPromoteUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let idx := bp.findPromoteIdx
  let pAct := bp.unresStack idx
  let lastIdx := bp.unresLen - 1
  let pLast := bp.unresStack lastIdx
  let g₂ := Function.update (Function.update g₀ (.hdr 1) lastIdx) (.blk (4 * idx + 3)) pLast
  let g₃ := if idx < lastIdx then Function.update g₂ (.blk (4 * pLast + 1)) idx else g₂
  startJobWrBkt2Upd L (startJobWrBlk2Upd g₃ b pAct) b pAct 1

private theorem startJob_wrBlk2_abs {w b pAct : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w s₀
      (do wrBlkArrProg (L, (4 * pAct, 2))
          wrBlkArrProg (L, (4 * pAct + 1, b)))
      8 L.blkReg
      (AbsPost L hval s₀ (startJobWrBlk2Upd ((L.packedLayout hval).abs s₀.mem) b pAct)) :=
  have hpb := ptr_bounds hval
  ft_abs_wr (ft_wrBlk_abs hval hwf hfr (by omega : 4 * pAct < 4 * L.maxBlks)
      ((by decide : (2 : ℕ) < 3).trans_le hpb.1)) rfl Set.Subset.rfl Set.Subset.rfl
    fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * pAct + 1 < 4 * L.maxBlks)
      (hb.trans_le hpb.2.1)) g₁

private theorem startJob_wrBkt2_abs {w b pAct code : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hb : b < L.M) (hP : pAct < L.maxBlks) (hc : code < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (startJobWrBkt2Prog (L, (b, (pAct, code)))) 8 L.bktMetaReg
      (AbsPost L hval s₀ (startJobWrBkt2Upd L ((L.packedLayout hval).abs s₀.mem) b pAct code)) :=
  ft_abs_wr (ft_wrBktMeta_abs hval hwf hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4)
      (by decide)) (hP.trans_le (ptr_bounds hval).2.2.2.2.2.2.1)) rfl
      Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr) (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
      (by decide)) hc) g₁

private theorem maybeStartPromote_writes_abs {w b pAct : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w s₀ (maybeStartPromoteWritesProg (L, (b, pAct)))
      16 (L.blkReg ∪ L.bktMetaReg)
      (AbsPost L hval s₀
        (startJobWrBkt2Upd L (startJobWrBlk2Upd ((L.packedLayout hval).abs s₀.mem) b pAct)
          b pAct 1)) := by
  dsimp only [maybeStartPromoteWritesProg]
  rw [← bind_assoc]
  exact ft_abs_seq (startJob_wrBlk2_abs hval hwf hfr hb hP) Set.subset_union_left
    Set.subset_union_right fun _ f₁ hw₁ g₁ =>
    (startJob_wrBkt2_abs hval hw₁ (f₁ ▸ hfr) hb hP
      ((by decide : (1 : ℕ) < 3).trans_le (ptr_bounds hval).1)).mono le_rfl
      fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by simpa only [g₁] using habs⟩

private theorem maybeStartPromote_upd_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = maybeStartPromoteUpd L g₀ bp b) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) := by
  set idx := bp.findPromoteIdx
  set pAct := bp.unresStack idx
  set pLast := bp.unresStack (bp.unresLen - 1)
  have hblk : ∀ ix, g (.blk ix) =
      Function.update (Function.update
        (if idx < bp.unresLen - 1 then
          Function.update (Function.update (fun i => g₀ (.blk i)) (4 * idx + 3) pLast)
            (4 * pLast + 1) idx
        else Function.update (fun i => g₀ (.blk i)) (4 * idx + 3) pLast)
        (4 * pAct) 2) (4 * pAct + 1) b ix := fun _ => by
    simp only [hg, maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.blk.inj)]
    split_ifs <;> rfl
  refine ⟨fun j hj => ?_, fun b' hb' j hj h4 => ?_, fun P hP => ⟨?_, fun hPlt => ?_, ?_⟩,
    fun i hi => ?_⟩
  · simp only [hg, maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    match j, hj with
    | 1, _ => update_simp
    | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => update_simp using a₀.hdr _ (by decide)
  · simp only [hg, maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
    have := hval.hbktStride
    by_cases he : b' = b
    · subst he
      match j, hj with
      | 3, _ | 4, _ =>
        dsimp only [BlockPoolState.bktMetaVal, BlockPoolState.maybeStartPromoteState]
        update_simp
      | 0, _ | 1, _ | 2, _ =>
        update_simp using a₀.bktMeta b' hb' _ (by decide) (fun h => absurd h (by decide))
    · have hc_eq : (BlockPoolState.maybeStartPromoteState bp b).actCode b' = bp.actCode b' :=
        Function.update_of_ne he ..
      update_simp using (a₀.bktMeta b' hb' j hj (hc_eq ▸ h4)).trans (match j, hj with
        | 0, _ | 1, _ | 2, _ => rfl
        | 3, _ | 4, _ => (Function.update_of_ne he ..).symm)
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
    rw [hblk]
    rcases eq_or_ne P pAct with rfl | hne
    · update_simp
    · split_ifs <;> update_simp using a₀.blkTag P hP
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
    rw [hblk]
    rcases eq_or_ne P pAct with rfl | hne
    · update_simp
    · split_ifs with hlt
      · rcases eq_or_ne P pLast with rfl | hneL <;>
          first | update_simp using a₀.blkMeta1 P hPlt | update_simp
      · update_simp using a₀.blkMeta1 P hPlt
  · rw [hblk]
    split_ifs <;> update_simp using a₀.blkMeta2 P hP
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] at hi ⊢
    rw [hblk]
    rcases eq_or_ne i idx with rfl | hne
    · rw [ite_eq_left hi]
      update_simp
    · split_ifs <;> update_simp using a₀.unresStack i (by omega)

private theorem maybeStartPromote_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartPromoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hcv_m := (hcv.maybeStartPromote_frame hc0 h5).2.2.2.2.2.2.2.2
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hupd := maybeStartPromote_upd_abs hval a₀ habs
  have hsame : ∀ {c : BlockPoolCell}, (∀ i, c ≠ .hdr i) → (∀ i, c ≠ .bktMeta i) →
      (∀ i, c ≠ .blk i) → (L.packedLayout hval).abs t.mem c = (L.packedLayout hval).abs s₀.mem c :=
    fun {c} h1 h2 h3 => by
      cases c with
      | hdr i => exact absurd rfl (h1 i)
      | bktMeta i => exact absurd rfl (h2 i)
      | blk i => exact absurd rfl (h3 i)
      | slabOf _ | tailRing _ | tailOwner _ =>
        simp only [habs, maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, ite_apply,
          Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self]
  have htag_old : ∀ P, (BlockPoolState.maybeStartPromoteState bp b).blkTag P = 0 ∨
      (BlockPoolState.maybeStartPromoteState bp b).blkTag P = 2 →
      bp.blkTag P = 0 ∨ bp.blkTag P = 2 := fun P ht => by
    by_cases hPe : P = bp.unresStack bp.findPromoteIdx
    · exact Or.inl (hPe ▸ (hcv.unres_fwd _ (hcv.findPromoteIdx_spec h5).2.1).2.1)
    · simpa only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt,
        Function.update_of_ne hPe] using ht
  have hlive_old : ∀ u, (BlockPoolState.maybeStartPromoteState bp b).LiveTail u → bp.LiveTail u :=
    fun _ ⟨b', hb', k, hge, hlt, htr⟩ => ⟨b', hb', k, hcv_m b' ▸ hge, hlt, htr⟩
  refine ⟨BlockPoolRep.of_absRep_bounds hval hwt hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      hrep.nSide_fits hbf_lt
      (fun b' hb' => hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1)
      ((Nat.sub_le _ _).trans (hcv.unresLen_le_bFull.trans hbf_lt.le))
      (hrep.M_eq ▸ hcv.freeTbTop_le_max)
      (fun P hP ht => hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd P hP (htag_old P ht)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max)
      (fun u hu => (hcv.liveTail_lt (hlive_old u hu)).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))
      { hdr := hupd.1
        bktMeta := hupd.2.1
        bkt_slabOf := fun b' hb' vp hvp =>
          (hsame (by simp) (by simp) (by simp)).trans (a₀.bkt_slabOf b' hb' vp hvp)
        bkt_tailRing := fun b' hb' k hge hlt =>
          (hsame (by simp) (by simp) (by simp)).trans
            (a₀.bkt_tailRing b' hb' k (hcv_m b' ▸ hge) hlt)
        blkTag := fun P hP => (hupd.2.2.1 P hP).1
        blkMeta1 := fun P hP => (hupd.2.2.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hupd.2.2.1 P hP).2.2
        unresStack := hupd.2.2.2
        freeTbStack := fun i hi => (hsame (by simp) (by simp) (by simp)).trans (a₀.freeTbStack i hi)
        tbPhysBlk := fun P hP ht =>
          (hsame (by simp) (by simp) (by simp)).trans (a₀.tbPhysBlk P hP (htag_old P ht))
        tailOwnerBkt := fun u hu =>
          (hsame (by simp) (by simp) (by simp)).trans (a₀.tailOwnerBkt u (hlive_old u hu))
        tailOwnerRing := fun u hu =>
          (hsame (by simp) (by simp) (by simp)).trans (a₀.tailOwnerRing u (hlive_old u hu)) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have := hval.hbktStride
      simp only [habs, maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, ite_apply,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
      update_simp⟩

private theorem maybeStartPromoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (maybeStartPromoteProg (L, b)) 45 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hidx := hcv.findPromoteIdx_spec h5
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
  have hp_lt : bp.unresStack bp.findPromoteIdx < L.maxBlks :=
    (hcv.unres_fwd _ hidx.2.1).1.trans hbf_lt
  have hpl_lt : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
    (hcv.unres_fwd _ (by omega)).1.trans hbf_lt
  have hfp := findPromoteIdxProg_framedTriple hval hfr hrep hcv h5
  have hrd := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.findPromoteIdx + 3) =
      bp.unresStack bp.findPromoteIdx from hrep.unresStack bp.findPromoteIdx hidx.2.1) ▸
    ft_rdBlk hval hfr (by omega : 4 * bp.findPromoteIdx + 3 < 4 * L.maxBlks)
  have hur_ft := unresRemoveAtProg_framedTriple_abs hval hwf hfr (hrep.hdr_unresLen ▸ by omega)
    (hrep.hdr_unresLen ▸ hule) (hrep.hdr_unresLen ▸ hidx.2.1) (by
      rw [hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
      exact hpl_lt)
  have hchain : Memory.FramedTriple w s₀
      (do unresRemoveAtProg (L, bp.findPromoteIdx)
          maybeStartPromoteWritesProg (L, (b, bp.unresStack bp.findPromoteIdx)))
      30 L.footprint
      (AbsPost L hval s₀ (maybeStartPromoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b)) :=
    ft_abs_seq hur_ft (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
      (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.1) fun _ f₁ hw₁ g₁ =>
      (maybeStartPromote_writes_abs hval hw₁ (f₁ ▸ hfr) hb hp_lt).mono le_rfl
        fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
          rw [habs, g₁, hrep.hdr_unresLen, hrep.unresStack _ (by omega)]⟩
  dsimp only [maybeStartPromoteProg]
  exact Memory.FramedTriple.call_eq (c₂ := 32) hfp (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (c₂ := 30) hrd (Set.empty_subset _)
      (hchain.mono le_rfl fun _ t ⟨hr, f, hw, habs⟩ =>
        let ⟨hrep', hbmo⟩ := maybeStartPromote_rep_of_abs hval hwf hw hrep hcv hc0 h5 habs
        ⟨hr, f, hw, hrep', hbmo⟩))

private def MaybeStartPromoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 5 ≤ bp.unresLen

private theorem realizesBounded_startJobWrBkt2 :
    RealizesBounded .exact startJobWrBkt2Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (pAct, code))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ code < 2 ^ L.ptrBits) (fun _ _ => 0) := by
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨pAct, code⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP, hc⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hpb.2.2.2.2.2.2.2.1
    first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | omega | fits

private theorem realizesBounded_maybeStartPromoteWrites :
    RealizesBounded .exact maybeStartPromoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, pAct)) _ => L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks) (fun _ _ => 0) := by
  have hbk_w := realizesBounded_wrBlkArr
  have hbm_w := realizesBounded_startJobWrBkt2
  realize
  all_goals
    rcases d with ⟨L, ⟨b, pAct⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP⟩ := h
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    first
    | exact hval
    | exact hb
    | exact hP
    | exact (by decide : (1 : ℕ) < 3).trans_le (ptr_bounds hval).1
    | omega | fits

private theorem realizesBounded_maybeStartPromote :
    RealizesBounded .exact maybeStartPromoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartPromoteMetaPre (fun _ _ => 0) := by
  have hfp := realizesBounded_findPromoteIdx
  have hbk_r := realizesBounded_rdBlkArr
  have hur := realizesBounded_unresRemoveAt
  have hwr := realizesBounded_maybeStartPromoteWrites
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, h5⟩ := h
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, h5⟩
    | exact hval
    | exact hb
    | (have hfp := (framedTriple_iff_realization.mp
         (findPromoteIdxProg_framedTriple hval hfr hrep hcv h5)).2.2.2
       have hidx := hcv.findPromoteIdx_spec h5
       have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
       have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
       have hp_lt : bp.unresStack bp.findPromoteIdx < L.maxBlks :=
         (hcv.unres_fwd _ hidx.2.1).1.trans hbf_lt
       have hpl_lt : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
         (hcv.unres_fwd _ (by omega)).1.trans hbf_lt
       have := hval.bounds_for_omega
       repeat
         first
         | rw [hfp.2]
         | rw [clientState_rdBlkArrProg]
         | rw [clientResult_rdBlkArrProg]
         | rw [hfp.1]
         | rw [hrep.hdr_unresLen]
       first
       | exact hfr
       | exact hule
       | exact hidx.2.1
       | (rw [hrep.unresStack _ (by omega)]
          exact hpl_lt)
       | (change L.rdUnresStack s.mem bp.findPromoteIdx < L.maxBlks
          rw [hrep.unresStack _ hidx.2.1]
          exact hp_lt)
       | omega | fits)

private def maybeStartDemoteReadProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, b) => do
    let q_b ← rdBktMetaProg (L, L.bktStride * b + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    let pAct ← rdSlabOfIdxProg (L, b * L.maxSlabs + (q_b - 1))
    pure (q_b, (r_b, (hd_b, pAct)))

private def maybeStartDemoteWrBkt5Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, q_b - 1))
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b + L.K))
    wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + 5 * L.K) % (6 * L.K)))
    startJobWrBkt2Prog (L, (b, (pAct, 2 * L.K)))

private def maybeStartDemoteWritesProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    maybeStartDemoteWrBkt5Prog (L, (b, (q_b, (r_b, (hd_b, pAct)))))
    wrBlkArrProg (L, (4 * pAct, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))

private def maybeStartDemoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let st ← maybeStartDemoteReadProg (L, b)
    allocTbForProg (L, st.2.2.2)
    maybeStartDemoteWritesProg (L, (b, st))

private abbrev maybeStartDemoteBkt5Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b q_b r_b hd_b pAct : ℕ) : BlockPoolCell → ℕ :=
  startJobWrBkt2Upd L (Function.update (Function.update (Function.update g
    (.bktMeta (L.bktStride * b + 0)) (q_b - 1))
    (.bktMeta (L.bktStride * b + 1)) (r_b + L.K))
    (.bktMeta (L.bktStride * b + 2)) ((hd_b + 5 * L.K) % (6 * L.K))) b pAct (2 * L.K)

private abbrev maybeStartDemoteWrUpd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b q_b r_b hd_b pAct : ℕ) : BlockPoolCell → ℕ :=
  startJobWrBlk2Upd (maybeStartDemoteBkt5Upd L g b q_b r_b hd_b pAct) b pAct

private theorem maybeStartDemote_writes_abs {w b q_b r_b hd_b pAct : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks)
    (hq : q_b - 1 < 2 ^ L.ptrBits) (hr : r_b + L.K < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (maybeStartDemoteWritesProg (L, (b, (q_b, (r_b, (hd_b, pAct))))))
      28 (L.bktMetaReg ∪ L.blkReg)
      (AbsPost L hval s₀
        (maybeStartDemoteWrUpd L ((L.packedLayout hval).abs s₀.mem) b q_b r_b hd_b pAct)) := by
  have hpb := ptr_bounds hval
  have hK := hval.hK
  have h2K : 2 * L.K < 2 ^ L.ptrBits := (by omega : 2 * L.K < 6 * L.K).trans_le hpb.2.2.1
  have hhd_ptr : (hd_b + 5 * L.K) % (6 * L.K) < 2 ^ L.ptrBits :=
    (Nat.mod_lt _ (by omega : 0 < 6 * L.K)).trans_le hpb.2.2.1
  dsimp only [maybeStartDemoteWritesProg]
  exact ft_abs_seq (c₂ := 8)
    (by
      dsimp only [maybeStartDemoteWrBkt5Prog]
      exact ft_abs_wr (c₂ := 16) (ft_wrBktMeta_abs hval hwf hfr
          (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by decide)) hq) rfl
          Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
        ft_abs_wr (c₂ := 12) (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr)
            (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by decide)) hr) g₁
          Set.Subset.rfl Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
          ft_abs_wr (c₂ := 8) (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
              (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by decide)) hhd_ptr) g₂
            Set.Subset.rfl Set.Subset.rfl fun _ f₃ hw₃ g₃ =>
            (startJob_wrBkt2_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) hb hP h2K).mono le_rfl
              fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₃] using habs⟩)
    Set.subset_union_left Set.subset_union_right fun _ f₄ hw₄ g₄ =>
    (startJob_wrBlk2_abs hval hw₄ (f₄ ▸ hfr) hb hP).mono le_rfl
      fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₄] using habs⟩

private structure AllocTbPost (L : BlockPoolLayout) (bp : BlockPoolState) (b : ℕ)
    (s₀ t₁ : Memory.State) : Prop where
  mod : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₀ t₁
  hh2 : t₁.mem (L.hdrBase + 2) = if 0 < bp.freeTbTop then bp.tbHighWater else bp.tbHighWater + 1
  hh3 : t₁.mem (L.hdrBase + 3) = if 0 < bp.freeTbTop then bp.freeTbTop - 1 else bp.freeTbTop
  hh_o : ∀ j < 8, j ≠ 2 → j ≠ 3 → t₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)
  hm2 : L.rdBlkMeta2 t₁.mem (bp.slabOf b (bp.q b - 1)) =
    if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  hm2_o : ∀ Q < L.maxBlks, Q ≠ bp.slabOf b (bp.q b - 1) →
    L.rdBlkMeta2 t₁.mem Q = L.rdBlkMeta2 s₀.mem Q
  hbk_o : ∀ Q < L.maxBlks, L.rdBlkTag t₁.mem Q = L.rdBlkTag s₀.mem Q ∧
    L.rdBlkMeta1 t₁.mem Q = L.rdBlkMeta1 s₀.mem Q ∧
    L.rdUnresStack t₁.mem Q = L.rdUnresStack s₀.mem Q
  htb_eq : L.rdTbPhysBlk t₁.mem
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
    bp.slabOf b (bp.q b - 1)
  htb_o : ∀ tb' < 8 * L.M,
    tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
    L.rdTbPhysBlk t₁.mem tb' = L.rdTbPhysBlk s₀.mem tb'
  hftb_o : ∀ i < 8 * L.M, L.rdFreeTbStack t₁.mem i = L.rdFreeTbStack s₀.mem i
  htr_o : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t₁.mem b' rk = L.rdTailRing s₀.mem b' rk

private theorem maybeStartDemote_bFull (bp : BlockPoolState) (b : ℕ) :
    (BlockPoolState.maybeStartDemoteState bp b).bFull = bp.bFull := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  unfold BlockPoolState.bFull BlockPoolState.maybeStartDemoteState
  rw [hf.nSide, hf.K]

private theorem maybeStartDemote_actCur {bp : BlockPoolState} (hv : bp.CoreValid) {b b' : ℕ} :
    (BlockPoolState.maybeStartDemoteState bp b).actCur b' =
      if b' = b then bp.K else bp.actCur b' := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hK := hv.K_pos
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl, BlockPoolState.actCur_of_val (Function.update_self ..)]
    have hKm : (BlockPoolState.maybeStartDemoteState bp b').K = bp.K := hf.K
    simp only [hKm, ite_eq_right (by omega : 2 * bp.K ≠ 0),
      ite_eq_right (by omega : ¬ 2 * bp.K ≤ bp.K)]
    omega
  · rw [ite_eq_right he]
    exact BlockPoolState.actCur_of_eq hf.K
      ((Function.update_of_ne he ..).trans (congrFun hf.actCode b'))

private theorem maybeStartDemote_ring_back {bp : BlockPoolState} (hv : bp.CoreValid) {b b' k : ℕ}
    (hc0 : bp.actCode b = 0) (hge : (BlockPoolState.maybeStartDemoteState bp b).actCur b' ≤ k)
    (hlt : k < (BlockPoolState.maybeStartDemoteState bp b).r b') :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∃ k', bp.actCur b' ≤ k' ∧ k' < bp.r b' ∧
      (bp'.head b' + k) % (6 * bp.K) = (bp.head b' + k') % (6 * bp.K) ∧
      bp'.tailRing b' ((bp'.head b' + k) % (6 * bp.K)) =
        bp.tailRing b' ((bp.head b' + k') % (6 * bp.K)) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hKpos := hv.K_pos
  rw [maybeStartDemote_actCur hv] at hge
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl] at hge
    have hcur0 : bp.actCur b' = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
    have hlt' : k < bp.r b' + bp.K :=
      (Function.update_self .. : (BlockPoolState.maybeStartDemoteState bp b').r b' = _) ▸ hlt
    have hidx : ((BlockPoolState.maybeStartDemoteState bp b').head b' + k) % (6 * bp.K) =
        (bp.head b' + (k - bp.K)) % (6 * bp.K) := by
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [Function.update_self, Nat.mod_add_mod,
        show bp.head b' + 5 * bp.K + k = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
        Nat.add_mod_left]
    exact ⟨k - bp.K, hcur0 ▸ Nat.zero_le _, by omega, hidx, by
      rw [hidx]
      exact congrFun (congrFun hf.tailRing b') _⟩
  · rw [ite_eq_right he] at hge
    have hr_o : (BlockPoolState.maybeStartDemoteState bp b).r b' = bp.r b' :=
      (Function.update_of_ne he ..).trans (congrFun hf.r b')
    have hhd_o : (BlockPoolState.maybeStartDemoteState bp b).head b' = bp.head b' :=
      (Function.update_of_ne he ..).trans (congrFun hf.head b')
    exact ⟨k, hge, hr_o ▸ hlt, by rw [hhd_o], by
      rw [hhd_o]
      exact congrFun (congrFun hf.tailRing b') _⟩

private theorem maybeStartDemote_liveTail {bp : BlockPoolState} (hv : bp.CoreValid) {b u : ℕ}
    (hc0 : bp.actCode b = 0) (hu : (BlockPoolState.maybeStartDemoteState bp b).LiveTail u) :
    bp.LiveTail u := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  obtain ⟨b', hb', k, hge, hlt, htr⟩ := hu
  obtain ⟨k', hge', hlt', _, htr'⟩ := maybeStartDemote_ring_back hv hc0 hge hlt
  exact ⟨b', hf.M ▸ hb', k', hge', hlt', htr'.symm.trans (hf.K ▸ htr)⟩

private theorem maybeStartDemote_blkMeta2_lt {bp : BlockPoolState} (hv : bp.CoreValid) {b P : ℕ}
    (hP : P ≤ (BlockPoolState.maybeStartDemoteState bp b).bFull)
    (ht : (BlockPoolState.maybeStartDemoteState bp b).blkTag P = 0 ∨
      (BlockPoolState.maybeStartDemoteState bp b).blkTag P = 2) :
    (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P < 8 * bp.M := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have htop := bp.allocTbFor_meta2_top (bp.slabOf b (bp.q b - 1))
  rw [maybeStartDemote_bFull] at hP
  rcases eq_or_ne P (bp.slabOf b (bp.q b - 1)) with rfl | hne
  · rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 (bp.slabOf b (bp.q b - 1)) =
        _ from htop.1]
    split_ifs with hp
    · exact hv.freeTbStack_top_lt hp
    · exact hv.tbHighWater_lt_of_freeTbTop_zero (by omega)
  · have ht_old : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
      simpa only [BlockPoolState.maybeStartDemoteState, Function.update_of_ne hne, hf.blkTag]
        using ht
    rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P from
      hf.blkMeta2_ne P hne]
    exact (hv.tbAlloc.tb_fwd P hP ht_old).1.trans_le hv.tbAlloc.tbHighWater_le_max

private theorem maybeStartDemote_bkt_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hc0 : bp.actCode b = 0)
    (a₀ : BlockPoolAbsRep L bp ((L.packedLayout hval).abs s₀.mem))
    (hal : AllocTbPost L bp b s₀ t₁)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartDemoteWrUpd L ((L.packedLayout hval).abs t₁.mem) b (bp.q b) (bp.r b) (bp.head b)
        (bp.slabOf b (bp.q b - 1))) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      (L.packedLayout hval).abs t.mem (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ vp < bp'.q b',
      (L.packedLayout hval).abs t.mem (.slabOf (b' * L.maxSlabs + vp)) = bp'.slabOf b' vp) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      (L.packedLayout hval).abs t.mem (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) ∧
    (∀ u, bp'.LiveTail u →
      (L.packedLayout hval).abs t.mem (.tailOwner (2 * u)) = bp'.tailOwnerBkt u ∧
      (L.packedLayout hval).abs t.mem (.tailOwner (2 * u + 1)) = bp'.tailOwnerRing u) := by
  have hd := hval.disj_pairs
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hK := hrep.K_eq
  refine ⟨fun b' hb' j hj h4 => ?_, fun b' hb' vp hvp => ?_, fun b' hb' k hge hlt => ?_,
    fun u hu => ?_⟩
  · simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
    by_cases he : b' = b
    · subst he
      match j, hj with
      | 0, _ | 4, _ =>
        dsimp only [BlockPoolState.bktMetaVal, BlockPoolState.maybeStartDemoteState]
        update_simp
      | 1, _ | 2, _ | 3, _ =>
        dsimp only [BlockPoolState.bktMetaVal, BlockPoolState.maybeStartDemoteState]
        rw [hK]
        update_simp
    · have := hval.hbktStride
      have hc_eq : (BlockPoolState.maybeStartDemoteState bp b).actCode b' = bp.actCode b' :=
        (Function.update_of_ne he ..).trans (congrFun hf.actCode b')
      have hg_b := L.abs_eq_of_modifies_disj hval hfr hal.mod (c := .bktMeta (L.bktStride * b' + j))
        (Disjoint.union_left (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hd.2.1.2.1.symm)
      update_simp using hg_b.trans ((a₀.bktMeta b' hb' j hj (hc_eq ▸ h4)).trans (by
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
          simp only [BlockPoolState.bktMetaVal, BlockPoolState.maybeStartDemoteState,
            Function.update_of_ne he, hf.q, hf.r, hf.head, hf.actCode, hf.actBlk]))
  · simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hvp' : vp < bp.q b' := by
      by_cases he : b' = b
      · subst he
        have : (BlockPoolState.maybeStartDemoteState bp b').q b' = bp.q b' - 1 :=
          Function.update_self ..
        omega
      · exact ((Function.update_of_ne he ..).trans (congrFun hf.q b')) ▸ hvp
    exact (L.abs_eq_of_modifies_disj hval hfr hal.mod (c := .slabOf _)
      (Disjoint.union_left (Disjoint.union_left hd.1.2.1 hd.2.2.1.2.1.symm)
        hd.2.2.1.1.symm)).trans
      ((a₀.bkt_slabOf b' hb' vp hvp').trans (congrFun (congrFun hf.slabOf b') vp).symm)
  · simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h6K : 0 < 6 * L.K := Nat.mul_pos (by decide) hval.K_pos
    rw [L.abs_tailRing hval (BlockPoolLayout.tailRing_idx_lt hb' (Nat.mod_lt _ h6K))]
    obtain ⟨k', hge', hlt', hidx, htr'⟩ := maybeStartDemote_ring_back hcv hc0 hge hlt
    exact (hal.htr_o b' hb' _ (Nat.mod_lt _ h6K)).trans (by
      rw [← hK, htr', hidx, hK]
      exact hrep.bkt_tailRing b' hb' k' hge' hlt')
  · simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hlive := maybeStartDemote_liveTail hcv hc0 hu
    have hdj := Disjoint.union_left (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.2) hd.2.2.2.1.2
    have hto := fun ix => L.abs_eq_of_modifies_disj hval hfr hal.mod (c := .tailOwner ix) hdj
    exact ⟨(hto _).trans ((a₀.tailOwnerBkt u hlive).trans (congrFun hf.tailOwnerBkt u).symm),
      (hto _).trans ((a₀.tailOwnerRing u hlive).trans (congrFun hf.tailOwnerRing u).symm)⟩

private theorem maybeStartDemote_blk_abs {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hal : AllocTbPost L bp b s₀ t₁)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartDemoteWrUpd L ((L.packedLayout hval).abs t₁.mem) b (bp.q b) (bp.r b) (bp.head b)
        (bp.slabOf b (bp.q b - 1))) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ P ≤ bp'.bFull,
      (L.packedLayout hval).abs t.mem (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → (L.packedLayout hval).abs t.mem (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      (L.packedLayout hval).abs t.mem (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen,
      (L.packedLayout hval).abs t.mem (.blk (4 * i + 3)) = bp'.unresStack i) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hbf := maybeStartDemote_bFull bp b
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hblk : ∀ ix, (L.packedLayout hval).abs t.mem (.blk ix) =
      Function.update (Function.update (fun i => (L.packedLayout hval).abs t₁.mem (.blk i))
        (4 * bp.slabOf b (bp.q b - 1)) 2) (4 * bp.slabOf b (bp.q b - 1) + 1) b ix := fun _ => by
    simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.blk.inj)]
  refine ⟨fun P hP => ?_, fun i hi => ?_⟩
  · rw [hbf] at hP
    have hP_max : P < L.maxBlks := hP.trans_lt hbf_lt
    rw [hblk, hblk, hblk]
    rcases eq_or_ne P (bp.slabOf b (bp.q b - 1)) with rfl | hne
    · refine ⟨by
          dsimp only [BlockPoolState.maybeStartDemoteState]
          update_simp,
        fun _ => by
          dsimp only [BlockPoolState.maybeStartDemoteState]
          update_simp,
        by
          update_simp
          rw [L.abs_blk hval (by omega)]
          exact hal.hm2.trans (bp.allocTbFor_meta2_top _).1.symm⟩
    · refine ⟨by
          dsimp only [BlockPoolState.maybeStartDemoteState]
          rw [Function.update_of_ne hne, hf.blkTag]
          update_simp
          rw [L.abs_blk hval (by omega)]
          exact (hal.hbk_o P hP_max).1.trans (hrep.blkTag P hP),
        fun hPlt => by
          dsimp only [BlockPoolState.maybeStartDemoteState]
          rw [Function.update_of_ne hne, hf.blkMeta1]
          update_simp
          rw [L.abs_blk hval (by omega)]
          exact (hal.hbk_o P hP_max).2.1.trans (hrep.blkMeta1 P (hbf ▸ hPlt)),
        by
          update_simp
          rw [L.abs_blk hval (by omega),
            show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P =
              bp.blkMeta2 P from hf.blkMeta2_ne P hne]
          exact (hal.hm2_o P hP_max hne).trans (hrep.blkMeta2 P hP)⟩
  · rw [hblk]
    dsimp only [BlockPoolState.maybeStartDemoteState] at hi ⊢
    rw [hf.unresLen] at hi
    have hi_max : i < L.maxBlks := hi.trans_le (hcv.unresLen_le_bFull.trans hbf_lt.le)
    rw [hf.unresStack]
    update_simp
    rw [L.abs_blk hval (by omega)]
    exact (hal.hbk_o i hi_max).2.2.trans (hrep.unresStack i hi)

private theorem maybeStartDemote_hdr_tb_abs {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t₁ t : Memory.State} (hval : L.Valid w)
    (hw₁ : Memory.WellFormed w t₁) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hal : AllocTbPost L bp b s₀ t₁)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartDemoteWrUpd L ((L.packedLayout hval).abs t₁.mem) b (bp.q b) (bp.r b) (bp.head b)
        (bp.slabOf b (bp.q b - 1))) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ j < 8, (L.packedLayout hval).abs t.mem (.hdr j) = bp'.hdrVal j) ∧
    (∀ i < bp'.freeTbTop,
      (L.packedLayout hval).abs t.mem (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      (L.packedLayout hval).abs t.mem (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have htop := bp.allocTbFor_meta2_top (bp.slabOf b (bp.q b - 1))
  have htr : ∀ ix, (L.packedLayout hval).abs t.mem (.tailRing ix) =
      (L.packedLayout hval).abs t₁.mem (.tailRing ix) := fun _ => by
    simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
      startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [L.abs_hdr hval hj (hval.hwEq ▸ hw₁.mem_fits _)]
    dsimp only [BlockPoolState.hdrVal, BlockPoolState.maybeStartDemoteState]
    match j, hj with
    | 2, _ =>
      rw [hal.hh2]
      unfold BlockPoolState.allocTbFor
      split_ifs <;> rfl
    | 3, _ =>
      rw [hal.hh3]
      unfold BlockPoolState.allocTbFor
      split_ifs <;> rfl
    | 0, _ | 1, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      rw [hal.hh_o _ (by decide) (by decide) (by decide), hf.nSide, hf.unresLen, hf.topSwapAct,
        hf.topSwapSrc, hf.topSwapDst, hf.topSwapCur]
      first
        | exact hrep.hdr_nSide
        | exact hrep.hdr_unresLen
        | exact hrep.hdr_topSwapAct
        | exact hrep.hdr_topSwapSrc
        | exact hrep.hdr_topSwapDst
        | exact hrep.hdr_topSwapCur
  · rw [htr]
    dsimp only [BlockPoolState.maybeStartDemoteState] at hi ⊢
    have hi_lt : i < bp.freeTbTop := hi.trans_le htop.2.2.1
    rw [htop.2.2.2, L.abs_tailRing hval
      (BlockPoolLayout.tb_idx_lt (hi_lt.trans_le (hrep.M_eq ▸ hcv.freeTbTop_le_max))).1]
    exact (hal.hftb_o i (hi_lt.trans_le (hrep.M_eq ▸ hcv.freeTbTop_le_max))).trans
      (hrep.freeTbStack i hi_lt)
  · have htb_lt := hrep.M_eq ▸ maybeStartDemote_blkMeta2_lt hcv hP ht
    rw [htr, L.abs_tailRing hval (BlockPoolLayout.tb_idx_lt htb_lt).2]
    rw [maybeStartDemote_bFull] at hP
    rcases eq_or_ne P (bp.slabOf b (bp.q b - 1)) with rfl | hne
    · rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 (bp.slabOf b (bp.q b - 1)) = _
          from htop.1,
        show (BlockPoolState.maybeStartDemoteState bp b).tbPhysBlk _ = _ from htop.2.1]
      exact hal.htb_eq
    · have ht_old : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
        simpa only [BlockPoolState.maybeStartDemoteState, Function.update_of_ne hne, hf.blkTag]
          using ht
      have hm2_eq : (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P :=
        hf.blkMeta2_ne P hne
      have hne_tb := (hcv.allocTbFor_tb_ne hP ht_old).symm
      rw [hm2_eq] at htb_lt ⊢
      refine (hal.htb_o (bp.blkMeta2 P) htb_lt hne_tb).trans ((hrep.tbPhysBlk P hP ht_old).trans ?_)
      dsimp only [BlockPoolState.maybeStartDemoteState]
      unfold BlockPoolState.allocTbFor
      split_ifs at hne_tb ⊢ <;> exact (Function.update_of_ne hne_tb ..).symm

private theorem maybeStartDemote_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t₁ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hw₁ : Memory.WellFormed w t₁) (hwt : Memory.WellFormed w t) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hc0 : bp.actCode b = 0)
    (hal : AllocTbPost L bp b s₀ t₁)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartDemoteWrUpd L ((L.packedLayout hval).abs t₁.mem) b (bp.q b) (bp.r b) (bp.head b)
        (bp.slabOf b (bp.q b - 1))) :
    BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hbkt := maybeStartDemote_bkt_abs hval hfr hrep hcv hc0
    (hrep.to_absRep hval hwf₀ hcv) hal habs
  have hblk := maybeStartDemote_blk_abs hval hrep hcv hal habs
  have hhtb := maybeStartDemote_hdr_tb_abs hval hw₁ hrep hcv hal habs
  refine ⟨BlockPoolRep.of_absRep_bounds hval hwt (hf.M.trans hrep.M_eq) (hf.K.trans hrep.K_eq)
      (hf.maxSlabs.trans hrep.maxSlabs_eq) (hf.nSide ▸ hrep.nSide_lt) (hf.nSide ▸ hrep.nSide_fits)
      ((maybeStartDemote_bFull bp b).symm ▸ hbf_lt)
      (fun b' hb' => by
        have hq := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1
        dsimp only [BlockPoolState.maybeStartDemoteState]
        by_cases he : b' = b
        · subst he
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans hq
        · rw [Function.update_of_ne he, hf.q]
          exact hq)
      (hf.unresLen ▸ hcv.unresLen_le_bFull.trans hbf_lt.le)
      ((bp.allocTbFor_meta2_top _).2.2.1.trans (hrep.M_eq ▸ hcv.freeTbTop_le_max))
      (fun P hP ht => hrep.M_eq ▸ maybeStartDemote_blkMeta2_lt hcv hP ht)
      (fun u hu => (hcv.liveTail_lt (maybeStartDemote_liveTail hcv hc0 hu)).trans_eq
        (by rw [hrep.M_eq, hrep.K_eq]))
      { hdr := hhtb.1
        bktMeta := hbkt.1
        bkt_slabOf := hbkt.2.1
        bkt_tailRing := hbkt.2.2.1
        blkTag := fun P hP => (hblk.1 P hP).1
        blkMeta1 := fun P hP => (hblk.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hblk.1 P hP).2.2
        unresStack := hblk.2
        freeTbStack := hhtb.2.1
        tbPhysBlk := hhtb.2.2
        tailOwnerBkt := fun u hu => (hbkt.2.2.2 u hu).1
        tailOwnerRing := fun u hu => (hbkt.2.2.2 u hu).2 },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have := hval.hbktStride
      simp only [habs, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd, startJobWrBlk2Upd,
        startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
      update_simp using L.abs_eq_of_modifies_disj hval hfr hal.mod
        (Disjoint.union_left (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hd.2.1.2.1.symm)⟩

private theorem maybeStartDemote_setup {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    bp.slabOf b (bp.q b - 1) < L.maxBlks ∧ s₀.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
    (0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
    (s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) ∧
    bp.q b - 1 < 2 ^ L.ptrBits ∧ bp.r b + L.K < 2 ^ L.ptrBits := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  have hpb := ptr_bounds hval
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hP_lt : bp.slabOf b (bp.q b - 1) < L.maxBlks :=
    (hcv.slab_fwd b (hM ▸ hb) (bp.q b - 1) hvp_lt).1.trans hbf_lt
  have hr_lt : bp.r b < 6 * L.K := hK ▸ (hcv.bkt_bounds b (hM ▸ hb)).2.1
  refine ⟨hP_lt, hrep.hdr_freeTbTop ▸ hM ▸ hcv.freeTbTop_le_max,
    fun hp => by
      rw [hrep.hdr_freeTbTop] at hp ⊢
      rw [hrep.freeTbStack _ (by omega)]
      exact hM ▸ hcv.freeTbStack_top_lt hp,
    fun hz => by
      rw [hrep.hdr_freeTbTop] at hz
      rw [hrep.hdr_tbHighWater, ← hM]
      exact hcv.tbHighWater_lt_of_freeTbTop_zero hz,
    (hvp_lt.trans_le (hcv.bkt_bounds b (hM ▸ hb)).1).trans (hrep.maxSlabs_eq ▸ hpb.2.2.2.2.2.1),
    (by omega : bp.r b + L.K < 8 * L.K).trans_le ((Nat.le_mul_of_pos_left _ hval.hM).trans (by
      rw [show 8 * L.M * L.K = L.M * (8 * L.K) by ring] at hpb
      exact hpb.2.2.2.2.1))⟩

private theorem maybeStartDemoteRead_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteReadProg (L, b)) 8 ∅ fun r t =>
      r = (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))) ∧ t = s₀ := by
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
  have hso : Memory.FramedTriple w s₀ (rdSlabOfIdxProg (L, b * L.maxSlabs + (bp.q b - 1))) 2 ∅
      fun r t => r = bp.slabOf b (bp.q b - 1) ∧ t = s₀ :=
    (ft_rdSlabOf hval hfr (BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le))).mono le_rfl
      fun _ _ h => ⟨h.1.trans (hrep.bkt_slabOf b hb (bp.q b - 1) hvp_lt), h.2⟩
  have hq_rd := hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
  have hr_rd := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hhd_rd := hrep.bkt_head b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  unfold maybeStartDemoteReadProg
  framed_triple

private theorem maybeStartDemoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteProg (L, b)) 48 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit⟩ :=
    maybeStartDemote_setup hval hrep hcv hb hq_pos
  have hrd := maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos
  have htb_mem : (if 0 < s₀.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) else s₀.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [hrep.hdr_freeTbTop, hrep.hdr_tbHighWater]
    split_ifs with hp
    · exact hrep.freeTbStack _ (Nat.sub_lt hp Nat.one_pos)
    · rfl
  dsimp only [maybeStartDemoteProg]
  exact Memory.FramedTriple.call_eq (c₂ := 40) hrd (Set.empty_subset _)
    (Memory.FramedTriple.call (c₂ := 28)
      (allocTbForProg_framedTriple hval hwf hfr hP_lt hft_le hpop hnew)
      (Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
        L.reg_sub_fp.2.2.2.1)
      fun _ t₁ ⟨_, f₁, hw₁, hh2, hh3, hh_o, hm2, hm2_o, hbk_o, htb_eq, htb_o, hftb_o, htr_o⟩ hm₁ =>
      (maybeStartDemote_writes_abs hval hw₁ (f₁ ▸ hfr) hb hP_lt hq_fit hr_fit).weaken
        (Set.union_subset L.reg_sub_fp.2.1 L.reg_sub_fp.2.2.2.2.1)
        fun _ t ⟨hr, ft, hwt, habs⟩ _ =>
          let ⟨hrep', hbmo⟩ := maybeStartDemote_rep_of_abs hval hwf hw₁ hwt hfr hrep hcv hc0
            ⟨hm₁, by simpa only [hrep.hdr_freeTbTop, hrep.hdr_tbHighWater] using hh2,
              by simpa only [hrep.hdr_freeTbTop] using hh3, hh_o, hm2.trans htb_mem, hm2_o, hbk_o,
              htb_mem ▸ htb_eq, htb_mem ▸ htb_o, hftb_o, htr_o⟩ habs
          ⟨hr, ft.trans f₁, hwt, hrep', hbmo⟩)

private def MaybeStartDemoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 0 < bp.q b

private theorem realizesBounded_maybeStartDemoteRead :
    RealizesBounded .exact maybeStartDemoteReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ)))) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hso_r := realizesBounded_rdSlabOfIdx
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
    have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
    have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
    have := hval.bounds_for_omega
    have := ptr_bounds hval
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | (have hq0 : L.rdBktMeta s.mem (L.bktStride * b) = bp.q b := hrep.bkt_q b hb
       repeat
         first
         | rw [clientResult_rdBktMetaProg]
         | rw [hq0]
       first
       | exact BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le)
        | (have : b * L.maxSlabs + L.maxSlabs ≤ L.M * L.maxSlabs := by stride_omega
           first | omega | fits))

private theorem realizesBounded_maybeStartDemoteWrBkt5 :
    RealizesBounded .exact maybeStartDemoteWrBkt5Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  have hbm_w := realizesBounded_wrBktMeta
  have h2_w := realizesBounded_startJobWrBkt2
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
  all_goals first
    | exact hval | exact hb | exact hP
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact (by omega : 2 * L.K < 6 * L.K).trans_le hpb.2.2.1
    | (have : 2 ^ L.ptrBits ≤ 2 ^ w :=
         Nat.pow_le_pow_right (by decide : 0 < 2) hpb.2.2.2.2.2.2.2.1
       have : 11 * L.K ≤ 16 * L.M * L.K :=
         Nat.mul_le_mul_right L.K (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 16 hval.hM))
       first | omega | fits)

private theorem realizesBounded_maybeStartDemoteWrites :
    RealizesBounded .exact maybeStartDemoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  have h5 := realizesBounded_maybeStartDemoteWrBkt5
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
  all_goals first
    | exact hval
    | exact hb
    | exact hP
    | exact hq1
    | exact hq_f
    | exact hr_f
    | exact hhd_lt
    | exact h6K_f
    | omega | fits

private theorem realizesBounded_maybeStartDemote :
    RealizesBounded .exact maybeStartDemoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  have hrd := realizesBounded_maybeStartDemoteRead
  have hal := realizesBounded_allocTbFor
  have hwr := realizesBounded_maybeStartDemoteWrites
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩
    | exact hval
    | exact hb
    | (obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit⟩ :=
         maybeStartDemote_setup hval hrep hcv hb hq_pos
       obtain ⟨hrd_res, hrd_st⟩ := (framedTriple_iff_realization.mp
         (maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos)).2.2.2
       repeat first | rw [hrd_st] | rw [hrd_res]
       have hhd_lt : bp.head b < 6 * L.K :=
         hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
       have hq_le : bp.q b ≤ L.maxSlabs :=
         hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
       have hr_lt : bp.r b < 6 * L.K :=
         hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have := hval.bounds_for_omega
       first
       | exact hfr
       | exact hP_lt
       | exact hft_le
       | exact hpop
       | exact hnew
       | exact hq_fit
       | exact hr_fit
       | exact hhd_lt
       | omega | fits)

private def maybeStartBktJobProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let c ← rdBktMetaProg (L, L.bktStride * b + 3)
    if c ≠ 0 then
      pure ()
    else
      let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
      let q_b ← rdBktMetaProg (L, L.bktStride * b)
      let ulen ← Memory.read (L.hdrBase + 1)
      if 5 * L.K ≤ r_b ∧ q_b < L.maxSlabs ∧ 5 ≤ ulen then
        maybeStartPromoteProg (L, b)
      else if 0 < q_b ∧ 2 * r_b ≤ 7 * L.K then
        maybeStartDemoteProg (L, b)
      else
        pure ()

private theorem maybeStartBktJobProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) :
    Memory.FramedTriple w s₀ (maybeStartBktJobProg (L, b)) 55 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.maybeStartBktJob b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hms := hrep.maxSlabs_eq
  have hrc := hrep.bkt_actCode b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega))
  unfold maybeStartBktJobProg
  by_cases hc : bp.actCode b ≠ 0
  · unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_left hc]
    framed_triple [ite_eq_left hc]
    exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  · have hc0 : bp.actCode b = 0 := not_not.mp hc
    have hrr := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
    have hrq := hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
    by_cases hp : 5 * L.K ≤ bp.r b ∧ bp.q b < L.maxSlabs ∧ 5 ≤ bp.unresLen
    · unfold BlockPoolState.maybeStartBktJob
      rw [ite_eq_right hc, ite_eq_left (by rwa [hK, hms])]
      obtain ⟨_, _, -, -, hmp, -, hpost⟩ :=
        (maybeStartPromoteProg_framedTriple hval hwf hfr hrep hcv hb hc0 hp.2.2).exists_eq
      framed_triple [hc, hrep.hdr_unresLen, hp]
    · by_cases hd : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * L.K
      · unfold BlockPoolState.maybeStartBktJob
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_left (by rwa [hK])]
        obtain ⟨_, _, -, -, hmd, -, hpost⟩ :=
          (maybeStartDemoteProg_framedTriple hval hwf hfr hrep hcv hb hc0 hd.1).exists_eq
        framed_triple [hc, hrep.hdr_unresLen, hp, hd]
      · unfold BlockPoolState.maybeStartBktJob
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_right (by rwa [hK])]
        framed_triple [hc, hrep.hdr_unresLen, hp, hd]
        exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩

private def MaybeStartBktJobMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M

private theorem realizesBounded_maybeStartBktJob :
    RealizesBounded .exact maybeStartBktJobProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartBktJobMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hpr := realizesBounded_maybeStartPromote
  have hdm := realizesBounded_maybeStartDemote
  realize
  all_goals
    clear hbm_r hpr hdm
    rcases d with ⟨L, b⟩
    dsimp only at *
    repeat
      first
      | rw [clientState_rdBktMetaProg] at *
      | rw [clientResult_rdBktMetaProg] at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb⟩ := h
    have := hval.bounds_for_omega
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | (have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
       have hhf := hval.hfitRegs.1
       have hr_lt : bp.r b < 6 * L.K := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have hq0 : L.rdBktMeta s.mem (L.bktStride * b) = bp.q b := hrep.bkt_q b hb
       have : 12 * L.K ≤ 16 * L.M * L.K :=
         Nat.mul_le_mul_right L.K (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 16 hval.hM))
       try rw [hrep.bkt_r b hb] at *
       rw [hrep.bkt_actCode b hb] at *
       try rw [hrep.hdr_unresLen] at *
       first
       | exact ⟨by omega, by omega⟩
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega⟩
       | omega | fits)

private theorem bktTickOne_prom_q_lt {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hsi : bp.StepInv b t) (hb : b < L.M)
    (hcK : (bp.maybeStartBktJob b).actCode b = L.K) :
    (bp.maybeStartBktJob b).q b < L.maxSlabs := by
  unfold BlockPoolState.maybeStartBktJob at hcK ⊢
  by_cases hc0 : bp.actCode b ≠ 0
  · rw [ite_eq_left hc0] at hcK ⊢
    exact hms ▸ hsi.core.prom_q_lt_of_bktCount_le (hM ▸ hb) (hsi.bktCount_le _ (hM ▸ hb))
      (Or.inr (hK ▸ hcK))
  · rw [ite_eq_right hc0] at hcK ⊢
    have hK64 := hval.hK
    split_ifs at hcK
    · have h1 : (1 : ℕ) = L.K := by simpa [BlockPoolState.maybeStartPromoteState] using hcK
      omega
    · have h2 : 2 * L.K = L.K := by simpa [BlockPoolState.maybeStartDemoteState, hK] using hcK
      omega
    · rw [not_not.mp hc0] at hcK
      omega

/-- Compiled metadata program for `BlockPoolState.bktTickOne`, returning the encoded optional
physical-swap descriptor (`encOptSwap`). -/
def bktTickOneMetaProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    maybeStartBktJobProg (L, b)
    actStepOneProg (L, b)

/-- Unconditional nonzero cost lower bound for `bktTickOneMetaProg`. -/
theorem memoryCost_bktTickOneMetaProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (bktTickOneMetaProg x) s := by
  rcases x with ⟨L, b⟩
  prog_cost [bktTickOneMetaProg, maybeStartBktJobProg, rdBktMetaProg, readPackedGenProg,
    memoryCost_readPackedProg]

/-- WordRAM precondition for `realizesBounded_bktTickOneMeta`. -/
@[expose] def BktTickOneMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp t, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.StepInv b t ∧ b < L.M

/-- Framed triple for `bktTickOneMetaProg` with cost `156` and frame `L.footprint`. -/
theorem bktTickOneMetaProg_framedTriple {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem)
    (hsi : bp.StepInv b t) (hb : b < L.M) :
    Memory.FramedTriple w s₀ (bktTickOneMetaProg (L, b)) 156 L.footprint fun r t' =>
      r = encOptSwap (bp.bktTickOne b).2 ∧ t'.frontier = s₀.frontier ∧
      Memory.WellFormed w t' ∧ BlockPoolRep L (bp.bktTickOne b).1 t'.mem ∧
      L.BktMetaOtherFrame s₀.mem t'.mem := by
  have hbm := hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)
  have hprom_q := bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb
  unfold bktTickOneMetaProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (55 + 92) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (maybeStartBktJobProg_framedTriple hval hwf hfr hrep hsi.core hb)
    le_rfl fun _ t₁ ⟨_, ft₁, hw₁, hrep₁, hbmo₁⟩ _ => ?_
  have hfr₁ : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  refine (actStepOneProg_framedTriple hval hw₁ hfr₁ hrep₁ hbm.1 hb hprom_q).weaken le_rfl
    fun r t₂ ⟨hr, ft₂, hw₂, hrep₂, hbmo₂⟩ _ => ?_
  exact ⟨hr, ft₂.trans ft₁, hw₂, hrep₂, hbmo₁.trans hbmo₂⟩

/-- Exact bounded realization for `bktTickOneMetaProg`. -/
theorem realizesBounded_bktTickOneMeta :
    RealizesBounded .exact bktTickOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) BktTickOneMetaPre (fun _ _ => 0) := by
  have hm := realizesBounded_maybeStartBktJob
  have ha := realizesBounded_actStepOne
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, t, hval, hfr, hrep, hsi, hb⟩ := h
    have hms := (framedTriple_iff_realization.mp
      (maybeStartBktJobProg_framedTriple hval hmem hfr hrep hsi.core hb)).2.2.2
    have hbm := hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)
    have hprom_q := bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb
    first
    | exact ⟨bp, hval, hfr, hrep, hsi.core, hb⟩
    | exact ⟨bp.maybeStartBktJob b, hval, hms.2.1 ▸ hfr, hms.2.2.2.1, hbm.1, hb, hprom_q⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
