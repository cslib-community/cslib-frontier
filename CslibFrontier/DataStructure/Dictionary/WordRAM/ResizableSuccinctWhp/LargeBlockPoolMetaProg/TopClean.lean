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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
import CslibFrontier.Tactic.WramOmega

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

private theorem findTopSwapIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull
    (if g 0 then 0 else if g 1 then 1 else 2) = bp.findTopSwapIdx := by
  intro g
  by_cases h0 : g 0
  · exact (ite_eq_left h0).trans
      (bp.findTopSwapIdx_eq_of_first (by decide) h0 fun _ h => by omega).symm
  rw [ite_eq_right h0]
  by_cases h1 : g 1
  · exact (ite_eq_left h1).trans
      (bp.findTopSwapIdx_eq_of_first (by decide) h1 fun j hj =>
        (Nat.lt_one_iff.mp hj).symm ▸ h0).symm
  rw [ite_eq_right h1]
  by_cases h2 : g 2
  · exact (bp.findTopSwapIdx_eq_of_first (by decide) h2 fun j hj =>
      (by omega : j = 0 ∨ j = 1).elim (· ▸ h0) (· ▸ h1)).symm
  · exact (bp.findTopSwapIdx_eq_fallback fun j hj =>
      (by omega : j = 0 ∨ j = 1 ∨ j = 2).elim (· ▸ h0)
        (fun h => h.elim (· ▸ h1) (· ▸ h2))).symm

private def findTopSwapIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (bFull, ulen)) => do
    let p0 ← rdBlkArrProg (L, 3)
    if 0 < ulen ∧ 3 ≤ bFull ∧ p0 ≤ bFull - 3 then pure 0
    else
      let p1 ← rdBlkArrProg (L, 7)
      if 1 < ulen ∧ 3 ≤ bFull ∧ p1 ≤ bFull - 3 then pure 1 else pure 2

private theorem ft_rdBlk_eq {w idx v : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hi : idx < 4 * L.maxBlks)
    (hv : readPacked L.blkBase L.ptrBits L.w s₀.mem idx = v) :
    Memory.FramedTriple w s₀ (rdBlkArrProg (L, idx)) 2 ∅ fun r t => r = v ∧ t = s₀ :=
  hv ▸ ft_rdBlk hval hfr hi

private theorem findTopSwapIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h3 : 3 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen))) 4 ∅ fun r t =>
      r = bp.findTopSwapIdx ∧ t = s₀ := by
  have hle : 3 ≤ L.maxBlks :=
    (h3.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hr0 := ft_rdBlk_eq hval hfr (by omega) (hrep.unresStack 0 (by omega))
  have hr1 := ft_rdBlk_eq hval hfr (by omega) (hrep.unresStack 1 (by omega))
  have hiff : ∀ i, (i < bp.unresLen ∧ 3 ≤ bp.bFull ∧ bp.unresStack i ≤ bp.bFull - 3) ↔
      (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull) := fun _ => by omega
  unfold findTopSwapIdxProg
  framed_triple
  · rename_i h0
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_left ((hiff 0).mp h0)], rfl⟩
  · rename_i h0 h1
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_right (mt (hiff 0).mpr h0),
      ite_eq_left ((hiff 1).mp h1)], rfl⟩
  · rename_i h0 h1
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_right (mt (hiff 0).mpr h0),
      ite_eq_right (mt (hiff 1).mpr h1)], rfl⟩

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
    first | exact hval | omega | wram_omega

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
  have h1 : Fits w 1 :=
    (by decide : 1 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hval.eleven_le_w)
  unfold startTopSwapProg
  exact Memory.FramedTriple.call (c₂ := 3) (ft_wrHdr_abs hval hwf hfr (by decide) h1) le_rfl
    fun _ s₁ ⟨_, f₁, hw₁, g₁⟩ _ =>
    Memory.FramedTriple.call (c₂ := 2) (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (by decide)
      (hS.trans hval.fits_maxBlks)) le_rfl fun _ s₂ ⟨_, f₂, hw₂, g₂⟩ _ =>
    Memory.FramedTriple.call (c₂ := 1) (ft_wrHdr_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (by decide)
      (hD.trans hval.fits_maxBlks)) le_rfl fun _ s₃ ⟨_, f₃, hw₃, g₃⟩ _ =>
    (ft_wrHdr_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by decide) (hval.hwEq ▸ Nat.two_pow_pos _)).mono
      le_rfl fun _ t ⟨_, f₄, hwt, g₄⟩ => by
        have habs : (L.packedLayout hval).abs t.mem =
            Function.update (Function.update (Function.update (Function.update
              ((L.packedLayout hval).abs s₀.mem) (.hdr 4) 1) (.hdr 5) S) (.hdr 6) D)
              (.hdr 7) 0 := by rw [g₄, g₃, g₂, g₁]
        have hh : ∀ j < 8, t.mem (L.hdrBase + j) = (L.packedLayout hval).abs t.mem (.hdr j) :=
          fun j hj => (L.abs_hdr hval hj (hval.hwEq ▸ hwt.mem_fits _)).symm
        exact ⟨rfl, f₄.trans (f₃.trans (f₂.trans f₁)), hwt,
          BlockPoolRep.of_nonHdr_abs hval hcv hrep
            (fun j hj => by
              simp [hh j (by omega), habs, show j ≠ 4 by omega, show j ≠ 5 by omega,
                show j ≠ 6 by omega, show j ≠ 7 by omega,
                L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwf.mem_fits _)])
            (by simp [hh 4 (by decide), habs]) (by simp [hh 5 (by decide), habs])
            (by simp [hh 6 (by decide), habs]) (by simp [hh 7 (by decide), habs])
            (fun c hc _ => by simp [habs, hc 4, hc 5, hc 6, hc 7]),
          BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ _ _ => by simp [habs]⟩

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
    wram_omega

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

private def updIf {α β : Type} [DecidableEq α] (p : Prop) [Decidable p]
    (f : α → β) (a : α) (v : β) : α → β :=
  if p then Function.update f a v else f

private theorem updIf_of_ne {α β : Type} [DecidableEq α] {p : Prop} [Decidable p]
    {f : α → β} {a b : α} {v : β} (h : b ≠ a) : updIf p f a v b = f b := by
  unfold updIf
  split_ifs <;> first | exact Function.update_of_ne h .. | rfl

private theorem update_map_eq {α : Type} [DecidableEq α] {f : ℕ → ℕ} {g : α → ℕ}
    {c : ℕ → α} (hc : Function.Injective c) {a v x : ℕ} (h : x ≠ a → g (c x) = f x) :
    Function.update g (c a) v (c x) = Function.update f a v x := by
  by_cases hx : x = a
  · simp [hx]
  · rw [Function.update_of_ne (fun e => hx (hc e)), Function.update_of_ne hx, h hx]

private theorem updIf_map_eq {α : Type} [DecidableEq α] {p : Prop} [Decidable p]
    {f : ℕ → ℕ} {g : α → ℕ} {c : ℕ → α} (hc : Function.Injective c) {a v x : ℕ}
    (h : (p → x ≠ a) → g (c x) = f x) : updIf p g (c a) v (c x) = updIf p f a v x := by
  unfold updIf
  split_ifs with hp
  · exact update_map_eq hc fun hne => h fun _ => hne
  · exact h fun h' => absurd h' hp

private def commitTopSwapBlk6Prog : BlockPoolLayout × CommitTopSwapArgs → Memory.Prog Unit
  | (L, a) => do
    (do wrBlkArrProg (L, (4 * a.dst, a.tagS))
        wrBlkArrProg (L, (4 * a.src, 0)))
    (do wrBlkArrProg (L, (4 * a.dst + 1, a.m1S))
        wrBlkArrProg (L, (4 * a.src + 1, a.posD)))
    (do wrBlkArrProg (L, (4 * a.dst + 2, a.m2S))
        wrBlkArrProg (L, (4 * a.src + 2, a.tbD)))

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
    | omega | wram_omega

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

private def commitTopSwapAbs (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) : BlockPoolCell → ℕ
  | .hdr j => Function.update (Function.update (fun i => g₀ (.hdr i)) 4 0) 7 0 j
  | .bktMeta idx => updIf (bp.blkTag bp.topSwapSrc ≠ 0 ∧ bp.blkTag bp.topSwapSrc ≠ 1)
      (fun i => g₀ (.bktMeta i)) (L.bktStride * bp.blkMeta1 bp.topSwapSrc + 4) bp.topSwapDst idx
  | .slabOf idx => updIf (bp.blkTag bp.topSwapSrc = 1) (fun i => g₀ (.slabOf i))
      (bp.blkMeta1 bp.topSwapSrc * L.maxSlabs + bp.blkMeta2 bp.topSwapSrc) bp.topSwapDst idx
  | .tailRing idx => updIf (bp.blkTag bp.topSwapSrc ≠ 1)
      (Function.update (fun i => g₀ (.tailRing i))
        (6 * L.M * L.K + 2 * bp.blkMeta2 bp.topSwapDst + 1) bp.topSwapSrc)
      (6 * L.M * L.K + 2 * bp.blkMeta2 bp.topSwapSrc + 1) bp.topSwapDst idx
  | .blk idx =>
    let f := Function.update (Function.update (fun i => g₀ (.blk i)) (4 * bp.topSwapDst + 0)
      (bp.blkTag bp.topSwapSrc)) (4 * bp.topSwapSrc + 0) 0
    let f := Function.update (Function.update f (4 * bp.topSwapDst + 1)
      (bp.blkMeta1 bp.topSwapSrc)) (4 * bp.topSwapSrc + 1) (bp.blkMeta1 bp.topSwapDst)
    let f := Function.update (Function.update f (4 * bp.topSwapDst + 2)
      (bp.blkMeta2 bp.topSwapSrc)) (4 * bp.topSwapSrc + 2) (bp.blkMeta2 bp.topSwapDst)
    Function.update (updIf (bp.blkTag bp.topSwapSrc = 0) f (4 * bp.blkMeta1 bp.topSwapSrc + 3)
      bp.topSwapDst) (4 * bp.blkMeta1 bp.topSwapDst + 3) bp.topSwapSrc idx
  | .tailOwner idx => g₀ (.tailOwner idx)

private theorem commitTopSwap_branch_pre {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let S := bp.topSwapSrc
    let D := bp.topSwapDst
    L.Valid w ∧ Fits w S ∧ Fits w D ∧ bp.blkMeta1 D < L.maxBlks ∧ bp.blkMeta2 D < 8 * L.M ∧
    (bp.blkTag S = 0 → bp.blkMeta1 S < L.maxBlks ∧ bp.blkMeta2 S < 8 * L.M) ∧
    (bp.blkTag S = 1 → bp.blkMeta1 S < L.M ∧ bp.blkMeta2 S < L.maxSlabs) ∧
    (bp.blkTag S ≠ 0 → bp.blkTag S ≠ 1 → bp.blkMeta1 S < L.M ∧ bp.blkMeta2 S < 8 * L.M) := by
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have htb : ∀ {P}, P ≤ bp.bFull → (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P < 8 * L.M :=
    fun hP ht => hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hur : ∀ {P}, P < bp.bFull → bp.blkTag P = 0 → bp.blkMeta1 P < L.maxBlks := fun hP ht =>
    (hcv.unres_bwd _ hP ht).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le)
  refine ⟨hval, (htv.2.1.trans hBf_lt).trans hval.fits_maxBlks,
    (htv.2.2.1.trans hBf_lt).trans hval.fits_maxBlks, hur htv.2.2.1 htv.2.2.2.1,
    htb htv.2.2.1.le (Or.inl htv.2.2.2.1),
    fun ht0 => ⟨hur htv.2.1 ht0, htb htv.2.1.le (Or.inl ht0)⟩,
    fun ht1 => let hs := hcv.slab_bwd _ htv.2.1 ht1
      ⟨hrep.M_eq ▸ hs.1, hrep.maxSlabs_eq ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1⟩,
    fun hn0 hn1 =>
      let ht2 : bp.blkTag bp.topSwapSrc = 2 := by
        have := hcv.blkTag_lt _ htv.2.1
        omega
      ⟨hrep.M_eq ▸ (hcv.act_bwd _ htv.2.1 ht2).1, htb htv.2.1.le (Or.inr ht2)⟩⟩

private theorem commitTopSwap_rep_of_abs {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwf₁ : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1)
    (habs : (L.packedLayout hval).abs t.mem =
      commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp) :
    BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  let S := bp.topSwapSrc
  let D := bp.topSwapDst
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hbf' : bp.commitTopSwap.bFull = bp.bFull := by
    simp only [BlockPoolState.bFull, hf.nSide, hf.K]
  have hne_pos : bp.blkTag S = 0 → bp.blkMeta1 S ≠ bp.blkMeta1 D := fun ht0 heq =>
    htv.2.2.2.2 ((hcv.unres_bwd _ htv.2.1 ht0).2.symm.trans
      ((congrArg bp.unresStack heq).trans (hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).2))
  obtain ⟨hSrc', hDst', hCur', hTag', hM1', hM2', hAct', hUnres', hTb', hSlab'⟩ :
      bp.commitTopSwap.topSwapSrc = S ∧ bp.commitTopSwap.topSwapDst = D ∧
      bp.commitTopSwap.topSwapCur = 0 ∧
      bp.commitTopSwap.blkTag = Function.update (Function.update bp.blkTag D (bp.blkTag S)) S 0 ∧
      bp.commitTopSwap.blkMeta1 =
        Function.update (Function.update bp.blkMeta1 D (bp.blkMeta1 S)) S (bp.blkMeta1 D) ∧
      bp.commitTopSwap.blkMeta2 =
        Function.update (Function.update bp.blkMeta2 D (bp.blkMeta2 S)) S (bp.blkMeta2 D) ∧
      bp.commitTopSwap.actBlk = updIf (bp.blkTag S ≠ 0 ∧ bp.blkTag S ≠ 1) bp.actBlk
        (bp.blkMeta1 S) D ∧
      bp.commitTopSwap.unresStack = Function.update
        (updIf (bp.blkTag S = 0) bp.unresStack (bp.blkMeta1 S) D) (bp.blkMeta1 D) S ∧
      bp.commitTopSwap.tbPhysBlk = updIf (bp.blkTag S ≠ 1)
        (Function.update bp.tbPhysBlk (bp.blkMeta2 D) S) (bp.blkMeta2 S) D ∧
      bp.commitTopSwap.slabOf = (if bp.blkTag S = 1 then Function.update bp.slabOf (bp.blkMeta1 S)
        (Function.update (bp.slabOf (bp.blkMeta1 S)) (bp.blkMeta2 S) D) else bp.slabOf) := by
    unfold BlockPoolState.commitTopSwap updIf
    by_cases h0 : bp.blkTag S = 0
    · simp [S, D, h0, Function.update_comm (hne_pos h0).symm]
    · by_cases h1 : bp.blkTag S = 1
      · simp [S, D, h1]
      · simp [S, D, h0, h1]
  have hHdr : ∀ j < 8, t.mem (L.hdrBase + j) =
      commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp (.hdr j) := fun j hj =>
    (L.abs_hdr hval hj (hval.hwEq ▸ hwf₁.mem_fits _)).symm.trans (congrFun habs (.hdr j))
  have hH : ∀ j, j < 8 ∧ j ≠ 4 ∧ j ≠ 7 → ∀ {v}, s₀.mem (L.hdrBase + j) = v →
      t.mem (L.hdrBase + j) = v := fun j hj _ h => by
    rw [hHdr j hj.1, commitTopSwapAbs, Function.update_of_ne hj.2.2, Function.update_of_ne hj.2.1]
    exact (L.abs_hdr hval hj.1 (hval.hwEq ▸ hwf₀.mem_fits _)).trans h
  have hB : ∀ {b j v}, b < L.M → j < 4 → L.rdBktMeta s₀.mem (L.bktStride * b + j) = v →
      L.rdBktMeta t.mem (L.bktStride * b + j) = v := fun {b j _} hb hj h => by
    have hi := BlockPoolLayout.bktMeta_idx_lt (j := j) hval hb (by omega)
    rw [← L.abs_bktMeta (m := t.mem) hval hi, habs, commitTopSwapAbs,
      updIf_of_ne (BlockPoolLayout.bktMeta_idx_inj hval (by decide) (by omega) (Or.inr (by omega)))]
    exact (L.abs_bktMeta hval hi).trans h
  have hinj4 : ∀ o, Function.Injective (fun P => 4 * P + o) := fun _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  have hinjTb : Function.Injective (fun x => 6 * L.M * L.K + 2 * x + 1) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel (Nat.add_right_cancel h))
  have hinjBm : Function.Injective (fun b => L.bktStride * b + 4) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide) hval.hbktStride)
      (Nat.add_right_cancel h)
  have skip2 {f : ℕ → ℕ} {a b v₁ v₂ x o₁ o₂} (h : o₁ < 4 ∧ o₂ < 4 ∧ o₁ ≠ o₂ := by decide) :
      Function.update (Function.update f (4 * a + o₂) v₁) (4 * b + o₂) v₂ (4 * x + o₁) =
        f (4 * x + o₁) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have skip3 {p} [Decidable p] {f : ℕ → ℕ} {a b v₁ v₂ x o} (h : o < 3 := by decide) :
      Function.update (updIf p f (4 * a + 3) v₁) (4 * b + 3) v₂ (4 * x + o) = f (4 * x + o) := by
    rw [Function.update_of_ne (by omega), updIf_of_ne (by omega)]
  have hblk : ∀ {P o}, P < L.maxBlks → o < 4 →
      readPacked L.blkBase L.ptrBits L.w t.mem (4 * P + o) =
        commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp (.blk (4 * P + o)) :=
    fun hP ho => (L.abs_blk hval (by omega)).symm.trans (congrFun habs _)
  have hlive : ∀ {u}, bp.commitTopSwap.LiveTail u → bp.LiveTail u := fun hu => by
    simpa only [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.actCode,
      BlockPoolState.LiveTail, BlockPoolState.actCur] using hu
  have hTO : ∀ {u} o, bp.commitTopSwap.LiveTail u → o < 2 →
      readPacked L.tailOwnerBase L.ptrBits L.w t.mem (2 * u + o) =
        readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem (2 * u + o) := fun {u} o hu ho => by
    have := BlockPoolLayout.tailOwner_idx_lt
      ((hcv.liveTail_lt (hlive hu)).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))
    exact (L.abs_tailOwner hval (by omega)).symm.trans ((congrFun habs (.tailOwner _)).trans
      (L.abs_tailOwner hval (by omega)))
  refine ⟨{
    M_eq := hf.M.trans hrep.M_eq, K_eq := hf.K.trans hrep.K_eq
    maxSlabs_eq := hf.maxSlabs.trans hrep.maxSlabs_eq
    nSide_lt := hf.nSide ▸ hrep.nSide_lt, nSide_fits := hf.nSide ▸ hrep.nSide_fits
    hdr_nSide := hH 0 (by decide) (hrep.hdr_nSide.trans hf.nSide.symm)
    hdr_unresLen := hH 1 (by decide) (hrep.hdr_unresLen.trans hf.unresLen.symm)
    hdr_tbHighWater := hH 2 (by decide) (hrep.hdr_tbHighWater.trans hf.tbHighWater.symm)
    hdr_freeTbTop := hH 3 (by decide) (hrep.hdr_freeTbTop.trans hf.freeTbTop.symm)
    hdr_topSwapAct := by simp [hHdr 4 (by decide), commitTopSwapAbs, hf.topSwapAct]
    hdr_topSwapSrc := hH 5 (by decide) (hrep.hdr_topSwapSrc.trans hSrc'.symm)
    hdr_topSwapDst := hH 6 (by decide) (hrep.hdr_topSwapDst.trans hDst'.symm)
    hdr_topSwapCur := by simp [hHdr 7 (by decide), commitTopSwapAbs, hCur']
    bkt_q := fun b hb => hB hb (by decide) ((hrep.bkt_q b hb).trans (congrFun hf.q b).symm)
    bkt_r := fun b hb => hB hb (by decide) ((hrep.bkt_r b hb).trans (congrFun hf.r b).symm)
    bkt_head := fun b hb => hB hb (by decide) ((hrep.bkt_head b hb).trans (congrFun hf.head b).symm)
    bkt_actCode := fun b hb =>
      hB hb (by decide) ((hrep.bkt_actCode b hb).trans (congrFun hf.actCode b).symm)
    bkt_actBlk := fun b hb hac => by
      have hi := BlockPoolLayout.bktMeta_idx_lt (j := 4) hval hb (by decide)
      rw [← L.abs_bktMeta (m := t.mem) hval hi, habs, commitTopSwapAbs, hAct']
      exact updIf_map_eq hinjBm fun _ =>
        (L.abs_bktMeta hval hi).trans (hrep.bkt_actBlk b hb ((congrFun hf.actCode b) ▸ hac))
    bkt_slabOf := fun b hb vp hvp => by
      have hvp0 : vp < bp.q b := (congrFun hf.q b) ▸ hvp
      have hvpm := hrep.maxSlabs_eq ▸ hvp0.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
      have hi := BlockPoolLayout.slabOf_idx_lt hb hvpm
      have hsb0 := (L.abs_slabOf hval hi).trans (hrep.bkt_slabOf b hb vp hvp0)
      rw [BlockPoolLayout.rdSlabOf, ← L.abs_slabOf (m := t.mem) hval hi, habs, commitTopSwapAbs,
        hSlab']
      by_cases ht1 : bp.blkTag S = 1
      · have hm2p := hrep.maxSlabs_eq ▸ (hcv.slab_bwd _ htv.2.1 ht1).2.1.trans_le
          (hcv.bkt_bounds _ (hcv.slab_bwd _ htv.2.1 ht1).1).1
        by_cases hm : b = bp.blkMeta1 S ∧ vp = bp.blkMeta2 S
        · simp [S, D, updIf, ht1, hm.1, hm.2]
        · rw [updIf, ite_eq_left ht1, ite_eq_left ht1,
            Function.update_of_ne (BlockPoolLayout.slabOf_idx_inj hvpm hm2p (not_and_or.mp hm)),
            hsb0]
          by_cases hbm : b = bp.blkMeta1 S
          · simp [S, D, hbm, show vp ≠ bp.blkMeta2 S from fun hv => hm ⟨hbm, hv⟩]
          · simp [S, D, hbm]
      · simp [S, updIf, ht1, hsb0]
    bkt_tailRing := fun b hb k hk1 hk2 => by
      have hcur' : bp.commitTopSwap.actCur b = bp.actCur b := by
        simp only [BlockPoolState.actCur, hf.K, congrFun hf.actCode b]
      have hk_mod := Nat.mod_lt (bp.head b + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
      have hi := BlockPoolLayout.tailRing_idx_lt hb hk_mod
      have hne : ∀ x, b * (6 * L.K) + (bp.head b + k) % (6 * L.K) ≠ 6 * L.M * L.K + 2 * x + 1 :=
        fun x h => BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * x + 1) hb hk_mod (by omega)
      rw [BlockPoolLayout.rdTailRing, congrFun hf.head b, ← L.abs_tailRing (m := t.mem) hval hi,
        habs, commitTopSwapAbs, updIf_of_ne (hne _), Function.update_of_ne (hne _),
        congrFun hf.tailRing b]
      exact (L.abs_tailRing hval hi).trans
        (hrep.bkt_tailRing b hb k (hcur' ▸ hk1) ((congrFun hf.r b) ▸ hk2))
    blkTag := fun P hP => by
      have hPm := (hbf' ▸ hP).trans_lt hBf_lt
      rw [BlockPoolLayout.rdBlkTag, ← Nat.add_zero (4 * P), hblk hPm (by decide), commitTopSwapAbs,
        hTag', skip3, skip2, skip2]
      exact update_map_eq (hinj4 0) fun _ => update_map_eq (hinj4 0) fun _ =>
        (L.abs_blk hval (by omega)).trans (hrep.blkTag P (hbf' ▸ hP))
    blkMeta1 := fun P hPlt => by
      have hPm := (hbf' ▸ hPlt).trans hBf_lt
      rw [BlockPoolLayout.rdBlkMeta1, hblk hPm (by decide), commitTopSwapAbs, hM1', skip3, skip2]
      exact update_map_eq (hinj4 1) fun _ => update_map_eq (hinj4 1) fun _ =>
        Eq.trans skip2 ((L.abs_blk hval (by omega)).trans (hrep.blkMeta1 P (hbf' ▸ hPlt)))
    blkMeta2 := fun P hP => by
      have hPm := (hbf' ▸ hP).trans_lt hBf_lt
      rw [BlockPoolLayout.rdBlkMeta2, hblk hPm (by decide), commitTopSwapAbs, hM2', skip3]
      exact update_map_eq (hinj4 2) fun _ => update_map_eq (hinj4 2) fun _ =>
        Eq.trans skip2 (Eq.trans skip2 ((L.abs_blk hval (by omega)).trans
          (hrep.blkMeta2 P (hbf' ▸ hP))))
    unresStack := fun i hi => by
      have hi0 : i < bp.unresLen := hf.unresLen ▸ hi
      have him := hi0.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le)
      rw [BlockPoolLayout.rdUnresStack, hblk him (by decide), commitTopSwapAbs, hUnres']
      exact update_map_eq (hinj4 3) fun _ => updIf_map_eq (hinj4 3) fun _ =>
        Eq.trans skip2 (Eq.trans skip2 (Eq.trans skip2 ((L.abs_blk hval (by omega)).trans
          (hrep.unresStack i hi0))))
    freeTbStack := fun i hi => by
      have hi0 : i < bp.freeTbTop := hf.freeTbTop ▸ hi
      have him := (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸ hi0.trans_le hcv.freeTbTop_le_max)).1
      rw [BlockPoolLayout.rdFreeTbStack, ← L.abs_tailRing (m := t.mem) hval him, habs,
        commitTopSwapAbs, updIf_of_ne (by omega), Function.update_of_ne (by omega),
        congrFun hf.freeTbStack i]
      exact (L.abs_tailRing hval him).trans (hrep.freeTbStack i hi0)
    tbPhysBlk := fun P hP ht => by
      have hQ_le : Equiv.swap S D P ≤ bp.bFull := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> first | exact htv.2.1.le | exact htv.2.2.1.le | exact hbf' ▸ hP
      have hQ_ht : bp.blkTag (Equiv.swap S D P) = 0 ∨ bp.blkTag (Equiv.swap S D P) = 2 := by
        rwa [← hf.blkTag P]
      have htb := (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸ (hf.blkMeta2 P ▸
        (hcv.tbAlloc.tb_fwd _ hQ_le hQ_ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max))).2
      rw [BlockPoolLayout.rdTbPhysBlk, ← L.abs_tailRing (m := t.mem) hval htb, habs,
        commitTopSwapAbs, hTb']
      exact updIf_map_eq hinjTb fun _ => update_map_eq hinjTb fun _ =>
        (L.abs_tailRing hval htb).trans ((hf.blkMeta2 P).symm ▸ hrep.tbPhysBlk _ hQ_le hQ_ht)
    tailOwnerBkt := fun u hu => (hTO 0 hu (by decide)).trans
      ((hrep.tailOwnerBkt u (hlive hu)).trans (congrFun hf.tailOwnerBkt u).symm)
    tailOwnerRing := fun u hu => (hTO 1 hu (by decide)).trans
      ((hrep.tailOwnerRing u (hlive hu)).trans (congrFun hf.tailOwnerRing u).symm) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ s hs5 hslt => by
      have := hval.hbktStride
      rw [habs, commitTopSwapAbs, updIf_of_ne fun h => by
        have hmod := congrArg (· % L.bktStride) h
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hslt,
          Nat.mod_eq_of_lt (by omega : 4 < L.bktStride)] at hmod
        omega]⟩

private theorem commitTopSwapAtProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) (hS : S = bp.topSwapSrc) (hD : D = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (commitTopSwapAtProg (L, (S, D))) 52 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  let P (s : Memory.State) (f : BlockPoolCell → ℕ) : Unit → Memory.State → Prop := fun r t =>
    r = () ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ (L.packedLayout hval).abs t.mem = f
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨h3p, _, _, h8Mp, _, _, hmaxp, _, _⟩ := ptr_bounds hval
  obtain ⟨_, _, _, hposD, htbD, ht0, ht1, ht2⟩ := commitTopSwap_branch_pre hval hrep hcv ha1
  simp only [← hS, ← hD] at htv hposD htbD ht0 ht1 ht2
  have hS_lt := (htv.2.1.trans hBf_lt).trans_le hmaxp
  have hD_lt := (htv.2.2.1.trans hBf_lt).trans_le hmaxp
  have hr1 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkTag S htv.2.1.le)
  have hr2 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta1 S htv.2.1)
  have hr3 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta2 S htv.2.1.le)
  have hr4 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta1 D htv.2.2.1)
  have hr5 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta2 D htv.2.2.1.le)
  have wr2 : ∀ {s i₁ i₂ v₁ v₂}, Memory.WellFormed w s → L.inFrontier s.frontier →
      i₁ < 4 * L.maxBlks → i₂ < 4 * L.maxBlks → v₁ < 2 ^ L.ptrBits → v₂ < 2 ^ L.ptrBits →
      Memory.FramedTriple w s
        (do wrBlkArrProg (L, (i₁, v₁))
            wrBlkArrProg (L, (i₂, v₂)))
        8 L.blkReg (P s (Function.update (Function.update ((L.packedLayout hval).abs s.mem)
          (.blk i₁) v₁) (.blk i₂) v₂)) := fun hws hfs hi₁ hi₂ hv₁ hv₂ =>
    Memory.FramedTriple.call (c₂ := 4) (ft_wrBlk_abs hval hws hfs hi₁ hv₁) le_rfl
      fun _ s₁ ⟨_, f₁, hw₁, g₁⟩ _ => (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfs) hi₂ hv₂).mono le_rfl
        fun _ t ⟨_, f₂, hwt, g₂⟩ => ⟨rfl, f₂.trans f₁, hwt, by rw [g₂, g₁]⟩
  unfold commitTopSwapAtProg
  refine Memory.FramedTriple.mono (c := 2 + (2 + (2 + (2 + (2 + (1 + (1 + (24 + 16)))))))) ?_
    (by decide) fun _ _ h => h
  iterate 5 framed_triple_step
  refine Memory.FramedTriple.call
    (ft_wrHdr_abs hval hwf hfr (by decide) (hval.hwEq ▸ Nat.two_pow_pos _)) L.reg_sub_fp.1
    fun _ s₁ ⟨_, f₁, hw₁, g₁⟩ _ =>
    Memory.FramedTriple.call
      (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (by decide) (hval.hwEq ▸ Nat.two_pow_pos _)) L.reg_sub_fp.1
      fun _ s₂ ⟨_, f₂, hw₂, g₂⟩ _ =>
    Memory.FramedTriple.call (c₁ := 24) (S₁ := L.blkReg) (Q₁ := P s₂ (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        ((L.packedLayout hval).abs s₂.mem) (.blk (4 * D + 0)) (bp.blkTag S)) (.blk (4 * S + 0)) 0)
        (.blk (4 * D + 1)) (bp.blkMeta1 S)) (.blk (4 * S + 1)) (bp.blkMeta1 D))
        (.blk (4 * D + 2)) (bp.blkMeta2 S)) (.blk (4 * S + 2)) (bp.blkMeta2 D))) ?_
      L.reg_sub_fp.2.2.2.2.1 fun _ s₅ ⟨_, f₅, hw₅, g₅⟩ _ => ?_
  · unfold commitTopSwapBlk6Prog
    dsimp only
    exact Memory.FramedTriple.call (c₂ := 16) (wr2 hw₂ (f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
        ((hcv.blkTag_lt _ htv.2.1).trans_le h3p) (Nat.two_pow_pos _)) le_rfl
      fun _ s₃ ⟨_, f₃, hw₃, ga⟩ _ =>
      Memory.FramedTriple.call (c₂ := 8) (wr2 hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
          ((hrep.blkMeta1 _ htv.2.1).symm.trans_lt (readPacked_lt ..))
          (hposD.trans_le hmaxp)) le_rfl fun _ s₄ ⟨_, f₄, hw₄, gb⟩ _ =>
      (wr2 hw₄ (f₄ ▸ f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
        ((hrep.blkMeta2 _ htv.2.1.le).symm.trans_lt (readPacked_lt ..))
        (htbD.trans_le h8Mp)).mono le_rfl fun _ t ⟨_, f₅', hwt, gc⟩ =>
        ⟨rfl, f₅'.trans (f₄.trans f₃), hwt, by simp only [gc, gb, ga, Nat.add_zero]⟩
  · unfold commitTopSwapBranchProg
    dsimp only
    have hfr₅ : L.inFrontier s₅.frontier := f₅ ▸ f₂ ▸ f₁ ▸ hfr
    refine (show Memory.FramedTriple w s₅ _ 16 L.footprint
        (P s₅ (commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp)) from ?_).mono le_rfl
      fun _ t ⟨hr, ft, hwt, habs⟩ =>
      let ⟨hrep', hbmo⟩ := commitTopSwap_rep_of_abs hval hwf hwt hrep hcv ha1 habs
      ⟨hr, ft.trans (f₅.trans (f₂.trans f₁)), hwt, hrep', hbmo⟩
    refine Memory.FramedTriple.call (c₂ := 12) (Q₁ := P s₅
        (updIf (bp.blkTag S ≠ 0 ∧ bp.blkTag S ≠ 1) (updIf (bp.blkTag S = 1)
          (updIf (bp.blkTag S = 0) ((L.packedLayout hval).abs s₅.mem)
            (.blk (4 * bp.blkMeta1 S + 3)) D)
          (.slabOf (bp.blkMeta1 S * L.maxSlabs + bp.blkMeta2 S)) D)
        (.bktMeta (L.bktStride * bp.blkMeta1 S + 4)) D)) ?_ le_rfl
      fun _ s₆ ⟨_, f₆, hw₆, g₆⟩ _ => ?_
    · by_cases h0 : bp.blkTag S = 0
      · rw [ite_eq_left h0]
        have hm1 := (ht0 h0).1
        exact (ft_wrBlk_abs hval hw₅ hfr₅ (by omega) hD_lt).frame_mono L.reg_sub_fp.2.2.2.2.1
          |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ => ⟨r, f, w', by simp [g, updIf, h0]⟩
      · rw [ite_eq_right h0]
        by_cases h1 : bp.blkTag S = 1
        · rw [ite_eq_left h1]
          exact (ft_wrSlabOf_abs hval hw₅ hfr₅ (BlockPoolLayout.slabOf_idx_lt (ht1 h1).1 (ht1 h1).2)
            hD_lt).frame_mono L.reg_sub_fp.2.2.1 |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ =>
            ⟨r, f, w', by simp [g, updIf, h1]⟩
        · rw [ite_eq_right h1]
          exact (ft_wrBktMeta_abs hval hw₅ hfr₅
            (BlockPoolLayout.bktMeta_idx_lt hval (ht2 h0 h1).1 (by decide))
            hD_lt).frame_mono L.reg_sub_fp.2.1 |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ =>
            ⟨r, f, w', by simp [g, updIf, h0, h1]⟩
    refine Memory.FramedTriple.call (c₂ := 8) (ft_wrBlk_abs hval hw₆ (f₆ ▸ hfr₅) (by omega) hS_lt)
      L.reg_sub_fp.2.2.2.2.1 fun _ s₇ ⟨_, f₇, hw₇, g₇⟩ _ =>
      Memory.FramedTriple.call (c₂ := 4)
        (ft_wrTailRing_abs hval hw₇ (f₇ ▸ f₆ ▸ hfr₅) (BlockPoolLayout.tb_idx_lt htbD).2 hS_lt)
        L.reg_sub_fp.2.2.2.1 fun _ s₈ ⟨_, f₈, hw₈, g₈⟩ _ => ?_
    have hfin : ∀ m, m = updIf (bp.blkTag S ≠ 1) ((L.packedLayout hval).abs s₈.mem)
        (.tailRing (6 * L.M * L.K + 2 * bp.blkMeta2 S + 1)) D →
        m = commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp := fun _ hm => by
      have ui : ∀ {k : ℕ → BlockPoolCell}, Function.Injective k → ∀ g a v x,
          Function.update g (k a) v (k x) = Function.update (fun i => g (k i)) a v x :=
        fun hk _ _ _ _ => update_map_eq hk fun _ => rfl
      have uii : ∀ {k : ℕ → BlockPoolCell}, Function.Injective k → ∀ {p} [Decidable p] g a v x,
          updIf p g (k a) v (k x) = updIf p (fun i => g (k i)) a v x :=
        fun hk _ _ _ _ _ _ => updIf_map_eq hk fun _ => rfl
      rw [hm, g₈, g₇, g₆, g₅, g₂, g₁, hS, hD]
      funext c
      cases c <;> simp only [commitTopSwapAbs, updIf_of_ne, Function.update_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, ui (fun _ _ => BlockPoolCell.hdr.inj),
        ui (fun _ _ => BlockPoolCell.blk.inj), ui (fun _ _ => BlockPoolCell.tailRing.inj),
        uii (fun _ _ => BlockPoolCell.bktMeta.inj), uii (fun _ _ => BlockPoolCell.slabOf.inj),
        uii (fun _ _ => BlockPoolCell.tailRing.inj), uii (fun _ _ => BlockPoolCell.blk.inj)]
    by_cases hnt1 : bp.blkTag S ≠ 1
    · rw [ite_eq_left hnt1]
      have hm2 : bp.blkMeta2 S < 8 * L.M :=
        if h0 : bp.blkTag S = 0 then (ht0 h0).2 else (ht2 h0 hnt1).2
      exact (ft_wrTailRing_abs hval hw₈ (f₈ ▸ f₇ ▸ f₆ ▸ hfr₅) (BlockPoolLayout.tb_idx_lt hm2).2
        hD_lt).frame_mono L.reg_sub_fp.2.2.2.1 |>.mono le_rfl fun _ _ ⟨_, f₉, hwt, g₉⟩ =>
        ⟨rfl, f₉.trans (f₈.trans (f₇.trans f₆)), hwt, hfin _ (by simp [g₉, updIf, hnt1])⟩
    · rw [ite_eq_right hnt1]
      exact Memory.FramedTriple.pure
        ⟨rfl, f₈.trans (f₇.trans f₆), hw₈, hfin _ (by simp [updIf, hnt1])⟩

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
    | omega | wram_omega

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
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold topSwapStepOneAtProg
  by_cases hmid : bp.topSwapCur + 1 < L.K
  · refine (Memory.FramedTriple.read_bind (c := 1) (by omega) ?_).mono (by decide) fun _ _ h => h
    rw [hrep.hdr_topSwapCur, ite_eq_left hmid]
    refine Memory.FramedTriple.call (c₂ := 0)
      (ft_wrHdr_abs hval hwf hfr (by decide : 7 < 8) (hmid.trans hval.fits_K)) L.reg_sub_fp.1
      fun _ t ⟨_, ft, hwt, habs⟩ _ => Memory.FramedTriple.pure ?_
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_left (hK.symm ▸ hmid)]
    have hpre : ∀ j < 7, t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) := fun j hj => by
      simp [← L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwt.mem_fits _), habs,
        show j ≠ 7 by omega, L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwf.mem_fits _)]
    exact ⟨by simp [encOptSwap, hK], ft, hwt,
      BlockPoolRep.of_nonHdr_abs hval hcv hrep (fun j hj => hpre j (by omega))
        ((hpre 4 (by decide)).trans hrep.hdr_topSwapAct)
        ((hpre 5 (by decide)).trans hrep.hdr_topSwapSrc)
        ((hpre 6 (by decide)).trans hrep.hdr_topSwapDst)
        (by simp [← L.abs_hdr (j := 7) hval (by decide) (hval.hwEq ▸ hwt.mem_fits _), habs])
        (fun c hc _ => by simp [habs, hc 7]),
      BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ _ _ => by simp [habs]⟩
  · obtain ⟨_, t, -, -, hcm, -, -, ft, hwt, hrep', hbmo⟩ :=
      (commitTopSwapAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).exists_eq
    framed_triple [hrep.hdr_topSwapCur, hmid]
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_right (fun h => hmid (hK ▸ h))]
    exact ⟨by simp [encOptSwap, hK], ft, hwt, hrep', hbmo⟩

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
    | omega | wram_omega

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
  have hrns := readNSideProg_framedTriple (s₀ := s₀) (L := L) (w := w) (by omega)
  have hns_eq : s₀.mem L.hdrBase = bp.nSide := by simpa only [Nat.add_zero] using hrep.hdr_nSide
  have hbf_eq : bp.nSide / L.K = bp.bFull := by simp only [BlockPoolState.bFull, hK]
  have hnoop : (0, (0, 0)) = encOptSwap none ∧ s₀.frontier = s₀.frontier ∧
      Memory.WellFormed w s₀ ∧ BlockPoolRep L bp s₀.mem ∧ L.BktMetaOtherFrame s₀.mem s₀.mem :=
    ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  unfold topCleanOneMetaProg
  refine Memory.FramedTriple.call (c₂ := 97) hrns (Set.empty_subset _) fun _ s₁ ⟨hr, hs⟩ _ => ?_
  rw [hs, hr, hns_eq, hbf_eq]
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2]
    exact Memory.FramedTriple.pure
      (by simpa only [BlockPoolState.topCleanOne, hlt2, ↓reduceIte] using hnoop)
  rw [ite_eq_right hlt2]
  have hBf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  set P := bp.bFull - 2
  have hrtg := ft_rdBlk_eq hval hfr (by omega : 4 * P < 4 * L.maxBlks) (hrep.blkTag P (by omega))
  unfold topCleanBodyProg
  refine Memory.FramedTriple.read_bind (c := 96) (by omega) ?_
  rw [hrep.hdr_topSwapAct]
  refine Memory.FramedTriple.call (c₂ := 94) hrtg (Set.empty_subset _) fun _ s₂ ⟨hr₂, hs₂⟩ _ => ?_
  rw [hs₂, hr₂]
  by_cases ha1 : bp.topSwapAct = 1
  · rw [ite_eq_left ha1]
    unfold topCleanActiveBranchProg
    by_cases hc : bp.topSwapSrc = P ∨ bp.topSwapDst = P ∨ bp.blkTag P ≠ 0
    · obtain ⟨r, t, -, -, hst, -, hpost⟩ :=
        (topSwapStepOneAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).exists_eq
      framed_triple [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst, hc]
      simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, hc, ↓reduceIte] using hpost
    · framed_triple [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst, hc]
      simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, hc, ↓reduceIte] using hnoop
  · rw [ite_eq_right ha1]
    by_cases ht0 : bp.blkTag P = 0
    · rw [ite_eq_left ht0]
      exact Memory.FramedTriple.pure
        (by simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ↓reduceIte] using hnoop)
    · rw [ite_eq_right ht0]
      by_cases ht2 : bp.blkTag P = 2
      · rw [ite_eq_left ht2]
        have hac := hcv.act_bwd P (by omega) ht2
        have hrb := ft_rdBlk_eq hval hfr (by omega : 4 * P + 1 < 4 * L.maxBlks)
          (hrep.blkMeta1 P (by omega))
        obtain ⟨r, t, -, -, hact, -, hpost⟩ := (actStepOneProg_framedTriple hval hwf hfr hrep hcv
          (hrep.M_eq ▸ hac.1) fun hcK => hrep.maxSlabs_eq ▸
            hcv.prom_q_lt_of_bktCount_le hac.1 (hcap _ hac.1) (Or.inr (hK ▸ hcK))).exists_eq
        framed_triple
        simpa [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ht2] using hpost
      · rw [ite_eq_right ht2]
        unfold topCleanStartBranchProg
        by_cases h3 : 3 ≤ bp.unresLen
        · have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
          have hfidx := findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3
          have hu_le := hcv.unresLen_le_bFull.trans hBf_lt.le
          have hidx_lt := hs.idx_lt
          have hrb := ft_rdBlk_eq hval hfr (by omega : 4 * bp.findTopSwapIdx + 3 < 4 * L.maxBlks)
            (hrep.unresStack _ hidx_lt)
          obtain ⟨_, s₁, -, -, hst, -, -, f₁, hw₁, hrep₁, hbmo₁⟩ :=
            (startTopSwapProg_framedTriple hval hwf hfr hrep hcv (by omega : P < L.maxBlks)
              (hs.dst_lt.trans hBf_lt)).exists_eq
          have hst' := hst.frame_mono L.reg_sub_fp.1
          obtain ⟨r, t, -, -, hstep, -, hr, ft, hwt, hrep₂, hbmo₂⟩ :=
            (topSwapStepOneAtProg_framedTriple hval hw₁ (f₁ ▸ hfr) hrep₁ hs.coreValid
              rfl rfl rfl).exists_eq
          framed_triple [hrep.hdr_unresLen, h3]
          rw [hs.topCleanOne_eq]
          exact ⟨hr, ft.trans f₁, hwt, hrep₂, hbmo₁.trans hbmo₂⟩
        · framed_triple [hrep.hdr_unresLen, h3]
          simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ht2, h3, ↓reduceIte]
            using hnoop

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
    simpa only [BlockPoolLayout.rdUnresStack] using hrep.unresStack _ hs.idx_lt
  rw [hidx_s, hidx_r, hur]
  have hft := framedTriple_iff_realization.mp (startTopSwapProg_framedTriple hval hm hfr hrep hcv
    (by omega : bp.bFull - 2 < L.maxBlks) (hs.dst_lt.trans hBf_lt))
  have := hcv.unresLen_le_bFull
  have hidx_lt := hs.idx_lt
  exact ⟨by omega, (by omega : 4 * bp.findTopSwapIdx + 3 < 4 * L.maxBlks).trans hval.hfitBlk,
    ⟨hval, hfr, (by omega : bp.bFull - 2 < L.maxBlks).trans hval.fits_maxBlks,
      (hs.dst_lt.trans hBf_lt).trans hval.fits_maxBlks⟩,
    bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx),
      hval, hft.2.2.2.2.1 ▸ hfr, hft.2.2.2.2.2.2.1, hs.coreValid, rfl, rfl, rfl⟩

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
    | omega | wram_omega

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
    | exact hval | omega | wram_omega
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
    | exact hval | omega | wram_omega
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
    | omega | wram_omega
    | exact ⟨bp, hval, hfr, hrep, hcv, hcap, by rw [BlockPoolState.bFull, hK],
        by simpa only [BlockPoolState.bFull, ← hK] using ‹¬bp.nSide / d.K < 2›⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
