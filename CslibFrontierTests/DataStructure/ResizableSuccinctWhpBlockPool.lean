/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CircularWindow
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps

/-!
# Large Block Pool Allocator Tests

Concrete `decide` boundary tests (including `freeTbTop > 0` recycled tail-block ID allocation and
all `topDebt` branches), non-vacuity `Balanced` witnesses across empty, wrapped-tail, recycled-ID,
block-rollover (`rem = K - 1`), block-shrink (`0 < nSide ∧ rem = 0`), active promotion/demotion,
and active top-swap regimes, and plain-import staged and end-to-end specification smoke checks for
`CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps`.
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

def emptyPool : BlockPoolState := BlockPoolState.empty 2 64 4

theorem emptyPool_balanced : emptyPool.Balanced :=
  BlockPoolState.empty_balanced (by decide) (by decide)

def mkWrapPool (slabP topAct topDst topCur r1 ft : ℕ) : BlockPoolState where
  M := 2
  K := 64
  maxSlabs := 6
  nSide := 320 + r1
  q := fun b => if b = 0 then 1 else 0
  r := fun b => if b = 0 then 256 else if b = 1 then r1 else 0
  head := fun b => if b = 0 then 300 else if b = 1 then 350 else 0
  actCode := fun _ => 0
  actBlk := fun _ => 0
  slabOf := fun _ _ => slabP
  tailRing := fun b rk =>
    if b = 0 then circOffset 384 300 rk
    else if b = 1 then 256 + circOffset 384 350 rk
    else 0
  blkTag := fun P => if P = slabP then 1 else 0
  blkMeta1 := fun P => if P = slabP then 0 else if P < slabP then P else P - 1
  blkMeta2 := fun P => if P = slabP then 0 else if P < slabP then P else P - 1
  unresLen := (320 + r1) / 64 - 1
  unresStack := fun i => if i < slabP then i else i + 1
  tbHighWater := (320 + r1) / 64 + ft
  freeTbTop := ft
  freeTbStack := fun i => (320 + r1) / 64 + i
  tbPhysBlk := fun tb => if tb < slabP then tb else tb + 1
  tailOwnerBkt := fun t => if t < 256 then 0 else 1
  tailOwnerRing := fun t => if t < 256 then (300 + t) % 384 else (350 + (t - 256)) % 384
  topSwapAct := topAct
  topSwapSrc := slabP
  topSwapDst := topDst
  topSwapCur := topCur

private theorem mkWrapPool_tail {slabP topAct topDst topCur r1 ft : ℕ} (hs : slabP < 5)
    (hr1_lo : 100 ≤ r1) (hr1_hi : r1 ≤ 128) :
    (mkWrapPool slabP topAct topDst topCur r1 ft).TailInv := by
  have hBf_eq : (320 + r1) / 64 = if r1 = 128 then 7 else 6 := by split_ifs <;> omega
  have hrem_eq : (320 + r1) % 64 = if r1 = 128 then 0 else r1 - 64 := by split_ifs <;> omega
  refine ⟨fun b hb k _ hk => ?_, fun P hP off hoff hdom hor => ?_⟩
  · have hb2 : b = 0 ∨ b = 1 := by dsimp only [mkWrapPool] at hb; omega
    rcases hb2 with rfl | rfl
    · simp only [mkWrapPool, BlockPoolState.bFull, BlockPoolState.rem, ↓reduceIte] at hk ⊢
      have hcirc : circOffset 384 300 ((300 + k) % (6 * 64)) = k :=
        circOffset_add_mod (by omega : k < 384)
      simp only [hcirc, hk, ↓reduceIte]
      have hne : (if k / 64 < slabP then k / 64 else k / 64 + 1) ≠ slabP := by split_ifs <;> omega
      have hlt : (if k / 64 < slabP then k / 64 else k / 64 + 1) < (320 + r1) / 64 := by
        rw [hBf_eq]; split_ifs <;> omega
      have hm2 : (if (if k / 64 < slabP then k / 64 else k / 64 + 1) = slabP then 0
          else if (if k / 64 < slabP then k / 64 else k / 64 + 1) < slabP
          then if k / 64 < slabP then k / 64 else k / 64 + 1
          else (if k / 64 < slabP then k / 64 else k / 64 + 1) - 1) = k / 64 := by
        split_ifs <;> omega
      exact ⟨by omega, hlt.le, hm2, Or.inl ⟨ite_eq_right hne, Or.inl hlt⟩, trivial, trivial⟩
    · simp only [mkWrapPool, BlockPoolState.bFull, BlockPoolState.rem,
        show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte] at hk ⊢
      have hcirc : circOffset 384 350 ((350 + k) % (6 * 64)) = k :=
        circOffset_add_mod (by omega : k < 384)
      simp only [hcirc, show ¬(256 + k < 256) by omega, ↓reduceIte]
      have hne : (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) ≠
          slabP := by split_ifs <;> omega
      have hm2 : (if (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) =
            slabP then 0
          else if (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) < slabP
          then if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1
          else (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) - 1) =
          (256 + k) / 64 := by split_ifs <;> omega
      have hle : (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) ≤
          (320 + r1) / 64 := by rw [hBf_eq]; split_ifs <;> omega
      have hdom' : (if (256 + k) / 64 < slabP then (256 + k) / 64 else (256 + k) / 64 + 1) <
          (320 + r1) / 64 ∨ (256 + k) % 64 < (320 + r1) % 64 := by
        rw [hBf_eq, hrem_eq]; split_ifs <;> omega
      exact ⟨by omega, hle, hm2, Or.inl ⟨ite_eq_right hne, hdom'⟩,
        trivial, by rw [show 256 + k - 256 = k by omega]⟩
  · dsimp only [mkWrapPool, BlockPoolState.bFull, BlockPoolState.rem,
      BlockPoolState.actCur] at hP hoff hdom hor ⊢
    have hPne : P ≠ slabP := by
      rcases hor with h0 | ⟨h2, _⟩ <;> split_ifs at * <;> omega
    set tb := if P = slabP then 0 else if P < slabP then P else P - 1
    have htb_lt : tb * 64 + off < 256 + r1 := by
      rw [hBf_eq] at hP hdom; rw [hrem_eq] at hdom
      dsimp only [tb]; split_ifs at * <;> omega
    by_cases hlt : tb * 64 + off < 256
    · simp only [hlt, ↓reduceIte]
      rw [circOffset_add_mod (by omega : tb * 64 + off < 384)]
      exact ⟨by decide, Nat.mod_lt _ (by decide), Nat.zero_le _, hlt, rfl⟩
    · simp only [hlt, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
      rw [circOffset_add_mod (by omega : tb * 64 + off - 256 < 384)]
      exact ⟨by decide, Nat.mod_lt _ (by decide), Nat.zero_le _, by omega, by omega⟩

private theorem mkWrapPool_balanced {slabP topAct topDst topCur r1 ft : ℕ} (hs : slabP < 5)
    (hr1_lo : 100 ≤ r1) (hr1_hi : r1 ≤ 128) (hft : ft ≤ 2) (ha_le : topAct ≤ 1)
    (hswap : topAct = 1 → topCur < 64 ∧ topDst < 5 ∧ topDst ≠ slabP)
    (hrem0 : r1 = 128 → topAct = 0) :
    (mkWrapPool slabP topAct topDst topCur r1 ft).Balanced := by
  have hBf_eq : (320 + r1) / 64 = if r1 = 128 then 7 else 6 := by split_ifs <;> omega
  have hrem_eq : (320 + r1) % 64 = if r1 = 128 then 0 else r1 - 64 := by split_ifs <;> omega
  obtain ⟨htf, htb⟩ := mkWrapPool_tail (topAct := topAct) (topDst := topDst) (topCur := topCur)
    (ft := ft) hs hr1_lo hr1_hi
  have hcv : (mkWrapPool slabP topAct topDst topCur r1 ft).CoreValid :=
    { M_pos := by dsimp only [mkWrapPool]; decide
      K_ge := by dsimp only [mkWrapPool]; decide
      bkt_bounds := fun b hb => by
        have : b = 0 ∨ b = 1 := by dsimp only [mkWrapPool] at hb; omega
        rcases this with rfl | rfl <;>
          (simp only [mkWrapPool, BlockPoolState.actCur,
            show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]; omega)
      blkTag_lt := fun P _ => by dsimp only [mkWrapPool]; split_ifs <;> omega
      blkTag_top := by
        dsimp only [mkWrapPool, BlockPoolState.bFull]; rw [hBf_eq]
        exact ite_eq_right (by split_ifs <;> omega)
      unres_fwd := fun i hi => by
        dsimp only [mkWrapPool, BlockPoolState.bFull] at hi ⊢; rw [hBf_eq] at hi ⊢
        split_ifs at hi ⊢ <;> omega
      unres_bwd := fun P hP h0 => by
        dsimp only [mkWrapPool, BlockPoolState.bFull] at hP h0 ⊢; rw [hBf_eq] at hP ⊢
        split_ifs at hP h0 ⊢ <;> omega
      slab_fwd := fun b hb v hvp => by
        have hb2 : b = 0 ∨ b = 1 := by dsimp only [mkWrapPool] at hb; omega
        rcases hb2 with rfl | rfl
        · simp only [mkWrapPool, BlockPoolState.bFull, ↓reduceIte] at hvp ⊢
          rw [hBf_eq]; exact ⟨by split_ifs <;> omega, trivial, trivial, by omega⟩
        · simp only [mkWrapPool, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte] at hvp; omega
      slab_bwd := fun P _ h1 => by
        dsimp only [mkWrapPool] at h1 ⊢
        split_ifs at h1 with he
        subst he; simp only [↓reduceIte]; exact ⟨by decide, by decide, trivial⟩
      act_fwd := fun _ _ hne => absurd rfl hne
      act_bwd := fun _ _ h2 => by dsimp only [mkWrapPool] at h2; split_ifs at h2; omega
      tbAlloc :=
        { tb_fwd := fun P hP hor => by
            dsimp only [mkWrapPool, BlockPoolState.bFull] at hP hor ⊢
            have hne : P ≠ slabP := by rcases hor with h0 | h2 <;> split_ifs at * <;> omega
            rw [hBf_eq] at hP ⊢; split_ifs at hP ⊢ <;> omega
          freeTb_valid := fun i hi => by
            dsimp only [mkWrapPool, BlockPoolState.bFull] at hi ⊢
            refine ⟨by omega, fun P hP hor => ?_⟩
            have hne : P ≠ slabP := by rcases hor with h0 | h2 <;> split_ifs at * <;> omega
            rw [hBf_eq] at hP ⊢; split_ifs at hP ⊢ <;> omega
          freeTb_inj := fun i _ j _ heq => by dsimp only [mkWrapPool] at heq; omega
          tbHighWater_supply := by
            have hcard : ∀ bf ∈ ({6, 7} : Finset ℕ), ∀ s < 5,
                bf ≤ ((Finset.range (bf + 1)).filter fun P =>
                  (if P = s then 1 else 0) = 0 ∨ (if P = s then 1 else 0) = 2).card := by decide
            have hmem : (mkWrapPool slabP topAct topDst topCur r1 ft).bFull ∈
                ({6, 7} : Finset ℕ) := by
              change (320 + r1) / 64 ∈ _; rw [hBf_eq]; split_ifs <;> decide
            have hc := hcard _ hmem slabP hs
            exact (Nat.add_comm _ ft).le.trans (Nat.add_le_add_left hc ft)
          tbHighWater_le_max := by dsimp only [mkWrapPool]; rw [hBf_eq]; split_ifs <;> omega }
      topSwap_act_le := ha_le
      topSwap_valid := fun ha => by
        obtain ⟨hcur, hdst, hne⟩ := hswap ha
        dsimp only [mkWrapPool, BlockPoolState.bFull]; rw [hBf_eq]
        exact ⟨hcur, by split_ifs <;> omega, by split_ifs <;> omega, ite_eq_right hne, hne.symm⟩
      tail_fwd := htf, tail_bwd := htb }
  exact
    { core := hcv
      bktCount_le := fun b hb => by
        have : b = 0 ∨ b = 1 := by dsimp only [mkWrapPool] at hb; omega
        rcases this with rfl | rfl <;>
          (simp only [mkWrapPool, BlockPoolState.bktCount,
            show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]; omega)
      hyst := fun b hb => by
        have : b = 0 ∨ b = 1 := by dsimp only [mkWrapPool] at hb; omega
        rcases this with rfl | rfl
        · simp only [mkWrapPool, BlockPoolState.BktHyst, ↓reduceIte]
          exact ⟨Or.inl (by decide), fun _ => Or.inl (by decide)⟩
        · simp only [mkWrapPool, BlockPoolState.BktHyst,
            show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
          exact ⟨Or.inl (by omega), fun h => by omega⟩
      low_blk := fun P htag => by
        dsimp only [mkWrapPool, BlockPoolState.bFull] at htag ⊢
        rw [hBf_eq]; split_ifs at htag ⊢ <;> omega
      low_swap := fun ha => by
        obtain ⟨_, hdst, _⟩ := hswap ha
        dsimp only [mkWrapPool, BlockPoolState.bFull]; rw [hBf_eq]; split_ifs <;> omega
      debt_le := by
        have hbw : ∀ Q, (mkWrapPool slabP topAct topDst topCur r1 ft).blkWork Q ≤ 64 := fun Q => by
          unfold BlockPoolState.blkWork; simp only [mkWrapPool]; split_ifs <;> omega
        unfold BlockPoolState.topDebt; dsimp only
        have h1 := hbw ((mkWrapPool slabP topAct topDst topCur r1 ft).bFull - 2)
        have h2 := hbw (mkWrapPool slabP topAct topDst topCur r1 ft).topSwapSrc
        have hBf : (mkWrapPool slabP topAct topDst topCur r1 ft).bFull =
            if r1 = 128 then 7 else 6 := hBf_eq
        have hr : (mkWrapPool slabP topAct topDst topCur r1 ft).rem =
            if r1 = 128 then 0 else r1 - 64 := hrem_eq
        by_cases h128 : r1 = 128
        · have ha0 := hrem0 h128
          have hBf7 : (mkWrapPool slabP topAct topDst topCur r1 ft).bFull = 7 := by
            rw [hBf, ite_eq_left h128]
          have htag5 : (mkWrapPool slabP topAct topDst topCur r1 ft).blkTag 5 = 0 :=
            ite_eq_right (by omega)
          rw [hBf7, show (mkWrapPool slabP topAct topDst topCur r1 ft).topSwapAct = 0 from ha0]
          simp only [show ¬(7 : ℕ) < 2 by decide, ↓reduceIte, BlockPoolState.blkWork, htag5]
          exact Nat.zero_le _
        · rw [hr, ite_eq_right h128]
          have hK : (mkWrapPool slabP topAct topDst topCur r1 ft).K = 64 := rfl
          split_ifs <;> omega }

def wrapPool : BlockPoolState := mkWrapPool 0 0 0 0 100 0

def topSwapPool : BlockPoolState := mkWrapPool 4 1 0 20 100 0

def topSwapDstPool : BlockPoolState := mkWrapPool 0 1 4 20 100 0

def topDirtyIdlePool : BlockPoolState := mkWrapPool 4 0 0 0 100 0

def freeTbPool : BlockPoolState := mkWrapPool 0 0 0 0 100 2

def rolloverPool : BlockPoolState := mkWrapPool 0 0 0 0 127 0

def shrinkPool : BlockPoolState := mkWrapPool 0 0 0 0 128 0

theorem wrapPool_balanced : wrapPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) (fun h => absurd h (by decide))

theorem topSwapPool_balanced : topSwapPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => by decide) (fun h => absurd h (by decide))

theorem topSwapDstPool_balanced : topSwapDstPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => by decide) (fun h => absurd h (by decide))

theorem topDirtyIdlePool_balanced : topDirtyIdlePool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) (fun h => absurd h (by decide))

theorem freeTbPool_balanced : freeTbPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) (fun h => absurd h (by decide))

theorem rolloverPool_balanced : rolloverPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) (fun h => absurd h (by decide))

theorem shrinkPool_balanced : shrinkPool.Balanced :=
  mkWrapPool_balanced (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) (fun _ => rfl)

theorem boundary_and_topDebt_concrete :
    emptyPool.bFull = 0 ∧
    emptyPool.rem = 0 ∧
    emptyPool.bktCount 0 = 0 ∧
    emptyPool.topDebt = 0 ∧
    wrapPool.bFull = 6 ∧
    wrapPool.rem = 36 ∧
    wrapPool.bktCount 0 = 320 ∧
    wrapPool.bktCount 1 = 100 ∧
    wrapPool.toPhys 0 5 = 5 ∧
    wrapPool.toPhys 0 200 = 200 ∧
    wrapPool.toPhys 1 50 = 370 ∧
    wrapPool.ownerOf 200 = (0, 200) ∧
    wrapPool.ownerOf 370 = (1, 50) ∧
    wrapPool.topDebt = 0 ∧
    topSwapPool.topDebt = 44 ∧
    topSwapPool.blkWork 4 = 64 ∧
    topSwapPool.effBlk 4 19 = 0 ∧
    topSwapPool.effBlk 0 19 = 4 ∧
    topSwapPool.effBlk 4 20 = 4 ∧
    topSwapPool.effBlk 0 20 = 0 ∧
    topSwapPool.toPhys 0 19 = 19 ∧
    topSwapPool.toPhys 0 20 = 276 ∧
    topSwapDstPool.topDebt = 108 ∧
    topDirtyIdlePool.topDebt = 64 ∧
    ({ topSwapPool with topSwapSrc := 0, topSwapDst := 1 }).topDebt = 108 ∧
    ({ wrapPool with
        topSwapAct := 1, topSwapSrc := 0, topSwapDst := 1, topSwapCur := 20 }).topDebt = 0 ∧
    freeTbPool.freeTbTop = 2 ∧
    freeTbPool.tbHighWater = 8 ∧
    (freeTbPool.allocTbFor 9).freeTbTop = 1 ∧
    (freeTbPool.allocTbFor 9).tbHighWater = 8 ∧
    (freeTbPool.allocTbFor 9).blkMeta2 9 = 7 ∧
    (freeTbPool.allocTbFor 9).tbPhysBlk 7 = 9 ∧
    rolloverPool.bFull = 6 ∧
    rolloverPool.rem = 63 ∧
    shrinkPool.bFull = 7 ∧
    shrinkPool.rem = 0 ∧
    shrinkPool.topDebt = 0 := by
  decide

def actMidPool : BlockPoolState where
  M := 2
  K := 64
  maxSlabs := 6
  nSide := 608
  q := fun _ => 0
  r := fun b => if b = 0 then 320 else if b = 1 then 288 else 0
  head := fun _ => 0
  actCode := fun b => if b = 0 then 21 else if b = 1 then 96 else 0
  actBlk := fun b => if b = 0 then 0 else if b = 1 then 1 else 0
  slabOf := fun _ _ => 0
  tailRing := fun b rk =>
    if b = 0 then if rk < 64 then rk else 64 + rk
    else if b = 1 then if rk < 64 then 64 + rk else 320 + rk
    else 0
  blkTag := fun P => if P < 2 then 2 else 0
  blkMeta1 := fun P => if P < 2 then P else P - 2
  blkMeta2 := fun P => P
  unresLen := 7
  unresStack := fun i => i + 2
  tbHighWater := 10
  freeTbTop := 0
  freeTbStack := fun _ => 0
  tbPhysBlk := fun tb => tb
  tailOwnerBkt := fun t =>
    if t < 64 then 0 else if t < 128 then 1 else if t < 384 then 0 else 1
  tailOwnerRing := fun t =>
    if t < 64 then t else if t < 128 then t - 64 else if t < 384 then t - 64 else t - 320
  topSwapAct := 0
  topSwapSrc := 0
  topSwapDst := 0
  topSwapCur := 0

theorem actMidPool_concrete :
    actMidPool.bFull = 9 ∧
    actMidPool.rem = 32 ∧
    actMidPool.actCur 0 = 20 ∧
    actMidPool.actCur 1 = 32 ∧
    actMidPool.blkWork 0 = 108 ∧
    actMidPool.blkWork 1 = 32 ∧
    actMidPool.topDebt = 0 ∧
    actMidPool.toPhys 0 10 = 10 ∧
    actMidPool.toPhys 0 25 = 25 ∧
    actMidPool.toPhys 0 100 = 164 ∧
    actMidPool.toPhys 1 10 = 74 ∧
    actMidPool.toPhys 1 40 = 104 ∧
    actMidPool.toPhys 1 100 = 420 ∧
    actMidPool.ownerOf 164 = (0, 100) ∧
    actMidPool.ownerOf 420 = (1, 100) := by
  decide

private theorem actMidPool_tail_fwd : actMidPool.TailFwdInv := by
  intro b hb k hge hlt
  have hb2 : b = 0 ∨ b = 1 := by dsimp only [actMidPool] at hb; omega
  rcases hb2 with rfl | rfl
  · have hge' : 20 ≤ k := hge
    simp only [actMidPool, BlockPoolState.bFull, BlockPoolState.rem, ↓reduceIte] at hlt ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, show k / 64 = 0 by omega]
      refine ⟨by omega, by decide, trivial, Or.inr ⟨by decide, by decide, ?_⟩, trivial, trivial⟩
      change 20 ≤ k % 64; omega
    · simp only [h64, ↓reduceIte, show ¬(64 + k < 64) by omega,
        show ¬(64 + k < 128) by omega, show 64 + k < 384 by omega]
      exact ⟨by omega, by omega, trivial,
        Or.inl ⟨ite_eq_right (by omega), Or.inl (by omega)⟩, trivial, by omega⟩
  · have hge' : 32 ≤ k := hge
    simp only [actMidPool, BlockPoolState.bFull, BlockPoolState.rem,
      show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte] at hlt ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, show ¬(64 + k < 64) by omega,
        show 64 + k < 128 by omega, show (64 + k) / 64 = 1 by omega]
      refine ⟨by omega, by decide, trivial, Or.inr ⟨by decide, by decide, ?_⟩, trivial, by omega⟩
      change 32 ≤ (64 + k) % 64; omega
    · simp only [h64, ↓reduceIte, show ¬(320 + k < 64) by omega,
        show ¬(320 + k < 128) by omega, show ¬(320 + k < 384) by omega]
      exact ⟨by omega, by omega, trivial,
        Or.inl ⟨ite_eq_right (by omega), by omega⟩, trivial, by omega⟩

private theorem actMidPool_tail_bwd : actMidPool.TailBwdInv := by
  have hco : ∀ {x : ℕ}, x < 6 * 64 → circOffset (6 * 64) 0 x = x := fun {x} hx => by
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hx] using
      circOffset_add_mod (M := 6 * 64) (base := 0) hx
  intro P hP off hoff hdom hor
  dsimp only [actMidPool, BlockPoolState.bFull, BlockPoolState.rem] at hP hoff hdom ⊢
  match P with
  | 0 =>
    have hoff20 : 20 ≤ off := hor.elim (fun h0 => absurd h0 (by decide)) And.right
    simp only [Nat.zero_mul, Nat.zero_add, hoff, ↓reduceIte]
    rw [hco (by omega)]
    exact ⟨by decide, by omega, hoff20, by omega, trivial⟩
  | 1 =>
    have hoff32 : 32 ≤ off := hor.elim (fun h0 => absurd h0 (by decide)) And.right
    simp only [Nat.one_mul, show ¬(64 + off < 64) by omega, show 64 + off < 128 by omega,
      show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
    rw [show 64 + off - 64 = off by omega, hco (by omega)]
    exact ⟨by decide, by omega, hoff32, by omega, by rw [ite_eq_left hoff]⟩
  | P' + 2 =>
    by_cases hlt6 : P' + 2 < 6
    · simp only [show ¬((P' + 2) * 64 + off < 64) by omega,
        show ¬((P' + 2) * 64 + off < 128) by omega,
        show (P' + 2) * 64 + off < 384 by omega, ↓reduceIte]
      rw [hco (by omega)]
      exact ⟨by decide, by omega, by change 20 ≤ _; omega, by omega,
        by rw [ite_eq_right (by omega)]; omega⟩
    · simp only [show ¬((P' + 2) * 64 + off < 64) by omega,
        show ¬((P' + 2) * 64 + off < 128) by omega,
        show ¬((P' + 2) * 64 + off < 384) by omega,
        show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
      rw [hco (by omega)]
      exact ⟨by decide, by omega, by change 32 ≤ _; omega, by omega,
        by rw [ite_eq_right (by omega)]; omega⟩

theorem actMidPool_balanced : actMidPool.Balanced where
  core :=
    { M_pos := by decide, K_ge := by decide
      bkt_bounds := fun b hb => by
        have : b = 0 ∨ b = 1 := by dsimp only [actMidPool] at hb; omega
        rcases this with rfl | rfl <;> decide
      blkTag_lt := fun P _ => by dsimp only [actMidPool]; split_ifs <;> omega
      blkTag_top := rfl
      unres_fwd := fun i hi => by
        dsimp only [actMidPool, BlockPoolState.bFull] at hi ⊢
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨by omega, rfl, by omega⟩
      unres_bwd := fun P hP h0 => by
        dsimp only [actMidPool, BlockPoolState.bFull] at hP h0 ⊢; split_ifs at h0 ⊢; omega
      slab_fwd := fun _ _ _ hvp => by dsimp only [actMidPool] at hvp; omega
      slab_bwd := fun P _ h1 => by dsimp only [actMidPool] at h1; split_ifs at h1; omega
      act_fwd := fun b hb _ => by
        have : b = 0 ∨ b = 1 := by dsimp only [actMidPool] at hb; omega
        rcases this with rfl | rfl <;> decide
      act_bwd := fun P _ h2 => by
        dsimp only [actMidPool] at h2
        have hlt2 : P < 2 := by split_ifs at h2; omega
        have : P = 0 ∨ P = 1 := by omega
        rcases this with rfl | rfl <;> decide
      tbAlloc :=
        { tb_fwd := fun P hP _ => by
            dsimp only [actMidPool, BlockPoolState.bFull] at hP ⊢; exact ⟨by omega, rfl⟩
          freeTb_valid := fun _ hi => by dsimp only [actMidPool] at hi; omega
          freeTb_inj := fun _ hi => by dsimp only [actMidPool] at hi; omega
          tbHighWater_supply := by decide
          tbHighWater_le_max := by decide }
      topSwap_act_le := by decide
      topSwap_valid := fun h => by simp [actMidPool] at h
      tail_fwd := actMidPool_tail_fwd
      tail_bwd := actMidPool_tail_bwd }
  bktCount_le := fun b hb => by
    have : b = 0 ∨ b = 1 := by dsimp only [actMidPool] at hb; omega
    rcases this with rfl | rfl <;> decide
  hyst := fun b hb => by
    have : b = 0 ∨ b = 1 := by dsimp only [actMidPool] at hb; omega
    rcases this with rfl | rfl <;>
      (unfold BlockPoolState.BktHyst BlockPoolState.actCur actMidPool; decide)
  low_blk := fun P htag => by
    dsimp only [actMidPool, BlockPoolState.bFull] at htag ⊢; split_ifs at htag <;> omega
  low_swap := fun h => by simp [actMidPool] at h
  debt_le := by decide

theorem stepAppend_rollover_and_stepPopBack_shrink_smoke :
    let r_up := rolloverPool.stepAppend 1
    let r_dn := shrinkPool.stepPopBack 1
    r_up.1.Balanced ∧ r_up.1.bFull = 7 ∧ r_up.1.rem = 0 ∧ r_up.1.maxSlabs = 6 ∧
    r_dn.1.Balanced ∧ r_dn.1.bFull = 6 ∧ r_dn.1.rem = 63 ∧ r_dn.1.maxSlabs = 6 := by
  obtain ⟨hbal_u, _, hK_u, hms_u, hn_u, _, _, _, _, _⟩ :=
    BlockPoolState.Balanced.stepAppend_spec.{0} rolloverPool_balanced (b := 1)
      (by decide) (by decide)
  obtain ⟨hbal_d, _, hK_d, hms_d, _, hn_d, _, _, _, _, _⟩ :=
    BlockPoolState.Balanced.stepPopBack_spec.{0} shrinkPool_balanced (b := 1)
      (by decide) (by decide)
  refine ⟨hbal_u, ?_, ?_, hms_u, hbal_d, ?_, ?_, hms_d⟩
  · unfold BlockPoolState.bFull; rw [hn_u, hK_u]; decide
  · unfold BlockPoolState.rem; rw [hn_u, hK_u]; decide
  · unfold BlockPoolState.bFull; rw [hn_d, hK_d]; decide
  · unfold BlockPoolState.rem; rw [hn_d, hK_d]; decide

theorem stepAppend_stepPopBack_chain_smoke (arr : ℕ → ℕ) :
    let r₁ := wrapPool.stepAppend 0
    let r₂ := r₁.1.stepPopBack 1
    let r₃ := r₂.1.stepAppend 0
    r₃.1.Balanced ∧ r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 33 ∧ r₃.2.length ≤ 16 ∧
    r₃.1.nSide = 421 ∧ r₃.1.maxSlabs = 6 ∧
    applySwaps r₂.2 (applySwaps r₁.2 arr) (r₂.1.toPhys 0 320) = arr 420 ∧
    applySwaps r₂.2 (applySwaps r₁.2 arr) 420 = arr (wrapPool.toPhys 1 99) ∧
    applySwaps r₃.2 (applySwaps r₂.2 (applySwaps r₁.2 arr)) (r₃.1.toPhys 0 321) =
      arr (wrapPool.toPhys 1 99) := by
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁, hbc₁_0, hbc₁_ne, hlen₁, _, harr₁⟩ :=
    wrapPool_balanced.stepAppend_spec (b := 0) (by decide) (by decide)
  have hb₁ : 1 < (wrapPool.stepAppend 0).1.M := by rw [hM₁]; decide
  have hcnt₁ : 0 < (wrapPool.stepAppend 0).1.bktCount 1 := by
    rw [hbc₁_ne 1 (by decide)]; decide
  obtain ⟨hbal₂, hM₂, hK₂, hms₂, _, hn₂, _, hbc₂_ne, hlen₂, _, harr₂⟩ :=
    hbal₁.stepPopBack_spec hb₁ hcnt₁
  have h320 : 320 < ((wrapPool.stepAppend 0).1.stepPopBack 1).1.bktCount 0 := by
    rw [hbc₂_ne 0 (by decide), hbc₁_0]; decide
  have hcap₂ : ((wrapPool.stepAppend 0).1.stepPopBack 1).1.bktCount 0 <
      ((wrapPool.stepAppend 0).1.stepPopBack 1).1.maxSlabs *
      ((wrapPool.stepAppend 0).1.stepPopBack 1).1.K := by
    rw [hbc₂_ne 0 (by decide), hbc₁_0, hms₂, hms₁, hK₂, hK₁]; decide
  obtain ⟨hbal₃, _, _, hms₃, hn₃, _, _, hlen₃, _, harr₃⟩ :=
    hbal₂.stepAppend_spec (b := 0) (by rw [hM₂, hM₁]; decide) hcap₂
  obtain ⟨hnew₁, hold₁⟩ := harr₁ arr
  obtain ⟨hpop₂, hrem₂⟩ := harr₂ (applySwaps (wrapPool.stepAppend 0).2 arr)
  obtain ⟨hnew₃, _⟩ := harr₃ (applySwaps ((wrapPool.stepAppend 0).1.stepPopBack 1).2
    (applySwaps (wrapPool.stepAppend 0).2 arr))
  have h420 : (wrapPool.stepAppend 0).1.nSide - 1 = 420 := by rw [hn₁]; decide
  have h99 : (wrapPool.stepAppend 0).1.bktCount 1 - 1 = 99 := by
    rw [hbc₁_ne 1 (by decide)]; decide
  have hpop_eq : applySwaps ((wrapPool.stepAppend 0).1.stepPopBack 1).2
      (applySwaps (wrapPool.stepAppend 0).2 arr) 420 = arr (wrapPool.toPhys 1 99) := by
    rw [← h420, hpop₂, h99]; exact hold₁ 1 (by decide) 99 (by decide)
  refine ⟨hbal₃, hlen₁, hlen₂, hlen₃, by rw [hn₃, hn₂, hn₁]; decide,
    by rw [hms₃, hms₂, hms₁]; decide,
    (hrem₂ 0 (by rw [hM₁]; decide) 320 h320).trans hnew₁, hpop_eq, ?_⟩
  have hbc2_eq : ((wrapPool.stepAppend 0).1.stepPopBack 1).1.bktCount 0 = 321 := by
    rw [hbc₂_ne 0 (by decide), hbc₁_0]; decide
  have hn2_eq : ((wrapPool.stepAppend 0).1.stepPopBack 1).1.nSide = 420 := by
    rw [hn₂, hn₁]; decide
  rw [← hbc2_eq, hnew₃, hn2_eq]; exact hpop_eq

theorem staged_append_binary_doubling_smoke (arr : ℕ → ℕ) :
    let bp0 := wrapPool.rawPostAppend 0
    let r1 := BlockPoolState.runBktTicks 0 8 bp0
    let r2 := BlockPoolState.runBktTicks 0 8 r1.1
    (r2.1, r1.2 ++ r2.2) = wrapPool.stepAppend 0 ∧
    bp0.StepInv 0 16 ∧
    bp0.toPhys 0 320 = 420 ∧
    r2.1.StepInv 0 0 ∧
    (r1.2 ++ r2.2).length ≤ 16 ∧
    applySwaps (r1.2 ++ r2.2) arr (r2.1.toPhys 0 320) = arr 420 := by
  obtain ⟨hsi0, hM0, _, _, hn0, hbc0, _, _, hnew0, _⟩ :=
    wrapPool_balanced.rawPostAppend_spec (b := 0) (by decide) (by decide)
  have hsplit : wrapPool.stepAppend 0 =
      let r1 := BlockPoolState.runBktTicks 0 8 (wrapPool.rawPostAppend 0)
      let r2 := BlockPoolState.runBktTicks 0 8 r1.1
      (r2.1, r1.2 ++ r2.2) := by
    rw [BlockPoolState.stepAppend_eq, show (16 : ℕ) = 8 + 8 by decide,
      BlockPoolState.runBktTicks_add]
  have h16 := BlockPoolState.StepInv.runBktTicks_spec 16 (hM0.symm ▸ (by decide : 0 < wrapPool.M))
    hsi0
  rw [← BlockPoolState.stepAppend_eq, hsplit] at h16
  obtain ⟨hsi_fin, _, _, _, _, _, _, hlen, _, harr⟩ := h16
  refine ⟨hsplit.symm, hsi0, hnew0, hsi_fin, hlen, ?_⟩
  exact (harr arr 0 320 (hM0.symm ▸ by decide) (by rw [hbc0]; decide)).trans (congrArg arr hnew0)

theorem staged_popBack_binary_doubling_smoke (arr : ℕ → ℕ) :
    let p0 := topDirtyIdlePool.prepPopBktBack 1
    let bp_c := p0.1.commitPopBktBack 1
    let rb := BlockPoolState.runBktTicks 1 16 bp_c
    let rc1 := BlockPoolState.runTopCleanTicks 8 rb.1
    let rc2 := BlockPoolState.runTopCleanTicks 8 rc1.1
    (rc2.1, p0.2.toList ++ rb.2 ++ (rc1.2 ++ rc2.2)) = topDirtyIdlePool.stepPopBack 1 ∧
    bp_c.StepInv 1 16 ∧
    rb.1.StepInv 1 0 ∧
    rc2.1.StepInv 1 0 ∧
    rc2.1.topDebt = rb.1.topDebt - 16 ∧
    (rc1.2 ++ rc2.2).length ≤ 16 ∧
    applySwaps (rc1.2 ++ rc2.2) arr (rc2.1.toPhys 0 0) = arr (rb.1.toPhys 0 0) := by
  dsimp only
  rcases hp0 : topDirtyIdlePool.prepPopBktBack 1 with ⟨bp1, osw0⟩
  dsimp only
  have hprep :=
    BlockPoolState.Balanced.prepPopBktBack_spec.{0} topDirtyIdlePool_balanced (b := 1)
      (by decide) (by decide)
  rw [hp0] at hprep
  obtain ⟨hbal1, hM1, _, _, hn1, hbc1, _, htp_end, _, _⟩ := hprep
  obtain ⟨hsi_c, hM_c, _, _, _, _, hbc_ne_c, _, _⟩ :=
    hbal1.commitPopBktBack_spec (b := 1) (by rw [hM1]; decide) (by rw [hbc1 1]; decide)
      (by rw [hbc1 1, hn1]; exact htp_end)
  rcases hrb_eq : BlockPoolState.runBktTicks 1 16 (bp1.commitPopBktBack 1) with ⟨bp2, sws1⟩
  dsimp only
  have hrb := BlockPoolState.StepInv.runBktTicks_spec.{0} 16 (by rw [hM_c, hM1]; decide) hsi_c
  rw [hrb_eq] at hrb
  obtain ⟨hsi2, hM2, _, _, _, hbc2, _, _, _, _⟩ := hrb
  have hsplit_c : BlockPoolState.runTopCleanTicks 16 bp2 =
      let rc1 := BlockPoolState.runTopCleanTicks 8 bp2
      let rc2 := BlockPoolState.runTopCleanTicks 8 rc1.1
      (rc2.1, rc1.2 ++ rc2.2) := by
    rw [show (16 : ℕ) = 8 + 8 by decide, BlockPoolState.runTopCleanTicks_add]
  have hrc := BlockPoolState.StepInv.runTopCleanTicks_spec 16 hsi2
  rw [hsplit_c] at hrc
  obtain ⟨hsi_fin, _, _, _, _, _, hdebt_fin, hlen_c, _, harr_c⟩ := hrc
  have hstep : topDirtyIdlePool.stepPopBack 1 =
      let rc1 := BlockPoolState.runTopCleanTicks 8 bp2
      let rc2 := BlockPoolState.runTopCleanTicks 8 rc1.1
      (rc2.1, osw0.toList ++ sws1 ++ (rc1.2 ++ rc2.2)) := by
    rw [BlockPoolState.stepPopBack_eq, hp0]; dsimp only; rw [hrb_eq]; dsimp only; rw [hsplit_c]
  refine ⟨hstep.symm, hsi_c, hsi2, hsi_fin, hdebt_fin, hlen_c,
    harr_c arr 0 0 (by rw [hM2, hM_c, hM1]; decide)
      (by rw [hbc2 0, hbc_ne_c 0 (by decide), hbc1 0]; decide)⟩

end CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool
