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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps

/-!
# Large Block Pool Allocator Tests

Concrete `decide` boundary and bijection checks (including `freeTbTop > 0` recycled tail-block ID
allocation and `effBlk` swap-cursor boundaries), non-vacuity `CoreValid` witnesses across empty,
wrapped-tail, recycled-ID, block-rollover (`rem = K - 1`), block-shrink (`0 < nSide ∧ rem = 0`),
active promotion/demotion, and active top-swap regimes, and plain-import (no `import all`)
refinement and single-tick specification checks for
`CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolState` and
`CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps`.
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

def emptyPool : BlockPoolState := BlockPoolState.empty 2 64 4

theorem emptyPool_coreValid : emptyPool.CoreValid :=
  BlockPoolState.empty_coreValid (by decide) (by decide)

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

private theorem mkWrapPool_coreValid {slabP topAct topDst topCur r1 ft : ℕ} (hs : slabP < 5)
    (hr1_lo : 100 ≤ r1) (hr1_hi : r1 ≤ 128) (hft : ft ≤ 2) (ha_le : topAct ≤ 1)
    (hswap : topAct = 1 → topCur < 64 ∧ topDst < 5 ∧ topDst ≠ slabP) :
    (mkWrapPool slabP topAct topDst topCur r1 ft).CoreValid := by
  have hBf_eq : (320 + r1) / 64 = if r1 = 128 then 7 else 6 := by split_ifs <;> omega
  obtain ⟨htf, htb⟩ := mkWrapPool_tail (topAct := topAct) (topDst := topDst) (topCur := topCur)
    (ft := ft) hs hr1_lo hr1_hi
  exact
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

def wrapPool : BlockPoolState := mkWrapPool 0 0 0 0 100 0

def topSwapPool : BlockPoolState := mkWrapPool 4 1 0 20 100 0

def topSwapDstPool : BlockPoolState := mkWrapPool 0 1 4 20 100 0

def topDirtyIdlePool : BlockPoolState := mkWrapPool 4 0 0 0 100 0

def freeTbPool : BlockPoolState := mkWrapPool 0 0 0 0 100 2

def rolloverPool : BlockPoolState := mkWrapPool 0 0 0 0 127 0

def shrinkPool : BlockPoolState := mkWrapPool 0 0 0 0 128 0

theorem wrapPool_coreValid : wrapPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h)

theorem topSwapPool_coreValid : topSwapPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => by decide)

theorem topSwapDstPool_coreValid : topSwapDstPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => by decide)

theorem topDirtyIdlePool_coreValid : topDirtyIdlePool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h)

theorem freeTbPool_coreValid : freeTbPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h)

theorem rolloverPool_coreValid : rolloverPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h)

theorem shrinkPool_coreValid : shrinkPool.CoreValid :=
  mkWrapPool_coreValid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h)

theorem boundary_and_bijection_concrete :
    emptyPool.bFull = 0 ∧
    emptyPool.rem = 0 ∧
    emptyPool.bktCount 0 = 0 ∧
    wrapPool.bFull = 6 ∧
    wrapPool.rem = 36 ∧
    wrapPool.bktCount 0 = 320 ∧
    wrapPool.bktCount 1 = 100 ∧
    wrapPool.toPhys 0 5 = 5 ∧
    wrapPool.toPhys 0 200 = 200 ∧
    wrapPool.toPhys 1 50 = 370 ∧
    wrapPool.ownerOf 200 = (0, 200) ∧
    wrapPool.ownerOf 370 = (1, 50) ∧
    wrapPool.findPromoteIdx = 0 ∧
    topSwapPool.findPromoteIdx = 1 ∧
    emptyPool.findPromoteIdx = 4 ∧
    topDirtyIdlePool.findTopSwapIdx = 0 ∧
    ({ topDirtyIdlePool with unresStack := fun i => if i = 0 then 5 else 0 }).findTopSwapIdx = 1 ∧
    emptyPool.findTopSwapIdx = 2 ∧
    topSwapPool.effBlk 4 19 = 0 ∧
    topSwapPool.effBlk 0 19 = 4 ∧
    topSwapPool.effBlk 4 20 = 4 ∧
    topSwapPool.effBlk 0 20 = 0 ∧
    topSwapPool.toPhys 0 19 = 19 ∧
    topSwapPool.toPhys 0 20 = 276 ∧
    freeTbPool.freeTbTop = 2 ∧
    freeTbPool.tbHighWater = 8 ∧
    (freeTbPool.allocTbFor 9).freeTbTop = 1 ∧
    (freeTbPool.allocTbFor 9).tbHighWater = 8 ∧
    (freeTbPool.allocTbFor 9).blkMeta2 9 = 7 ∧
    (freeTbPool.allocTbFor 9).tbPhysBlk 7 = 9 ∧
    rolloverPool.bFull = 6 ∧
    rolloverPool.rem = 63 ∧
    shrinkPool.bFull = 7 ∧
    shrinkPool.rem = 0 := by
  rw [wrapPool.findPromoteIdx_eq_of_first (i := 0) (by decide) (by decide) (fun _ h => by omega),
    topSwapPool.findPromoteIdx_eq_of_first (i := 1) (by decide) (by decide)
      (fun | 0, _ => by decide | _ + 1, hj => by omega),
    emptyPool.findPromoteIdx_eq_fallback
      (fun j hj => by dsimp only [emptyPool, BlockPoolState.empty]; omega),
    topDirtyIdlePool.findTopSwapIdx_eq_of_first (i := 0) (by decide) (by decide)
      (fun _ h => by omega),
    BlockPoolState.findTopSwapIdx_eq_of_first
      { topDirtyIdlePool with unresStack := fun i => if i = 0 then 5 else 0 }
      (i := 1) (by decide) (by decide)
      (fun | 0, _ => by decide | _ + 1, hj => by omega),
    emptyPool.findTopSwapIdx_eq_fallback
      (fun j hj => by dsimp only [emptyPool, BlockPoolState.empty]; omega)]
  decide

def mkActPool (code0 : ℕ) : BlockPoolState where
  M := 2
  K := 64
  maxSlabs := 6
  nSide := 608
  q := fun _ => 0
  r := fun b => if b = 0 then 320 else if b = 1 then 288 else 0
  head := fun _ => 0
  actCode := fun b => if b = 0 then code0 else if b = 1 then 96 else 0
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

def actMidPool : BlockPoolState := mkActPool 21

def actCommitPool : BlockPoolState := mkActPool 64

theorem actMidPool_concrete :
    actMidPool.bFull = 9 ∧
    actMidPool.rem = 32 ∧
    actMidPool.actCur 0 = 20 ∧
    actMidPool.actCur 1 = 32 ∧
    actMidPool.toPhys 0 10 = 10 ∧
    actMidPool.toPhys 0 25 = 25 ∧
    actMidPool.toPhys 0 100 = 164 ∧
    actMidPool.toPhys 1 10 = 74 ∧
    actMidPool.toPhys 1 40 = 104 ∧
    actMidPool.toPhys 1 100 = 420 ∧
    actMidPool.ownerOf 164 = (0, 100) ∧
    actMidPool.ownerOf 420 = (1, 100) := by
  decide

private theorem mkActPool_tail_fwd {code0 : ℕ} (hlo : 1 ≤ code0) (hhi : code0 ≤ 64) :
    (mkActPool code0).TailFwdInv := by
  have hcur0 : (mkActPool code0).actCur 0 = code0 - 1 := by
    rw [BlockPoolState.actCur_of_val (v := code0) rfl, ite_eq_right (by omega),
      ite_eq_left (by change code0 ≤ 64; omega)]
  intro b hb k hge hlt
  have hb2 : b = 0 ∨ b = 1 := by dsimp only [mkActPool] at hb; omega
  rcases hb2 with rfl | rfl
  · rw [hcur0] at hge
    simp only [mkActPool, BlockPoolState.bFull, BlockPoolState.rem, ↓reduceIte] at hlt ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, show k / 64 = 0 by omega]
      refine ⟨by omega, by decide, trivial, Or.inr ⟨by decide, by decide, ?_⟩, trivial, trivial⟩
      change (mkActPool code0).actCur 0 ≤ k % 64
      rw [hcur0]
      omega
    · simp only [h64, ↓reduceIte, show ¬(64 + k < 64) by omega,
        show ¬(64 + k < 128) by omega, show 64 + k < 384 by omega]
      exact ⟨by omega, by omega, trivial,
        Or.inl ⟨ite_eq_right (by omega), Or.inl (by omega)⟩, trivial, by omega⟩
  · have hge' : 32 ≤ k := hge
    simp only [mkActPool, BlockPoolState.bFull, BlockPoolState.rem,
      show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte] at hlt ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, show ¬(64 + k < 64) by omega,
        show 64 + k < 128 by omega, show (64 + k) / 64 = 1 by omega]
      refine ⟨by omega, by decide, trivial, Or.inr ⟨by decide, by decide, ?_⟩, trivial, by omega⟩
      change 32 ≤ (64 + k) % 64
      omega
    · simp only [h64, ↓reduceIte, show ¬(320 + k < 64) by omega,
        show ¬(320 + k < 128) by omega, show ¬(320 + k < 384) by omega]
      exact ⟨by omega, by omega, trivial,
        Or.inl ⟨ite_eq_right (by omega), by omega⟩, trivial, by omega⟩

private theorem mkActPool_tail_bwd {code0 : ℕ} (hlo : 1 ≤ code0) (hhi : code0 ≤ 64) :
    (mkActPool code0).TailBwdInv := by
  have hcur0 : (mkActPool code0).actCur 0 = code0 - 1 := by
    rw [BlockPoolState.actCur_of_val (v := code0) rfl, ite_eq_right (by omega),
      ite_eq_left (by change code0 ≤ 64; omega)]
  have hco : ∀ {x : ℕ}, x < 6 * 64 → circOffset (6 * 64) 0 x = x := fun {x} hx => by
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hx] using
      circOffset_add_mod (M := 6 * 64) (base := 0) hx
  intro P hP off hoff hdom hor
  dsimp only [mkActPool, BlockPoolState.bFull, BlockPoolState.rem] at hP hoff hdom ⊢
  match P with
  | 0 =>
    have hoff_ge : code0 - 1 ≤ off := by
      have h := hor.elim (fun h0 => absurd h0 (by dsimp only [mkActPool]; decide)) And.right
      change (mkActPool code0).actCur 0 ≤ off at h
      rwa [hcur0] at h
    simp only [Nat.zero_mul, Nat.zero_add, hoff, ↓reduceIte]
    rw [hco (by omega)]
    exact ⟨by decide, by omega,
      by change (mkActPool code0).actCur 0 ≤ off; rw [hcur0]; exact hoff_ge,
      by omega, trivial⟩
  | 1 =>
    have hoff32 : 32 ≤ off :=
      hor.elim (fun h0 => absurd h0 (by dsimp only [mkActPool]; decide)) And.right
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
      exact ⟨by decide, by omega,
        by change (mkActPool code0).actCur 0 ≤ _; rw [hcur0]; omega, by omega,
        by rw [ite_eq_right (by omega)]; omega⟩
    · simp only [show ¬((P' + 2) * 64 + off < 64) by omega,
        show ¬((P' + 2) * 64 + off < 128) by omega,
        show ¬((P' + 2) * 64 + off < 384) by omega,
        show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
      rw [hco (by omega)]
      exact ⟨by decide, by omega, by change 32 ≤ _; omega, by omega,
        by rw [ite_eq_right (by omega)]; omega⟩

private theorem mkActPool_coreValid {code0 : ℕ} (hlo : 1 ≤ code0) (hhi : code0 ≤ 64) :
    (mkActPool code0).CoreValid where
  M_pos := by dsimp only [mkActPool]; decide
  K_ge := by dsimp only [mkActPool]; decide
  bkt_bounds := fun b hb => by
    have : b = 0 ∨ b = 1 := by dsimp only [mkActPool] at hb; omega
    rcases this with rfl | rfl
    · simp only [mkActPool, BlockPoolState.actCur, ↓reduceIte]
      split_ifs <;> omega
    · simp only [mkActPool, BlockPoolState.actCur, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
      decide
  blkTag_lt := fun P _ => by dsimp only [mkActPool]; split_ifs <;> omega
  blkTag_top := by dsimp only [mkActPool, BlockPoolState.bFull]; decide
  unres_fwd := fun i hi => by
    dsimp only [mkActPool, BlockPoolState.bFull] at hi ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨by omega, rfl, by omega⟩
  unres_bwd := fun P hP h0 => by
    dsimp only [mkActPool, BlockPoolState.bFull] at hP h0 ⊢
    split_ifs at h0 ⊢
    omega
  slab_fwd := fun _ _ _ hvp => by dsimp only [mkActPool] at hvp; omega
  slab_bwd := fun P _ h1 => by dsimp only [mkActPool] at h1; split_ifs at h1; omega
  act_fwd := fun b hb _ => by
    have : b = 0 ∨ b = 1 := by dsimp only [mkActPool] at hb; omega
    rcases this with rfl | rfl <;> (dsimp only [mkActPool, BlockPoolState.bFull]; decide)
  act_bwd := fun P _ h2 => by
    dsimp only [mkActPool] at h2
    have hlt2 : P < 2 := by split_ifs at h2; omega
    have : P = 0 ∨ P = 1 := by omega
    rcases this with rfl | rfl
    · refine ⟨by dsimp only [mkActPool]; decide, by change code0 ≠ 0; omega, rfl⟩
    · simp only [mkActPool, show (1 : ℕ) < 2 by decide, show (1 : ℕ) = 0 ↔ False by decide,
        ↓reduceIte]
      decide
  tbAlloc :=
    { tb_fwd := fun P hP _ => by
        dsimp only [mkActPool, BlockPoolState.bFull] at hP ⊢
        exact ⟨by omega, rfl⟩
      freeTb_valid := fun _ hi => by dsimp only [mkActPool] at hi; omega
      freeTb_inj := fun _ hi => by dsimp only [mkActPool] at hi; omega
      tbHighWater_supply := by
        rw [Finset.filter_eq_self.mpr (fun P _ => by dsimp only [mkActPool]; split_ifs <;> simp),
          Finset.card_range]
        dsimp only [mkActPool, BlockPoolState.bFull]
        decide
      tbHighWater_le_max := by dsimp only [mkActPool]; decide }
  topSwap_act_le := by dsimp only [mkActPool]; decide
  topSwap_valid := fun h => by simp [mkActPool] at h
  tail_fwd := mkActPool_tail_fwd hlo hhi
  tail_bwd := mkActPool_tail_bwd hlo hhi

theorem actMidPool_coreValid : actMidPool.CoreValid :=
  mkActPool_coreValid (by decide) (by decide)

theorem actCommitPool_coreValid : actCommitPool.CoreValid :=
  mkActPool_coreValid (by decide) (by decide)

private def clientScan (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, 1 => i
  | i, n + 2 => if p i then i else clientScan p (i + 1) (n + 1)

private theorem clientScan_eq {p : ℕ → Prop} [DecidablePred p] {k idx : ℕ}
    (hfirst : ∀ i < k, p i → (∀ j < i, ¬p j) → idx = i)
    (hfallback : (∀ j < k, ¬p j) → idx = k - 1) :
    ∀ (i n : ℕ), i + n = k → 0 < n → (∀ j < i, ¬p j) →
      clientScan (fun j => decide (p j)) i n = idx
  | _, 0, _, hn, _ => absurd hn (by omega)
  | i, 1, hik, _, hlt => by
    dsimp only [clientScan]
    by_cases hi : p i
    · exact (hfirst i (by omega) hi hlt).symm
    · rw [show i = k - 1 by omega]
      exact (hfallback fun j hj =>
        if hji : j < i then hlt j hji else (show j = i by omega) ▸ hi).symm
  | i, n + 2, hik, _, hlt => by
    dsimp only [clientScan]
    by_cases hi : p i
    · simp only [decide_eq_true hi, ↓reduceIte]
      exact (hfirst i (by omega) hi hlt).symm
    · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
      exact clientScan_eq hfirst hfallback (i + 1) (n + 1) (by omega) (by omega)
        fun j hj => if hji : j < i then hlt j hji else (show j = i by omega) ▸ hi

def clientPromoteOk (bp : BlockPoolState) (i : ℕ) : Bool :=
  decide (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
    (bp.topSwapAct = 0 ∨
      (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc)))

def clientFindPromoteIdx (bp : BlockPoolState) : ℕ :=
  if clientPromoteOk bp 0 then 0
  else if clientPromoteOk bp 1 then 1
  else if clientPromoteOk bp 2 then 2
  else if clientPromoteOk bp 3 then 3
  else 4

theorem clientFindPromoteIdx_eq (bp : BlockPoolState) :
    clientFindPromoteIdx bp = bp.findPromoteIdx :=
  clientScan_eq (k := 5) (fun _ => bp.findPromoteIdx_eq_of_first) bp.findPromoteIdx_eq_fallback
    0 5 rfl (by decide) (fun _ h => by omega)

def clientTopSwapOk (bp : BlockPoolState) (i : ℕ) : Bool :=
  decide (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull)

def clientFindTopSwapIdx (bp : BlockPoolState) : ℕ :=
  if clientTopSwapOk bp 0 then 0
  else if clientTopSwapOk bp 1 then 1
  else 2

theorem clientFindTopSwapIdx_eq (bp : BlockPoolState) :
    clientFindTopSwapIdx bp = bp.findTopSwapIdx :=
  clientScan_eq (k := 3) (fun _ => bp.findTopSwapIdx_eq_of_first) bp.findTopSwapIdx_eq_fallback
    0 3 rfl (by decide) (fun _ h => by omega)

theorem client_maybeStartPromote_refinement {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0)
    (hr : 5 * bp.K ≤ bp.r b) (hq : bp.q b < bp.maxSlabs) (h5 : 5 ≤ bp.unresLen) :
    let bp' := bp.maybeStartBktJob b
    let P_act := bp.unresStack (clientFindPromoteIdx bp)
    bp'.CoreValid ∧ bp'.actCode b = 1 ∧ bp'.actCur b = 0 ∧ bp'.actBlk b = P_act ∧
    P_act + 3 ≤ bp.bFull ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  obtain ⟨hcv', _, _, htp'⟩ := hv.maybeStartBktJob_spec hb
  obtain ⟨_, _, hP_add3, _, _, _, _, _, hac'⟩ := hv.maybeStartPromote_frame hc0 h5
  have hbp : bp.maybeStartBktJob b = bp.maybeStartPromoteState b := by
    unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_right (not_not.mpr hc0), ite_eq_left ⟨hr, hq, h5⟩]
  have hac0 : bp.actCur b = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
  refine ⟨hcv', ?_, ?_, ?_, ?_, htp'⟩
  · rw [hbp]; exact Function.update_self ..
  · rw [hbp, hac' b, hac0]
  · rw [hbp, clientFindPromoteIdx_eq]; exact Function.update_self ..
  · rw [clientFindPromoteIdx_eq]; exact hP_add3

theorem client_promoteMid_step_refinement {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0) (hc_lt : bp.actCode b < bp.K)
    (hcur_r : bp.actCode b - 1 < bp.r b) :
    let cur := bp.actCode b - 1
    let t_cur := bp.tailRing b ((bp.head b + cur) % (6 * bp.K))
    let t_act := bp.blkMeta2 (bp.actBlk b) * bp.K + cur
    let (bp', osw) := bp.actStepOne b
    bp'.CoreValid ∧ bp'.actCode b = bp.actCode b + 1 ∧
    osw = (if t_cur = t_act then none
      else some ⟨bp.physOfTail t_cur, bp.physOfTail t_act⟩) ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hspec := hv.actStepOne_spec hb (fun h => absurd h (Nat.ne_of_lt hc_lt))
  set cur := bp.actCode b - 1
  set t_cur := bp.tailRing b ((bp.head b + cur) % (6 * bp.K))
  set t_act := bp.blkMeta2 (bp.actBlk b) * bp.K + cur
  have hstep : bp.actStepOne b =
      (BlockPoolState.promoteMidState (bp.swapTailCoords t_cur t_act).1 b,
        (bp.swapTailCoords t_cur t_act).2) := by
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right hc0, ite_eq_left hc_lt.le, ite_eq_right (not_le.mpr hcur_r)]
    dsimp only; rw [ite_eq_left (by omega)]
  have hosw : (bp.swapTailCoords t_cur t_act).2 =
      if t_cur = t_act then none else some ⟨bp.physOfTail t_cur, bp.physOfTail t_act⟩ :=
    bp.swapTailCoords_snd t_cur t_act
  rw [hstep] at hspec ⊢
  obtain ⟨hcv', _, _, hsw', harr'⟩ := hspec
  refine ⟨hcv', ?_, hosw, hsw', harr'⟩
  dsimp only [BlockPoolState.promoteMidState]
  rw [Function.update_self, (bp.swapTailCoords_unchanged t_cur t_act).actCode]

theorem client_demoteMid_step_refinement {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K + 1 < bp.actCode b) :
    let (bp', osw) := bp.actStepOne b
    bp'.CoreValid ∧ bp'.actCode b = bp.actCode b - 1 ∧ osw = none ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  have hspec := hv.actStepOne_spec hb (fun h => by omega)
  have hstep : bp.actStepOne b =
      ({ bp.demoteStepBase b with
          actCode := Function.update (bp.demoteStepBase b).actCode b (bp.actCode b - 1) },
        none) := by
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only; rw [ite_eq_left (by omega)]
  rw [hstep] at hspec ⊢
  obtain ⟨hcv', _, _, _, harr'⟩ := hspec
  exact ⟨hcv', Function.update_self .., rfl, fun b' hb' loc' hloc' =>
    harr' id b' loc' hb' hloc'⟩

theorem client_topSwap_step_refinement {bp : BlockPoolState} (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let (bp', osw) := bp.topSwapStepOne
    let sw : PhysSwap :=
      ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
    bp'.CoreValid ∧ osw = some sw ∧ sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide ∧
    (if bp.topSwapCur + 1 < bp.K then
        bp'.topSwapAct = 1 ∧ bp'.topSwapCur = bp.topSwapCur + 1
      else
        bp'.topSwapAct = 0 ∧ bp'.blkTag bp.topSwapSrc = 0) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hspec := hv.topSwapStepOne_spec
  set sw : PhysSwap :=
    ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
  by_cases hmid : bp.topSwapCur + 1 < bp.K
  · have hstep : bp.topSwapStepOne = ({ bp with topSwapCur := bp.topSwapCur + 1 }, some sw) := by
      unfold BlockPoolState.topSwapStepOne
      rw [ite_eq_right (by omega), ite_eq_left hmid]
    rw [hstep] at hspec ⊢
    obtain ⟨hcv', _, _, hsw', harr'⟩ := hspec
    obtain ⟨hp1, hp2⟩ := hsw' sw rfl
    exact ⟨hcv', rfl, hp1, hp2, by rw [ite_eq_left hmid]; exact ⟨ha1, rfl⟩, harr'⟩
  · have hstep : bp.topSwapStepOne = (bp.commitTopSwap, some sw) := by
      unfold BlockPoolState.topSwapStepOne
      rw [ite_eq_right (by omega), ite_eq_right hmid]
    rw [hstep] at hspec ⊢
    obtain ⟨hcv', _, _, hsw', harr'⟩ := hspec
    obtain ⟨hp1, hp2⟩ := hsw' sw rfl
    have hf := hv.commitTopSwap_fields_and_unres ha1
    obtain ⟨_, _, _, hD0, _⟩ := hv.topSwap_valid ha1
    refine ⟨hcv', rfl, hp1, hp2, ?_, harr'⟩
    rw [ite_eq_right hmid]
    exact ⟨hf.topSwapAct, by rw [hf.blkTag, Equiv.swap_apply_left, hD0]⟩

theorem client_topClean_startSwap_refinement {bp : BlockPoolState} (hv : bp.CoreValid)
    (hge2 : 2 ≤ bp.bFull) (ha1 : bp.topSwapAct ≠ 1)
    (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0) (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2)
    (h3 : 3 ≤ bp.unresLen) :
    let P := bp.bFull - 2
    let D := bp.unresStack (clientFindTopSwapIdx bp)
    let (bp', osw) := bp.topCleanOne
    bp'.CoreValid ∧ D + 3 ≤ bp.bFull ∧
    bp'.topSwapAct = 1 ∧ bp'.topSwapSrc = P ∧ bp'.topSwapDst = D ∧ bp'.topSwapCur = 1 ∧
    osw = some ⟨P * bp.K, D * bp.K⟩ ∧ P * bp.K < bp.nSide ∧ D * bp.K < bp.nSide ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨_, _, hD_add3, _, hv_s, htp_s, _, _, _, _, htc_eq⟩ :=
    hv.topClean_startSwap_spec hge2 ha1 ht0 ht2 h3
  have hspec := hv_s.topSwapStepOne_spec
  have hK : 1 < bp.K := by have := hv.K_ge; omega
  have hstep : (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapStepOne =
      ({ bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx) with topSwapCur := 1 },
        some ⟨(bp.bFull - 2) * bp.K, bp.unresStack bp.findTopSwapIdx * bp.K⟩) := by
    unfold BlockPoolState.topSwapStepOne BlockPoolState.startTopSwap
    simp only [Nat.add_zero, one_ne_zero, ↓reduceIte, hK]
  rw [hstep] at hspec
  rw [htc_eq, hstep]
  obtain ⟨hcv', _, _, hsw', harr'⟩ := hspec
  obtain ⟨hp1, hp2⟩ := hsw' _ rfl
  rw [clientFindTopSwapIdx_eq]
  exact ⟨hcv', hD_add3, rfl, rfl, rfl, rfl, rfl, hp1, hp2, fun arr b' loc' hb' hloc' =>
    (harr' arr b' loc' hb' hloc').trans (congrArg arr (htp_s b' loc'))⟩

theorem actMidPool_single_tick_smoke (arr : ℕ → ℕ) :
    let r₀ := actMidPool.actStepOne 0
    let r₁ := r₀.1.actStepOne 1
    r₀.1.CoreValid ∧ r₀.1.actCode 0 = 22 ∧ r₀.2 = none ∧
    r₁.1.CoreValid ∧ r₁.1.actCode 1 = 95 ∧ r₁.2 = none ∧
    applySwaps r₀.2.toList arr (r₀.1.toPhys 0 100) = arr 164 ∧
    r₁.1.toPhys 1 100 = 420 := by
  obtain ⟨hcv₀, hc₀, _, _, harr₀⟩ :=
    client_promoteMid_step_refinement actMidPool_coreValid (b := 0) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨hcv₁, hc₁, hosw₁, htp₁⟩ :=
    client_demoteMid_step_refinement hcv₀ (b := 1) (by decide) (by decide)
  exact ⟨hcv₀, hc₀, rfl, hcv₁, hc₁, hosw₁,
    harr₀ arr 0 100 (by decide) (by decide),
    (htp₁ 1 (by decide) 100 (by decide)).trans (harr₀ id 1 100 (by decide) (by decide))⟩

theorem client_swapTailCoords_ne_eq (bp : BlockPoolState) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    bp.swapTailCoords t₁ t₂ =
      ((bp.bindTailSlot (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁) t₂).bindTailSlot
          (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁,
        some ⟨bp.physOfTail t₁, bp.physOfTail t₂⟩) := by
  unfold BlockPoolState.swapTailCoords
  exact ite_eq_right hne

def actSwapPool : BlockPoolState := (actMidPool.swapTailCoords 20 128).1

theorem actSwapPool_coreValid : actSwapPool.CoreValid :=
  (actMidPool_coreValid.swapTailCoords_coreValid
    ⟨0, by decide, 20, by decide, by decide, rfl⟩
    ⟨0, by decide, 64, by decide, by decide, rfl⟩).1

theorem actSwapPool_promote_emit_swap_smoke (arr : ℕ → ℕ) :
    let r := actSwapPool.actStepOne 0
    actSwapPool =
      (actMidPool.bindTailSlot (actMidPool.tailOwnerBkt 20) (actMidPool.tailOwnerRing 20)
        128).bindTailSlot (actMidPool.tailOwnerBkt 128) (actMidPool.tailOwnerRing 128) 20 ∧
    r.1.CoreValid ∧
    r.1.actCode 0 = 22 ∧
    r.2 = some ⟨128, 20⟩ ∧
    applySwaps r.2.toList arr (r.1.toPhys 0 20) = arr 128 ∧
    applySwaps r.2.toList arr (r.1.toPhys 0 64) = arr 20 ∧
    applySwaps r.2.toList arr (r.1.toPhys 1 100) = arr 420 := by
  have heq_pool : actSwapPool =
      (actMidPool.bindTailSlot (actMidPool.tailOwnerBkt 20) (actMidPool.tailOwnerRing 20)
        128).bindTailSlot (actMidPool.tailOwnerBkt 128) (actMidPool.tailOwnerRing 128) 20 :=
    congrArg Prod.fst (client_swapTailCoords_ne_eq actMidPool (by decide : (20 : ℕ) ≠ 128))
  obtain ⟨hcv', hc', hosw', _, harr'⟩ :=
    client_promoteMid_step_refinement actSwapPool_coreValid (b := 0) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨heq_pool, hcv', hc', hosw',
    harr' arr 0 20 (by decide) (by decide),
    harr' arr 0 64 (by decide) (by decide),
    harr' arr 1 100 (by decide) (by decide)⟩

theorem actCommitPool_finish_promotion_smoke (arr : ℕ → ℕ) :
    let rc := actCommitPool.actStepOne 0
    rc.1.CoreValid ∧
    rc.2 = none ∧
    rc.1.actCode 0 = 0 ∧
    rc.1.q 0 = 1 ∧
    rc.1.r 0 = 256 ∧
    rc.1.head 0 = 64 ∧
    rc.1.slabOf 0 0 = 0 ∧
    rc.1.blkTag 0 = 1 ∧
    rc.1.freeTbTop = 1 ∧
    rc.1.bktCount 0 = 320 ∧
    applySwaps rc.2.toList arr (rc.1.toPhys 0 63) = arr 63 ∧
    applySwaps rc.2.toList arr (rc.1.toPhys 0 100) = arr 164 ∧
    applySwaps rc.2.toList arr (rc.1.toPhys 1 100) = arr 420 := by
  have hspec := actCommitPool_coreValid.actStepOne_spec (b := 0) (by decide) (fun _ => by decide)
  have hstep :
      actCommitPool.actStepOne 0 = (BlockPoolState.promoteCommitState actCommitPool 0, none) := by
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right (by decide : actCommitPool.actCode 0 ≠ 0),
      ite_eq_left (by decide : actCommitPool.actCode 0 ≤ actCommitPool.K),
      ite_eq_right (by decide : ¬actCommitPool.r 0 ≤ actCommitPool.actCode 0 - 1)]
    dsimp only
    rw [show actCommitPool.tailRing 0
        ((actCommitPool.head 0 + (actCommitPool.actCode 0 - 1)) % (6 * actCommitPool.K)) =
        actCommitPool.blkMeta2 (actCommitPool.actBlk 0) * actCommitPool.K +
          (actCommitPool.actCode 0 - 1) by decide,
      actCommitPool.swapTailCoords_self, ite_eq_right (by decide)]
  rw [hstep] at hspec ⊢
  obtain ⟨hcv', _, hbc', _, harr'⟩ := hspec
  refine ⟨hcv', rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hbc' 0, harr' arr 0 63 (by decide) (by decide), harr' arr 0 100 (by decide) (by decide),
    harr' arr 1 100 (by decide) (by decide)⟩

theorem topClean_single_tick_smoke (arr : ℕ → ℕ) :
    let rc := topDirtyIdlePool.topCleanOne
    let rs := topSwapPool.topSwapStepOne
    rc.1.CoreValid ∧ rc.1.topSwapAct = 1 ∧ rc.1.topSwapSrc = 4 ∧ rc.1.topSwapDst = 0 ∧
    rc.1.topSwapCur = 1 ∧ rc.2 = some ⟨256, 0⟩ ∧
    applySwaps rc.2.toList arr (rc.1.toPhys 0 0) = arr 256 ∧
    rs.1.CoreValid ∧ rs.1.topSwapAct = 1 ∧ rs.1.topSwapCur = 21 ∧
    rs.2 = some ⟨276, 20⟩ ∧
    applySwaps rs.2.toList arr (rs.1.toPhys 0 20) = arr 276 := by
  obtain ⟨hcv_c, _, ha_c, hs_c, hd_c, hcur_c, hosw_c, _, _, harr_c⟩ :=
    client_topClean_startSwap_refinement topDirtyIdlePool_coreValid (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨hcv_s, hosw_s, _, _, hmid_s, harr_s⟩ :=
    client_topSwap_step_refinement topSwapPool_coreValid (by decide)
  rw [ite_eq_left (by decide : topSwapPool.topSwapCur + 1 < topSwapPool.K)] at hmid_s
  exact ⟨hcv_c, ha_c, hs_c, hd_c, hcur_c, hosw_c, harr_c arr 0 0 (by decide) (by decide),
    hcv_s, hmid_s.1, hmid_s.2, hosw_s, harr_s arr 0 20 (by decide) (by decide)⟩

end CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool
