/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps
public import CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool

/-!
# Large Block Pool Hysteresis and Bounded-Swap Operation Tests

Plain-import (no `import all`) tests for
`CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps` and the
generalized `Cslib.DataStructure.WordRAM.Resizable.iterSwaps_spec` / `iterSwaps_add` contract:

* Dormant-tag representation-independence theorem (`withDormantTags_balanced`): arbitrary nonzero
  tags in `(bFull, cap)` (modeling allocated capacity beyond the active prefix) preserve `CoreValid`
  and `Balanced`, including across block rollover (`rem = K - 1`) and shrink (`rem = 0`).
* Concrete `Balanced` non-vacuity witnesses across empty, wrapped, recycled-ID, rollover, shrink,
  active top-swap, top-swap-destination, top-dirty-idle, and active promote/demote regimes, plus
  concrete `topDebt`, `blkWork`, and `iterSwaps_add` boundary checks.
* Staged binary-doubling client checks for `stepAppend` and `stepPopBack` verifying both `8`-tick
  halves AND the intermediate `StepInv b 8` / `StepInv b 0` states explicitly.
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPoolOps

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool

/-- Perturb `blkTag` strictly above `bp.bFull` inside `[bp.bFull + 1, cap)` with dormant tag `tag`,
modeling a realization that leaves stale tags in allocated capacity beyond the active prefix. -/
def withDormantTags (bp : BlockPoolState) (cap tag : ℕ) : BlockPoolState :=
  { bp with
    blkTag := fun P =>
      if P ≤ bp.bFull then bp.blkTag P else if P < cap then tag else 0 }

private theorem withDormantTags_blkTag_le (bp : BlockPoolState) {cap tag P : ℕ}
    (hP : P ≤ bp.bFull) : (withDormantTags bp cap tag).blkTag P = bp.blkTag P :=
  ite_eq_left hP

theorem withDormantTags_coreValid {bp : BlockPoolState} (hv : bp.CoreValid) (cap tag : ℕ) :
    (withDormantTags bp cap tag).CoreValid where
  M_pos := hv.M_pos
  K_ge := hv.K_ge
  bkt_bounds := hv.bkt_bounds
  blkTag_lt := fun P hP => by
    rw [withDormantTags_blkTag_le bp hP.le]
    exact hv.blkTag_lt P hP
  blkTag_top := by
    rw [show (withDormantTags bp cap tag).bFull = bp.bFull from rfl,
      withDormantTags_blkTag_le bp le_rfl]
    exact hv.blkTag_top
  unres_fwd := fun i hi =>
    let ⟨hP, h0, hm1⟩ := hv.unres_fwd i hi
    ⟨hP, (withDormantTags_blkTag_le bp hP.le).trans h0, hm1⟩
  unres_bwd := fun P hP h0 => by
    rw [withDormantTags_blkTag_le bp hP.le] at h0
    exact hv.unres_bwd P hP h0
  slab_fwd := fun b hb v hvq =>
    let ⟨hP, h1, hm1, hm2⟩ := hv.slab_fwd b hb v hvq
    ⟨hP, (withDormantTags_blkTag_le bp hP.le).trans h1, hm1, hm2⟩
  slab_bwd := fun P hP h1 => by
    rw [withDormantTags_blkTag_le bp hP.le] at h1
    exact hv.slab_bwd P hP h1
  act_fwd := fun b hb hc =>
    let ⟨hP, h2, hm1⟩ := hv.act_fwd b hb hc
    ⟨hP, (withDormantTags_blkTag_le bp hP.le).trans h2, hm1⟩
  act_bwd := fun P hP h2 => by
    rw [withDormantTags_blkTag_le bp hP.le] at h2
    exact hv.act_bwd P hP h2
  tbAlloc :=
    { tb_fwd := fun P hP hor => by
        rw [withDormantTags_blkTag_le bp hP] at hor
        exact hv.tbAlloc.tb_fwd P hP hor
      freeTb_valid := fun i hi =>
        let ⟨hlt, hne⟩ := hv.tbAlloc.freeTb_valid i hi
        ⟨hlt, fun P hP hor => by
          rw [withDormantTags_blkTag_le bp hP] at hor
          exact hne P hP hor⟩
      freeTb_inj := hv.tbAlloc.freeTb_inj
      tbHighWater_supply := by
        have hflt : ((Finset.range (bp.bFull + 1)).filter fun P =>
              (withDormantTags bp cap tag).blkTag P = 0 ∨
                (withDormantTags bp cap tag).blkTag P = 2) =
            (Finset.range (bp.bFull + 1)).filter fun P =>
              bp.blkTag P = 0 ∨ bp.blkTag P = 2 :=
          Finset.filter_congr fun P hP => by
            rw [withDormantTags_blkTag_le bp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hP))]
        change bp.tbHighWater ≤ bp.freeTbTop +
          ((Finset.range (bp.bFull + 1)).filter fun P =>
            (withDormantTags bp cap tag).blkTag P = 0 ∨
              (withDormantTags bp cap tag).blkTag P = 2).card
        rw [hflt]
        exact hv.tbAlloc.tbHighWater_supply
      tbHighWater_le_max := hv.tbAlloc.tbHighWater_le_max }
  topSwap_act_le := hv.topSwap_act_le
  topSwap_valid := fun ha =>
    let ⟨hcur, hS, hD, hD0, hSD⟩ := hv.topSwap_valid ha
    ⟨hcur, hS, hD, (withDormantTags_blkTag_le bp hD.le).trans hD0, hSD⟩
  tail_fwd := fun b hb k hk1 hk2 =>
    let ⟨a1, a2, a3, hor, a5, a6⟩ := hv.tail_fwd b hb k hk1 hk2
    ⟨a1, a2, a3, hor.elim (fun ⟨h0, hd⟩ => Or.inl ⟨(withDormantTags_blkTag_le bp a2).trans h0, hd⟩)
      (fun ⟨hlt, h2, hc2⟩ => Or.inr ⟨hlt, (withDormantTags_blkTag_le bp a2).trans h2, hc2⟩), a5, a6⟩
  tail_bwd := fun P hP off hoff hdom hor => by
    rw [withDormantTags_blkTag_le bp hP] at hor
    exact hv.tail_bwd P hP off hoff hdom hor

theorem withDormantTags_balanced {bp : BlockPoolState} (hbal : bp.Balanced) (cap tag : ℕ) :
    (withDormantTags bp cap tag).Balanced := by
  have hbw : ∀ P < bp.bFull, (withDormantTags bp cap tag).blkWork P = bp.blkWork P := fun P hP => by
    unfold BlockPoolState.blkWork
    rw [withDormantTags_blkTag_le bp hP.le]
    rfl
  have hdebt : (withDormantTags bp cap tag).topDebt = bp.topDebt := by
    unfold BlockPoolState.topDebt
    rw [show (withDormantTags bp cap tag).bFull = bp.bFull from rfl]
    by_cases hlt : bp.bFull < 2
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      dsimp only
      by_cases ha0 : bp.topSwapAct = 0
      · rw [show (withDormantTags bp cap tag).topSwapAct = 0 from ha0, ite_eq_left rfl,
          ite_eq_left ha0]
        exact hbw _ (by omega)
      · rw [show (withDormantTags bp cap tag).topSwapAct = bp.topSwapAct from rfl,
          ite_eq_right ha0, ite_eq_right ha0]
        by_cases hs : bp.topSwapSrc = bp.bFull - 2
        · rw [show (withDormantTags bp cap tag).topSwapSrc = bp.bFull - 2 from hs,
            ite_eq_left rfl, ite_eq_left hs]
          rfl
        · rw [show (withDormantTags bp cap tag).topSwapSrc = bp.topSwapSrc from rfl,
            ite_eq_right hs, ite_eq_right hs]
          by_cases hd : bp.topSwapDst = bp.bFull - 2
          · rw [show (withDormantTags bp cap tag).topSwapDst = bp.bFull - 2 from hd,
              ite_eq_left rfl, ite_eq_left hd]
            have hact1 : bp.topSwapAct = 1 := by
              have := hbal.core.topSwap_act_le
              omega
            exact congrArg (_ + ·) (hbw _ (hbal.core.topSwap_valid hact1).2.1)
          · rw [show (withDormantTags bp cap tag).topSwapDst = bp.topSwapDst from rfl,
              ite_eq_right hd, ite_eq_right hd, withDormantTags_blkTag_le bp (by omega)]
            by_cases ht0 : bp.blkTag (bp.bFull - 2) = 0
            · rw [ite_eq_left ht0, ite_eq_left ht0]
            · rw [ite_eq_right ht0, ite_eq_right ht0]
              exact congrArg (_ + ·) (hbw _ (by omega))
  exact
    { core := withDormantTags_coreValid hbal.core cap tag
      bktCount_le := hbal.bktCount_le
      hyst := hbal.hyst
      low_blk := fun P hP htag => by
        rw [withDormantTags_blkTag_le bp hP.le] at htag
        exact hbal.low_blk P hP htag
      low_swap := hbal.low_swap
      debt_le := by
        rw [hdebt]
        exact hbal.debt_le }

theorem emptyPool_balanced : emptyPool.Balanced :=
  BlockPoolState.empty_balanced (by decide) (by decide)

private theorem mkWrapPool_balanced {slabP topAct topDst topCur r1 ft : ℕ}
    (hcv : (mkWrapPool slabP topAct topDst topCur r1 ft).CoreValid)
    (hs : slabP + 2 ≤ (320 + r1) / 64)
    (hr1_lo : 100 ≤ r1) (hr1_hi : r1 ≤ 128)
    (hswap : topAct = 1 → topDst + 2 ≤ (320 + r1) / 64)
    (hdebt : (mkWrapPool slabP topAct topDst topCur r1 ft).topDebt ≤ 16 * ((320 + r1) % 64)) :
    (mkWrapPool slabP topAct topDst topCur r1 ft).Balanced where
  core := hcv
  bktCount_le := fun b hb => by
    have : b = 0 ∨ b = 1 := by
      dsimp only [mkWrapPool] at hb
      omega
    rcases this with rfl | rfl <;>
      (simp only [mkWrapPool, BlockPoolState.bktCount, show (1 : ℕ) = 0 ↔ False by decide,
        ↓reduceIte]
       omega)
  hyst := fun b hb => by
    have : b = 0 ∨ b = 1 := by
      dsimp only [mkWrapPool] at hb
      omega
    rcases this with rfl | rfl <;>
      (simp only [mkWrapPool, BlockPoolState.BktHyst, show (1 : ℕ) = 0 ↔ False by decide,
        ↓reduceIte]
       omega)
  low_blk := fun P _ htag => by
    dsimp only [mkWrapPool, BlockPoolState.bFull] at htag ⊢
    split_ifs at htag with he
    · omega
    · exact absurd rfl htag
  low_swap := fun ha => by
    dsimp only [mkWrapPool, BlockPoolState.bFull] at ha ⊢
    exact ⟨hs, hswap ha⟩
  debt_le := hdebt

theorem wrapPool_balanced : wrapPool.Balanced :=
  mkWrapPool_balanced wrapPool_coreValid (by decide) (by decide) (by decide)
    (fun h => by simp at h) (by decide)

theorem topSwapPool_balanced : topSwapPool.Balanced :=
  mkWrapPool_balanced topSwapPool_coreValid (by decide) (by decide) (by decide)
    (fun _ => by decide) (by decide)

theorem topSwapDstPool_balanced : topSwapDstPool.Balanced :=
  mkWrapPool_balanced topSwapDstPool_coreValid (by decide) (by decide) (by decide)
    (fun _ => by decide) (by decide)

theorem topDirtyIdlePool_balanced : topDirtyIdlePool.Balanced :=
  mkWrapPool_balanced topDirtyIdlePool_coreValid (by decide) (by decide) (by decide)
    (fun h => by simp at h) (by decide)

theorem freeTbPool_balanced : freeTbPool.Balanced :=
  mkWrapPool_balanced freeTbPool_coreValid (by decide) (by decide) (by decide)
    (fun h => by simp at h) (by decide)

theorem rolloverPool_balanced : rolloverPool.Balanced :=
  mkWrapPool_balanced rolloverPool_coreValid (by decide) (by decide) (by decide)
    (fun h => by simp at h) (by decide)

theorem shrinkPool_balanced : shrinkPool.Balanced :=
  mkWrapPool_balanced shrinkPool_coreValid (by decide) (by decide) (by decide)
    (fun h => by simp at h) (by decide)

theorem actMidPool_balanced : actMidPool.Balanced where
  core := actMidPool_coreValid
  bktCount_le := fun b hb => by
    have : b = 0 ∨ b = 1 := by
      dsimp only [actMidPool, mkActPool] at hb
      omega
    rcases this with rfl | rfl <;> decide
  hyst := fun b hb => by
    have : b = 0 ∨ b = 1 := by
      dsimp only [actMidPool, mkActPool] at hb
      omega
    rcases this with rfl | rfl <;> (
      unfold BlockPoolState.BktHyst
      decide)
  low_blk := fun P _ htag => by
    dsimp only [actMidPool, mkActPool, BlockPoolState.bFull] at htag ⊢
    split_ifs at htag <;> omega
  low_swap := fun h => by simp [actMidPool, mkActPool] at h
  debt_le := by decide

def dormantWrapPool : BlockPoolState := withDormantTags wrapPool 12 2

def dormantRolloverPool : BlockPoolState := withDormantTags rolloverPool 12 2

def dormantShrinkPool : BlockPoolState := withDormantTags shrinkPool 12 2

theorem dormantWrapPool_balanced : dormantWrapPool.Balanced :=
  withDormantTags_balanced wrapPool_balanced 12 2

theorem dormantRolloverPool_balanced : dormantRolloverPool.Balanced :=
  withDormantTags_balanced rolloverPool_balanced 12 2

theorem dormantShrinkPool_balanced : dormantShrinkPool.Balanced :=
  withDormantTags_balanced shrinkPool_balanced 12 2

theorem topDebt_dormant_and_iterSwaps_concrete :
    emptyPool.topDebt = 0 ∧
    wrapPool.topDebt = 0 ∧
    topSwapPool.topDebt = 44 ∧
    topSwapDstPool.topDebt = 108 ∧
    topDirtyIdlePool.topDebt = 64 ∧
    actMidPool.blkWork 0 = 108 ∧
    actMidPool.blkWork 1 = 32 ∧
    actMidPool.topDebt = 0 ∧
    dormantWrapPool.blkTag 7 = 2 ∧
    dormantWrapPool.blkTag 11 = 2 ∧
    dormantWrapPool.blkTag 12 = 0 ∧
    dormantWrapPool.topDebt = 0 ∧
    dormantRolloverPool.bFull = 6 ∧
    dormantRolloverPool.rem = 63 ∧
    dormantRolloverPool.blkTag 7 = 2 ∧
    dormantRolloverPool.topDebt = 0 ∧
    (iterSwaps (fun n : ℕ => (n + 1, [⟨n, n + 1⟩])) (2 + 3) 0).1 = 5 ∧
    (iterSwaps (fun n : ℕ => (n + 1, [⟨n, n + 1⟩])) (2 + 3) 0).2.length = 5 := by
  decide

theorem iterSwaps_add_concrete :
    iterSwaps (fun n : ℕ => (n + 1, [⟨n, n + 1⟩])) (2 + 3) 0 =
      let r₁ := iterSwaps (fun n : ℕ => (n + 1, [⟨n, n + 1⟩])) 2 0
      let r₂ := iterSwaps (fun n : ℕ => (n + 1, [⟨n, n + 1⟩])) 3 r₁.1
      (r₂.1, r₁.2 ++ r₂.2) :=
  iterSwaps_add _ 2 3 0

theorem staged_append_binary_doubling_smoke (arr : ℕ → ℕ) :
    let bp0 := wrapPool.rawPostAppend 0
    let r1 := BlockPoolState.runBktTicks 0 8 bp0
    let r2 := BlockPoolState.runBktTicks 0 8 r1.1
    bp0.StepInv 0 16 ∧
    r1.1.StepInv 0 8 ∧
    r2.1.StepInv 0 0 ∧
    (r2.1, r1.2 ++ r2.2) = wrapPool.stepAppend 0 ∧
    r2.1.Balanced ∧
    r2.1.nSide = 421 ∧
    r2.1.bktCount 0 = 321 ∧
    r1.2.length ≤ 8 ∧
    r2.2.length ≤ 8 ∧
    applySwaps r1.2 arr (r1.1.toPhys 0 320) = arr 420 ∧
    applySwaps (r1.2 ++ r2.2) arr (r2.1.toPhys 0 320) = arr 420 ∧
    applySwaps (r1.2 ++ r2.2) arr (r2.1.toPhys 1 50) = arr 370 := by
  obtain ⟨hsi0, hM0, _, _, hn0, hbc0, _, _, htp_new0, _⟩ :=
    wrapPool_balanced.rawPostAppend_spec (b := 0) (by decide) (by decide)
  have hr1 := hsi0.runBktTicks_spec 8 (hM0.symm ▸ (by decide : 0 < wrapPool.M))
  dsimp only
  rcases heq1 : BlockPoolState.runBktTicks 0 8 (wrapPool.rawPostAppend 0) with ⟨bp1, sw1⟩
  rw [heq1] at hr1
  dsimp only
  obtain ⟨hsi1, hM1, _, _, _, _, _, hlen1, _, harr1⟩ := hr1
  have hr2 := hsi1.runBktTicks_spec.{0} 8 (hM1.symm ▸ hM0.symm ▸ (by decide : 0 < wrapPool.M))
  rcases heq2 : BlockPoolState.runBktTicks 0 8 bp1 with ⟨bp2, sw2⟩
  rw [heq2] at hr2
  dsimp only
  obtain ⟨hsi2, _, _, _, _, _, _, hlen2, _, _⟩ := hr2
  have hcomp : (bp2, sw1 ++ sw2) = wrapPool.stepAppend 0 := by
    rw [BlockPoolState.stepAppend_eq, show (16 : ℕ) = 8 + 8 from rfl,
      BlockPoolState.runBktTicks_add, heq1]
    dsimp only
    rw [heq2]
  have hspec := wrapPool_balanced.stepAppend_spec (b := 0) (by decide) (by decide)
  rw [← hcomp] at hspec
  obtain ⟨hbal2, _, _, _, hn2, hbc2, _, _, _, harr_all⟩ := hspec
  obtain ⟨hnew, hold⟩ := harr_all arr
  refine ⟨hsi0, hsi1, hsi2, hcomp, hbal2, hn2, hbc2, hlen1, hlen2, ?_, hnew,
    hold 1 (by decide) 50 (by decide)⟩
  have hbc0' : (wrapPool.rawPostAppend 0).bktCount 0 = 321 := hbc0
  exact (harr1 arr 0 320 (hM0.symm ▸ by decide) (hbc0' ▸ (by decide : 320 < 321))).trans
    (congrArg arr htp_new0)

theorem staged_popBack_binary_doubling_smoke (arr : ℕ → ℕ) :
    let p0 := wrapPool.prepPopBktBack 1
    let bp0 := p0.1.commitPopBktBack 1
    let rb1 := BlockPoolState.runBktTicks 1 8 bp0
    let rb2 := BlockPoolState.runBktTicks 1 8 rb1.1
    let rc1 := BlockPoolState.runTopCleanTicks 8 rb2.1
    let rc2 := BlockPoolState.runTopCleanTicks 8 rc1.1
    p0.1.Balanced ∧
    bp0.StepInv 1 16 ∧
    rb1.1.StepInv 1 8 ∧
    rb2.1.StepInv 1 0 ∧
    rc1.1.StepInv 1 0 ∧
    rc2.1.StepInv 1 0 ∧
    rc1.1.topDebt = rb2.1.topDebt - 8 ∧
    rc2.1.topDebt = rc1.1.topDebt - 8 ∧
    (rc2.1, p0.2.toList ++ (rb1.2 ++ rb2.2) ++ (rc1.2 ++ rc2.2)) = wrapPool.stepPopBack 1 ∧
    rc2.1.Balanced ∧
    rc2.1.nSide = 419 ∧
    rc2.1.bktCount 1 = 99 ∧
    rb1.2.length ≤ 8 ∧ rb2.2.length ≤ 8 ∧ rc1.2.length ≤ 8 ∧ rc2.2.length ≤ 8 ∧
    applySwaps (p0.2.toList ++ (rb1.2 ++ rb2.2) ++ (rc1.2 ++ rc2.2)) arr 419 =
      arr (wrapPool.toPhys 1 99) ∧
    applySwaps (p0.2.toList ++ (rb1.2 ++ rb2.2) ++ (rc1.2 ++ rc2.2)) arr (rc2.1.toPhys 0 200) =
      arr 200 := by
  have hp0 := wrapPool_balanced.prepPopBktBack_spec.{0} (b := 1) (by decide) (by decide)
  dsimp only
  rcases hep0 : wrapPool.prepPopBktBack 1 with ⟨bp_p, osw0⟩
  rw [hep0] at hp0
  dsimp only
  obtain ⟨hbal_p, hM_p, _, _, hn_p, hbc_p, _, htp_end, _, _⟩ := hp0
  obtain ⟨hsi0, hM0, _, _, _, _, _, _, _⟩ :=
    hbal_p.commitPopBktBack_spec (hM_p.symm ▸ (by decide : 1 < wrapPool.M))
      (hbc_p 1 ▸ (by decide : 0 < wrapPool.bktCount 1))
      (by
        rw [hbc_p 1, hn_p]
        exact htp_end)
  have hrb1 := hsi0.runBktTicks_spec.{0} 8 (hM0.symm ▸ hM_p.symm ▸ (by decide : 1 < wrapPool.M))
  rcases heb1 : BlockPoolState.runBktTicks 1 8 (bp_p.commitPopBktBack 1) with ⟨b1, swb1⟩
  rw [heb1] at hrb1
  dsimp only
  obtain ⟨hsi_b1, hM_b1, _, _, _, _, _, hlen_b1, _, _⟩ := hrb1
  have hrb2 := hsi_b1.runBktTicks_spec.{0} 8
    (hM_b1.symm ▸ hM0.symm ▸ hM_p.symm ▸ (by decide : 1 < wrapPool.M))
  rcases heb2 : BlockPoolState.runBktTicks 1 8 b1 with ⟨b2, swb2⟩
  rw [heb2] at hrb2
  dsimp only
  obtain ⟨hsi_b2, _, _, _, _, _, _, hlen_b2, _, _⟩ := hrb2
  have hrc1 := hsi_b2.runTopCleanTicks_spec.{0} 8
  rcases hec1 : BlockPoolState.runTopCleanTicks 8 b2 with ⟨c1, swc1⟩
  rw [hec1] at hrc1
  dsimp only
  obtain ⟨hsi_c1, _, _, _, _, _, hdebt_c1, hlen_c1, _, _⟩ := hrc1
  have hrc2 := hsi_c1.runTopCleanTicks_spec.{0} 8
  rcases hec2 : BlockPoolState.runTopCleanTicks 8 c1 with ⟨c2, swc2⟩
  rw [hec2] at hrc2
  dsimp only
  obtain ⟨hsi_c2, _, _, _, _, _, hdebt_c2, hlen_c2, _, _⟩ := hrc2
  have hcomp : (c2, osw0.toList ++ (swb1 ++ swb2) ++ (swc1 ++ swc2)) = wrapPool.stepPopBack 1 := by
    rw [BlockPoolState.stepPopBack_eq, hep0]
    dsimp only
    rw [show (16 : ℕ) = 8 + 8 from rfl, BlockPoolState.runBktTicks_add, heb1]
    dsimp only
    rw [heb2, BlockPoolState.runTopCleanTicks_add, hec1]
    dsimp only
    rw [hec2]
  have hspec := wrapPool_balanced.stepPopBack_spec (b := 1) (by decide) (by decide)
  rw [← hcomp] at hspec
  obtain ⟨hbal_c2, _, _, _, _, hn_c2, hbc_c2, hbc_ne, _, _, harr_all⟩ := hspec
  obtain ⟨hpop, hrem⟩ := harr_all arr
  exact ⟨hbal_p, hsi0, hsi_b1, hsi_b2, hsi_c1, hsi_c2, hdebt_c1, hdebt_c2, hcomp, hbal_c2,
    hn_c2, hbc_c2, hlen_b1, hlen_b2, hlen_c1, hlen_c2, hpop,
    hrem 0 (by decide) 200
      (by
        rw [hbc_ne 0 (by decide)]
        decide)⟩

theorem dormant_rollover_and_shrink_smoke (arr : ℕ → ℕ) :
    let rRoll := dormantRolloverPool.stepAppend 1
    let rShr := dormantShrinkPool.stepPopBack 1
    let rA := dormantWrapPool.stepAppend 0
    let rP := rA.1.stepPopBack 0
    rRoll.1.Balanced ∧ rRoll.1.bFull = 7 ∧ rRoll.1.rem = 0 ∧ rRoll.1.blkTag 7 = 0 ∧
    rRoll.2.length ≤ 16 ∧
    applySwaps rRoll.2 arr (rRoll.1.toPhys 1 127) = arr 447 ∧
    rShr.1.Balanced ∧ rShr.1.bFull = 6 ∧ rShr.1.rem = 63 ∧ rShr.2.length ≤ 33 ∧
    applySwaps rShr.2 arr 447 = arr (dormantShrinkPool.toPhys 1 127) ∧
    rA.1.Balanced ∧ rP.1.Balanced ∧ rP.1.nSide = 420 ∧ rP.1.bktCount 0 = 320 := by
  obtain ⟨hbal_r, _, hK_r, _, hn_r, _, _, hlen_r, _, harr_r⟩ :=
    dormantRolloverPool_balanced.stepAppend_spec (b := 1) (by decide) (by decide)
  obtain ⟨hbal_s, _, hK_s, _, _, hn_s, _, _, hlen_s, _, harr_s⟩ :=
    dormantShrinkPool_balanced.stepPopBack_spec (b := 1) (by decide) (by decide)
  obtain ⟨hbal_a, hM_a, _, _, hn_a, hbc_a, _, _, _, _⟩ :=
    dormantWrapPool_balanced.stepAppend_spec.{0} (b := 0) (by decide) (by decide)
  obtain ⟨hbal_p, _, _, _, _, hn_p, hbc_p, _, _, _, _⟩ :=
    hbal_a.stepPopBack_spec.{0} (hM_a.symm ▸ (by decide : 0 < dormantWrapPool.M))
      (by
        rw [hbc_a]
        decide)
  have hBf_r : (dormantRolloverPool.stepAppend 1).1.bFull = 7 := by
    unfold BlockPoolState.bFull
    rw [hn_r, hK_r]
    decide
  have hrem_r : (dormantRolloverPool.stepAppend 1).1.rem = 0 := by
    unfold BlockPoolState.rem
    rw [hn_r, hK_r]
    decide
  have htag_r : (dormantRolloverPool.stepAppend 1).1.blkTag 7 = 0 :=
    hBf_r ▸ hbal_r.core.blkTag_top
  have hBf_s : (dormantShrinkPool.stepPopBack 1).1.bFull = 6 := by
    unfold BlockPoolState.bFull
    rw [hn_s, hK_s]
    decide
  have hrem_s : (dormantShrinkPool.stepPopBack 1).1.rem = 63 := by
    unfold BlockPoolState.rem
    rw [hn_s, hK_s]
    decide
  exact ⟨hbal_r, hBf_r, hrem_r, htag_r, hlen_r, (harr_r arr).1,
    hbal_s, hBf_s, hrem_s, hlen_s, (harr_s arr).1,
    hbal_a, hbal_p,
    by
      rw [hn_p, hn_a]
      decide,
    by
      rw [hbc_p, hbc_a]
      decide⟩

theorem stepAppend_stepPopBack_chain_smoke (arr : ℕ → ℕ) :
    let r1 := emptyPool.stepAppend 0
    let r2 := r1.1.stepAppend 1
    let r3 := r2.1.stepPopBack 0
    let a1 := actMidPool.stepAppend 0
    let a2 := a1.1.stepPopBack 1
    r1.1.Balanced ∧ r2.1.Balanced ∧ r3.1.Balanced ∧
    r3.1.nSide = 1 ∧ r3.1.bktCount 0 = 0 ∧ r3.1.bktCount 1 = 1 ∧
    applySwaps (r1.2 ++ r2.2 ++ r3.2) arr (r3.1.toPhys 1 0) = arr 1 ∧
    a1.1.Balanced ∧ a2.1.Balanced ∧ a2.1.nSide = 608 ∧
    a2.1.bktCount 0 = 321 ∧ a2.1.bktCount 1 = 287 ∧
    a1.2.length ≤ 16 ∧ a2.2.length ≤ 33 := by
  obtain ⟨hbal1, hM1, hK1, hms1, hn1, hbc10, hbc1_ne, _, hsw1, _⟩ :=
    emptyPool_balanced.stepAppend_spec.{0} (b := 0) (by decide) (by decide)
  obtain ⟨hbal2, hM2, _, _, hn2, hbc21, hbc2_ne, _, _, harr2⟩ :=
    hbal1.stepAppend_spec (b := 1) (hM1.symm ▸ by decide)
      (by
        rw [hbc1_ne 1 (by decide), hms1, hK1]
        decide)
  obtain ⟨hbal3, _, _, _, _, hn3, hbc30, hbc3_ne, _, _, harr3⟩ :=
    hbal2.stepPopBack_spec (b := 0) (hM2.symm ▸ hM1.symm ▸ by decide)
      (by
        rw [hbc2_ne 0 (by decide), hbc10]
        decide)
  obtain ⟨ha1, hMa1, _, _, hna1, hbca10, hbca1_ne, hlena1, _, _⟩ :=
    actMidPool_balanced.stepAppend_spec.{0} (b := 0) (by decide) (by decide)
  obtain ⟨ha2, _, _, _, _, hna2, hbca21, hbca2_ne, hlena2, _, _⟩ :=
    ha1.stepPopBack_spec.{0} (b := 1) (hMa1.symm ▸ by decide)
      (by
        rw [hbca1_ne 1 (by decide)]
        decide)
  have h10 : (emptyPool.stepAppend 0).1.bktCount 1 = 0 := hbc1_ne 1 (by decide)
  have hlookup :
      applySwaps ((emptyPool.stepAppend 0).2 ++ ((emptyPool.stepAppend 0).1.stepAppend 1).2 ++
        (((emptyPool.stepAppend 0).1.stepAppend 1).1.stepPopBack 0).2) arr
        ((((emptyPool.stepAppend 0).1.stepAppend 1).1.stepPopBack 0).1.toPhys 1 0) = arr 1 := by
    rw [applySwaps_append, applySwaps_append]
    have h3 := (harr3 (applySwaps ((emptyPool.stepAppend 0).1.stepAppend 1).2
      (applySwaps (emptyPool.stepAppend 0).2 arr))).2 1 (hM2.symm ▸ hM1.symm ▸ by decide) 0
      (by
        rw [hbc3_ne 1 (by decide), hbc21]
        omega)
    have h2 := (harr2 (applySwaps (emptyPool.stepAppend 0).2 arr)).1
    rw [h10, hn1] at h2
    exact h3.trans (h2.trans (applySwaps_of_ne _ arr fun s hs =>
      let ⟨h1, h2⟩ := hsw1 s hs
      ⟨ne_of_gt h1, ne_of_gt h2⟩))
  exact ⟨hbal1, hbal2, hbal3,
    by
      rw [hn3, hn2, hn1]
      decide,
    by
      rw [hbc30, hbc2_ne 0 (by decide), hbc10]
      decide,
    by
      rw [hbc3_ne 1 (by decide), hbc21, h10],
    hlookup, ha1, ha2,
    by
      rw [hna2, hna1]
      decide,
    by
      rw [hbca2_ne 0 (by decide), hbca10]
      decide,
    by
      rw [hbca21, hbca1_ne 1 (by decide)]
      decide,
    hlena1, hlena2⟩

end CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPoolOps
