/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackPromoteProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-!
# Tests for `LargeBlockPoolProg`, `FallbackBaseProg`, `FallbackSwapProg`, `FallbackPromoteProg`

Reuses `appendTestLayout` and `appendTestLayout_valid` from
`ResizableSuccinctWhpLargeBlockPoolMetaAppend` together with `runNativeBounded` from
`ResizableSuccinctWhpTestSupport` via plain `import` to test:
1. `BlockPoolSysLayout.Valid` via `Valid.of_ico` on `testSysL` (`w = 14`, metadata `[0, 2294)`,
   direct pair array `[2300, 2412)`).
2. Full operational chain `bpSysInitProg` → `bpAppendProg` (twice) → `bpWriteAtProg` →
   `bpReadAtProg` → `bpPopBktBackProg` → `bpReadAtProg`, checking `BktMetaOtherFrame` preservation
   of caller slot `26 ↦ 13`, out-of-footprint sentinel `2450 ↦ 99` preservation, and exact
   `(q, v)` readbacks.
3. Native Word-RAM `ExecBounded 14` + `¬Code.ReadsWidth` + `y ≠ x` witness for `bpReadAtProg` via
   `runNativeBounded realizesBounded_bpReadAt`, plus direct `FallbackBaseProg` checks
   (`fullBlocks = 1`, `fbOwnerOfProg` full-block and tail branches, native `ExecBounded 14`
   `fbScanProg` hit, scan miss `⟨0, 0, 0⟩`, and post-state sentinel `2450 ↦ 99` preservation).
4. Direct `FallbackSwapProg` checks (`fbTestMem` & `swapTestMem`): `fbFindHeavyBktLoopProg`
   (`tailLen = 64 < M * K = 128` via existential `hex`), `fbFindMatchLoopProg`, native
   `ExecBounded 14` (`¬Code.ReadsWidth`) `fbSwapTailSlotsProg` with memory mutation `y.mem ≠ x.mem`,
   `fbSwapRangeProg`, and post-state sentinel `2450 ↦ 99` preservation.
5. Direct `FallbackPromoteProg` checks reusing `swapTestMem`: `fbPromoteFinishProg` block commit
   (`fullBlocks = 1`, `ownerBlk 0 = 1`), native `ExecBounded 14` (`¬Code.ReadsWidth`)
   `fbShiftLeftProg` mutating `ownerTail 0` from `0` to `1` (`y.mem ≠ x.mem`), and post-state
   sentinel `2450 ↦ 99` preservation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

private def testSysL : BlockPoolSysLayout :=
  ⟨appendTestLayout, directSlotIo 14 8 4 128 2300⟩

private theorem valid_testSysL : testSysL.Valid 14 := by
  refine BlockPoolSysLayout.Valid.of_ico appendTestLayout_valid
    { hw := by decide
      hwEq := rfl
      hqBits := by decide
      hvBits := by decide
      hsplit := fun _ hs => absurd rfl hs
      hpaged := fun h => absurd rfl h }
    (lo := 0) (hi := 2294)
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    (Set.disjoint_left.mpr fun a ha₁ ha₂ => by
      simp only [SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet, Set.mem_Ico,
        ↓reduceIte] at ha₁ ha₂
      omega)

private theorem inFrontier_testSysL {fr : ℕ} (hfr : 2412 ≤ fr) :
    testSysL.inFrontier fr := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
    rcases ha with ((((h | h) | h) | h) | h) | h <;>
      simp only [testSysL, appendTestLayout, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
        BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
        BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
        BlockPoolLayout.tailRingCap, packedWords, Set.mem_Ico] at h <;> omega
  · simp only [testSysL, SlotIoLayout.inFrontier, directSlotIo, ↓reduceIte]
    have hle : 2300 + packedWords 128 (8 + 4) 14 ≤ 2412 := by decide
    exact hle.trans hfr

private def seedMem : ℕ → ℕ := fun a =>
  if a = 2450 then 99 else writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13 a

private theorem wellFormed_seedMem : Memory.WellFormed 14 ⟨seedMem, 2500⟩ := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [seedMem]
  split_ifs with h
  · decide
  · by_cases ha : a ∈ Set.Ico appendTestLayout.bktMetaBase
        (appendTestLayout.bktMetaBase + packedWords 32 11 14)
    · exact writePacked_lt_two_pow (by decide) (fun _ => by decide) 26 13 a
    · rw [writePacked_outside (by decide) _ (by decide : 26 < 32) 13 ha]
      decide

private theorem fits_testSysL_read (i : Fin 29) :
    Fits 14 (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 0)) i) := by
  fin_cases i <;> exact by decide

private theorem step_modifies_chain {s₀ s₁ s₂ s₃ s₄ s₅ : Memory.State}
    (hm₁ : Memory.Modifies testSysL.mp.footprint s₀ s₁)
    (hm₂ : Memory.Modifies testSysL.OwnsAddr s₁ s₂)
    (hm₃ : Memory.Modifies testSysL.OwnsAddr s₂ s₃)
    (hm₄ : Memory.Modifies testSysL.io.ownedSet s₃ s₄)
    (hm₅ : Memory.Modifies testSysL.OwnsAddr s₄ s₅) :
    Memory.Modifies testSysL.OwnsAddr s₀ s₅ :=
  (hm₁.mono Set.subset_union_left).trans
    (hm₂.trans (hm₃.trans ((hm₄.mono Set.subset_union_right).trans hm₅)))

private def chainS₀ : Memory.State := ⟨seedMem, 2500⟩
private def chainS₁ : Memory.State := (Memory.spec 14).clientState chainS₀ (bpSysInitProg testSysL)
private def chainS₂ : Memory.State :=
  (Memory.spec 14).clientState chainS₁ (bpAppendProg (testSysL, (1, (42, 7))))
private def chainS₃ : Memory.State :=
  (Memory.spec 14).clientState chainS₂ (bpAppendProg (testSysL, (1, (99, 3))))
private def chainS₄ : Memory.State :=
  (Memory.spec 14).clientState chainS₃ (bpWriteAtProg (testSysL, (1, (0, (55, 9)))))
private def chainS₅ : Memory.State :=
  (Memory.spec 14).clientState chainS₄ (bpPopBktBackProg (testSysL, 1))

/-- Operational invariant and readback chain across `bpSysInitProg`, two `bpAppendProg` calls,
`bpWriteAtProg`, and `bpPopBktBackProg`. -/
theorem bpSys_chain_facts :
    let bp₀ := BlockPoolState.empty 2 64 2
    let bp₂ := ((bp₀.stepAppend 1).1.stepAppend 1).1
    let bp₃ := (bp₂.stepPopBack 1).1
    chainS₄.frontier = 2500 ∧ testSysL.StateInv bp₂ 0 chainS₄.mem ∧
    chainS₅.frontier = 2500 ∧ Memory.WellFormed 14 chainS₅ ∧
    testSysL.StateInv bp₃ 0 chainS₅.mem ∧
    bp₂.bktCount 1 = 2 ∧ bp₃.bktCount 1 = 1 ∧
    testSysL.BktMetaOtherFrame chainS₀.mem chainS₅.mem ∧
    Memory.Modifies testSysL.OwnsAddr chainS₀ chainS₅ ∧
    testSysL.bpPairAt bp₂ chainS₄.mem 1 0 = (55, 9) ∧
    testSysL.bpPairAt bp₂ chainS₄.mem 1 1 = (99, 3) ∧
    testSysL.bpPairAt bp₃ chainS₅.mem 1 0 = (55, 9) := by
  let bp₀ := BlockPoolState.empty 2 64 2
  let bp₁ := (bp₀.stepAppend 1).1
  let bp₂ := (bp₁.stepAppend 1).1
  let bp₃ := (bp₂.stepPopBack 1).1
  have hio₀ : testSysL.io.StateInvWithSlack chainS₀.mem 0 0 := by
    simp only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
    decide
  have hft₁ := bpSysInitProg_framedTriple wellFormed_seedMem valid_testSysL
    (inFrontier_testSysL (by decide)) hio₀
  obtain ⟨hw₁, f₁, hinv₁, hbmo₁, _⟩ := hft₁.post
  change testSysL.StateInv bp₀ 0 chainS₁.mem at hinv₁
  have hft₂ := bpAppendProg_framedTriple hw₁ valid_testSysL (f₁ ▸ inFrontier_testSysL (by decide))
    hinv₁ (by simp [testSysL, SlotIoLayout.AppendCap, directSlotIo, bp₀, BlockPoolState.empty])
    (b := 1) (q := 42) (v := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨hw₂, f₂, hinv₂, hbmo₂, _, _, _⟩ := hft₂.post
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁_eq, hbc₁_eq, _⟩ :=
    (BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
      (by decide) (by decide)).stepAppend_spec.{0} (b := 1) (by decide) (by decide)
  have hbc₁ : bp₁.bktCount 1 = 1 := hbc₁_eq.trans (by decide)
  have hns₁ : bp₁.nSide = 1 := by simpa [bp₀, bp₁, BlockPoolState.empty] using hn₁_eq
  obtain ⟨_, _, _, _, _, hbc₂_eq, _⟩ :=
    hbal₁.stepAppend_spec.{0} (b := 1) (hM₁.symm ▸ by decide)
      (hbc₁_eq ▸ hms₁ ▸ hK₁ ▸ by decide)
  have hbc₂ : bp₂.bktCount 1 = 2 := hbc₂_eq.trans (by rw [hbc₁])
  have hcap₃ : testSysL.io.AppendCap chainS₂.mem bp₁.nSide := by
    simp only [testSysL, SlotIoLayout.AppendCap, directSlotIo, ↓reduceIte]
    exact hns₁.symm ▸ by decide
  have hft₃ := bpAppendProg_framedTriple hw₂ valid_testSysL
    ((f₂.trans f₁) ▸ inFrontier_testSysL (by decide)) hinv₂ hcap₃ (b := 1) (q := 99) (v := 3)
    (by decide) (hbc₁.symm ▸ by decide) (hns₁.symm ▸ by decide) (hns₁.symm ▸ by decide)
    (by decide) (by decide)
  obtain ⟨hw₃, f₃, hinv₃, hbmo₃, hnew₃, _, _⟩ := hft₃.post
  have hft₄ := bpWriteAtProg_framedTriple hw₃ valid_testSysL
    ((f₃.trans (f₂.trans f₁)) ▸ inFrontier_testSysL (by decide)) hinv₃
    (b := 1) (loc := 0) (q := 55) (v := 9) (by decide) (hbc₂.symm ▸ by decide)
    (by decide) (by decide)
  obtain ⟨hw₄, f₄, hinv₄, hbmo₄, hup₄, _⟩ := hft₄.post
  have hft₅ := bpPopBktBackProg_framedTriple hw₄ valid_testSysL
    ((f₄.trans (f₃.trans (f₂.trans f₁))) ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1)
    (by decide) (hbc₂.symm ▸ by decide)
  obtain ⟨hw₅, f₅, hinv₅, hbmo₅, hold₅, _⟩ := hft₅.post
  have hM₂ : bp₂.M = 2 := hinv₃.1.M_eq
  obtain ⟨_, _, _, _, _, _, hbc₃_eq, _⟩ :=
    (hinv₃.2.1).stepPopBack_spec.{0} (b := 1) (hM₂.symm ▸ by decide) (hbc₂.symm ▸ by decide)
  have hbc₃ : bp₃.bktCount 1 = 1 := hbc₃_eq.trans (by rw [hbc₂])
  have hp40 : testSysL.bpPairAt bp₂ chainS₄.mem 1 0 = (55, 9) := by
    simpa [chainS₀, chainS₁, chainS₂, chainS₃, chainS₄] using
      hup₄ 1 (by decide) 0 (hbc₂.symm ▸ by decide)
  have hp41 : testSysL.bpPairAt bp₂ chainS₄.mem 1 1 = (99, 3) := by
    have h1 := hup₄ 1 (by decide) 1 (hbc₂.symm ▸ by decide)
    rw [ite_eq_right (by decide)] at h1
    rw [show (bp₀.stepAppend 1).1.bktCount 1 = 1 from hbc₁] at hnew₃
    exact h1.trans (by simpa [chainS₀, chainS₁, chainS₂, chainS₃] using hnew₃)
  refine ⟨f₄.trans (f₃.trans (f₂.trans f₁)), hinv₄, f₅.trans (f₄.trans (f₃.trans (f₂.trans f₁))),
    hw₅, hinv₅, hbc₂, hbc₃,
    hbmo₁.trans (hbmo₂.trans (hbmo₃.trans (hbmo₄.trans hbmo₅))),
    step_modifies_chain hft₁.modifies hft₂.modifies hft₃.modifies hft₄.modifies hft₅.modifies,
    hp40, hp41, (hold₅ 1 (by decide) 0 (hbc₃.symm ▸ by decide)).trans hp40⟩

/-- End-to-end chain `bpSysInitProg` → `bpAppendProg` (×2) → `bpWriteAtProg` → `bpPopBktBackProg`
with `BktMetaOtherFrame`, out-of-footprint sentinel invariance, exact `bpPairAt` readbacks, and
native `ExecBounded 14` execution of `bpReadAtProg`. -/
theorem bpSys_chain_and_read_native :
    chainS₅.frontier = 2500 ∧
    testSysL.BktMetaOtherFrame chainS₀.mem chainS₅.mem ∧
    testSysL.mp.rdBktMeta chainS₅.mem 26 = 13 ∧
    chainS₅.mem 2450 = 99 ∧
    (Memory.spec 14).clientResult chainS₄ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) ∧
    (Memory.spec 14).clientResult chainS₄ (bpReadAtProg (testSysL, (1, 1))) = (99, 3) ∧
    (Memory.spec 14).clientResult chainS₅ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 29 → Fin r)
      (out : Fin 2 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = chainS₅.mem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 0)) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (bpReadAtProg (testSysL, (1, 0))) (memoryState fr x) + 1)) ∧
      y.regs (out 0) = 55 ∧ y.regs (out 1) = 9 ∧ y ≠ x := by
  let bp₃ := (((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1 |>.1
  obtain ⟨hfr₄, hinv₄, hfr₅, hw₅, hinv₅, hbc₂, hbc₃, hbmo, hm_all, hp40, hp41, hp50⟩ :=
    bpSys_chain_facts
  have hr40 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₄.symm ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1) (loc := 0)
    (by decide) (hbc₂.symm ▸ by decide)
  have hr41 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₄.symm ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1) (loc := 1)
    (by decide) (hbc₂.symm ▸ by decide)
  have hr50 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₅.symm ▸ inFrontier_testSysL (by decide)) hinv₅ (b := 1) (loc := 0)
    (by decide) (hbc₃.symm ▸ by decide)
  have h2450_nout : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  have h2450 : chainS₅.mem 2450 = 99 :=
    (hm_all.2 2450 (by decide) h2450_nout).trans (by simp [chainS₀, seedMem])
  have hsent : testSysL.mp.rdBktMeta chainS₀.mem 26 = 13 := by
    have hne : ∀ a ∈ Set.Ico appendTestLayout.bktMetaBase
        (appendTestLayout.bktMetaBase + packedWords 32 11 14), a ≠ 2450 := fun a ha => by
      simp only [appendTestLayout, Set.mem_Ico] at ha
      have hpw : packedWords 32 11 14 = 28 := by decide
      omega
    have hcongr : testSysL.mp.rdBktMeta chainS₀.mem 26 =
        readPacked appendTestLayout.bktMetaBase 11 14
          (writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13) 26 :=
      readPacked_congr (by decide) (fun a ha => by simp [chainS₀, seedMem, hne a ha])
        (by decide : 26 < 32)
    exact hcongr.trans (readPacked_writePacked_self _ _ _ _ _ (by decide))
  refine ⟨hfr₅, hbmo, (hbmo 1 (by decide) 10 (by decide) (by decide)).trans hsent, h2450,
    hr40.post.1.trans hp40, hr41.post.1.trans hp41, hr50.post.1.trans hp50, ?_⟩
  have hs₅' : (⟨chainS₅.mem, 2500⟩ : Memory.State) = chainS₅ := Memory.State.ext rfl hfr₅.symm
  have hvh : (Memory.spec 14).ValidHistory ⟨chainS₅.mem, 2500⟩
      ((Memory.spec 14).clientHistory ⟨chainS₅.mem, 2500⟩ (bpReadAtProg (testSysL, (1, 0)))) :=
    hs₅'.symm ▸ hr50.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, _, hout⟩ :=
    runNativeBounded realizesBounded_bpReadAt (w := 14) (fr := 2500) (d := (testSysL, (1, 0)))
      (xMem := chainS₅.mem) (by decide) hw₅.mem_fits fits_testSysL_read
      ⟨bp₃, valid_testSysL, inFrontier_testSysL (by decide), hinv₅.1, hinv₅.2.1.core, by decide,
        hbc₃.symm ▸ by decide⟩ hvh
  have hms : memoryState fr x = chainS₅ := Memory.State.ext hxmem (hxfr.trans hfr₅.symm)
  have hres : (Memory.spec 14).clientResult chainS₅ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) :=
    hr50.post.1.trans hp50
  have ho0 : y.regs (out 0) = 55 := by
    have h := hout 0
    rw [hms, hres] at h
    exact h.trans (by decide)
  have ho1 : y.regs (out 1) = 9 := by
    have h := hout 1
    rw [hms, hres] at h
    exact h.trans (by decide)
  refine ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, ho0, ho1, fun heq => ?_⟩
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho0, hxout 0] at h
  exact (by decide : (55 : ℕ) ≠ 0) h

private def fbTestBase : ℕ → ℕ := fun a =>
  if a = 2450 then 99 else if a = 0 then 65 else if a = 1 then 1 else 0

private def fbTestMeta : ℕ → ℕ :=
  writePacked appendTestLayout.blkBase 11 14 fbTestBase 1 1

private def fbTestMem : ℕ → ℕ :=
  writePair 2300 8 4 14 fbTestMeta 0 55 9

private def fbTestS : Memory.State := ⟨fbTestMem, 2500⟩

private theorem fbTestMem_facts :
    let fb := extractFallback testSysL.mp fbTestMem
    Memory.WellFormed 14 fbTestS ∧ fbTestMem 2450 = 99 ∧ fb.nSide = 65 ∧ fb.fullBlocks = 1 ∧
    testSysL.io.StateInvWithSlack fbTestMem fb.nSide 0 ∧
    (∀ p < 64, fb.owner p = 1) ∧ fb.owner 64 = 0 ∧
    slotIoPairAt testSysL.io fbTestMem 0 = (55, 9) ∧
    ∀ p < 65, p ≠ 0 → (slotIoPairAt testSysL.io fbTestMem p).1 = 0 := by
  have h112 : packedWords 128 (8 + 4) 14 = 112 := by decide
  have h9 : packedWords (4 * 2) 11 14 = 9 := by decide
  have hio_out : ∀ a, a < 2300 ∨ 2412 ≤ a → fbTestMem a = fbTestMeta a := fun a ha =>
    writePair_outside (n := 128) (by decide) (by decide) fbTestMeta (by omega)
  have hblk_out : ∀ a, a < 673 ∨ 682 ≤ a → fbTestMeta a = fbTestBase a := fun a ha =>
    writePacked_outside (by decide) fbTestBase (N := 4 * 2) (by decide) 1 (by
      simp only [appendTestLayout]
      omega)
  have hz : ∀ a, 682 ≤ a → a < 2412 → fbTestMeta a = 0 := fun a h1 h2 => by
    rw [hblk_out a (Or.inr h1)]
    dsimp only [fbTestBase]
    split_ifs <;> omega
  have hns : (extractFallback testSysL.mp fbTestMem).nSide = 65 :=
    (hio_out 0 (Or.inl (by decide))).trans (hblk_out 0 (Or.inl (by decide)))
  have hfb1 : (extractFallback testSysL.mp fbTestMem).fullBlocks = 1 :=
    (hio_out 1 (Or.inl (by decide))).trans (hblk_out 1 (Or.inl (by decide)))
  have hK : (extractFallback testSysL.mp fbTestMem).K = 64 := rfl
  have hblk1 : testSysL.mp.rdBlkMeta1 fbTestMem 0 = 1 :=
    (readPacked_congr (N := 4 * 2) (by decide) (fun a ha => hio_out a (Or.inl (by
      simp only [testSysL, appendTestLayout] at ha
      omega))) (by decide)).trans (readPacked_writePacked_self _ _ _ _ _ (by decide))
  refine ⟨wellFormed_writePair (cfg := ⟨2300, 8, 4, 14⟩) (s := ⟨fbTestMeta, 2500⟩)
      (d := 0) (q := 55) (v := 9)
      ⟨by decide, writePacked_lt_two_pow (base := appendTestLayout.blkBase) (k := 11) (w := 14)
        (mem := fbTestBase) (by decide) (fun a => by
        dsimp only [fbTestBase]
        split_ifs <;> decide) 1 1⟩ (by decide) (by decide),
    (hio_out 2450 (Or.inr (by decide))).trans (hblk_out 2450 (Or.inr (by decide))), hns, hfb1,
    by
      rw [hns]
      simp only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
      decide,
    fun p hp => by
      rw [FallbackState.owner, hfb1, hK, Nat.one_mul, ite_eq_left hp, Nat.div_eq_of_lt hp]
      exact (ite_eq_left (h := inferInstance) (e := 0) (by decide : 0 < 2)).trans hblk1,
    by
      rw [FallbackState.owner, hfb1, hK, ite_eq_right (by decide)]
      exact (ite_eq_left (h := inferInstance) (e := 0)
        (by decide : 64 - 1 * 64 < 8 * 2 * 64)).trans (readPacked_zero
        ((hio_out 682 (Or.inl (by decide))).trans (hz 682 (by decide) (by decide)))
        ((hio_out 683 (Or.inl (by decide))).trans (hz 683 (by decide) (by decide)))),
    Prod.ext (pairQuotAt_writePair_self (by decide) fbTestMeta (by decide))
      (pairValAt_writePair_self fbTestMeta (by decide)),
    fun p hp hne => by
      change pairQuotAt 2300 8 4 14 (writePair 2300 8 4 14 fbTestMeta 0 55 9) p = 0
      rw [pairQuotAt_writePair_of_ne (by decide) fbTestMeta hne]
      have hlt := wOffQ_add_one_lt_packedWords (n := 128) (q_bits := 8) (v_bits := 4) (w := 14)
        (d := p) (by decide) (by omega)
      exact readBitSlice_zero (hz _ (by omega) (by omega)) (hz _ (by omega) (by omega))⟩

/-- Concrete native `ExecBounded 14` (`¬ReadsWidth`) witness for `fbOwnerOfProg` (full-block
branch `p = 63 ↦ 1` with `fullBlocks = 1` and tail branch `p = 64 ↦ 0`), `fbScanProg` hit
`(1, 55) ↦ ⟨1, 0, 9⟩` with `y ≠ x`, and post-state sentinel `2450 ↦ 99` across both programs. -/
example :
    (extractFallback testSysL.mp fbTestMem).fullBlocks = 1 ∧
    (Memory.spec 14).clientResult fbTestS (fbOwnerOfProg (testSysL.mp, 63)) = 1 ∧
    (Memory.spec 14).clientResult fbTestS (fbOwnerOfProg (testSysL.mp, 64)) = 0 ∧
    ((Memory.spec 14).clientState fbTestS (fbOwnerOfProg (testSysL.mp, 63))).mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 29 → Fin r)
      (out : Fin 3 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = fbTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbScanProg (testSysL, (1, 55))) (memoryState fr x) + 1)) ∧
      y.mem 2450 = 99 ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y.regs (out 2) = 9 ∧ y ≠ x := by
  obtain ⟨hwf, h2450, hns, hfb1, hio, how_blk, how64, hpair0, hq0⟩ := fbTestMem_facts
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have hfo63 := fbOwnerOfProg_framedTriple (s₀ := fbTestS) (p := 63) valid_testSysL.mp_valid hfr.1
  have hfo64 := fbOwnerOfProg_framedTriple (s₀ := fbTestS) (p := 64) valid_testSysL.mp_valid hfr.1
  have hsc := fbScanProg_framedTriple (s₀ := fbTestS) (bkt := 1) (qU := 55) valid_testSysL hfr hio
  have hfits : ∀ i, Fits 14
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, hym, hout⟩ :=
    runNativeBounded realizesBounded_fbScan (w := 14) (fr := 2500) (d := (testSysL, (1, 55)))
      (xMem := fbTestMem) (by decide) hwf.mem_fits hfits ⟨valid_testSysL, hfr⟩ hsc.validHistory
  have hms : memoryState fr x = fbTestS := Memory.State.ext hxmem hxfr
  have hst : memoryState fr y = fbTestS := by
    rw [hym, hms]
    exact hsc.post.1
  have hres : (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 55))) =
      ⟨1, 0, 9⟩ := by
    have hpost := hsc.post.2
    set res := (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 55)))
    rcases hpost with ⟨_, hall⟩ | ⟨hf1, hlt, _, hpair⟩
    · exact absurd ⟨how_blk 0 (by decide), congrArg Prod.fst hpair0⟩ (hall 0 (hns.symm ▸ by decide))
    · by_cases hp0 : res.pos = 0
      · have hpair' := hpair0.symm.trans (hp0 ▸ hpair)
        exact (congrArg₂ (FallbackScanResult.mk · · res.val) hf1 hp0).trans
          (congrArg (FallbackScanResult.mk 1 0) (congrArg Prod.snd hpair').symm)
      · exact False.elim ((by decide : (0 : ℕ) ≠ 55)
          ((hq0 res.pos (hns ▸ hlt) hp0).symm.trans (congrArg Prod.fst hpair)))
  have hout' (i : Fin 3) :
      y.regs (out i) = WordEncoding.encode (α := FallbackScanResult) ⟨1, 0, 9⟩ i :=
    (hout i).trans (by rw [hms, hres])
  have ho0 : y.regs (out 0) = 1 := (hout' 0).trans (by decide)
  exact ⟨hfb1, hfo63.post.1.trans (how_blk 63 (by decide)), hfo64.post.1.trans how64,
    (congrArg (fun st => st.mem 2450) hfo63.post.2).trans h2450,
    r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy,
    (congrArg (fun st => st.mem 2450) hst).trans h2450,
    ho0, (hout' 1).trans (by decide), (hout' 2).trans (by decide), fun heq =>
      (by decide : (1 : ℕ) ≠ 0)
        (ho0.symm.trans ((congrArg (fun st : Data r => st.regs (out 0)) heq).trans (hxout 0)))⟩

/-- Concrete `fbScanProg` scan-miss check (`⟨0, 0, 0⟩`) on `fbTestS` for quotient mismatch
`(1, 56)` (`56 ≠ 55`) with post-state sentinel preservation `mem 2450 = 99`. -/
example :
    (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 56))) = ⟨0, 0, 0⟩ ∧
    ((Memory.spec 14).clientState fbTestS (fbScanProg (testSysL, (1, 56)))).mem 2450 = 99 := by
  obtain ⟨_, h2450, hns, _, hio, _, _, hpair0, hq0⟩ := fbTestMem_facts
  have hmiss := fbScanProg_framedTriple (s₀ := fbTestS) (bkt := 1) (qU := 56) valid_testSysL
    (inFrontier_testSysL (fr := 2500) (by decide)) hio
  refine ⟨?_, (congrArg (fun st => st.mem 2450) hmiss.post.1).trans h2450⟩
  have hpost := hmiss.post.2
  set res := (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 56)))
  rcases hpost with ⟨hr0, _⟩ | ⟨_, hlt, _, hpair⟩
  · exact hr0
  · by_cases hp0 : res.pos = 0
    · exact absurd (congrArg Prod.fst (hpair0.symm.trans (hp0 ▸ hpair))) (by decide)
    · exact False.elim ((by decide : (0 : ℕ) ≠ 56)
        ((hq0 res.pos (hns ▸ hlt) hp0).symm.trans (congrArg Prod.fst hpair)))

private def swapTestMeta : ℕ → ℕ :=
  writePacked appendTestLayout.tailOwnerBase 11 14 fbTestMem 2 1

private def swapTestMem : ℕ → ℕ :=
  writePair 2300 8 4 14 swapTestMeta 65 77 5

private def swapTestS : Memory.State := ⟨swapTestMem, 2500⟩

private theorem swapTestMem_facts :
    let ot := (extractFallback testSysL.mp swapTestMem).ownerTail
    Memory.WellFormed 14 swapTestS ∧ swapTestMem 2450 = 99 ∧ ot 0 = 0 ∧ ot 1 = 1 ∧
    testSysL.io.StateInvWithSlack swapTestMem 66 0 ∧
    slotIoPairAt testSysL.io swapTestMem 0 = (55, 9) ∧
    slotIoPairAt testSysL.io swapTestMem 65 = (77, 5) := by
  obtain ⟨hwf, h2450, hns, hfb1, hio65, _, how64, hpair0, _⟩ := fbTestMem_facts
  have h112 : packedWords 128 (8 + 4) 14 = 112 := by decide
  have htail_end : 682 + packedWords 2048 11 14 ≤ 2294 := by decide
  have hio_out : ∀ a, a < 2300 ∨ 2412 ≤ a → swapTestMem a = swapTestMeta a := fun a ha =>
    writePair_outside (n := 128) (by decide) (by decide) swapTestMeta (by omega)
  have htail_out : ∀ a, a < 682 ∨ 2294 ≤ a → swapTestMeta a = fbTestMem a := fun a ha =>
    writePacked_outside (by decide) fbTestMem (N := 2048) (by decide) 1 (by
      simp only [appendTestLayout]
      omega)
  have hp0_m : slotIoPairAt testSysL.io swapTestMeta 0 = (55, 9) := ((testSysL.io.congr_of_outside
    (by decide) hio65 fun a ha => htail_out a (Or.inr (by
      simp only [testSysL, SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet,
        Set.mem_Ico, ↓reduceIte] at ha
      omega))).2 0 (hns.symm ▸ by decide)).trans hpair0
  have hot_eq : ∀ i < 4, (extractFallback testSysL.mp swapTestMem).ownerTail i =
      testSysL.mp.rdTailOwnerBkt swapTestMeta i := fun i hi =>
    (ite_eq_left (h := inferInstance) (e := 0) (by omega : i < 8 * 2 * 64)).trans
      (readPacked_congr (N := 2048) (by decide) (fun a ha => hio_out a (Or.inl (by
        simp only [testSysL, appendTestLayout] at ha
        omega))) (by omega))
  have hot0_fb : testSysL.mp.rdTailOwnerBkt fbTestMem 0 = 0 := by
    rw [FallbackState.owner, hfb1] at how64
    change (if 64 < 1 * 64 then _ else
      if 0 < 8 * 2 * 64 then testSysL.mp.rdTailOwnerBkt fbTestMem 0 else 0) = 0 at how64
    rwa [ite_eq_right (by decide), ite_eq_left (by decide)] at how64
  refine ⟨wellFormed_writePair (cfg := ⟨2300, 8, 4, 14⟩) (s := ⟨swapTestMeta, 2500⟩) (d := 65)
    (q := 77) (v := 5) ⟨by decide, writePacked_lt_two_pow (base := appendTestLayout.tailOwnerBase)
      (k := 11) (w := 14) (mem := fbTestMem) (by decide) hwf.mem_fits 2 1⟩ (by decide) (by decide),
    (hio_out 2450 (Or.inr (by decide))).trans ((htail_out 2450 (Or.inr (by decide))).trans h2450),
    (hot_eq 0 (by decide)).trans
      ((readPacked_writePacked_of_ne (by decide) fbTestMem (by decide : 0 ≠ 2) 1).trans hot0_fb),
    (hot_eq 1 (by decide)).trans (readPacked_writePacked_self _ _ _ _ _ (by decide)),
    (ite_eq_left (rfl : testSysL.io.usePaged = 0)).mpr (by decide),
    Prod.ext ((pairQuotAt_writePair_of_ne (by decide) swapTestMeta (by decide : 0 ≠ 65)).trans
      (congrArg Prod.fst hp0_m)) ((pairValAt_writePair_of_ne (by decide) swapTestMeta
        (by decide : 0 ≠ 65)).trans (congrArg Prod.snd hp0_m)),
    Prod.ext (pairQuotAt_writePair_self (by decide) swapTestMeta (by decide))
      (pairValAt_writePair_self swapTestMeta (by decide))⟩

/-- Concrete witness for `fbFindHeavyBktLoopProg` on `fbTestMem` (`tailLen = 64 < M * K = 128`,
exercising the generalized existential `hex` hypothesis) with post-state sentinel `2450 ↦ 99`. -/
example :
    (Memory.spec 14).clientResult fbTestS (fbFindHeavyBktLoopProg (testSysL.mp, 64)) = 0 ∧
    ((Memory.spec 14).clientState fbTestS (fbFindHeavyBktLoopProg (testSysL.mp, 64))).mem 2450 =
      99 := by
  have htail_end : 682 + packedWords 2048 11 14 ≤ 2294 := by decide
  have h682 : appendTestLayout.blkBase + packedWords 8 11 14 = 682 := by decide
  have hot : ∀ i < 64, (extractFallback testSysL.mp fbTestS.mem).ownerTail i = 0 := fun i hi => by
    have hlt := wordOffset_add_one_lt_packedWords (N := 2048) (k := 11) (w := 14) (idx := 2 * i)
      (by decide) (by omega)
    have hz : ∀ a, 682 ≤ a → a < 2300 → fbTestMem a = 0 := fun a h1 h2 => by
      rw [fbTestMem, writePair_outside (n := 128) (by decide) (by decide) fbTestMeta fun ⟨h, _⟩ =>
          absurd h (not_le_of_gt h2), fbTestMeta, writePacked_outside (by decide) fbTestBase
          (N := 8) (by decide) 1 fun ⟨_, h⟩ => absurd (h682 ▸ h) (not_lt_of_ge h1),
        fbTestBase, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    change (if i < 8 * 2 * 64 then readPacked 682 11 14 fbTestMem (2 * i) else 0) = 0
    rw [ite_eq_left (by omega)]
    exact readPacked_zero (hz _ (Nat.le_add_right _ _) (by omega)) (hz _ (by omega) (by omega))
  have hfh := fbFindHeavyBktLoop_spec (mp := testSysL.mp) (w := 14) (tailLen := 64)
    (s₀ := fbTestS) valid_testSysL.mp_valid (inFrontier_testSysL (fr := 2500) (by decide)).1
    (by decide) ⟨0, by decide, (Finset.filter_true_of_mem fun i hi => hot i
      (Finset.mem_range.mp hi)).symm ▸ (by decide : testSysL.mp.K ≤ (Finset.range 64).card)⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hfh.post.2.2)
  exact ⟨(Finset.mem_filter.mp hi).2.symm.trans (hot i (Finset.mem_range.mp
    (Finset.mem_filter.mp hi).1)), (congrArg (·.mem 2450) hfh.post.1).trans fbTestMem_facts.2.1⟩

/-- Concrete witness for `fbFindMatchLoopProg`, native `ExecBounded 14` (`¬Code.ReadsWidth`)
`fbSwapTailSlotsProg` with memory mutation `y.mem ≠ x.mem`, `fbSwapRangeProg`, and post-state
sentinel `2450 ↦ 99` preservation across all three programs. -/
example :
    let matchArgs : FbFindMatchArgs := ⟨testSysL.mp, 2, 1, 0⟩
    let swapArgs : FbSwapTailArgs := ⟨testSysL, 64, 0, 1⟩
    let rangeArgs : FbSwapRangeArgs := ⟨testSysL, 0, 65, 1⟩
    let sR := (Memory.spec 14).clientState swapTestS (fbSwapRangeProg rangeArgs)
    (Memory.spec 14).clientResult swapTestS (fbFindMatchLoopProg matchArgs) = 1 ∧
    ((Memory.spec 14).clientState swapTestS (fbFindMatchLoopProg matchArgs)).mem 2450 = 99 ∧
    slotIoPairAt testSysL.io sR.mem 0 = (77, 5) ∧
    slotIoPairAt testSysL.io sR.mem 65 = (55, 9) ∧
    sR.mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 30 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = swapTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := FbSwapTailArgs) swapArgs ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbSwapTailSlotsProg swapArgs) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).ownerTail 0 = 1 ∧
      (extractFallback testSysL.mp y.mem).ownerTail 1 = 0 ∧
      slotIoPairAt testSysL.io y.mem 64 = (77, 5) ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  obtain ⟨hwf, h2450, hot0, hot1, hio66, hp0, hp65⟩ := swapTestMem_facts
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have h2450_out : 2450 ∉ testSysL.mp.tailOwnerReg ∪ testSysL.io.ownedSet := fun h =>
    let ⟨_, _, _, _, _, hts⟩ := testSysL.mp.reg_sub_fp
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt (h.imp (hts ·) id)) (by decide)
  have hfm := fbFindMatchLoop_spec (args := ⟨testSysL.mp, 2, 1, 0⟩) (s₀ := swapTestS)
    valid_testSysL.mp_valid hfr.1 (by decide) ⟨1, by decide, by decide, hot1⟩
  obtain ⟨hfm_s, _, hfm_lt, hfm_eq⟩ := hfm.post
  have hrng := fbSwapRangeProg_spec (args := ⟨testSysL, 0, 65, 1⟩) (s₀ := swapTestS)
    hwf valid_testSysL hfr hio66 (by decide) (by decide) (Or.inr (Or.inl (by decide)))
  obtain ⟨_, _, _, _, hrng_arr, _⟩ := hrng.post
  let swapArgs : FbSwapTailArgs := ⟨testSysL, 64, 0, 1⟩
  have hsw := fbSwapTailSlotsProg_spec (args := swapArgs) (s₀ := swapTestS)
    hwf valid_testSysL hfr hio66 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hsw_fb, _, hsw_arr, _⟩ := hsw.post
  have hfits : ∀ i, Fits 14 (WordEncoding.encode (α := FbSwapTailArgs) swapArgs i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hym, _⟩ :=
    runNativeBounded realizesBounded_fbSwapTailSlots (w := 14) (fr := 2500) (d := swapArgs)
      (xMem := swapTestMem) (by decide) hwf.mem_fits hfits ⟨valid_testSysL, hfr⟩ hsw.validHistory
  have hst := (congrArg Memory.State.mem hym).trans (congrArg
    (fun st => ((Memory.spec 14).clientState st (fbSwapTailSlotsProg swapArgs)).mem)
    (Memory.State.ext hxmem hxfr : memoryState fr x = swapTestS))
  have hy_ot (i : ℕ) : (extractFallback testSysL.mp y.mem).ownerTail i =
      (extractFallback testSysL.mp swapTestMem).ownerTail (Equiv.swap 0 1 i) :=
    (congrArg (fun m => (extractFallback testSysL.mp m).ownerTail i) hst).trans
      ((congrArg (fun fb => fb.ownerTail i) hsw_fb).trans (PhysSwap.apply_eq_swap ⟨0, 1⟩ _ i))
  have hy_ot0 := (hy_ot 0).trans ((congrArg _ (Equiv.swap_apply_left 0 1)).trans hot1)
  exact ⟨(Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hfm_lt)).resolve_right fun h0 =>
      (by decide : (0 : ℕ) ≠ 1) (hot0.symm.trans ((Nat.lt_one_iff.mp h0) ▸ hfm_eq)),
    (congrArg (fun st => st.mem 2450) hfm_s).trans h2450,
    (hrng_arr 0 (by decide)).trans hp65, (hrng_arr 65 (by decide)).trans hp0,
    (hrng.modifies.2 2450 (by decide) fun h => h2450_out (Or.inr h)).trans h2450,
    r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hsrc, hy, hy_ot0,
    (hy_ot 1).trans ((congrArg _ (Equiv.swap_apply_right 0 1)).trans hot0),
    (congrArg (fun m => slotIoPairAt testSysL.io m 64) hst).trans ((hsw_arr 64 (by decide)).trans
      ((PhysSwap.apply_eq_swap ⟨64, 65⟩ _ 64).trans ((Equiv.swap_apply_left 64 65).symm ▸ hp65))),
    fun heq => (by decide : (1 : ℕ) ≠ 0) (hy_ot0.symm.trans ((congrArg (fun m =>
      (extractFallback testSysL.mp m).ownerTail 0) (heq.trans hxmem)).trans hot0)),
    (congrArg (fun m => m 2450) hst).trans
      ((hsw.modifies.2 2450 (by decide) h2450_out).trans h2450)⟩

/-- Concrete witness for `fbPromoteFinishProg` (`fullBlocks = 1`, `ownerBlk 0 = 1`), native
`ExecBounded 14` (`¬Code.ReadsWidth`) `fbShiftLeftProg` mutating `ownerTail 0` from `0` to `1`
with `y.mem ≠ x.mem`, and post-state sentinel `2450 ↦ 99` preservation across both programs. -/
example :
    let finArgs : FbPromoteFinishArgs := ⟨testSysL.mp, 0, 64, 1⟩
    let sFin := (Memory.spec 14).clientState swapTestS (fbPromoteFinishProg finArgs)
    (extractFallback testSysL.mp sFin.mem).fullBlocks = 1 ∧
    (extractFallback testSysL.mp sFin.mem).ownerBlk 0 = 1 ∧
    sFin.mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 15 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = swapTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := FbShiftArgs × ℕ) (⟨testSysL.mp, 1⟩, 1) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbShiftLeftProg (⟨testSysL.mp, 1⟩, 1)) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).ownerTail 0 = 1 ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  obtain ⟨hwf, h2450, hot0, hot1, _, _, _⟩ := swapTestMem_facts
  have hfrMp : testSysL.mp.inFrontier 2500 := (inFrontier_testSysL (fr := 2500) (by decide)).1
  have hfin := fbPromoteFinishProg_spec (args := ⟨testSysL.mp, 0, 64, 1⟩) (s₀ := swapTestS)
    hwf valid_testSysL.mp_valid hfrMp (by decide) le_rfl (by decide) (by decide)
  obtain ⟨_, _, _, _, hfinFb, hfinOb, _⟩ := hfin.post
  have h2450Fin : 2450 ∉ ({testSysL.mp.hdrBase + 1} ∪ testSysL.mp.blkReg ∪
      testSysL.mp.tailOwnerReg) := by
    obtain ⟨_, _, _, _, hBlk, hTo⟩ := testSysL.mp.reg_sub_fp
    have hOut : 2450 ∉ testSysL.mp.footprint := fun hm =>
      absurd ((inFrontier_testSysL (fr := 2412) le_rfl).1 2450 hm) (by decide)
    rintro ((hEq | hb) | ht)
    · exact (by decide : (2450 : ℕ) ≠ testSysL.mp.hdrBase + 1) hEq
    · exact hOut (hBlk hb)
    · exact hOut (hTo ht)
  have hsh := fbShiftLeftProg_spec (args := ⟨testSysL.mp, 1⟩) (count := 1) (s₀ := swapTestS)
    hwf valid_testSysL.mp_valid hfrMp (by decide)
  obtain ⟨_, _, _, _, _, _, hshOt⟩ := hsh.post
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hmemEq, _⟩ :=
    runNativeBounded realizesBounded_fbShiftLeft (w := 14) (fr := 2500)
      (d := (⟨testSysL.mp, 1⟩, 1)) (xMem := swapTestMem) (by decide) hwf.mem_fits
      (fun i => by fin_cases i <;> decide) ⟨valid_testSysL.mp_valid, hfrMp⟩ hsh.validHistory
  have hms : memoryState fr x = swapTestS := Memory.State.ext hxm hxf
  have hym : y.mem =
      ((Memory.spec 14).clientState swapTestS (fbShiftLeftProg (⟨testSysL.mp, 1⟩, 1))).mem :=
    (congrArg Memory.State.mem hmemEq).trans
      (congrArg (fun st => ((Memory.spec 14).clientState st
        (fbShiftLeftProg (⟨testSysL.mp, 1⟩, 1))).mem) hms)
  have hy0 : (extractFallback testSysL.mp y.mem).ownerTail 0 = 1 :=
    (congrArg (fun m => (extractFallback testSysL.mp m).ownerTail 0) hym).trans
      ((hshOt 0 (by decide)).trans hot1)
  have hne : y.mem ≠ x.mem := fun h => (by decide : (1 : ℕ) ≠ 0)
    (hy0.symm.trans ((congrArg (fun m => (extractFallback testSysL.mp m).ownerTail 0)
      (h.trans hxm)).trans hot0))
  exact ⟨hfinFb, (congrArg (fun f => f 0) hfinOb).trans (Function.update_self 0 1 _),
    (hfin.modifies.2 2450 (by decide) h2450Fin).trans h2450,
    r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hy, hy0, hne,
    (congrArg (fun m => m 2450) hym).trans
      ((hsh.modifies.2 2450 (by decide) fun h => h2450Fin (Or.inr h)).trans h2450)⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool
