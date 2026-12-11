/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-!
# Concrete End-to-End Tests for `LargeBlockPoolProg`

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
   `runNativeBounded realizesBounded_bpReadAt`, plus `FallbackBaseProg` (`extractFallback`,
   `fbOwnerOfProg`, `fbScanProg`) execution on `chainS₅`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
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

private theorem runBktTicks_idle {bp : BlockPoolState} {b : ℕ}
    (hact : bp.actCode b = 0) (hq : bp.q b = 0) (hr : bp.r b < 5 * bp.K) (t : ℕ) :
    (BlockPoolState.runBktTicks b t bp).1 = bp := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : bp.bktTickOne b = (bp, none) := by
      unfold BlockPoolState.bktTickOne BlockPoolState.maybeStartBktJob BlockPoolState.actStepOne
      rw [ite_eq_right (not_not.mpr hact), ite_eq_right (not_and.mpr fun h => by omega),
        ite_eq_right (not_and.mpr fun h => by omega), ite_eq_left hact]
    change (BlockPoolState.runBktTicks b t (bp.bktTickOne b).1).1 = bp
    rw [h1]
    exact ih

private theorem runTopCleanTicks_idle {bp : BlockPoolState} (hb : bp.bFull < 2) (t : ℕ) :
    (BlockPoolState.runTopCleanTicks t bp).1 = bp := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : bp.topCleanOne = (bp, none) := by
      unfold BlockPoolState.topCleanOne
      rw [ite_eq_left hb]
    change (BlockPoolState.runTopCleanTicks t bp.topCleanOne.1).1 = bp
    rw [h1]
    exact ih

private theorem chainS5_bp3_eq :
    let bp₀ := BlockPoolState.empty 2 64 2
    let bp₃ := ((((bp₀.stepAppend 1).1.stepAppend 1).1.stepPopBack 1).1)
    bp₃.nSide = 1 ∧ bp₃.unresLen = 0 ∧ bp₃.tailOwnerBkt 0 = 1 ∧ bp₃.LiveTail 0 := by
  let bp₀ := BlockPoolState.empty 2 64 2
  let bp₁ := (bp₀.stepAppend 1).1
  let bp₂ := (bp₁.stepAppend 1).1
  let bp₃ := (bp₂.stepPopBack 1).1
  have hr₀ : bp₀.rem = 0 ∧ bp₀.bFull = 0 ∧ bp₀.K = 64 ∧ bp₀.blkMeta2 0 = 0 ∧
      bp₀.head 1 = 0 ∧ bp₀.r 1 = 0 := ⟨by decide, by decide, rfl, rfl, rfl, rfl⟩
  have hraw₁ : bp₀.rawPostAppend 1 =
      { bp₀.bindTailSlot 1 0 0 with nSide := 1, r := Function.update bp₀.r 1 1 } := by
    unfold BlockPoolState.rawPostAppend
    rw [hr₀.1, hr₀.2.1, hr₀.2.2.1, hr₀.2.2.2.1, hr₀.2.2.2.2.1, hr₀.2.2.2.2.2,
      ite_eq_left (by decide)]
    rfl
  have hbp₁ : bp₁ = bp₀.rawPostAppend 1 := by
    dsimp only [bp₁]
    rw [BlockPoolState.stepAppend_eq]
    exact runBktTicks_idle (by rw [hraw₁]; rfl) (by rw [hraw₁]; rfl)
      (by rw [hraw₁]; dsimp only; rw [Function.update_self]; decide) 16
  have hr₁ : bp₁.rem = 1 ∧ bp₁.bFull = 0 ∧ bp₁.K = 64 ∧ bp₁.blkMeta2 0 = 0 ∧
      bp₁.head 1 = 0 ∧ bp₁.r 1 = 1 ∧ bp₁.nSide = 1 := by
    rw [hbp₁, hraw₁]
    exact ⟨by decide, by decide, rfl, rfl, rfl, by dsimp only; rw [Function.update_self], rfl⟩
  have hraw₂ : bp₁.rawPostAppend 1 =
      { bp₁.bindTailSlot 1 1 1 with nSide := 2, r := Function.update bp₁.r 1 2 } := by
    unfold BlockPoolState.rawPostAppend
    rw [hr₁.1, hr₁.2.1, hr₁.2.2.1, hr₁.2.2.2.1, hr₁.2.2.2.2.1, hr₁.2.2.2.2.2.1,
      hr₁.2.2.2.2.2.2, ite_eq_left (by decide)]
  have hbp₂ : bp₂ = bp₁.rawPostAppend 1 := by
    dsimp only [bp₂]
    rw [BlockPoolState.stepAppend_eq]
    exact runBktTicks_idle (by rw [hraw₂, hbp₁, hraw₁]; rfl) (by rw [hraw₂, hbp₁, hraw₁]; rfl)
      (by rw [hraw₂, hbp₁, hraw₁]; dsimp only; rw [Function.update_self]; decide) 16
  have hprep : bp₂.prepPopBktBack 1 = (bp₂, none) := by
    have heq : bp₂.popEndCoord 1 = bp₂.popTopCoord := by
      rw [hbp₂, hraw₂, hbp₁, hraw₁]
      unfold BlockPoolState.popEndCoord BlockPoolState.popTopCoord
      simp only [BlockPoolState.bindTailSlot, Function.update_self]
      decide
    unfold BlockPoolState.prepPopBktBack
    rw [heq, BlockPoolState.swapTailCoords_self]
  have hcmt : bp₂.commitPopBktBack 1 =
      { bp₂ with nSide := 1, r := Function.update bp₂.r 1 1 } := by
    have hrem2 : 0 < bp₂.rem := by rw [hbp₂, hraw₂, hbp₁, hraw₁]; decide
    unfold BlockPoolState.commitPopBktBack
    rw [ite_eq_left hrem2, show bp₂.nSide = 2 from by rw [hbp₂, hraw₂],
      show bp₂.r 1 = 2 from by rw [hbp₂, hraw₂]; dsimp only; rw [Function.update_self]]
  have hbt : (BlockPoolState.runBktTicks 1 16 (bp₂.commitPopBktBack 1)).1 =
      bp₂.commitPopBktBack 1 :=
    runBktTicks_idle (by rw [hcmt, hbp₂, hraw₂, hbp₁, hraw₁]; rfl)
      (by rw [hcmt, hbp₂, hraw₂, hbp₁, hraw₁]; rfl)
      (by rw [hcmt, hbp₂, hraw₂, hbp₁, hraw₁]; dsimp only; rw [Function.update_self]; decide) 16
  have hbf : (bp₂.commitPopBktBack 1).bFull < 2 := by
    rw [hcmt, hbp₂, hraw₂, hbp₁, hraw₁]
    decide
  have hbp₃ : bp₃ = bp₂.commitPopBktBack 1 := by
    dsimp only [bp₃]
    rw [BlockPoolState.stepPopBack_eq, hprep]
    dsimp only
    rw [hbt]
    exact runTopCleanTicks_idle hbf 16
  dsimp only
  rw [show ((((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1).1 =
    bp₃ from rfl, hbp₃, hcmt, hbp₂, hraw₂, hbp₁, hraw₁]
  refine ⟨rfl, rfl, ?_, 1, by decide, 0, ?_, by dsimp only; rw [Function.update_self]; decide, ?_⟩
  · simp only [BlockPoolState.bindTailSlot, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_self]
  · unfold BlockPoolState.actCur
    rw [ite_eq_left (by rfl)]
  · dsimp only [bp₀, BlockPoolState.empty]
    simp only [BlockPoolState.bindTailSlot, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_self]

private theorem chainS5_fallback_facts :
    let fb := extractFallback testSysL.mp chainS₅.mem
    fb.Valid ∧ fb.nSide = 1 ∧ fb.fullBlocks = 0 ∧ fb.owner 0 = 1 ∧
    slotIoPairAt testSysL.io chainS₅.mem 0 = (55, 9) := by
  obtain ⟨_, _, _, _, hinv₅, _, hbc₃, _, _, _, _, hp50⟩ := bpSys_chain_facts
  obtain ⟨hns, hunr, htb, hlt_live⟩ := chainS5_bp3_eq
  have hf_ns : (extractFallback testSysL.mp chainS₅.mem).nSide = 1 :=
    hinv₅.1.hdr_nSide.trans hns
  have hf_fb : (extractFallback testSysL.mp chainS₅.mem).fullBlocks = 0 :=
    hinv₅.1.hdr_unresLen.trans hunr
  have how0 : (extractFallback testSysL.mp chainS₅.mem).owner 0 = 1 := by
    have hto := hinv₅.1.tailOwnerBkt 0 hlt_live
    unfold FallbackState.owner
    rw [hf_fb, Nat.zero_mul, ite_eq_right (Nat.not_lt_zero 0), Nat.sub_zero]
    dsimp only [extractFallback]
    rw [ite_eq_left (by decide), hto, htb]
  have hp0_eq :
      ((((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1).1.toPhys
        1 0 = 0 := by
    have hM1 : 1 <
        ((((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1).1.M := by
      rw [hinv₅.1.M_eq]
      decide
    have hloc0 : 0 <
        ((((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1).1.bktCount
          1 := by
      rw [hbc₃]
      decide
    have hlt := hinv₅.2.1.core.toPhys_lt hM1 hloc0
    rw [hns] at hlt
    omega
  have hpair0 : slotIoPairAt testSysL.io chainS₅.mem 0 = (55, 9) := by
    simpa only [BlockPoolSysLayout.bpPairAt, hp0_eq] using hp50
  refine ⟨{
    M_ge := by decide
    K_ge := by decide
    blocks_le := by
      rw [hf_ns, hf_fb]
      decide
    tail_le := by
      dsimp only [FallbackState.tailLen]
      rw [hf_ns, hf_fb]
      decide
    blk_lt := fun _ h => by
      rw [hf_fb] at h
      exact absurd h (Nat.not_lt_zero _)
    tail_lt := fun t ht => by
      dsimp only [FallbackState.tailLen] at ht
      rw [hf_ns, hf_fb] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      have h0 : (extractFallback testSysL.mp chainS₅.mem).ownerTail 0 = 1 := by
        simpa only [FallbackState.owner, hf_fb, Nat.zero_mul, Nat.lt_irrefl, ↓reduceIte,
          Nat.sub_zero] using how0
      rw [h0]
      decide }, hf_ns, hf_fb, how0, hpair0⟩

/-- Concrete native `ExecBounded 14` (`¬ReadsWidth`) test for `fbOwnerOfProg` and `fbScanProg`
on `chainS₅` (`testSysL`), certifying `fbOwnerOfProg = 1`, `fbScanProg = (1, (0, 9))`, `y ≠ x`, and
out-of-footprint sentinel `chainS₅.mem 2450 = 99`. -/
example :
    (Memory.spec 14).clientResult chainS₅ (fbOwnerOfProg (testSysL.mp, 0)) = 1 ∧
    chainS₅.mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 29 → Fin r)
      (out : Fin 3 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = chainS₅.mem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbScanProg (testSysL, (1, 55))) (memoryState fr x) + 1)) ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y.regs (out 2) = 9 ∧ y ≠ x := by
  obtain ⟨_, _, hfr₅, hw₅, hinv₅, _, _, _, _, _, _, _⟩ := bpSys_chain_facts
  obtain ⟨hfb, hf_ns, _, how0, hpair0⟩ := chainS5_fallback_facts
  have hns_pos : 0 < (extractFallback testSysL.mp chainS₅.mem).nSide := by rw [hf_ns]; decide
  have hio₅ : testSysL.io.StateInvWithSlack chainS₅.mem
      (extractFallback testSysL.mp chainS₅.mem).nSide 0 := by
    rw [hf_ns, ← chainS5_bp3_eq.1]
    exact hinv₅.2.2
  have hfo := fbOwnerOfProg_framedTriple valid_testSysL.mp_valid
    (hfr₅.symm ▸ (inFrontier_testSysL (by decide)).1) hfb (by decide)
    (by rw [hf_ns]; decide) hns_pos
  have hsc := fbScanProg_framedTriple (bkt := 1) (qU := 55) valid_testSysL
    (hfr₅.symm ▸ inFrontier_testSysL (by decide)) hfb (by decide)
    (by rw [hf_ns]; decide) (by rw [hf_ns]; decide) hio₅
  have hs₅' : (⟨chainS₅.mem, 2500⟩ : Memory.State) = chainS₅ := Memory.State.ext rfl hfr₅.symm
  have hvh := hs₅'.symm ▸ hsc.validHistory
  have hfits : ∀ i, Fits 14
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, _, hout⟩ :=
    runNativeBounded realizesBounded_fbScan (w := 14) (fr := 2500) (d := (testSysL, (1, 55)))
      (xMem := chainS₅.mem) (by decide) hw₅.mem_fits hfits
      ⟨valid_testSysL, inFrontier_testSysL (by decide)⟩ hvh
  have hms : memoryState fr x = chainS₅ := Memory.State.ext hxmem (hxfr.trans hfr₅.symm)
  have hres : (Memory.spec 14).clientResult chainS₅ (fbScanProg (testSysL, (1, 55))) =
      (1, (0, 9)) := by
    rcases hsc.post.2 with ⟨_, _, hall⟩ | ⟨hf1, hlt, _, hpair⟩
    · exact absurd ⟨how0, congrArg Prod.fst hpair0⟩ (hall 0 (by rw [hf_ns]; decide))
    · have h0 : ((Memory.spec 14).clientResult chainS₅ (fbScanProg (testSysL, (1, 55)))).2.1 =
          0 := by
        rw [hf_ns] at hlt
        omega
      rw [h0, hpair0] at hpair
      exact Prod.ext hf1 (Prod.ext h0 (congrArg Prod.snd hpair).symm)
  have hout' : ∀ i : Fin 3, y.regs (out i) =
      WordEncoding.encode (α := ℕ × (ℕ × ℕ)) (1, (0, 9)) i := fun i => by
    have h := hout i
    rw [hms, hres] at h
    exact h
  refine ⟨hfo.post.1.trans how0, bpSys_chain_and_read_native.2.2.2.1,
    r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, hout' 0, hout' 1, hout' 2,
    fun heq => ?_⟩
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [hout' 0, hxout 0] at h
  exact (by decide : (1 : ℕ) ≠ 0) h

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool
