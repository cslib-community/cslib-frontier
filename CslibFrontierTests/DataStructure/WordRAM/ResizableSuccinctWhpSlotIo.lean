/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Multi-Mode and Native Word-RAM Tests for `SlotIoProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`,
`wellFormed_oneItemMem`, and `inv_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain
`import` to verify:
1. Direct-mode `directSlotIo 12 8 4 8 100`: `slotIoWriteProg_framedTriple` + native
   `ExecBounded 12` + `¬Code.ReadsWidth` + `x.regs ∘ src = WordEncoding.encode ...` readback of
   `(42, 7)` via `slotIoReadProg`.
2. Overlapping split-mode `splitSlotIo 12 4 4 8 8 12 14 10` (`baseHi = baseLo + 2`) and small-width
   `splitSlotIo 5 2 2 3 4 10 12 8` (`Fits 5`): exercises `qBits < qBitsHi` quotient masking,
   `idx < sp` vs `sp ≤ idx` writes across overlapping slices, and cross-boundary `slotIoSwapProg`.
3. Paged-mode `pagedSlotIo 0 testPgL`: `slotIoAppendProg_framedTriple` (`+ (42, 7)`),
   `slotIoPopBackProg_framedTriple`, and native `ExecBounded 12` execution of `slotIoAppendProg`
   binding `x.regs ∘ src = WordEncoding.encode ...` and `memoryState fr y = s₁`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSlotIo

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private def testDirL : SlotIoLayout := directSlotIo 12 8 4 8 100

private theorem valid_testDirL : testDirL.Valid 12 :=
  { hw := by decide
    hwEq := rfl
    hqBits := by decide
    hvBits := by decide
    hsplit := fun _ hs => absurd rfl hs
    hpaged := fun h => absurd rfl h }

private theorem inFrontier_testDirL : testDirL.inFrontier 200 := by
  unfold SlotIoLayout.inFrontier testDirL directSlotIo
  rw [ite_eq_left rfl, ite_eq_left rfl]
  dsimp only [PageArenaLayout.itemBase, PageArenaLayout.nCap, PageArenaLayout.qBits,
    PageArenaLayout.vBits, PageArenaLayout.w]
  decide

private theorem wellFormed_zeroMem : Memory.WellFormed 12 ⟨fun _ => 0, 200⟩ :=
  ⟨by decide, fun _ => Nat.two_pow_pos _⟩

private theorem fits_readDir (i : Fin 15) :
    Fits 12 (WordEncoding.encode (α := SlotIoLayout × ℕ) (testDirL, 2) i) := by
  fin_cases i <;>
    exact by decide

theorem direct_write_read_native :
    let s₁ := (Memory.spec 12).clientState ⟨fun _ => 0, 200⟩
      (slotIoWriteProg (testDirL, (2, (42, 7))))
    slotIoPairAt testDirL s₁.mem 2 = (42, 7) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 15 → Fin r)
      (out : Fin 2 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₁.mem ∧ x.regs fr = 200 ∧
      x.regs ∘ src = WordEncoding.encode (α := SlotIoLayout × ℕ) (testDirL, 2) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (slotIoReadProg (testDirL, 2)) (memoryState fr x) + 1)) ∧
      y.regs (out 0) = 42 ∧ y.regs (out 1) = 7 ∧ y ≠ x := by
  intro s₁
  have hinv₀ : testDirL.StateInv (fun _ => 0) 8 := by
    unfold SlotIoLayout.StateInv SlotIoLayout.StateInvWithSlack testDirL directSlotIo
    rw [ite_eq_left rfl]
  have hwr := slotIoWriteProg_framedTriple (L := testDirL) (s := ⟨fun _ => 0, 200⟩)
    wellFormed_zeroMem valid_testDirL inFrontier_testDirL hinv₀ (idx := 2) (q := 42) (v := 7)
    (by decide) (by decide) (by decide)
  obtain ⟨_, hwf1, hfr1, hinv1, hpairs1, _⟩ := hwr.post
  have hs₁ : (Memory.spec testDirL.pgL.w).clientState ⟨fun _ => 0, 200⟩
      (slotIoWriteProg (testDirL, (2, (42, 7)))) = s₁ := rfl
  rw [hs₁] at hwf1 hfr1 hinv1 hpairs1
  have hr42 : slotIoPairAt testDirL s₁.mem 2 = (42, 7) := by
    have h := hpairs1 2 (by decide)
    rw [ite_eq_left rfl] at h
    exact h
  have hrp := slotIoReadProg_framedTriple (L := testDirL) (s := s₁) (len := 8) (idx := 2)
    valid_testDirL (hfr1.symm ▸ inFrontier_testDirL) hinv1 (by decide)
  have hs₁' : (⟨s₁.mem, 200⟩ : Memory.State) = s₁ := Memory.State.ext rfl hfr1.symm
  have hvh' : (Memory.spec 12).ValidHistory ⟨s₁.mem, 200⟩
      ((Memory.spec 12).clientHistory ⟨s₁.mem, 200⟩ (slotIoReadProg (testDirL, 2))) :=
    hs₁'.symm ▸ hrp.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, _, hout⟩ :=
    runNativeBounded realizesBounded_slotIoRead (w := 12) (fr := 200) (d := (testDirL, 2))
      (xMem := s₁.mem) (by decide) hwf1.mem_fits fits_readDir
      ⟨valid_testDirL, inFrontier_testDirL⟩ hvh'
  have hms : memoryState fr x = s₁ := Memory.State.ext hxmem (hxfr.trans hfr1.symm)
  have hres : (Memory.spec 12).clientResult s₁ (slotIoReadProg (testDirL, 2)) = (42, 7) :=
    hrp.post.1.trans hr42
  have ho0 : y.regs (out 0) = 42 := by
    have h := hout 0
    rw [hms, hres] at h
    exact h
  have ho1 : y.regs (out 1) = 7 := by
    have h := hout 1
    rw [hms, hres] at h
    exact h
  refine ⟨hr42, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, ho0, ho1, fun heq => ?_⟩
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho0, hxout 0] at h
  exact (by decide : (42 : ℕ) ≠ 0) h

private def testPagedL : SlotIoLayout := pagedSlotIo 0 testPgL

private theorem valid_testPagedL : testPagedL.Valid 12 :=
  { hw := by decide
    hwEq := rfl
    hqBits := by decide
    hvBits := by decide
    hsplit := fun h0 => absurd h0 (by decide)
    hpaged := fun _ => valid_testPgL }

private theorem inFrontier_testPagedL : testPagedL.inFrontier 600 := by
  unfold SlotIoLayout.inFrontier testPagedL pagedSlotIo
  rw [ite_eq_right (by decide)]
  exact inFrontier_testPgL

private theorem fits_append_testPagedL (i : Fin 17) :
    Fits 12 (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))
      (testPagedL, (1, (42, 7))) i) := by
  fin_cases i
  · exact by decide
  · exact by decide
  · exact fits_testPgL ⟨0, by decide⟩
  · exact fits_testPgL ⟨1, by decide⟩
  · exact fits_testPgL ⟨2, by decide⟩
  · exact fits_testPgL ⟨3, by decide⟩
  · exact fits_testPgL ⟨4, by decide⟩
  · exact fits_testPgL ⟨5, by decide⟩
  · exact fits_testPgL ⟨6, by decide⟩
  · exact fits_testPgL ⟨7, by decide⟩
  · exact fits_testPgL ⟨8, by decide⟩
  · exact fits_testPgL ⟨9, by decide⟩
  · exact fits_testPgL ⟨10, by decide⟩
  · exact fits_testPgL ⟨11, by decide⟩
  · exact by decide
  · exact by decide
  · exact by decide

private theorem stateInv_paged_oneItemMem : testPagedL.StateInv oneItemMem 1 := by
  unfold SlotIoLayout.StateInv SlotIoLayout.StateInvWithSlack testPagedL pagedSlotIo
  rw [ite_eq_right (by decide)]
  refine ⟨inv_oneItemMem, rfl, ?_, ?_, fun h => absurd h (by decide), by decide⟩ <;>
    dsimp only [PagePairState.totalItems, PagePairState.virtLen, extractPageUnperm,
      extractPagePair, oneItemMem] <;>
    decide

private theorem paged_append_post :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (slotIoAppendProg (testPagedL, (1, (42, 7))))
    Memory.WellFormed 12 s₁ ∧ s₁.frontier = 600 ∧
    testPagedL.StateInv s₁.mem 2 ∧
    (extractPageUnperm testPgL s₁.mem).cleanPhase = 0 ∧
    (extractPagePair testPgL s₁.mem).totalItems = 2 ∧
    (∀ idx < 2, slotIoPairAt testPagedL s₁.mem idx =
      if idx = 1 then (42, 7) else slotIoPairAt testPagedL oneItemMem idx) ∧
    (Memory.spec 12).ValidHistory ⟨oneItemMem, 600⟩
      ((Memory.spec 12).clientHistory ⟨oneItemMem, 600⟩
        (slotIoAppendProg (testPagedL, (1, (42, 7))))) := by
  intro s₁
  have hcap : testPagedL.AppendCap oneItemMem 1 := by
    unfold SlotIoLayout.AppendCap testPagedL pagedSlotIo
    rw [ite_eq_right (by decide)]
    dsimp only [PagePairState.totalItems, PagePairState.virtLen, PagePairState.totalPages,
      extractPagePair, oneItemMem]
    decide
  have hap := slotIoAppendProg_framedTriple (L := testPagedL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPagedL inFrontier_testPagedL stateInv_paged_oneItemMem hcap
    (q := 42) (v := 7) (by decide) (by decide)
  obtain ⟨_, hwf1, hfr1, hinv1, hpairs1, hpart1⟩ := hap.post
  have hs₁ : (Memory.spec testPagedL.pgL.w).clientState ⟨oneItemMem, 600⟩
      (slotIoAppendProg (testPagedL, (1, (42, 7)))) = s₁ := rfl
  rw [hs₁] at hwf1 hfr1 hinv1 hpairs1 hpart1
  obtain ⟨hu1, _, htot1, _⟩ := hpart1 (by decide)
  have hpgL : testPagedL.pgL = testPgL := rfl
  rw [hpgL] at hu1 htot1
  have hcp0 : (extractPageUnperm testPgL oneItemMem).cleanPhase = 0 := by
    dsimp only [extractPageUnperm, oneItemMem]
    decide
  have hinv1' : testPagedL.StateInv s₁.mem 2 := by
    simpa [SlotIoLayout.StateInv, testPagedL, pagedSlotIo, hcp0] using hinv1
  have hcp1 : (extractPageUnperm testPgL s₁.mem).cleanPhase = 0 := by
    rw [hu1]
    exact (PageUnpermState.appendSlot_spec.{0} inv_oneItemMem (fun h => absurd h (by decide))
      (by decide)).2.1 hcp0
  have htot0 : (extractPagePair testPgL oneItemMem).totalItems = 1 := by
    dsimp only [PagePairState.totalItems, PagePairState.virtLen, extractPagePair, oneItemMem]
    decide
  have htot1' : (extractPagePair testPgL s₁.mem).totalItems = 2 := by
    rw [htot1, htot0]
  exact ⟨hwf1, hfr1, hinv1', hcp1, htot1', hpairs1, hap.validHistory⟩

theorem paged_append_popBack_roundTrip :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (slotIoAppendProg (testPagedL, (1, (42, 7))))
    let s₂ := (Memory.spec 12).clientState s₁ (slotIoPopBackProg testPagedL)
    let s₃ := (Memory.spec 12).clientState s₂ (slotIoAppendProg (testPagedL, (1, (19, 3))))
    Memory.WellFormed 12 s₁ ∧ Memory.WellFormed 12 s₂ ∧ Memory.WellFormed 12 s₃ ∧
    s₁.frontier = 600 ∧ s₂.frontier = 600 ∧ s₃.frontier = 600 ∧
    slotIoPairAt testPagedL s₁.mem 1 = (42, 7) ∧
    testPagedL.StateInv s₂.mem 1 ∧ testPagedL.StateInv s₃.mem 2 ∧
    slotIoPairAt testPagedL s₂.mem 0 = slotIoPairAt testPagedL oneItemMem 0 ∧
    slotIoPairAt testPagedL s₃.mem 1 = (19, 3) := by
  intro s₁ s₂ s₃
  obtain ⟨hwf1, hfr1, hinv1, hcp1, htot1, hpairs1, _⟩ := paged_append_post
  have hpb := slotIoPopBackProg_framedTriple (L := testPagedL) (s := s₁)
    hwf1 valid_testPagedL (hfr1.symm ▸ inFrontier_testPagedL) hinv1 (by decide)
  obtain ⟨_, hwf2, hfr2, hinv2, hpairs2, hpart2⟩ := hpb.post
  have hs₂ : (Memory.spec testPagedL.pgL.w).clientState s₁
      (slotIoPopBackProg testPagedL) = s₂ := rfl
  rw [hs₂] at hwf2 hfr2 hinv2 hpairs2 hpart2
  obtain ⟨hu2, _, htot2, _⟩ := hpart2 (by decide)
  have hpgL : testPagedL.pgL = testPgL := rfl
  have hcp1' : (extractPageUnperm testPgL s₁.mem).cleanPhase = 0 := hcp1
  have htot1' : (extractPagePair testPgL s₁.mem).totalItems = 2 := htot1
  rw [hpgL] at hu2 htot2 hinv2
  have hinv2' : testPagedL.StateInv s₂.mem 1 := by
    simpa [SlotIoLayout.StateInv, testPagedL, pagedSlotIo, hcp1'] using hinv2
  have hinv1_u := hinv1
  simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, testPagedL, pagedSlotIo,
    SlotIoLayout.side] at hinv1_u
  simp only [testPagedL, pagedSlotIo, SlotIoLayout.side] at hu2
  have hcp2 : (extractPageUnperm testPgL s₂.mem).cleanPhase = 0 := by
    rw [hu2]
    exact (PageUnpermState.popBackSlot_spec.{0} hinv1_u.1
      (hinv1_u.2.2.2.1.symm ▸ (by decide)) hinv1_u.2.2.2.2.2).2.1 hcp1'
  have hcap2 : testPagedL.AppendCap s₂.mem 1 := by
    unfold SlotIoLayout.AppendCap testPagedL pagedSlotIo
    rw [ite_eq_right (by decide)]
    change (extractPagePair testPgL s₂.mem).totalItems + 1 ≤ testPgL.nCap
    rw [show (extractPagePair testPgL s₂.mem).totalItems = 1 by omega]
    decide
  have hap2 := slotIoAppendProg_framedTriple (L := testPagedL) (s := s₂)
    hwf2 valid_testPagedL (hfr2.symm ▸ hfr1.symm ▸ inFrontier_testPagedL) hinv2' hcap2
    (q := 19) (v := 3) (by decide) (by decide)
  obtain ⟨_, hwf3, hfr3, hinv3, hpairs3, _⟩ := hap2.post
  have hs₃ : (Memory.spec testPagedL.pgL.w).clientState s₂
      (slotIoAppendProg (testPagedL, (1, (19, 3)))) = s₃ := rfl
  rw [hs₃] at hwf3 hfr3 hinv3 hpairs3
  have hinv3' : testPagedL.StateInv s₃.mem 2 := by
    simpa [SlotIoLayout.StateInv, testPagedL, pagedSlotIo, hcp2] using hinv3
  refine ⟨hwf1, hwf2, hwf3, hfr1, hfr2.trans hfr1, hfr3.trans (hfr2.trans hfr1), ?_,
    hinv2', hinv3', ?_, ?_⟩
  · simpa [s₁, ite_eq_left rfl] using hpairs1 1 (by decide)
  · rw [hpairs2 0 (by decide), hpairs1 0 (by decide), ite_eq_right (by decide)]
  · simpa [ite_eq_left rfl] using hpairs3 1 (by decide)

theorem paged_append_oneItemMem_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (slotIoAppendProg (testPagedL, (1, (42, 7))))
    slotIoPairAt testPagedL s₁.mem 1 = (42, 7) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 17 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ y ≠ x ∧ x.mem = oneItemMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))
        (testPagedL, (1, (42, 7))) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (slotIoAppendProg (testPagedL, (1, (42, 7))))
          (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ := by
  intro s₁
  obtain ⟨_, _, hinv1, _, _, hpairs1, hvh⟩ := paged_append_post
  have h42 : slotIoPairAt testPagedL s₁.mem 1 = (42, 7) := by
    have h := hpairs1 1 (by decide)
    rw [ite_eq_left rfl] at h
    exact h
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_slotIoAppend (w := 12) (fr := 600)
      (d := (testPagedL, (1, (42, 7)))) (xMem := oneItemMem)
      wellFormed_oneItemMem.frontier_fits wellFormed_oneItemMem.mem_fits fits_append_testPagedL
      ⟨valid_testPagedL, inFrontier_testPagedL⟩ hvh
  have hms : memoryState fr x = ⟨oneItemMem, 600⟩ := Memory.State.ext hxmem hxfr
  rw [hms] at hms_y
  have hne : y ≠ x := fun heq => by
    have hm : s₁.mem = oneItemMem :=
      (congrArg Memory.State.mem hms_y).symm.trans (congrArg Memory.State.mem (heq ▸ hms))
    have hlen1 : (extractPageUnperm testPgL oneItemMem).st.virtLen false = 1 := by
      have := stateInv_paged_oneItemMem
      simpa [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, testPagedL, pagedSlotIo,
        SlotIoLayout.side] using this.2.2.2.1
    have hlen2 : (extractPageUnperm testPgL s₁.mem).st.virtLen false = 2 := by
      simpa [s₁, SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, testPagedL, pagedSlotIo,
        SlotIoLayout.side] using hinv1.2.2.2.1
    rw [hm] at hlen2
    exact absurd (hlen1.symm.trans hlen2) (by decide)
  exact ⟨h42, r, C, c, fr, src, out, x, y, hnw, hne, hxmem, hxfr, hsrc, hy, hms_y⟩

/-! ## Overlapping `splitSlotIo` Boundary (`baseHi = baseLo + 2`) and `w = 5` Fit -/

private def testSplitSmallL : SlotIoLayout := splitSlotIo 5 2 2 3 4 10 12 8

private def testSplitL : SlotIoLayout := splitSlotIo 12 4 4 8 8 12 14 10

private theorem valid_testSplitL : testSplitL.Valid 12 :=
  { hw := by decide
    hwEq := rfl
    hqBits := by decide
    hvBits := by decide
    hsplit := fun _ _ => by
      dsimp [testSplitL, splitSlotIo]
      decide
    hpaged := fun h => absurd rfl h }

private theorem inFrontier_testSplitL : testSplitL.inFrontier 30 := by
  unfold SlotIoLayout.inFrontier testSplitL splitSlotIo
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  dsimp only [PageArenaLayout.metaBase, PageArenaLayout.offDir, PageArenaLayout.itemBase,
    PageArenaLayout.nCap, PageArenaLayout.qBits, PageArenaLayout.offTail,
    PageArenaLayout.vBits, PageArenaLayout.w]
  decide

private def splitInitMem : ℕ → ℕ :=
  writePair 14 8 4 12 (Function.update (fun _ => 0) 10 2) 4 23 6

private theorem wellFormed_splitInitMem : Memory.WellFormed 12 ⟨splitInitMem, 30⟩ := by
  have hm : ∀ b, Fits 12 (Function.update (fun _ => 0) 10 2 b) := fun b => by
    by_cases hb : b = 10 <;> simp [Function.update, hb, Fits]
  exact ⟨by decide, fun a => (wellFormed_writePair (cfg := ⟨14, 8, 4, 12⟩)
    (s := ⟨Function.update (fun _ => 0) 10 2, 30⟩) ⟨by decide, hm⟩
    (by decide) (by decide)).mem_fits a⟩

example (i : Fin 14) : Fits 5 (WordEncoding.encode testSplitSmallL i) := by
  fin_cases i <;>
    exact by decide

theorem split_overlapping_mask_write_swap :
    let s₀ : Memory.State := ⟨splitInitMem, 30⟩
    let s₁ := (Memory.spec 12).clientState s₀ (slotIoWriteProg (testSplitL, (0, (9, 5))))
    let s₂ := (Memory.spec 12).clientState s₁ (slotIoWriteProg (testSplitL, (5, (11, 3))))
    let s₃ := (Memory.spec 12).clientState s₂ (slotIoSwapProg (testSplitL, (0, 4)))
    (Memory.spec 12).clientResult s₀ (slotIoReadProg (testSplitL, 4)) = (7, 6) ∧
    slotIoPairAt testSplitL s₃.mem 0 = (7, 6) ∧
    slotIoPairAt testSplitL s₃.mem 4 = (9, 5) ∧
    slotIoPairAt testSplitL s₃.mem 5 = (11, 3) := by
  intro s₀ s₁ s₂ s₃
  have hinv₀ : testSplitL.StateInv splitInitMem 8 := by
    unfold SlotIoLayout.StateInv SlotIoLayout.StateInvWithSlack testSplitL splitSlotIo
    rw [ite_eq_left rfl]
  have hr4 := (slotIoReadProg_framedTriple (s := s₀) (slack := 0) valid_testSplitL
    inFrontier_testSplitL hinv₀ (idx := 4) (by decide)).post.1
  have h4_init : slotIoPairAt testSplitL splitInitMem 4 = (7, 6) := by
    unfold slotIoPairAt splitPairRead SlotIoLayout.splitCfg testSplitL splitSlotIo splitInitMem
    have hm10 : writePair 14 8 4 12 (Function.update (fun _ => 0) 10 2) 4 23 6 10 = 2 :=
      writePair_outside (n := 8) (by decide) (by decide) _ fun ha => by omega
    simp only [hm10]
    rw [pairQuotAt_writePair_self (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]
    decide
  have hw0 := slotIoWriteProg_framedTriple (slack := 0) wellFormed_splitInitMem valid_testSplitL
    inFrontier_testSplitL hinv₀ (idx := 0) (q := 9) (v := 5) (by decide) (by decide) (by decide)
  obtain ⟨_, hwf1, hfr1, hinv1, hpairs1, _⟩ := hw0.post
  have hs₁ : (Memory.spec testSplitL.pgL.w).clientState s₀
      (slotIoWriteProg (testSplitL, (0, (9, 5)))) = s₁ := rfl
  rw [hs₁] at hwf1 hfr1 hinv1 hpairs1
  have hw5 := slotIoWriteProg_framedTriple (slack := 0) hwf1 valid_testSplitL
    (hfr1.symm ▸ inFrontier_testSplitL) hinv1 (idx := 5) (q := 11) (v := 3)
    (by decide) (by decide) (by decide)
  obtain ⟨_, hwf2, hfr2, hinv2, hpairs2, _⟩ := hw5.post
  have hs₂ : (Memory.spec testSplitL.pgL.w).clientState s₁
      (slotIoWriteProg (testSplitL, (5, (11, 3)))) = s₂ := rfl
  rw [hs₂] at hwf2 hfr2 hinv2 hpairs2
  have hsw := slotIoSwapProg_framedTriple (slack := 0) hwf2 valid_testSplitL
    (hfr2.symm ▸ hfr1.symm ▸ inFrontier_testSplitL) hinv2 (p₁ := 0) (p₂ := 4)
    (by decide) (by decide)
  obtain ⟨_, _, _, _, hpairs3, _⟩ := hsw.post
  have hs₃ : (Memory.spec testSplitL.pgL.w).clientState s₂
      (slotIoSwapProg (testSplitL, (0, 4))) = s₃ := rfl
  rw [hs₃] at hpairs3
  have h4_s2 : slotIoPairAt testSplitL s₂.mem 4 = (7, 6) := by
    rw [hpairs2 4 (by decide), ite_eq_right (by decide), hpairs1 4 (by decide),
      ite_eq_right (by decide), h4_init]
  have h0_s2 : slotIoPairAt testSplitL s₂.mem 0 = (9, 5) := by
    rw [hpairs2 0 (by decide), ite_eq_right (by decide), hpairs1 0 (by decide), ite_eq_left rfl]
  have h5_s2 : slotIoPairAt testSplitL s₂.mem 5 = (11, 3) := by
    rw [hpairs2 5 (by decide), ite_eq_left rfl]
  refine ⟨hr4.trans h4_init, ?_, ?_, ?_⟩
  · rw [hpairs3 0 (by decide), PhysSwap.apply_p₁, h4_s2]
  · rw [hpairs3 4 (by decide), PhysSwap.apply_p₂, h0_s2]
  · rw [hpairs3 5 (by decide), PhysSwap.apply_of_ne _ _ (by decide) (by decide), h5_s2]

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSlotIo
