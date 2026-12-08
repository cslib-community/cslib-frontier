/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaCoreProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PageArenaCoreProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, and `oneItemMem` from
`ResizableSuccinctWhpPageArenaBase` via plain `public import` to verify:
1. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of `pageInitDirBatchProg`
   initializing all `4` directory slots, plus `Memory.FramedTriple` round-trip of
   `pageSwapPhysPagesDirProg` swapping physical pages `0` and `2`.
2. Successive-batch composition of `pageInitTailBatchProg` across the `4 * pgB` switch (`cur = 127`
   then `cur = 128`) with nonzero `pageInitTailQbMod` (`32`), checking prefix preservation and
   inverse-residue owner updates.
3. `pageMaybeStartJobProg` launching `.demoteBuild false 0` (checking both header writes and
   decoded `PageJob`) and `pageSwapTailSlotsProg` swapping distinct `(q, v)` payloads and tail
   metadata.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaCore

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private theorem fits_initDir_testPgL (i : Fin 14) :
    Fits 12 (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ) ((testPgL, 0), 4) i) := by
  fin_cases i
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

theorem initDir_swapPhys_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageInitDirBatchProg ((testPgL, 0), 4))
    let s₂ := (Memory.spec 12).clientState s₁ (pageSwapPhysPagesDirProg (testPgL, (0, 2)))
    (extractPagePair testPgL s₂.mem).pageOf false 0 = 2 ∧
    (extractPagePair testPgL s₂.mem).pageOf false 2 = 0 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r)
      (out : Fin 1 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = oneItemMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ) ((testPgL, 0), 4) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageInitDirBatchProg ((testPgL, 0), 4)) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 12).clientState (memoryState fr x)
        (pageInitDirBatchProg ((testPgL, 0), 4)) ∧
      y.regs (out 0) = 4 ∧ y ≠ x := by
  intro s₁ s₂
  have hid := pageInitDirBatchProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL (cur := 0) (by decide) 4
  have hr1 : (Memory.spec 12).clientResult ⟨oneItemMem, 600⟩
      (pageInitDirBatchProg ((testPgL, 0), 4)) = min testPgL.maxPages (0 + 4) := hid.post.1
  have hwf1 : Memory.WellFormed testPgL.w s₁ := hid.post.2.1
  have hfr1 : s₁.frontier = 600 := hid.post.2.2.1
  have hdir1 : ∀ vp < testPgL.maxPages, 0 ≤ vp → vp < min testPgL.maxPages (0 + 4) →
      (extractPagePair testPgL s₁.mem).pageOf false vp = vp ∧
      (extractPagePair testPgL s₁.mem).pageOf true vp = 0 ∧
      (extractPagePair testPgL s₁.mem).ownerSide vp = false ∧
      (extractPagePair testPgL s₁.mem).ownerVp vp = vp := hid.post.2.2.2.1
  have hsw := pageSwapPhysPagesDirProg_framedTriple (L := testPgL) (s := s₁)
    hwf1 valid_testPgL (hfr1.symm ▸ inFrontier_testPgL) (p₁ := 0) (p₂ := 2)
    (by decide) (by decide)
    (by
      rw [(hdir1 0 (by decide) (by decide) (by decide)).2.2.2]
      decide)
    (by
      rw [(hdir1 2 (by decide) (by decide) (by decide)).2.2.2]
      decide)
  obtain ⟨_, _, _, hu2⟩ := hsw.post
  have hpo_pair :
      (extractPagePair testPgL s₂.mem).pageOf false 0 = 2 ∧
      (extractPagePair testPgL s₂.mem).pageOf false 2 = 0 := by
    have hs : extractPagePair testPgL s₂.mem = (extractPagePair testPgL s₁.mem).swapPhysPages 0 2 :=
      congrArg PageUnpermState.st hu2
    rw [hs]
    dsimp only [PagePairState.swapPhysPages]
    have ho0 := hdir1 0 (by decide) (by decide) (by decide)
    have ho2 := hdir1 2 (by decide) (by decide) (by decide)
    rw [ho0.2.2.1, ho2.2.2.1, ho0.2.2.2, ho2.2.2.2]
    exact ⟨by simp [Function.update], by simp [Function.update]⟩
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxsrc, hxout, hy, hmsy, hout⟩ :=
    runNativeBounded realizesBounded_pageInitDirBatch (w := 12) (fr := 600)
      (d := ((testPgL, 0), 4)) (xMem := oneItemMem) wellFormed_oneItemMem.frontier_fits
      wellFormed_oneItemMem.mem_fits fits_initDir_testPgL
      ⟨valid_testPgL, inFrontier_testPgL⟩ hid.validHistory
  have hms : memoryState fr x = ⟨oneItemMem, 600⟩ := Memory.State.ext hxmem hxfr
  have ho_eq : y.regs (out 0) = 4 := by
    have hr1_eq : (Memory.spec 12).clientResult ⟨oneItemMem, 600⟩
        (pageInitDirBatchProg ((testPgL, 0), 4)) = 4 := hr1.trans (by decide)
    have h := hout 0
    rw [hms, hr1_eq] at h
    exact h
  refine ⟨hpo_pair.1, hpo_pair.2, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxsrc, hy, hmsy,
    ho_eq, ?_⟩
  intro heq
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho_eq, hxout 0] at h
  exact (by decide : (4 : ℕ) ≠ 0) h

private def demoteMem : ℕ → ℕ :=
  Function.update oneItemMem 3 1

private theorem wellFormed_demoteMem : Memory.WellFormed 12 ⟨demoteMem, 600⟩ :=
  ⟨by decide, fun a => by
    dsimp only
    unfold demoteMem
    by_cases h3 : a = 3
    · simp [Fits, Function.update, h3]
    · rw [Function.update_of_ne h3]
      exact wellFormed_oneItemMem.mem_fits a⟩

private theorem readPacked_demoteMem {base idx : ℕ} (hb : 5 < base) :
    readPacked base 10 12 demoteMem idx = 0 := by
  unfold readPacked
  refine readBitSlice_zero ?_ ?_
  · rw [demoteMem, Function.update_of_ne (by omega), oneItemMem,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [demoteMem, Function.update_of_ne (by omega), oneItemMem,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem extractPagePair_of_zero_packed (m : ℕ → ℕ)
    (hdir : ∀ idx,
      readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w m idx = 0)
    (htail : ∀ idx,
      readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w m idx = 0) :
    extractPagePair testPgL m =
      { pageSize := m (testPgL.hdrBase + 2)
        fullPages := fun s => if s then m (testPgL.hdrBase + 4) else m (testPgL.hdrBase + 3)
        tailCount := fun s => if s then m (testPgL.hdrBase + 6) else m (testPgL.hdrBase + 5)
        tailHead := fun s => if s then m (testPgL.hdrBase + 8) else m (testPgL.hdrBase + 7)
        pageOf := fun _ _ => 0
        ownerSide := fun _ => false
        ownerVp := fun _ => 0
        tailRes := fun _ _ => 0
        tailOwnerSide := fun _ => false
        tailOwnerRing := fun _ => 0
        job := decodePageJob (m (testPgL.hdrBase + 9)) (m (testPgL.hdrBase + 10))
          (m (testPgL.hdrBase + 11)) } := by
  unfold extractPagePair
  congr 1
  · ext s vp
    split_ifs <;> simp [hdir]
  · ext P
    split_ifs <;> simp [hdir]
  · ext P
    split_ifs <;> simp [hdir]
  · ext s k
    split_ifs <;> simp [htail]
  · ext res
    split_ifs <;> simp [htail]
  · ext res
    split_ifs <;> simp [htail]

private theorem extractPagePair_demoteMem :
    extractPagePair testPgL demoteMem =
      { pageSize := 32
        fullPages := fun s => if s then 0 else 1
        tailCount := fun s => if s then 0 else 1
        tailHead := fun _ => 0
        pageOf := fun _ _ => 0
        ownerSide := fun _ => false
        ownerVp := fun _ => 0
        tailRes := fun _ _ => 0
        tailOwnerSide := fun _ => false
        tailOwnerRing := fun _ => 0
        job := .idle } := by
  rw [extractPagePair_of_zero_packed demoteMem
    (fun _ => readPacked_demoteMem (by decide)) (fun _ => readPacked_demoteMem (by decide))]
  congr 1
  ext s
  cases s <;> rfl

theorem maybeStartJob_demoteBuild_launch :
    ∃ m : ℕ → ℕ, Memory.WellFormed 12 ⟨m, 600⟩ ∧
      let s₁ := (Memory.spec 12).clientState ⟨m, 600⟩ (pageMaybeStartJobProg testPgL)
      (extractPagePair testPgL m).job = .idle ∧
      extractPageUnperm testPgL s₁.mem = ⟨(extractPagePair testPgL m).maybeStartJob, 0, 0, 0⟩ ∧
      (extractPagePair testPgL s₁.mem).job = .demoteBuild false 0 ∧
      s₁.mem (testPgL.hdrBase + 9) = 3 ∧
      s₁.mem (testPgL.hdrBase + 10) = 0 ∧
      s₁.mem (testPgL.hdrBase + 11) = 0 := by
  refine ⟨demoteMem, wellFormed_demoteMem, ?_⟩
  intro s₁
  have hst := extractPagePair_demoteMem
  have htc : ∀ side, (extractPagePair testPgL demoteMem).tailCount side < 4 * testPgL.pgB := by
    rw [hst]
    intro side
    cases side <;> decide
  have hps : (extractPagePair testPgL demoteMem).pageSize = testPgL.pgB := by
    rw [hst]
    rfl
  have hmp : (extractPagePair testPgL demoteMem).totalPages < testPgL.maxPages := by
    rw [hst]
    decide
  have hm := pageMaybeStartJobProg_framedTriple (L := testPgL) (s := ⟨demoteMem, 600⟩)
    wellFormed_demoteMem valid_testPgL inFrontier_testPgL htc hps hmp
  have hex : extractPageUnperm testPgL s₁.mem =
      ⟨(extractPagePair testPgL demoteMem).maybeStartJob, 0, 0, 0⟩ := hm.post.2.2.2
  have hjob : (extractPagePair testPgL s₁.mem).job = .demoteBuild false 0 := by
    have hsj : (extractPagePair testPgL demoteMem).maybeStartJob =
        { extractPagePair testPgL demoteMem with job := .demoteBuild false 0 } := by
      have hidle : (extractPagePair testPgL demoteMem).job = .idle := by rw [hst]
      rw [PagePairState.maybeStartJob_of_idle hidle, hst]
      simp [PagePairState.totalPages]
    have hst1 : extractPagePair testPgL s₁.mem =
        (extractPagePair testPgL demoteMem).maybeStartJob :=
      congrArg PageUnpermState.st hex
    rw [hst1, hsj]
  have hdec : decodePageJob (s₁.mem (testPgL.hdrBase + 9)) (s₁.mem (testPgL.hdrBase + 10))
      (s₁.mem (testPgL.hdrBase + 11)) = .demoteBuild false 0 := hjob
  unfold decodePageJob at hdec
  split_ifs at hdec with h1 h2 h3
  simp only [PageJob.demoteBuild.injEq, decide_eq_false_iff_not, not_not] at hdec
  exact ⟨by rw [hst], hex, hjob, h3, hdec.1, hdec.2⟩

private def twoTailHeaderMem : ℕ → ℕ :=
  Function.update (Function.update (fun _ => 0) 2 32) 5 2

private def twoTailMetaMem : ℕ → ℕ :=
  let m1 := writePacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
    twoTailHeaderMem 1 1
  writePacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w m1 (8 * 32 + 1) 2

private def twoTailMem : ℕ → ℕ :=
  writePair testPgL.itemBase testPgL.qBits testPgL.vBits testPgL.w
    (writePair testPgL.itemBase testPgL.qBits testPgL.vBits testPgL.w twoTailMetaMem 0 42 7) 1 19 13

private theorem wellFormed_twoTailMem : Memory.WellFormed 12 ⟨twoTailMem, 600⟩ := by
  have hwf0 : Memory.WellFormed 12 ⟨twoTailHeaderMem, 600⟩ := ⟨by decide, fun a => by
    unfold twoTailHeaderMem
    by_cases h5 : a = 5
    · simp [Fits, Function.update, h5]
    · by_cases h2 : a = 2 <;> simp [Fits, Function.update, h5, h2]⟩
  have hwf1 : Memory.WellFormed 12
      ⟨writePacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
        twoTailHeaderMem 1 1, 600⟩ := wellFormed_writePacked (by decide) hwf0
  have hwf2 : Memory.WellFormed 12 ⟨twoTailMetaMem, 600⟩ :=
    wellFormed_writePacked (by decide) hwf1
  let cfg : PairStreamCfg := ⟨testPgL.itemBase, testPgL.qBits, testPgL.vBits, testPgL.w⟩
  have hwf3 := wellFormed_writePair (cfg := cfg) (d := 0) (q := 42) (v := 7) hwf2
    (by decide) (by decide)
  exact wellFormed_writePair (cfg := cfg) (d := 1) (q := 19) (v := 13) hwf3
    (by decide) (by decide)

private theorem readPacked_twoTailHeaderMem {base idx : ℕ} (hb : 5 < base) :
    readPacked base 10 12 twoTailHeaderMem idx = 0 := by
  unfold readPacked
  refine readBitSlice_zero ?_ ?_
  · rw [twoTailHeaderMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [twoTailHeaderMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem twoTailMem_eq_meta {a : ℕ} (ha : a ∈ testPgL.metaSet) :
    twoTailMem a = twoTailMetaMem a := by
  have hnot : ¬(testPgL.itemBase ≤ a ∧ a < testPgL.itemBase +
      packedWords testPgL.nCap (testPgL.qBits + testPgL.vBits) testPgL.w) := by
    simpa [PageArenaLayout.itemSet] using Set.disjoint_right.mp valid_testPgL.disjoint_item_meta ha
  unfold twoTailMem
  rw [writePair_outside (by decide) (by decide) _ hnot,
    writePair_outside (by decide) (by decide) _ hnot]

private theorem twoTailMem_hdr {k : ℕ} (hk : k < 14) :
    twoTailMem (testPgL.hdrBase + k) = twoTailHeaderMem (testPgL.hdrBase + k) := by
  have hnt : ¬(testPgL.metaBase + testPgL.offTail ≤ testPgL.hdrBase + k ∧
      testPgL.hdrBase + k < testPgL.metaBase + testPgL.offTail +
        packedWords (16 * testPgL.pgB) testPgL.ptrB testPgL.w) := by
    simpa [PageArenaLayout.tailSet] using
      Set.disjoint_left.mp valid_testPgL.hdisjHdrTail ⟨Nat.le_add_right _ _, by omega⟩
  rw [twoTailMem_eq_meta (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))]
  unfold twoTailMetaMem
  rw [writePacked_outside (by decide) _ (by decide) _ hnt,
    writePacked_outside (by decide) _ (by decide) _ hnt]

private theorem twoTailMem_dir {a : ℕ} (ha : a ∈ testPgL.dirSet) :
    twoTailMem a = twoTailHeaderMem a := by
  have hnt : ¬(testPgL.metaBase + testPgL.offTail ≤ a ∧
      a < testPgL.metaBase + testPgL.offTail +
        packedWords (16 * testPgL.pgB) testPgL.ptrB testPgL.w) := fun h => by
    simp only [testPgL, PageArenaLayout.dirSet, Set.mem_Ico] at ha h
    have : packedWords (4 * 4) 10 12 = 16 := by decide
    omega
  rw [twoTailMem_eq_meta (Or.inl (Or.inr ha))]
  unfold twoTailMetaMem
  rw [writePacked_outside (by decide) _ (by decide) _ hnt,
    writePacked_outside (by decide) _ (by decide) _ hnt]

private theorem twoTailMem_readTail {j : ℕ} (hj : j < 16 * testPgL.pgB) :
    readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w twoTailMem j =
      if j = 8 * 32 + 1 then 2 else if j = 1 then 1 else 0 := by
  rw [readPacked_congr (w := testPgL.w) (mem₂ := twoTailMetaMem) (by decide)
    (fun a ha => twoTailMem_eq_meta (Or.inr ha)) hj]
  unfold twoTailMetaMem
  have h2 := congrFun (readPacked_writePacked_bounded
    (base := testPgL.metaBase + testPgL.offTail) (N := 16 * testPgL.pgB)
    (k := testPgL.ptrB) (w := testPgL.w) (by decide)
    (by decide : 8 * 32 + 1 < 16 * testPgL.pgB) (by decide : 2 < 2 ^ testPgL.ptrB)
    (writePacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
      twoTailHeaderMem 1 1)) j
  have h1 := congrFun (readPacked_writePacked_bounded
    (base := testPgL.metaBase + testPgL.offTail) (N := 16 * testPgL.pgB)
    (k := testPgL.ptrB) (w := testPgL.w) (by decide)
    (by decide : 1 < 16 * testPgL.pgB) (by decide : 1 < 2 ^ testPgL.ptrB) twoTailHeaderMem) j
  simp only [hj, ↓reduceIte, Function.update_apply] at h1 h2
  have hr0 : readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
      twoTailHeaderMem j = 0 := readPacked_twoTailHeaderMem (by decide)
  rw [h2, h1, hr0]

private theorem twoTailMem_readDir {j : ℕ} (hj : j < 4 * testPgL.maxPages) :
    readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w twoTailMem j = 0 := by
  rw [readPacked_congr (w := testPgL.w) (by decide) (fun _ h => twoTailMem_dir h) hj]
  exact readPacked_twoTailHeaderMem (base := testPgL.metaBase + testPgL.offDir) (idx := j)
    (by decide)

private theorem twoTailMem_tail_fields :
    (extractPagePair testPgL twoTailMem).tailRes =
      (fun s k => if s = false ∧ k = 1 then 1 else 0) ∧
    (extractPagePair testPgL twoTailMem).tailOwnerSide = (fun _ => false) ∧
    (extractPagePair testPgL twoTailMem).tailOwnerRing = Function.update (fun _ => 0) 1 1 := by
  unfold extractPagePair
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext s k
    by_cases hk : k < 4 * testPgL.pgB
    · simp only [hk, ↓reduceIte]
      rw [twoTailMem_readTail (by cases s <;> dsimp only [Bool.rec] <;> omega),
        show testPgL.pgB = 32 from rfl]
      have hk128 : k < 128 := hk
      cases s
      · change (if 4 * 32 * 0 + k = 8 * 32 + 1 then 2
          else if 4 * 32 * 0 + k = 1 then 1 else 0) = _
        by_cases h1 : k = 1 <;> simp [h1, show k ≠ 8 * 32 + 1 by omega]
      · change (if 4 * 32 * 1 + k = 8 * 32 + 1 then 2
          else if 4 * 32 * 1 + k = 1 then 1 else 0) = _
        simp [show 4 * 32 * 1 + k ≠ 8 * 32 + 1 by omega, show 4 * 32 * 1 + k ≠ 1 by omega]
    · by_cases h1 : s = false ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd (by decide : 1 < 4 * testPgL.pgB) hk
      · simp [hk, h1]
  · ext res
    by_cases hr : res < 8 * testPgL.pgB
    · simp only [hr, ↓reduceIte]
      rw [twoTailMem_readTail (by omega), show testPgL.pgB = 32 from rfl]
      split_ifs
      · rfl
      · exfalso
        omega
      · rfl
    · simp [hr]
  · ext res
    by_cases hr : res < 8 * testPgL.pgB
    · simp only [hr, ↓reduceIte]
      rw [twoTailMem_readTail (by omega)]
      by_cases h1 : res = 1
      · subst h1
        simp [testPgL, Function.update]
      · simp only [Function.update_of_ne h1, show testPgL.pgB = 32 from rfl]
        split_ifs <;> omega
    · by_cases h1 : res = 1
      · subst h1
        exact absurd (by decide : 1 < 8 * testPgL.pgB) hr
      · simp [hr, Function.update_of_ne h1]

private theorem extractPagePair_twoTailMem :
    extractPagePair testPgL twoTailMem =
      { pageSize := 32
        fullPages := fun _ => 0
        tailCount := fun s => if s then 0 else 2
        tailHead := fun _ => 0
        pageOf := fun _ _ => 0
        ownerSide := fun _ => false
        ownerVp := fun _ => 0
        tailRes := fun s k => if s = false ∧ k = 1 then 1 else 0
        tailOwnerSide := fun _ => false
        tailOwnerRing := Function.update (fun _ => 0) 1 1
        job := .idle } := by
  obtain ⟨htr, htos, htor⟩ := twoTailMem_tail_fields
  unfold extractPagePair at htr htos htor ⊢
  dsimp only at htr htos htor
  rw [PagePairState.mk.injEq]
  refine ⟨(twoTailMem_hdr (k := 2) (by decide)).trans (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, htr, htos, htor, ?_⟩
  · ext s
    cases s
    · exact (twoTailMem_hdr (k := 3) (by decide)).trans (by decide)
    · exact (twoTailMem_hdr (k := 4) (by decide)).trans (by decide)
  · ext s
    cases s
    · exact (twoTailMem_hdr (k := 5) (by decide)).trans (by decide)
    · exact (twoTailMem_hdr (k := 6) (by decide)).trans (by decide)
  · ext s
    cases s
    · exact (twoTailMem_hdr (k := 7) (by decide)).trans (by decide)
    · exact (twoTailMem_hdr (k := 8) (by decide)).trans (by decide)
  · ext s vp
    by_cases hvp : vp < testPgL.maxPages
    · have hb : Bool.rec (0 : ℕ) 1 s ≤ 1 := by cases s <;> decide
      simp only [hvp, ↓reduceIte]
      rw [twoTailMem_readDir (j := 4 * vp + Bool.rec 0 1 s) (by omega)]
    · simp [hvp]
  · ext P
    by_cases hP : P < testPgL.maxPages
    · simp only [hP, ↓reduceIte]
      rw [twoTailMem_readDir (j := 4 * P + 2) (by omega)]
      decide
    · simp [hP]
  · ext P
    by_cases hP : P < testPgL.maxPages
    · simp only [hP, ↓reduceIte]
      rw [twoTailMem_readDir (j := 4 * P + 3) (by omega)]
    · simp [hP]
  · rw [twoTailMem_hdr (k := 9) (by decide)]
    simp [twoTailHeaderMem, testPgL, decodePageJob]

private theorem pagePairValid_twoTailMem : (extractPagePair testPgL twoTailMem).Valid := by
  rw [extractPagePair_twoTailMem]
  refine
    { pageSize_pos := by decide
      tailCount_lt := fun s => by cases s <;> decide
      tailHead_lt := fun s => by cases s <;> decide
      page_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
      owner_pageOf := fun _ _ h => absurd h (Nat.not_lt_zero _)
      pageOf_owner := fun _ h => absurd h (Nat.not_lt_zero _)
      tailRes_lt := fun _ _ _ => by
        dsimp only [PagePairState.ringSlot, circOffset]
        split_ifs <;> decide
      tail_lt := fun s t ht => by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl <;> (
            simp only [PagePairState.tailPhys, PagePairState.totalPages, PagePairState.totalItems,
              PagePairState.virtLen, denseOfCirc, PagePairState.ringSlot]
            decide)
        · exact absurd ht (Nat.not_lt_zero _)
      owner_tail := fun s t ht => by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl <;> (
            simp only [PagePairState.ringSlot, Function.update]
            decide)
        · exact absurd ht (Nat.not_lt_zero _)
      tail_owner := fun p hlo hhi => by
        dsimp only [PagePairState.totalItems, PagePairState.virtLen,
          PagePairState.totalPages] at hlo hhi
        simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi
        have hp01 : p = 0 ∨ p = 1 := by omega
        rcases hp01 with rfl | rfl
        · exact ⟨by decide, by decide, by
            simp only [PagePairState.tailPhys, PagePairState.totalPages, PagePairState.ringSlot,
              denseOfCirc, circOffset]
            decide⟩
        · exact ⟨by decide, by decide, by
            simp only [PagePairState.tailPhys, PagePairState.totalPages, PagePairState.ringSlot,
              denseOfCirc, circOffset]
            decide⟩ }

private theorem twoTailMem_pairs :
    arenaPairAt testPgL twoTailMem 0 = (42, 7) ∧
    arenaPairAt testPgL twoTailMem 1 = (19, 13) := by
  refine ⟨?_, ?_⟩ <;> unfold arenaPairAt twoTailMem
  · rw [pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]
  · rw [pairQuotAt_writePair_self (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]

theorem swapTailSlots_distinct_payloads :
    ∃ m : ℕ → ℕ, Memory.WellFormed 12 ⟨m, 600⟩ ∧
      arenaPairAt testPgL m 0 = (42, 7) ∧
      arenaPairAt testPgL m 1 = (19, 13) ∧
      let s₁ := (Memory.spec 12).clientState ⟨m, 600⟩ (pageSwapTailSlotsProg (testPgL, (0, 1)))
      arenaPairAt testPgL s₁.mem 0 = (19, 13) ∧
      arenaPairAt testPgL s₁.mem 1 = (42, 7) ∧
      (extractPagePair testPgL s₁.mem).tailRes false 0 = 1 ∧
      (extractPagePair testPgL s₁.mem).tailRes false 1 = 0 ∧
      (extractPagePair testPgL s₁.mem).tailOwnerRing 0 = 1 ∧
      (extractPagePair testPgL s₁.mem).tailOwnerRing 1 = 0 := by
  refine ⟨twoTailMem, wellFormed_twoTailMem, twoTailMem_pairs.1, twoTailMem_pairs.2, ?_⟩
  intro s₁
  have hst := extractPagePair_twoTailMem
  have hps : (extractPagePair testPgL twoTailMem).pageSize = testPgL.pgB := by
    rw [hst]
    rfl
  have hti : (extractPagePair testPgL twoTailMem).totalItems ≤ testPgL.nCap := by
    rw [hst]
    dsimp only [PagePairState.totalItems, PagePairState.virtLen]
    decide
  have h0lo : (extractPagePair testPgL twoTailMem).totalPages * testPgL.pgB ≤ 0 := by
    rw [hst]
    decide
  have h0hi : 0 < (extractPagePair testPgL twoTailMem).totalItems := by
    rw [hst]
    dsimp only [PagePairState.totalItems, PagePairState.virtLen]
    decide
  have h1lo : (extractPagePair testPgL twoTailMem).totalPages * testPgL.pgB ≤ 1 := by
    rw [hst]
    decide
  have h1hi : 1 < (extractPagePair testPgL twoTailMem).totalItems := by
    rw [hst]
    dsimp only [PagePairState.totalItems, PagePairState.virtLen]
    decide
  have hsw := pageSwapTailSlotsProg_framedTriple (L := testPgL) (s := ⟨twoTailMem, 600⟩)
    wellFormed_twoTailMem valid_testPgL inFrontier_testPgL pagePairValid_twoTailMem hps hti
    (p₁ := 0) (p₂ := 1) h0lo h0hi h1lo h1hi
  obtain ⟨_, _, _, hu1, har1⟩ := hsw.post
  have hs0 : arenaPairAt testPgL s₁.mem 0 = (19, 13) := (har1 0 (by decide)).trans (by
    rw [congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ (by decide : (0 : ℕ) ≠ 1)),
      applySwaps_cons, applySwaps_nil, PhysSwap.apply_p₁]
    exact twoTailMem_pairs.2)
  have hs1 : arenaPairAt testPgL s₁.mem 1 = (42, 7) := (har1 1 (by decide)).trans (by
    rw [congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ (by decide : (0 : ℕ) ≠ 1)),
      applySwaps_cons, applySwaps_nil, PhysSwap.apply_p₂]
    exact twoTailMem_pairs.1)
  have hex : extractPagePair testPgL s₁.mem =
      ((extractPagePair testPgL twoTailMem).swapTailSlots 0 1).1 :=
    congrArg PageUnpermState.st hu1
  rw [hex, congrArg Prod.fst (PagePairState.swapTailSlots_of_ne _ (by decide : (0 : ℕ) ≠ 1)), hst]
  exact ⟨hs0, hs1, by decide, by decide, by simp [Function.update], by simp [Function.update]⟩

private def testPgLBig : PageArenaLayout :=
  { testPgL with maxPages := 6, nCap := 128, offTail := 24, itemBase := 473 }

private theorem valid_testPgLBig : testPgLBig.Valid 12 where
  hwEq := rfl
  hptrB := by decide
  hqBits := by decide
  hvBits := by decide
  hpgB := by decide
  hpgTail := by decide
  hmaxPages := by decide
  hmaxPagesCap := by decide
  hnCapPages := by decide
  hnCapFit := by decide
  hdisjHdrDir := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testPgLBig, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.dirSet,
      Set.mem_Ico] at h1 h2
    have : packedWords (4 * 6) 10 12 = 22 := by decide
    omega
  hdisjHdrTail := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testPgLBig, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.tailSet,
      Set.mem_Ico] at h1 h2
    have : packedWords (16 * 32) 10 12 = 429 := by decide
    omega
  hdisjHdrItem := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testPgLBig, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.itemSet,
      Set.mem_Ico] at h1 h2
    have : packedWords 128 (8 + 4) 12 = 130 := by decide
    omega
  hdirTail := by decide
  htailItem := by decide

private theorem inFrontier_testPgLBig : testPgLBig.inFrontier 700 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem initTailBatch_boundary_switch :
    let L : PageArenaLayout :=
      { testPgL with maxPages := 6, nCap := 128, offTail := 24, itemBase := 473 }
    let s₀ : Memory.State := ⟨fun _ => 0, 700⟩
    let s₁ := (Memory.spec 12).clientState s₀ (pageInitTailBatchProg (((L, 80), 127), 1))
    let s₂ := (Memory.spec 12).clientState s₁ (pageInitTailBatchProg (((L, 80), 128), 1))
    pageInitTailQbMod L 80 = 32 ∧
    (Memory.spec 12).clientResult s₀ (pageInitTailBatchProg (((L, 80), 127), 1)) = 128 ∧
    (Memory.spec 12).clientResult s₁ (pageInitTailBatchProg (((L, 80), 128), 1)) = 129 ∧
    (extractPagePair L s₂.mem).tailRes false 127 = 159 ∧
    (extractPagePair L s₂.mem).tailRes true 127 = 159 ∧
    (extractPagePair L s₂.mem).tailOwnerRing 127 = 95 ∧
    (extractPagePair L s₂.mem).tailOwnerRing 128 = 96 := by
  intro L s₀ s₁ s₂
  have hwf0 : Memory.WellFormed 12 s₀ := ⟨by decide, fun _ => Nat.two_pow_pos _⟩
  have hqb : pageInitTailQbMod testPgLBig 80 = 32 := by decide
  have hb1 := pageInitTailBatchProg_framedTriple (L := testPgLBig) (s := s₀) hwf0 valid_testPgLBig
    inFrontier_testPgLBig (n₀ := 80) (by decide) (cur := 127) (by decide) 1
  have hb2 := pageInitTailBatchProg_framedTriple (L := testPgLBig) (s := s₁) hb1.post.2.1
    valid_testPgLBig (hb1.post.2.2.1.symm ▸ inFrontier_testPgLBig) (n₀ := 80) (by decide)
    (cur := 128) (by decide) 1
  have hres127 := hb1.post.2.2.2.1 127 (by decide) (by decide)
  have hown127 := (hb1.post.2.2.2.2.1 127 (by decide) (by decide)).2
  have hpres_tr := hb2.post.2.2.2.2.2.1 127 (by decide) (Or.inl (by decide))
  have hpres_to := (hb2.post.2.2.2.2.2.2 127 (by decide) (Or.inl (by decide))).2
  have hown128 := (hb2.post.2.2.2.2.1 128 (by decide) (by decide)).2
  rw [hqb] at hres127 hown127 hown128
  exact ⟨hqb, hb1.post.1.trans (by decide), hb2.post.1.trans (by decide),
    (hpres_tr false).trans (hres127 false), (hpres_tr true).trans (hres127 true),
    hpres_to.trans hown127, hown128⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaCore

end
