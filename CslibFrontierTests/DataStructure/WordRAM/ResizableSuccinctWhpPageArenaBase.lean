/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PageArenaBaseProg`

Exercises `PageArenaBaseProg` via plain `public import`:
1. Ground-term `PageArenaLayout.Valid 12`, `PageArenaLayout.inFrontier 600`, and `WordEncoding`
   fits (`12` words) for `testPgL`.
2. Concrete empty-plus-one-tail `PageUnpermState.InvWithSlack 0` witness `oneItemMem` and
   `extractPageUnperm_congr` invariance outside `testPgL.metaSet`.
3. End-to-end `pageWriteVirtBoundedProg` followed by a stub-rejecting native compiled Word-RAM
   `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` witness for `pageReadVirtBoundedProg` via
   `runNativeBounded`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-- Ground-term 12-bit `PageArenaLayout` (`pgB = 32`, `ptrB = 10`, `maxPages = 4`, `nCap = 64`,
header `[0, 14)`, directory `[20, 36)`, tail `[36, 465)`, items `[465, 531)`). -/
@[expose] def testPgL : PageArenaLayout where
  w := 12
  qBits := 8
  vBits := 4
  ptrB := 10
  pgB := 32
  maxPages := 4
  nCap := 64
  metaBase := 20
  hdrBase := 0
  offDir := 0
  offTail := 16
  itemBase := 465

/-- Ground-term `PageArenaLayout.Valid 12` witness for `testPgL`. -/
theorem valid_testPgL : testPgL.Valid 12 where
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
    simp only [testPgL, PageArenaLayout.hdrSet, PageArenaLayout.dirSet, Set.mem_Ico] at h1 h2
    have hpw : packedWords (4 * 4) 10 12 = 16 := by decide
    omega
  hdisjHdrTail := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testPgL, PageArenaLayout.hdrSet, PageArenaLayout.tailSet, Set.mem_Ico] at h1 h2
    have hpw : packedWords (16 * 32) 10 12 = 429 := by decide
    omega
  hdisjHdrItem := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testPgL, PageArenaLayout.hdrSet, PageArenaLayout.itemSet, Set.mem_Ico] at h1 h2
    have hpw : packedWords 64 (8 + 4) 12 = 66 := by decide
    omega
  hdirTail := by decide
  htailItem := by decide

theorem inFrontier_testPgL : testPgL.inFrontier 600 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem fits_testPgL (i : Fin 12) : Fits 12 (WordEncoding.encode testPgL i) := by
  fin_cases i <;> decide

/-- Ground memory image with `pageSize = 32` at slot `2` and `tailCount false = 1` at slot `5`. -/
@[expose] def oneItemMem : ℕ → ℕ :=
  Function.update (Function.update (fun _ => 0) 2 32) 5 1

theorem wellFormed_oneItemMem : Memory.WellFormed 12 ⟨oneItemMem, 600⟩ :=
  ⟨by decide, fun a => by
    unfold oneItemMem
    by_cases h5 : a = 5
    · simp [Fits, Function.update, h5]
    · by_cases h2 : a = 2 <;> simp [Fits, Function.update, h5, h2]⟩

private theorem readPacked_oneItemMem {base idx : ℕ} (hb : 5 < base) :
    readPacked base 10 12 oneItemMem idx = 0 := by
  unfold readPacked
  refine readBitSlice_zero ?_ ?_
  · rw [oneItemMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [oneItemMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem extractPagePair_oneItemMem :
    extractPagePair testPgL oneItemMem =
      { pageSize := 32
        fullPages := fun _ => 0
        tailCount := fun s => if s then 0 else 1
        tailHead := fun _ => 0
        pageOf := fun _ _ => 0
        ownerSide := fun _ => false
        ownerVp := fun _ => 0
        tailRes := fun _ _ => 0
        tailOwnerSide := fun _ => false
        tailOwnerRing := fun _ => 0
        job := .idle } := by
  have hdir : ∀ idx, readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w
      oneItemMem idx = 0 := fun _ => readPacked_oneItemMem (by decide)
  have htail : ∀ idx, readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
      oneItemMem idx = 0 := fun _ => readPacked_oneItemMem (by decide)
  unfold extractPagePair
  congr 1
  · ext s; cases s <;> rfl
  · ext s; cases s <;> rfl
  · ext s vp; split_ifs <;> simp [hdir]
  · ext P; split_ifs <;> simp [hdir]
  · ext P; split_ifs <;> simp [hdir]
  · ext s k; split_ifs <;> simp [htail]
  · ext res; split_ifs <;> simp [htail]
  · ext res; split_ifs <;> simp [htail]

private theorem pagePairValid_oneItemMem :
    (extractPagePair testPgL oneItemMem).Valid := by
  rw [extractPagePair_oneItemMem]
  refine
    { pageSize_pos := by decide
      tailCount_lt := fun s => by cases s <;> decide
      tailHead_lt := fun s => by cases s <;> decide
      page_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
      owner_pageOf := fun _ _ h => absurd h (Nat.not_lt_zero _)
      pageOf_owner := fun _ h => absurd h (Nat.not_lt_zero _)
      tailRes_lt := fun _ _ _ => Nat.zero_lt_succ _
      tail_lt := fun s t ht => by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have ht0 : t = 0 := by omega
          subst ht0
          dsimp only [PagePairState.tailPhys, PagePairState.totalPages,
            PagePairState.totalItems, PagePairState.virtLen, denseOfCirc]
          rw [ite_eq_right (by decide : 8 * 32 ≠ 0)]
          decide
        · exact absurd ht (Nat.not_lt_zero _)
      owner_tail := fun s t ht => by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have ht0 : t = 0 := by omega
          subst ht0
          exact ⟨rfl, rfl⟩
        · exact absurd ht (Nat.not_lt_zero _)
      tail_owner := fun p hlo hhi => by
        dsimp only [PagePairState.totalItems, PagePairState.virtLen,
          PagePairState.totalPages] at hlo hhi
        simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi
        have hp0 : p = 0 := by omega
        subst hp0
        refine ⟨by decide, by decide, ?_⟩
        dsimp only [PagePairState.tailPhys, PagePairState.totalPages, PagePairState.ringSlot,
          denseOfCirc, circOffset]
        rw [ite_eq_right (by decide : 8 * 32 ≠ 0)] }

theorem inv_oneItemMem : (extractPageUnperm testPgL oneItemMem).InvWithSlack 0 := by
  have hu : extractPageUnperm testPgL oneItemMem =
      PageUnpermState.ofPagePair (extractPagePair testPgL oneItemMem) := rfl
  have hwb : (extractPagePair testPgL oneItemMem).WellBalanced :=
    { valid := pagePairValid_oneItemMem
      pageSize_ge := by rw [extractPagePair_oneItemMem]
      jobValid := by rw [extractPagePair_oneItemMem]; trivial
      slack_le := by decide
      pot_bound := by
        rw [extractPagePair_oneItemMem]
        dsimp only [PagePairState.phi, PagePairState.dev]
        rw [ite_eq_left rfl]
        decide
      side_bound := by rw [extractPagePair_oneItemMem]; trivial }
  rw [hu]
  exact PageUnpermState.valid_ofPagePair hwb

theorem extractPageUnperm_congr_outside :
    extractPageUnperm testPgL (Function.update oneItemMem 15 99) =
      extractPageUnperm testPgL oneItemMem :=
  extractPageUnperm_congr (by decide) fun a ha =>
    Function.update_of_ne (fun heq => by
      subst heq
      simp only [testPgL, PageArenaLayout.metaSet, PageArenaLayout.hdrSet, PageArenaLayout.dirSet,
        PageArenaLayout.tailSet, Set.mem_union, Set.mem_Ico] at ha
      rcases ha with (h | h) | h <;> omega) 99 oneItemMem

private theorem fits_pair_testPgL (i : Fin 14) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)) (testPgL, (0, 0)) i) := by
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

theorem virt_write_read_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageWriteVirtBoundedProg (testPgL, ((0, 0), (42, 7))))
    (extractPageUnperm testPgL s₁.mem).virtAt (arenaPairAt testPgL s₁.mem) false 0 = (42, 7) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r)
      (out : Fin 2 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₁.mem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)) (testPgL, (0, 0)) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageReadVirtBoundedProg (testPgL, (0, 0))) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 12).clientState (memoryState fr x)
        (pageReadVirtBoundedProg (testPgL, (0, 0))) ∧
      y.regs (out 0) = 42 ∧ y.regs (out 1) = 7 ∧ y ≠ x := by
  intro s₁
  have hvl : 0 < (extractPagePair testPgL oneItemMem).virtLen false := by
    rw [extractPagePair_oneItemMem]
    dsimp only [PagePairState.virtLen]
    decide
  have hps : (extractPagePair testPgL oneItemMem).pageSize = testPgL.pgB := by
    rw [extractPagePair_oneItemMem]
    rfl
  have hti : (extractPagePair testPgL oneItemMem).totalItems ≤ testPgL.nCap := by
    rw [extractPagePair_oneItemMem]
    dsimp only [PagePairState.totalItems, PagePairState.virtLen, PagePairState.totalPages]
    decide
  have hwp := pageWriteVirtBoundedProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL inv_oneItemMem hps hti false
    (q := 42) (v := 7) hvl (by decide) (by decide)
  obtain ⟨_, hwf1, hfr1, hu1, hvirt1⟩ := hwp.post
  have hs₁ : (Memory.spec testPgL.w).clientState ⟨oneItemMem, 600⟩
      (pageWriteVirtBoundedProg (testPgL, ((if false then 1 else 0, 0), (42, 7)))) = s₁ := rfl
  rw [hs₁] at hwf1 hfr1 hu1 hvirt1
  have hwf1' : Memory.WellFormed 12 s₁ := hwf1
  have hfr1' : s₁.frontier = 600 := hfr1
  have hres1 := hvirt1 false 0 hvl
  simp only [and_self, ↓reduceIte] at hres1
  have hp : extractPagePair testPgL s₁.mem = extractPagePair testPgL oneItemMem :=
    congrArg PageUnpermState.st hu1
  have hrp := pageReadVirtBoundedProg_framedTriple (L := testPgL) (s := s₁)
    valid_testPgL (hfr1'.symm ▸ inFrontier_testPgL) (hu1 ▸ inv_oneItemMem)
    (hp ▸ hps) (hp ▸ hti) false (hp ▸ hvl)
  have hrp_eq : (Memory.spec testPgL.w).clientResult s₁
      (pageReadVirtBoundedProg (testPgL, (if false then 1 else 0, 0))) =
      (Memory.spec 12).clientResult s₁ (pageReadVirtBoundedProg (testPgL, (0, 0))) := rfl
  have hs₁' : (⟨s₁.mem, 600⟩ : Memory.State) = s₁ := Memory.State.ext rfl hfr1'.symm
  have hvh' : (Memory.spec 12).ValidHistory ⟨s₁.mem, 600⟩
      ((Memory.spec 12).clientHistory ⟨s₁.mem, 600⟩ (pageReadVirtBoundedProg (testPgL, (0, 0)))) :=
    hs₁'.symm ▸ hrp.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxsrc, hxout, hy, hmsy, hout⟩ :=
    runNativeBounded realizesBounded_pageReadVirt (w := 12) (fr := 600)
      (d := (testPgL, (0, 0))) (xMem := s₁.mem) (hfr1' ▸ hwf1'.frontier_fits) hwf1'.mem_fits
      fits_pair_testPgL ⟨valid_testPgL, inFrontier_testPgL⟩ hvh'
  have hms : memoryState fr x = s₁ := Memory.State.ext hxmem (hxfr.trans hfr1'.symm)
  have hpost1 : (Memory.spec 12).clientResult s₁ (pageReadVirtBoundedProg (testPgL, (0, 0))) =
      (42, 7) := hrp_eq ▸ hrp.post.1.trans hres1
  have ho0 : y.regs (out 0) = 42 := by
    have h := hout 0
    rw [hms, hpost1] at h
    exact h
  have ho1 : y.regs (out 1) = 7 := by
    have h := hout 1
    rw [hms, hpost1] at h
    exact h
  refine ⟨hres1, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxsrc, hy, hmsy, ho0, ho1,
    fun heq => ?_⟩
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho0, hxout 0] at h
  exact (by decide : (42 : ℕ) ≠ 0) h

private example : WordEncoding.encode (α := PageArenaLayout) testPgL = encPageArenaLayout testPgL :=
  rfl

private example (s : Memory.State) :
    memoryCost (pageReadPageOfProg (testPgL, (0, testPgL.maxPages))) s = 0 ∧
    memoryCost (pageToPhysBoundedProg (testPgL, (0, 0))) s ≤ 14 ∧
    memoryCost (pageTailPhysBoundedProg (testPgL, (0, 0))) s ≤ 7 ∧
    memoryCost (pageReadPageOfProg (testPgL, (0, 0))) s ≤ 2 :=
  ⟨by rw [show pageReadPageOfProg (testPgL, (0, testPgL.maxPages)) = pure 0 from rfl]
      exact memoryCost_pure 0 s,
    memoryCost_pageToPhysBoundedProg_le _ s,
    memoryCost_pageTailPhysBoundedProg_le _ s, memoryCost_pageReadPageOfProg_le _ s⟩

private example :
    pageSwapPhysProg (testPgL, (testPgL.nCap, 0)) = pure () ∧
    pageReadOwnerProg (testPgL, testPgL.maxPages) = pure (0, 0) ∧
    pageReadTailResProg (testPgL, (0, 4 * testPgL.pgB)) = pure 0 ∧
    pageReadTailOwnerProg (testPgL, 8 * testPgL.pgB) = pure (0, 0) ∧
    pageWritePageOfProg ((testPgL, (0, testPgL.maxPages)), 0) = pure () ∧
    pageWriteOwnerProg ((testPgL, testPgL.maxPages), (0, 0)) = pure () ∧
    pageWriteTailResProg ((testPgL, (0, 4 * testPgL.pgB)), 0) = pure () ∧
    pageWriteTailOwnerProg ((testPgL, 8 * testPgL.pgB), (0, 0)) = pure () ∧
    pageReadScalarPairProg (0, 1) = (do let x ← Memory.read 0; let y ← Memory.read 1; pure (x, y)) ∧
    pageWriteScalarTripleProg ((0, (1, 2)), (3, (4, 5))) =
      (do Memory.write 0 3; Memory.write 1 4; Memory.write 2 5) ∧
    pageReadVirtBoundedProg (testPgL, (0, 0)) =
      (do
        let p ← pageToPhysBoundedProg (testPgL, (0, 0))
        if p < testPgL.nCap then readPairGenProg (testPgL.pairCfg, p) else pure (0, 0)) ∧
    pageWriteVirtBoundedProg (testPgL, ((0, 0), (1, 2))) =
      (do
        let p ← pageToPhysBoundedProg (testPgL, (0, 0))
        if p < testPgL.nCap then writePairGenProg ((testPgL.pairCfg, p), (1, 2)) else pure ()) ∧
    (∃ k, pageTailPhysBoundedProg (testPgL, (0, 0)) =
      pageReadScalarPairProg (testPgL.hdrBase + 3, testPgL.hdrBase + 4) >>= k) ∧
    (∃ k, pageToPhysBoundedProg (testPgL, (0, 0)) =
      pageReadScalarPairProg (testPgL.hdrBase + 3, testPgL.hdrBase + 4) >>= k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

private example :
    (Memory.spec 0).clientResult ⟨oneItemMem, 600⟩ (pageTailPhysBoundedProg (testPgL, (0, 0))) =
      (extractPagePair testPgL oneItemMem).tailPhys false 0 :=
  pageTailPhysBoundedProg_eq valid_testPgL pagePairValid_oneItemMem
    (by rw [extractPagePair_oneItemMem]; rfl)
    (by
      rw [extractPagePair_oneItemMem]
      dsimp only [PagePairState.totalItems, PagePairState.virtLen, PagePairState.totalPages]
      decide)
    false (by rw [extractPagePair_oneItemMem]; decide)

private example :
    extractPageUnperm testPgL (Function.update oneItemMem 13 99) =
      extractPageUnperm testPgL oneItemMem := by
  have h13 : ∀ k < 13, Function.update oneItemMem 13 99 (testPgL.hdrBase + k) =
      oneItemMem (testPgL.hdrBase + k) := fun k hk =>
    Function.update_of_ne (by dsimp only [testPgL]; omega) _ _
  have hdir : ∀ d < 4 * testPgL.maxPages,
      readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w
        (Function.update oneItemMem 13 99) d =
      readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w oneItemMem d :=
    fun _ hd => readPacked_congr (by decide)
      (fun a ha => Function.update_of_ne (by
        simp only [testPgL] at ha
        omega) _ _) hd
  have htail : ∀ t < 16 * testPgL.pgB,
      readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
        (Function.update oneItemMem 13 99) t =
      readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w oneItemMem t :=
    fun _ ht => readPacked_congr (by decide)
      (fun a ha => Function.update_of_ne (by
        simp only [testPgL] at ha
        omega) _ _) ht
  have hjb : (extractPagePair testPgL (Function.update oneItemMem 13 99)).job =
      (extractPagePair testPgL oneItemMem).job := by
    unfold extractPagePair
    rw [h13 9 (by decide), h13 10 (by decide), h13 11 (by decide)]
  exact extractPageUnperm_of_job (fun k hk _ _ _ => h13 k hk) hdir htail hjb

private example :
    (Memory.spec 0).clientResult ⟨oneItemMem, 600⟩
        (pageReadTailOwnerProg (testPgL, 8 * testPgL.pgB)) = (0, 0) ∧
    Memory.FramedTriple testPgL.w ⟨oneItemMem, 600⟩
        (pageReadPageOfProg (testPgL, (0, testPgL.maxPages))) 2 ∅
        (fun r t => r = (extractPagePair testPgL oneItemMem).pageOf false testPgL.maxPages ∧
          t = ⟨oneItemMem, 600⟩) ∧
    Memory.FramedTriple testPgL.w ⟨oneItemMem, 600⟩
        (pageReadOwnerProg (testPgL, testPgL.maxPages)) 4 ∅
        (fun r t => r = (if (extractPagePair testPgL oneItemMem).ownerSide testPgL.maxPages then 1
          else 0, (extractPagePair testPgL oneItemMem).ownerVp testPgL.maxPages) ∧
          t = ⟨oneItemMem, 600⟩) ∧
    Memory.FramedTriple testPgL.w ⟨oneItemMem, 600⟩
        (pageReadTailResProg (testPgL, (0, 4 * testPgL.pgB))) 2 ∅
        (fun r t => r = (extractPagePair testPgL oneItemMem).tailRes false (4 * testPgL.pgB) ∧
          t = ⟨oneItemMem, 600⟩) ∧
    Memory.FramedTriple testPgL.w ⟨oneItemMem, 600⟩
        (pageReadTailOwnerProg (testPgL, 8 * testPgL.pgB)) 2 ∅
        (fun r t => r = (if (extractPagePair testPgL oneItemMem).tailOwnerSide (8 * testPgL.pgB)
          then 1 else 0, (extractPagePair testPgL oneItemMem).tailOwnerRing (8 * testPgL.pgB)) ∧
          t = ⟨oneItemMem, 600⟩) ∧
    Memory.FramedTriple testPgL.w ⟨oneItemMem, 600⟩
        (pageSwapPhysProg (testPgL, (testPgL.nCap, 0))) 24 testPgL.itemSet
        (fun r t => r = () ∧ Memory.WellFormed testPgL.w t ∧
          t = (Memory.spec 0).clientState ⟨oneItemMem, 600⟩
            (pageSwapPhysProg (testPgL, (testPgL.nCap, 0)))) :=
  ⟨by rw [clientResult_pageReadTailOwnerProg]; simp [extractPagePair],
    pageReadPageOfProg_framedTriple valid_testPgL inFrontier_testPgL false (vp := testPgL.maxPages),
    pageReadOwnerProg_framedTriple valid_testPgL inFrontier_testPgL (P := testPgL.maxPages),
    pageReadTailResProg_framedTriple valid_testPgL inFrontier_testPgL false (k := 4 * testPgL.pgB),
    pageReadTailOwnerProg_framedTriple valid_testPgL inFrontier_testPgL (res := 8 * testPgL.pgB),
    pageSwapPhysProg_framedTriple wellFormed_oneItemMem valid_testPgL inFrontier_testPgL
      Set.Subset.rfl⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

end
