/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaInitProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PageArenaInitProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`, and
`wellFormed_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain `public import` to
verify:
1. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of `pageInitDirBatchProg`
   initializing all `4` directory slots (`pageOf`, `ownerSide`, `ownerVp`).
2. Successive-batch composition of `pageInitTailBatchProg` across the `4 * pgB` switch (`cur = 127`
   then `cur = 128`) with nonzero `pageInitTailQbMod` (`32`), checking prefix preservation and
   inverse-residue owner updates.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaInit

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private theorem fits_initDir_testPgL (i : Fin 14) :
    Fits 12 (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ) ((testPgL, 0), 4) i) := by
  fin_cases i <;> decide

/-- Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
`pageInitDirBatchProg` initializing all `4` directory slots of `testPgL`. -/
theorem initDir_batch_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageInitDirBatchProg ((testPgL, 0), 4))
    (∀ vp < 4,
      (extractPagePair testPgL s₁.mem).pageOf false vp = vp ∧
      (extractPagePair testPgL s₁.mem).pageOf true vp = 0 ∧
      (extractPagePair testPgL s₁.mem).ownerSide vp = false ∧
      (extractPagePair testPgL s₁.mem).ownerVp vp = vp) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r)
      (out : Fin 1 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = oneItemMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ) ((testPgL, 0), 4) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageInitDirBatchProg ((testPgL, 0), 4)) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ ∧
      y.regs (out 0) = 4 ∧ y ≠ x := by
  intro s₁
  have hid := pageInitDirBatchProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL (cur := 0) (by decide) 4
  have hr1 : (Memory.spec 12).clientResult ⟨oneItemMem, 600⟩
      (pageInitDirBatchProg ((testPgL, 0), 4)) = min testPgL.maxPages (0 + 4) := hid.post.1
  have hdir1 : ∀ vp < testPgL.maxPages, 0 ≤ vp → vp < min testPgL.maxPages (0 + 4) →
      (extractPagePair testPgL s₁.mem).pageOf false vp = vp ∧
      (extractPagePair testPgL s₁.mem).pageOf true vp = 0 ∧
      (extractPagePair testPgL s₁.mem).ownerSide vp = false ∧
      (extractPagePair testPgL s₁.mem).ownerVp vp = vp := hid.post.2.2.2.1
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
  refine ⟨fun vp hvp => hdir1 vp hvp (Nat.zero_le vp) hvp,
    r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxsrc, hy, hmsy.trans (by rw [hms]), ho_eq, ?_⟩
  intro heq
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho_eq, hxout 0] at h
  exact (by decide : (4 : ℕ) ≠ 0) h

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

/-- Successive-batch composition of `pageInitTailBatchProg` across the `4 * pgB = 128`
`tailRes` / `tailOwner` boundary with nonzero `pageInitTailQbMod` (`32`). -/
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

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaInit

end
