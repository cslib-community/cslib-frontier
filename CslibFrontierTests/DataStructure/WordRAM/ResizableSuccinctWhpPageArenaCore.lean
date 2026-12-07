/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaCoreProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PageArenaCoreProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`,
`wellFormed_oneItemMem`, and `inv_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain
`public import` to verify:
1. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of `pageInitDirBatchProg`
   initializing all `4` directory slots.
2. `Memory.FramedTriple` round-trip of `pageSwapPhysPagesDirProg` swapping physical pages `0` and
   `2`, and `pageMaybeStartJobProg` on `oneItemMem`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaCore

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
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
      (extractPagePair testPgL s₁.mem).ownerVp vp = vp := hid.post.2.2.2
  have hsw := pageSwapPhysPagesDirProg_framedTriple (L := testPgL) (s := s₁)
    hwf1 valid_testPgL (hfr1.symm ▸ inFrontier_testPgL) (p₁ := 0) (p₂ := 2)
    (by decide) (by decide)
    (by rw [(hdir1 0 (by decide) (by decide) (by decide)).2.2.2]; decide)
    (by rw [(hdir1 2 (by decide) (by decide) (by decide)).2.2.2]; decide)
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

theorem maybeStartJob_oneItemMem :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩ (pageMaybeStartJobProg testPgL)
    extractPageUnperm testPgL s₁.mem =
      ⟨(extractPagePair testPgL oneItemMem).maybeStartJob, 0, 0, 0⟩ := by
  have hm := pageMaybeStartJobProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL
    (fun s => inv_oneItemMem.valid.tailCount_lt s) rfl (by
      dsimp only [PagePairState.totalPages, extractPagePair, oneItemMem]
      decide)
  exact hm.post.2.2.2

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaCore

end
