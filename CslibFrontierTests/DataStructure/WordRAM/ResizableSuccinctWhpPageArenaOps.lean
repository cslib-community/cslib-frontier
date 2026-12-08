/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaInitProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaOpsProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Native Word-RAM Test for `PageArenaOpsProg` Directory Swap

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `oneItemMem`, and `wellFormed_oneItemMem`
from `ResizableSuccinctWhpPageArenaBase` via plain `public import` to verify native
`ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of `pageSwapPhysPagesDirProg` swapping
physical pages `0` and `2` on an initialized directory.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaOps

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private theorem fits_swapDir_testPgL (i : Fin 14) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)) (testPgL, (0, 2)) i) := by
  fin_cases i <;> decide

/-- Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of `pageSwapPhysPagesDirProg`
transposing physical pages `0` and `2` after directory initialization. -/
theorem swapPhys_dir_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageInitDirBatchProg ((testPgL, 0), 4))
    let s₂ := (Memory.spec 12).clientState s₁ (pageSwapPhysPagesDirProg (testPgL, (0, 2)))
    (extractPagePair testPgL s₂.mem).pageOf false 0 = 2 ∧
    (extractPagePair testPgL s₂.mem).pageOf false 2 = 0 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₁.mem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)) (testPgL, (0, 2)) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageSwapPhysPagesDirProg (testPgL, (0, 2))) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₂ ∧ y ≠ x := by
  intro s₁ s₂
  have hid := pageInitDirBatchProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL (cur := 0) (by decide) 4
  have hwf1 : Memory.WellFormed testPgL.w s₁ := hid.post.2.1
  have hfr1 : s₁.frontier = 600 := hid.post.2.2.1
  have hdir1 : ∀ vp : ℕ, 0 ≤ vp → vp < min testPgL.maxPages (0 + 4) →
      (extractPagePair testPgL s₁.mem).pageOf false vp = vp ∧
      (extractPagePair testPgL s₁.mem).pageOf true vp = 0 ∧
      (extractPagePair testPgL s₁.mem).ownerSide vp = false ∧
      (extractPagePair testPgL s₁.mem).ownerVp vp = vp := hid.post.2.2.2.1
  have ho0 := hdir1 0 (by decide) (by decide)
  have ho2 := hdir1 2 (by decide) (by decide)
  have hsw := pageSwapPhysPagesDirProg_framedTriple (L := testPgL) (s := s₁)
    hwf1 valid_testPgL (hfr1.symm ▸ inFrontier_testPgL) (p₁ := 0) (p₂ := 2)
    (by decide) (by decide)
    (by
      rw [ho0.2.2.2]
      decide)
    (by
      rw [ho2.2.2.2]
      decide)
  have hpo_pair :
      (extractPagePair testPgL s₂.mem).pageOf false 0 = 2 ∧
      (extractPagePair testPgL s₂.mem).pageOf false 2 = 0 := by
    have hs : extractPagePair testPgL s₂.mem = (extractPagePair testPgL s₁.mem).swapPhysPages 0 2 :=
      congrArg PageUnpermState.st
        (hsw.post.2.2.2 : extractPageUnperm testPgL s₂.mem = _)
    rw [hs]
    dsimp only [PagePairState.swapPhysPages]
    rw [ho0.2.2.1, ho2.2.2.1, ho0.2.2.2, ho2.2.2.2]
    exact ⟨by simp [Function.update], by simp [Function.update]⟩
  have hs1_eq : s₁ = ⟨s₁.mem, 600⟩ := Memory.State.ext rfl hfr1
  have hvh : (Memory.spec 12).ValidHistory ⟨s₁.mem, 600⟩
      ((Memory.spec 12).clientHistory ⟨s₁.mem, 600⟩
        (pageSwapPhysPagesDirProg (testPgL, (0, 2)))) := by
    rw [← hs1_eq]
    exact hsw.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxsrc, _, hy, hmsy, _⟩ :=
    runNativeBounded realizesBounded_pageSwapPhysPagesDir (w := 12) (fr := 600)
      (d := (testPgL, (0, 2))) (xMem := s₁.mem) (hfr1 ▸ hwf1.frontier_fits)
      hwf1.mem_fits fits_swapDir_testPgL
      ⟨valid_testPgL, hfr1.symm ▸ inFrontier_testPgL⟩ hvh
  have hms : memoryState fr x = s₁ := Memory.State.ext hxmem (hxfr.trans hfr1.symm)
  have hys2 : memoryState fr y = s₂ := hmsy.trans (congrArg (fun st =>
    (Memory.spec 12).clientState st (pageSwapPhysPagesDirProg (testPgL, (0, 2)))) hms)
  refine ⟨hpo_pair.1, hpo_pair.2, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxsrc,
    hy, hys2, ?_⟩
  intro heq
  have hmem := congrArg (fun d : Data r => (extractPagePair testPgL d.mem).pageOf false 0) heq
  have hy_mem : y.mem = s₂.mem := congrArg Memory.State.mem hys2
  rw [hy_mem, hxmem, hpo_pair.1, ho0.1] at hmem
  exact (by decide : (2 : ℕ) ≠ 0) hmem

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaOps

end
