/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Invariant and Native Word-RAM Tests for `PageArenaTickProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`,
`wellFormed_oneItemMem`, and `inv_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain
`public import` to verify:
1. `Memory.FramedTriple` correctness of `pageTickBoundedProg` on `oneItemMem`.
2. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `x.regs ∘ src = WordEncoding.encode (testPgL, 3)`
   + `memoryState fr y = s₁` execution of `pageRunTicksBatchProg (testPgL, 3)` alongside
   `iterSwaps PagePairState.tick 3` state and `arenaPairAt` preservation.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private theorem fits_runTicks_testPgL (i : Fin 13) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × ℕ) (testPgL, 3) i) := by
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

private theorem oneItemMem_tick_hyps :
    PagePairState.DriftInv (extractPagePair testPgL oneItemMem) 0 ∧
    (extractPagePair testPgL oneItemMem).pageSize = testPgL.pgB ∧
    (extractPagePair testPgL oneItemMem).totalItems ≤ testPgL.nCap := by
  refine ⟨inv_oneItemMem.wb_boundary (Or.inl (by decide)), rfl, ?_⟩
  dsimp only [PagePairState.totalItems, PagePairState.virtLen, PagePairState.totalPages,
    extractPagePair, oneItemMem]
  decide

theorem tick_oneItemMem :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩ (pageTickBoundedProg testPgL)
    Memory.WellFormed 12 s₁ ∧ s₁.frontier = 600 ∧
    extractPageUnperm testPgL s₁.mem =
      ⟨(extractPagePair testPgL oneItemMem).tick.1, 0, 0, 0⟩ := by
  obtain ⟨hd, hps, hti⟩ := oneItemMem_tick_hyps
  have ht := pageTickBoundedProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL hd hps hti
  exact ⟨ht.post.2.1, ht.post.2.2.1, ht.post.2.2.2.1⟩

theorem runTicks_oneItemMem_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageRunTicksBatchProg (testPgL, 3))
    let res := iterSwaps PagePairState.tick 3 (extractPagePair testPgL oneItemMem)
    extractPageUnperm testPgL s₁.mem = ⟨res.1, 0, 0, 0⟩ ∧
    arenaPairAt testPgL s₁.mem 0 = applySwaps res.2 (arenaPairAt testPgL oneItemMem) 0 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 13 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = oneItemMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × ℕ) (testPgL, 3) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageRunTicksBatchProg (testPgL, 3)) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ := by
  intro s₁ res
  obtain ⟨hd, hps, hti⟩ := oneItemMem_tick_hyps
  have htb := pageRunTicksBatchProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL hd hps hti 3
  obtain ⟨_, _, _, hu1, har1⟩ := htb.post
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_pageRunTicksBatch (w := 12) (fr := 600)
      (d := (testPgL, 3)) (xMem := oneItemMem) wellFormed_oneItemMem.frontier_fits
      wellFormed_oneItemMem.mem_fits fits_runTicks_testPgL
      ⟨valid_testPgL, inFrontier_testPgL⟩ htb.validHistory
  have hms : memoryState fr x = ⟨oneItemMem, 600⟩ := Memory.State.ext hxmem hxfr
  rw [hms] at hms_y
  exact ⟨hu1, har1 0 (by decide), r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy,
    hms_y⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick

end
