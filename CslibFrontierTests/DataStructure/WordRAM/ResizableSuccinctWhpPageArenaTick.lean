/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaInitProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Invariant and Native Word-RAM Tests for `PageArenaTickProg`

Reuses `testPgL`, `oneItemMem`, and `wellFormed_oneItemMem` from
`ResizableSuccinctWhpPageArenaBase` via plain `public import` together with
`pageInitTailBatchProg` from `PageArenaInitProg` to verify:
1. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
   `pageRunTicksBatchProg (tickTestPgL, 2)` from a `WellBalanced` 88-item state
   (`tailCount false = 88`, `job = .idle`), launching `.promote false 0` on tick `1` and stepping
   to `.promote false 1` on tick `2` alongside `iterSwaps PagePairState.tick 2` state and
   `arenaPairAt` preservation.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-- `testPgL` widened to `maxPages = 6`, `nCap = 128`, `offTail = 24`, `itemBase = 500` so
`tailCount = 88` fits under `nCap ≤ (maxPages - 2) * pgB` inside `frontier = 700`. -/
@[expose] def tickTestPgL : PageArenaLayout :=
  { testPgL with maxPages := 6, nCap := 128, offTail := 24, itemBase := 500 }

private theorem valid_tickTestPgL : tickTestPgL.Valid 12 where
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
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.dirSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords (4 * 6) 10 12 ≤ 24 := by decide
    omega
  hdisjHdrTail := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.tailSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords (16 * 32) 10 12 = 429 := by decide
    omega
  hdisjHdrItem := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.itemSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords 128 (8 + 4) 12 ≤ 150 := by decide
    omega
  hdirTail := by decide
  htailItem := by decide

private theorem inFrontier_tickTestPgL : tickTestPgL.inFrontier 700 :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem fits_runTicks_tickTestPgL (i : Fin 13) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × ℕ) (tickTestPgL, 2) i) := by
  fin_cases i <;> decide

/-- Ground memory image with `pageSize = 32`, `tailCount false = 88`, and nonzero item slots at
`itemBase` (`500`, `501`). -/
@[expose] def promoteSeedMem : ℕ → ℕ :=
  Function.update (Function.update (Function.update oneItemMem 5 88) 500 291) 501 74

private theorem wellFormed_promoteSeedMem : Memory.WellFormed 12 ⟨promoteSeedMem, 700⟩ :=
  ⟨by decide, fun a => by
    dsimp only
    unfold promoteSeedMem
    by_cases h501 : a = 501
    · simp [Fits, Function.update, h501]
    · by_cases h500 : a = 500
      · simp [Fits, Function.update, h500]
      · by_cases h5 : a = 5
        · simp [Fits, Function.update, h5]
        · rw [Function.update_of_ne h501, Function.update_of_ne h500, Function.update_of_ne h5]
          exact wellFormed_oneItemMem.mem_fits a⟩

/-- Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
`pageRunTicksBatchProg (tickTestPgL, 2)` launching `.promote false 0` and stepping to
`.promote false 1`. -/
theorem runTicks_promote_native :
    let s₀ := (Memory.spec 12).clientState ⟨promoteSeedMem, 700⟩
      (pageInitTailBatchProg (((tickTestPgL, 0), 0), 88))
    let s₁ := (Memory.spec 12).clientState s₀ (pageRunTicksBatchProg (tickTestPgL, 2))
    let res := iterSwaps PagePairState.tick 2 (extractPagePair tickTestPgL s₀.mem)
    extractPageUnperm tickTestPgL s₁.mem = ⟨res.1, 0, 0, 0⟩ ∧
    (extractPagePair tickTestPgL s₁.mem).job = .promote false 1 ∧
    (∀ p < tickTestPgL.nCap,
      arenaPairAt tickTestPgL s₁.mem p = applySwaps res.2 (arenaPairAt tickTestPgL s₀.mem) p) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 13 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₀.mem ∧ x.regs fr = 700 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × ℕ) (tickTestPgL, 2) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageRunTicksBatchProg (tickTestPgL, 2)) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ ∧ y ≠ x := by
  intro s₀ s₁ res
  have hw12 : tickTestPgL.w = 12 := rfl
  have hi := pageInitTailBatchProg_framedTriple (L := tickTestPgL) (s := ⟨promoteSeedMem, 700⟩)
    wellFormed_promoteSeedMem valid_tickTestPgL inFrontier_tickTestPgL (n₀ := 0) (by decide)
    (cur := 0) (by decide) 88
  rw [hw12] at hi
  have hwf0 : Memory.WellFormed 12 s₀ := hi.post.2.1
  have hfr0 : s₀.frontier = 700 := hi.post.2.2.1
  have hhdr : ∀ k < 14, s₀.mem k = promoteSeedMem k := fun k hk =>
    hi.modifies.2 k (by
      dsimp only
      omega) fun hm =>
      Set.disjoint_left.mp valid_tickTestPgL.hdisjHdrTail ⟨Nat.zero_le _, hk⟩ hm
  have hps0 : (extractPagePair tickTestPgL s₀.mem).pageSize = 32 := by
    simpa [extractPagePair, promoteSeedMem, oneItemMem, tickTestPgL, testPgL] using
      hhdr 2 (by decide)
  have hfp0 : ∀ s, (extractPagePair tickTestPgL s₀.mem).fullPages s = 0 := by
    intro s
    cases s <;> simp [extractPagePair, hhdr 3 (by decide), hhdr 4 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have htc0 : (extractPagePair tickTestPgL s₀.mem).tailCount = fun s => if s then 0 else 88 := by
    ext s
    cases s <;> simp [extractPagePair, hhdr 5 (by decide), hhdr 6 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have hth0 : ∀ s, (extractPagePair tickTestPgL s₀.mem).tailHead s = 0 := by
    intro s
    cases s <;> simp [extractPagePair, hhdr 7 (by decide), hhdr 8 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have hjob0 : (extractPagePair tickTestPgL s₀.mem).job = .idle := by
    simp [extractPagePair, hhdr 9 (by decide), promoteSeedMem, oneItemMem, tickTestPgL, testPgL,
      decodePageJob]
  have hqb : pageInitTailQbMod tickTestPgL 0 = 0 := by decide
  have htr0 : ∀ k < 88, (extractPagePair tickTestPgL s₀.mem).tailRes false k = k := fun k hk => by
    have := hi.post.2.2.2.1 k (Nat.zero_le k) (by
      dsimp [tickTestPgL, testPgL]
      omega) false
    rw [hqb, Nat.zero_add, Nat.mod_eq_of_lt (by
      dsimp [tickTestPgL, testPgL]
      omega)] at this
    exact this
  have hto0 : ∀ p < 88, (extractPagePair tickTestPgL s₀.mem).tailOwnerSide p = false ∧
      (extractPagePair tickTestPgL s₀.mem).tailOwnerRing p = p := fun p hp => by
    have h := hi.post.2.2.2.2.1 p (Nat.zero_le p) (by
      dsimp [tickTestPgL, testPgL]
      omega)
    rw [hqb, Nat.sub_zero] at h
    refine ⟨h.1, h.2.trans ?_⟩
    dsimp only [tickTestPgL, testPgL]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hv0 : (extractPagePair tickTestPgL s₀.mem).Valid :=
    { pageSize_pos := by omega
      tailCount_lt := fun s => by
        rw [htc0, hps0]
        cases s <;> decide
      tailHead_lt := fun s => by
        rw [hth0, hps0]
        decide
      page_lt := fun _ _ h => by
        rw [hfp0] at h
        exact absurd h (Nat.not_lt_zero _)
      pageOf_owner := fun _ h => by
        simp only [PagePairState.totalPages, hfp0] at h
        exact absurd h (Nat.not_lt_zero _)
      owner_pageOf := fun _ _ h => by
        rw [hfp0] at h
        exact absurd h (Nat.not_lt_zero _)
      tailRes_lt := fun s t ht => by
        rw [htc0] at ht
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          rw [PagePairState.ringSlot, hth0, hps0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : t < 4 * 32), htr0 t ht]
          omega
        · exact absurd ht (Nat.not_lt_zero _)
      tail_lt := fun s t ht => by
        rw [htc0] at ht
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          simp only [PagePairState.tailPhys, PagePairState.ringSlot, PagePairState.totalPages,
            PagePairState.totalItems, PagePairState.virtLen, hfp0, htc0, hth0, hps0, denseOfCirc,
            Nat.zero_add, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (by decide : 8 * 32 ≠ 0),
            Nat.mod_eq_of_lt (by omega : t < 4 * 32), htr0 t ht,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t < 8 * 32)]
          omega
        · exact absurd ht (Nat.not_lt_zero _)
      owner_tail := fun s t ht => by
        rw [htc0] at ht
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht
          simp only [PagePairState.ringSlot, hth0, hps0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : t < 4 * 32), htr0 t ht]
          exact hto0 t ht
        · exact absurd ht (Nat.not_lt_zero _)
      tail_owner := fun p _ hhi => by
        simp only [PagePairState.totalItems, PagePairState.virtLen,
          hfp0, htc0, hps0, Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at hhi
        simp only [hps0, Nat.mod_eq_of_lt (by omega : p < 8 * 32), (hto0 p hhi).1,
          (hto0 p hhi).2, PagePairState.tailPhys, PagePairState.ringSlot, PagePairState.totalPages,
          hfp0, hth0, denseOfCirc, circOffset, Nat.zero_add, Nat.zero_mul, Nat.zero_mod,
          Nat.sub_zero]
        rw [ite_eq_right (by decide : 4 * 32 ≠ 0), ite_eq_right (by decide : 8 * 32 ≠ 0),
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p < 4 * 32),
          Nat.mod_eq_of_lt (by omega : p < 4 * 32), htr0 p hhi,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p < 8 * 32)]
        exact ⟨by omega, by
          rw [htc0]
          exact hhi, rfl⟩ }
  have hd0 : PagePairState.DriftInv (extractPagePair tickTestPgL s₀.mem) 0 :=
    { valid := hv0
      pageSize_ge := by omega
      jobValid := by simp [PagePairState.JobValid, hjob0]
      slack_le := by decide
      pot_bound := by
        simp [hjob0, PagePairState.phi, PagePairState.dev, hps0, hfp0, htc0]
      side_bound := by simp [PagePairState.ActiveSideBound, hjob0] }
  have hti0 : (extractPagePair tickTestPgL s₀.mem).totalItems ≤ tickTestPgL.nCap := by
    have hnc : tickTestPgL.nCap = 128 := rfl
    simp only [hnc, PagePairState.totalItems, PagePairState.virtLen, hfp0, htc0, hps0]
    decide
  have htb := pageRunTicksBatchProg_framedTriple (L := tickTestPgL) (s := s₀)
    hwf0 valid_tickTestPgL (hfr0.symm ▸ inFrontier_tickTestPgL) hd0 hps0 hti0 2
  rw [hw12] at htb
  obtain ⟨_, _, _, hu1, har1⟩ := htb.post
  have hs0_eq : s₀ = ⟨s₀.mem, 700⟩ := Memory.State.ext rfl hfr0
  have hvh : (Memory.spec 12).ValidHistory ⟨s₀.mem, 700⟩
      ((Memory.spec 12).clientHistory ⟨s₀.mem, 700⟩ (pageRunTicksBatchProg (tickTestPgL, 2))) := by
    rw [← hs0_eq]
    exact htb.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_pageRunTicksBatch (w := 12) (fr := 700)
      (d := (tickTestPgL, 2)) (xMem := s₀.mem) (hfr0 ▸ hwf0.frontier_fits)
      hwf0.mem_fits fits_runTicks_tickTestPgL
      ⟨valid_tickTestPgL, hfr0.symm ▸ inFrontier_tickTestPgL⟩ hvh
  have hms : memoryState fr x = s₀ := Memory.State.ext hxmem (hxfr.trans hfr0.symm)
  have hys1 : memoryState fr y = s₁ := hms_y.trans (congrArg (fun st =>
    (Memory.spec 12).clientState st (pageRunTicksBatchProg (tickTestPgL, 2))) hms)
  have hres_job : res.1.job = .promote false 1 := by
    dsimp only [res, iterSwaps, PagePairState.tick, PagePairState.tickOne]
    rw [hjob0]
    dsimp only
    rw [PagePairState.maybeStartJob_of_idle hjob0]
    have hsj : (extractPagePair tickTestPgL s₀.mem).startSideJob false =
        some (.promote false 0) := by
      simp [PagePairState.startSideJob, htc0, hps0]
    rw [hsj]
    dsimp only
    rw [ite_eq_left (by
      rw [hps0]
      decide)]
    rw [PagePairState.maybeStartJob_of_ne_idle (by simp)]
  have hs1_eq : extractPagePair tickTestPgL s₁.mem = res.1 := congrArg PageUnpermState.st hu1
  have hs1_job : (extractPagePair tickTestPgL s₁.mem).job = .promote false 1 := by
    rw [hs1_eq, hres_job]
  have hclean0 : (extractPageUnperm tickTestPgL s₀.mem).cleanPhase = 0 ∧
      (extractPageUnperm tickTestPgL s₀.mem).cleanVp = 0 ∧
      (extractPageUnperm tickTestPgL s₀.mem).cleanOff = 0 :=
    ⟨by simpa [extractPageUnperm, promoteSeedMem, oneItemMem, tickTestPgL, testPgL] using
      hhdr 0 (by decide),
     by simpa [extractPageUnperm, promoteSeedMem, oneItemMem, tickTestPgL, testPgL] using
      hhdr 1 (by decide),
     by simpa [extractPageUnperm, promoteSeedMem, oneItemMem, tickTestPgL, testPgL] using
      hhdr 12 (by decide)⟩
  have hu1_eq : extractPageUnperm tickTestPgL s₁.mem =
      ⟨res.1, (extractPageUnperm tickTestPgL s₀.mem).cleanPhase,
        (extractPageUnperm tickTestPgL s₀.mem).cleanVp,
        (extractPageUnperm tickTestPgL s₀.mem).cleanOff⟩ := hu1
  have hu1' : extractPageUnperm tickTestPgL s₁.mem = ⟨res.1, 0, 0, 0⟩ := by
    rw [hu1_eq, hclean0.1, hclean0.2.1, hclean0.2.2]
  refine ⟨hu1', hs1_job, har1, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc,
    hy, hys1, ?_⟩
  intro heq
  have hjob_eq := congrArg (fun d : Data r => (extractPagePair tickTestPgL d.mem).job) heq
  have hymem : y.mem = s₁.mem := congrArg Memory.State.mem hys1
  rw [hymem, hxmem, hs1_job, hjob0] at hjob_eq
  exact PageJob.noConfusion hjob_eq

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick

end
