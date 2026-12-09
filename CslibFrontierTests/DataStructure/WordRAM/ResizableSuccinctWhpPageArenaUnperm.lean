/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaUnpermProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Invariant and Native Word-RAM Tests for `PageArenaUnpermProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, and `fits_testPgL` from
`ResizableSuccinctWhpPageArenaBase` via plain `import` to verify:
1. Genuine non-no-op native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
   `pageBeginUnpermBoundedProg testPgL` launching `cleanPhase = 0 ↦ 2` from `emptyMem`
   (`pageSize = 32`, `virtLen false = 0`).
2. `pageRunUnpermBatchProg_framedTriple` advancing `cleanPhase = 2 ↦ 3 ↦ 4` in `2` steps on
   `testPgL`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaUnperm

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private def emptyMem : ℕ → ℕ :=
  Function.update (fun _ => 0) 2 32

private theorem wellFormed_emptyMem : Memory.WellFormed 12 ⟨emptyMem, 600⟩ :=
  ⟨by decide, fun a => by
    unfold emptyMem
    by_cases h2 : a = 2 <;> simp [Fits, Function.update, h2]⟩

private theorem readPacked_emptyMem {base idx : ℕ} (hb : 2 < base) :
    readPacked base 10 12 emptyMem idx = 0 := by
  unfold readPacked
  refine readBitSlice_zero ?_ ?_
  · rw [emptyMem, Function.update_of_ne (by omega)]
  · rw [emptyMem, Function.update_of_ne (by omega)]

private theorem inv_emptyMem : (extractPageUnperm testPgL emptyMem).InvWithSlack 0 ∧
    (extractPagePair testPgL emptyMem).pageSize = testPgL.pgB := by
  have hst : extractPagePair testPgL emptyMem =
      { pageSize := 32
        fullPages := fun _ => 0
        tailCount := fun _ => 0
        tailHead := fun _ => 0
        pageOf := fun _ _ => 0
        ownerSide := fun _ => false
        ownerVp := fun _ => 0
        tailRes := fun _ _ => 0
        tailOwnerSide := fun _ => false
        tailOwnerRing := fun _ => 0
        job := .idle } := by
    have hdir : ∀ idx, readPacked (testPgL.metaBase + testPgL.offDir) testPgL.ptrB testPgL.w
        emptyMem idx = 0 := fun _ => readPacked_emptyMem (by decide)
    have htail : ∀ idx, readPacked (testPgL.metaBase + testPgL.offTail) testPgL.ptrB testPgL.w
        emptyMem idx = 0 := fun _ => readPacked_emptyMem (by decide)
    unfold extractPagePair
    congr 1
    · ext s
      cases s <;> rfl
    · ext s
      cases s <;> rfl
    · ext s
      cases s <;> rfl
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
  have hv : (extractPagePair testPgL emptyMem).Valid := by
    rw [hst]
    exact
      { pageSize_pos := by decide
        tailCount_lt := fun s => by cases s <;> decide
        tailHead_lt := fun s => by cases s <;> decide
        page_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
        owner_pageOf := fun _ _ h => absurd h (Nat.not_lt_zero _)
        pageOf_owner := fun _ h => absurd h (Nat.not_lt_zero _)
        tailRes_lt := fun _ _ _ => Nat.zero_lt_succ _
        tail_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
        owner_tail := fun _ _ h => absurd h (Nat.not_lt_zero _)
        tail_owner := fun _ hlo hhi => by
          dsimp only [PagePairState.totalItems, PagePairState.virtLen,
            PagePairState.totalPages] at hlo hhi
          omega }
  have hwb : (extractPagePair testPgL emptyMem).WellBalanced :=
    { valid := hv
      pageSize_ge := by rw [hst]
      jobValid := by
        rw [hst]
        trivial
      slack_le := by decide
      pot_bound := by
        rw [hst]
        dsimp only [PagePairState.phi, PagePairState.dev]
        rw [ite_eq_left rfl]
        decide
      side_bound := by
        rw [hst]
        trivial }
  refine ⟨PageUnpermState.valid_ofPagePair hwb, ?_⟩
  rw [hst]
  rfl

theorem beginUnperm_then_finish_native :
    let s₀ : Memory.State := ⟨emptyMem, 600⟩
    let s₁ := (Memory.spec 12).clientState s₀ (pageBeginUnpermBoundedProg testPgL)
    let s₂ := (Memory.spec 12).clientState s₁ (pageRunUnpermBatchProg (testPgL, 2))
    (extractPageUnperm testPgL s₁.mem).cleanPhase = 2 ∧
    (extractPageUnperm testPgL s₂.mem).cleanPhase = 4 ∧
    (extractPageUnperm testPgL s₂.mem).Valid ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 12 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = emptyMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode testPgL ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageBeginUnpermBoundedProg testPgL) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ ∧ y ≠ x := by
  intro s₀ s₁ s₂
  obtain ⟨hi0, hps0⟩ := inv_emptyMem
  have hbeg := pageBeginUnpermBoundedProg_framedTriple (L := testPgL) (s := s₀)
    wellFormed_emptyMem valid_testPgL inFrontier_testPgL hi0.valid.pageSize_pos
  obtain ⟨_, hwf1, hfr1, hu1, _⟩ := hbeg.post
  have hs₁ : (Memory.spec testPgL.w).clientState s₀ (pageBeginUnpermBoundedProg testPgL) = s₁ :=
    rfl
  rw [hs₁] at hwf1 hfr1 hu1
  dsimp only [s₀] at hu1
  have hph0 : (extractPageUnperm testPgL emptyMem).cleanPhase = 0 := rfl
  have hvl0 : (extractPageUnperm testPgL emptyMem).st.virtLen false = 0 := by
    change (extractPagePair testPgL emptyMem).virtLen false = 0
    simp [PagePairState.virtLen, extractPagePair, emptyMem]
  have hid0 : (extractPageUnperm testPgL emptyMem).st.job = .idle := by
    change (extractPagePair testPgL emptyMem).job = .idle
    simp [extractPagePair, decodePageJob, emptyMem]
  have hu1_eq : extractPageUnperm testPgL s₁.mem =
      ⟨extractPagePair testPgL emptyMem, 2, 0, 0⟩ := by
    rw [hu1, PageUnpermState.beginUnperm_def]
    simp [hph0, hvl0, hid0]
    rfl
  have hph1 : (extractPageUnperm testPgL s₁.mem).cleanPhase = 2 := by
    rw [hu1_eq]
  have hi1 : (extractPageUnperm testPgL s₁.mem).InvWithSlack 0 := by
    rw [hu1]
    exact (PageUnpermState.beginUnperm_spec hi0).2.1
  have hps1 : (extractPagePair testPgL s₁.mem).pageSize = testPgL.pgB := by
    rw [show extractPagePair testPgL s₁.mem = (extractPageUnperm testPgL s₁.mem).st from rfl,
      hu1_eq]
    exact hps0
  have hti1 : (extractPagePair testPgL s₁.mem).totalItems ≤ testPgL.nCap := by
    rw [show extractPagePair testPgL s₁.mem = (extractPageUnperm testPgL s₁.mem).st from rfl,
      hu1_eq]
    simp [PagePairState.totalItems, PagePairState.virtLen, extractPagePair, emptyMem, testPgL]
  have hbatch := pageRunUnpermBatchProg_framedTriple (L := testPgL) (s := s₁)
    hwf1 valid_testPgL (hfr1.symm ▸ inFrontier_testPgL) hi1 hps1 hti1 2
  obtain ⟨_, _, _, hu2, _⟩ := hbatch.post
  have hs₂ : (Memory.spec testPgL.w).clientState s₁ (pageRunUnpermBatchProg (testPgL, 2)) = s₂ :=
    rfl
  rw [hs₂] at hu2
  have hph2 : (extractPageUnperm testPgL s₂.mem).cleanPhase = 4 ∧
      (extractPageUnperm testPgL s₂.mem).Valid := by
    have hstep1 := PageUnpermState.unpermStep_spec.{0} hi1
    have hstep2 := PageUnpermState.unpermStep_spec.{0} hstep1.1
    have hf1 : (extractPageUnperm testPgL s₁.mem).st.fullPages true = 0 := by
      rw [hu1_eq]
      simp [extractPagePair, emptyMem]
    have htc1 : (extractPageUnperm testPgL s₁.mem).st.tailCount true = 0 := by
      rw [hu1_eq]
      simp [extractPagePair, emptyMem]
    have u_eq : (iterSwaps PageUnpermState.unpermStep 2 (extractPageUnperm testPgL s₁.mem)).1 =
        (extractPageUnperm testPgL s₁.mem).unpermStep.1.unpermStep.1 := by
      simp only [iterSwaps]
    have hco1 : (extractPageUnperm testPgL s₁.mem).cleanOff = 0 := by rw [hu1_eq]
    have hcvp1 : (extractPageUnperm testPgL s₁.mem).cleanVp = 0 := by rw [hu1_eq]
    have hph_end :
        ((extractPageUnperm testPgL s₁.mem).unpermStep.1.unpermStep.1).cleanPhase = 4 := by
      simp [PageUnpermState.unpermStep_def, hph1, hco1, hf1, hcvp1, htc1]
    rw [hu2, u_eq]
    exact ⟨hph_end, hstep2.1⟩
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_pageBeginUnperm (w := 12) (fr := 600)
      (d := testPgL) (xMem := emptyMem) wellFormed_emptyMem.frontier_fits
      wellFormed_emptyMem.mem_fits fits_testPgL ⟨valid_testPgL, inFrontier_testPgL⟩
      hbeg.validHistory
  have hms : memoryState fr x = s₀ := Memory.State.ext hxmem hxfr
  rw [hms] at hms_y
  refine ⟨hph1, hph2.1, hph2.2, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, hms_y,
    fun heq => ?_⟩
  have hmem0 := congrArg (fun st : Data r => st.mem 0) heq
  have hy0 : y.mem 0 = 2 := by
    have hms0 := congrArg (fun st : Memory.State => st.mem 0) hms_y
    exact hms0.trans hph1
  have hx0 : x.mem 0 = 0 := by
    rw [hxmem]
    rfl
  omega

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaUnperm
