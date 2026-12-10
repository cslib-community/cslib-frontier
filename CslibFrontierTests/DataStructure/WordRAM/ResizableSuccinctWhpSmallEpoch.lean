/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Multi-Mode and Native Word-RAM Tests for `SmallEpochProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`,
`wellFormed_oneItemMem`, and `inv_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain
`import`s to verify:
1. Direct-mode `smallEpochInitProg` -> `smallEpochInsertProg` (`(42, 7)`, `(13, 5)`) ->
   `smallEpochDeleteProg` -> `smallEpochPopAnyProg` (`direct_smallEpoch_delete_popAny_spec`), plus
   a stub-rejecting native `ExecBounded 12` (`¬ReadsWidth`, `y ≠ x`) execution of
   `smallEpochQueryProg` returning `(1, 7)` while preserving sentinel `mem 180 = 77`.
2. Full-width `U = 2 ^ 12`, `V = 2 ^ 12` direct-mode execution
   (`fullWidth_smallEpoch_insert_native`) inserting `(4095, 4095)` via the 15-word
   `SmallEpochLayout` with native `ExecBounded 12`.
3. Paged-mode `pagedSlotIo 1 testPgL` (`metaBase = 540`) reusing `oneItemMem` to certify
   `smallEpochInitProg` -> `smallEpochInsertProg (99, 11)` -> `smallEpochPopAnyProg`
   (`paged_smallEpoch_init_insert_popAny_spec`, chaining via `extractPageUnperm` / `cleanPhase = 0`
   preservation) and a native `ExecBounded 12` (`¬ReadsWidth`, `y.mem ≠ x.mem`, `y ≠ x`) execution
   of `smallEpochInsertProg` (`paged_smallEpoch_insert_partner_native`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSmallEpoch

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private abbrev testDirIo : SlotIoLayout := directSlotIo 12 8 4 8 110

private abbrev testSmallDirL : SmallEpochLayout where
  metaBase := 100
  io := testDirIo

private theorem valid_testDirIo : testDirIo.Valid 12 where
  hw := by decide
  hwEq := rfl
  hqBits := by decide
  hvBits := by decide
  hsplit := fun _ hs => absurd rfl hs
  hpaged := fun h => absurd rfl h

private theorem valid_testSmallDirL : testSmallDirL.Valid 12 where
  hio := valid_testDirIo
  hnCap := by decide
  hdisj := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [testDirIo, directSlotIo, SlotIoLayout.ownedSet,
      PageArenaLayout.itemSet, Set.mem_Ico, ↓reduceIte] at h1 h2
    have hpw : packedWords 8 (8 + 4) 12 = 10 := by decide
    omega

private theorem inFrontier_testSmallDirL : testSmallDirL.inFrontier 200 := by
  refine ⟨by decide, ?_⟩
  unfold SlotIoLayout.inFrontier testSmallDirL testDirIo directSlotIo
  rw [ite_eq_left rfl, ite_eq_left rfl]
  decide

private abbrev dirInitMem : ℕ → ℕ := Function.update (fun _ => 0) 180 77

private theorem wellFormed_dirInitMem : Memory.WellFormed 12 ⟨dirInitMem, 200⟩ :=
  ⟨by decide, fun a => by
    by_cases ha : a = 180
    · exact ha ▸ (by simp [Fits])
    · simp [Function.update_of_ne ha, Fits]⟩

private theorem fits_queryDir :
    ∀ i : Fin 16, Fits 12 (WordEncoding.encode (α := SmallEpochLayout × ℕ) (testSmallDirL, 42) i) :=
  fun i => by fin_cases i <;> decide

private abbrev dirState₀ : Memory.State := ⟨dirInitMem, 200⟩

private abbrev dirState₁ : Memory.State :=
  (Memory.spec 12).clientState dirState₀ (smallEpochInitProg testSmallDirL)

private abbrev dirState₂ : Memory.State :=
  (Memory.spec 12).clientState dirState₁ (smallEpochInsertProg (testSmallDirL, (42, 7)))

private abbrev dirAbs₂ : Fin 256 → Option (Fin 16) :=
  Function.update (fun _ => none) ⟨42, by decide⟩ (some ⟨7, by decide⟩)

private theorem not_mem_dir_180 : (180 : ℕ) ∉ testSmallDirL.ownedSet := by
  simp only [testDirIo, directSlotIo, SmallEpochLayout.ownedSet,
    SlotIoLayout.ownedSet, PageArenaLayout.itemSet, Set.mem_union, Set.mem_Ico, ↓reduceIte]
  have hpw : packedWords 8 (8 + 4) 12 = 10 := by decide
  omega

private theorem dir_state₂_inv :
    Memory.WellFormed 12 dirState₂ ∧ dirState₂.frontier = 200 ∧
    testSmallDirL.StateInv 256 16 0 dirState₂.mem dirAbs₂ ∧ dirState₂.mem 180 = 77 := by
  have hio0 : testDirIo.StateInvWithSlack dirState₀.mem 0 0 := by
    unfold SlotIoLayout.StateInvWithSlack testDirIo directSlotIo
    rw [ite_eq_left rfl]
    decide
  have h1 := smallEpochInitProg_framedTriple (U := 256) (V := 16) wellFormed_dirInitMem
    valid_testSmallDirL inFrontier_testSmallDirL hio0
  obtain ⟨_, hwf1, hfr1, hinv1, _⟩ := h1.post
  have hns1 : dirState₁.mem (testSmallDirL.metaBase + 1) = 0 := by
    change ((Memory.spec testSmallDirL.io.pgL.w).clientState dirState₀
      (smallEpochInitProg testSmallDirL)).mem (testSmallDirL.metaBase + 1) = 0
    rw [hinv1.nSide_eq_card]
    decide
  have h2 := smallEpochInsertProg_framedTriple hwf1 valid_testSmallDirL
    (hfr1.symm ▸ inFrontier_testSmallDirL) hinv1 (by decide) (by decide) ⟨42, by decide⟩
    ⟨7, by decide⟩ (fun _ => by
      change testSmallDirL.io.AppendCap dirState₁.mem (dirState₁.mem (testSmallDirL.metaBase + 1))
      rw [hns1]
      simp only [SlotIoLayout.AppendCap, testDirIo, directSlotIo]
      decide)
  obtain ⟨_, hwf2, hfr2, hinv2, _⟩ := h2.post
  have hinv2' : testSmallDirL.StateInv 256 16 0 dirState₂.mem dirAbs₂ := by
    dsimp only [testDirIo, directSlotIo] at hinv2
    exact hinv2
  have h180_0 : dirState₀.mem 180 = 77 := Function.update_self 180 77 (fun _ => 0)
  exact ⟨hwf2, hfr2.trans hfr1, hinv2',
    (h2.modifies.2 180 (hfr1.symm ▸ (by decide : 180 < 200)) not_mem_dir_180).trans
      ((h1.modifies.2 180 (by decide) not_mem_dir_180).trans h180_0)⟩

theorem direct_smallEpoch_query_native :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 16 → Fin r)
      (out : Fin 2 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = dirState₂.mem ∧ x.regs fr = 200 ∧
      x.regs ∘ src = WordEncoding.encode (α := SmallEpochLayout × ℕ) (testSmallDirL, 42) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (smallEpochQueryProg (testSmallDirL, 42)) (memoryState fr x) + 1)) ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 7 ∧ y ≠ x := by
  obtain ⟨hwf2, hs2_f, hinv2, _⟩ := dir_state₂_inv
  have hq := smallEpochQueryProg_framedTriple valid_testSmallDirL
    (hs2_f.symm ▸ inFrontier_testSmallDirL) hinv2 ⟨42, by decide⟩
  have hs2' : (⟨dirState₂.mem, 200⟩ : Memory.State) = dirState₂ :=
    Memory.State.ext rfl hs2_f.symm
  have hvh : (Memory.spec 12).ValidHistory ⟨dirState₂.mem, 200⟩
      ((Memory.spec 12).clientHistory ⟨dirState₂.mem, 200⟩
        (smallEpochQueryProg (testSmallDirL, 42))) := hs2'.symm ▸ hq.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, _, hout⟩ :=
    runNativeBounded realizesBounded_smallEpochQuery (w := 12) (fr := 200)
      (d := (testSmallDirL, 42)) (xMem := dirState₂.mem) (by decide) hwf2.mem_fits
      fits_queryDir ⟨valid_testSmallDirL, inFrontier_testSmallDirL⟩ hvh
  have hms : memoryState fr x = dirState₂ := Memory.State.ext hxmem (hxfr.trans hs2_f.symm)
  have hq_res : (Memory.spec 12).clientResult dirState₂ (smallEpochQueryProg (testSmallDirL, 42)) =
      (1, 7) := by
    simpa [testSmallDirL, testDirIo, directSlotIo, dirAbs₂] using hq.post.2
  refine ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, ?_, ?_, fun heq => ?_⟩
  · have h := hout 0
    rw [hms, hq_res] at h
    exact h
  · have h := hout 1
    rw [hms, hq_res] at h
    exact h
  · have h := congrArg (fun st : Data r => st.regs (out 0)) heq
    have h0 := hout 0
    rw [hms, hq_res] at h0
    rw [h0, hxout 0] at h
    exact (by decide : (1 : ℕ) ≠ 0) h

theorem direct_smallEpoch_delete_popAny_spec :
    let s₃ := (Memory.spec 12).clientState dirState₂ (smallEpochInsertProg (testSmallDirL, (13, 5)))
    let s₄ := (Memory.spec 12).clientState s₃ (smallEpochDeleteProg (testSmallDirL, 42))
    let r₅ := (Memory.spec 12).clientResult s₄ (smallEpochPopAnyProg testSmallDirL)
    let s₅ := (Memory.spec 12).clientState s₄ (smallEpochPopAnyProg testSmallDirL)
    s₅.mem 180 = 77 ∧ r₅ = (13, 5) ∧ s₅.mem (testSmallDirL.metaBase + 1) = 0 := by
  intro s₃ s₄ r₅ s₅
  obtain ⟨hwf2, hs2_f, hinv2, h180_2⟩ := dir_state₂_inv
  have h3 := smallEpochInsertProg_framedTriple hwf2 valid_testSmallDirL
    (hs2_f.symm ▸ inFrontier_testSmallDirL) hinv2 (by decide) (by decide) ⟨13, by decide⟩
    ⟨5, by decide⟩ (fun _ => by
      have hle : (Finset.univ.filter fun u : Fin 256 => dirAbs₂ u ≠ none).card = 1 := by decide
      rw [hinv2.nSide_eq_card, hle]
      simp only [SlotIoLayout.AppendCap, testDirIo, directSlotIo]
      decide)
  obtain ⟨_, hwf3, hfr3, hinv3, _⟩ := h3.post
  have hs3_f : s₃.frontier = 200 := hfr3.trans hs2_f
  have h4 := smallEpochDeleteProg_framedTriple hwf3 valid_testSmallDirL
    (hs3_f.symm ▸ inFrontier_testSmallDirL)
    (by simpa [testDirIo, directSlotIo] using hinv3) ⟨42, by decide⟩
  obtain ⟨_, hwf4, hfr4, hinv4, _⟩ := h4.post
  have hs4_f : s₄.frontier = 200 := hfr4.trans hs3_f
  have hns4 : s₄.mem (testSmallDirL.metaBase + 1) = 1 :=
    hinv4.nSide_eq_card.trans (by decide)
  have h5 := smallEpochPopAnyProg_framedTriple hwf4 valid_testSmallDirL
    (hs4_f.symm ▸ inFrontier_testSmallDirL)
    (by simpa [testDirIo, directSlotIo] using hinv4)
    (Eq.mpr (congrArg (0 < ·) hns4) Nat.one_pos)
  obtain ⟨_, _, hm1_5, ⟨u5, v5, hr5, hs5_u, _⟩, _⟩ := h5.post
  have hr5' : r₅ = (↑u5, ↑v5) := hr5
  have hr5_eq : r₅ = (13, 5) := by
    by_cases hu42 : u5 = ⟨42, by decide⟩
    · subst hu42
      simp [dirAbs₂] at hs5_u
    · by_cases hu13 : u5 = ⟨13, by decide⟩
      · subst hu13
        have hv5 : v5 = ⟨5, by decide⟩ := Option.some.inj (by simpa [dirAbs₂] using hs5_u.symm)
        rw [hr5', hv5]
      · simp only [dirAbs₂, Function.update_apply] at hs5_u
        by_cases h1 : u5 = 42
        · rw [ite_eq_left h1] at hs5_u
          cases hs5_u
        · by_cases h2 : u5 = 13
          · exact absurd (Fin.ext (by simpa using congrArg Fin.val h2)) hu13
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hu42] at hs5_u
            cases hs5_u
  exact ⟨(h5.modifies.2 180 (hs4_f.symm ▸ (by decide : 180 < 200)) not_mem_dir_180).trans
    ((h4.modifies.2 180 (hs3_f.symm ▸ (by decide : 180 < 200)) not_mem_dir_180).trans
      ((h3.modifies.2 180 (hs2_f.symm ▸ (by decide : 180 < 200)) not_mem_dir_180).trans h180_2)),
    hr5_eq, (hm1_5.trans (congrArg (· - 1) hns4) : s₅.mem (testSmallDirL.metaBase + 1) = 0)⟩

private abbrev fullDirIo : SlotIoLayout := directSlotIo 12 12 12 4 110

private abbrev fullDirL : SmallEpochLayout where
  metaBase := 100
  io := fullDirIo

private theorem valid_fullDirL : fullDirL.Valid 12 where
  hio := ⟨by decide, rfl, by decide, by decide, fun _ hs => absurd rfl hs, fun h => absurd rfl h⟩
  hnCap := by decide
  hdisj := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [fullDirIo, directSlotIo, SlotIoLayout.ownedSet,
      PageArenaLayout.itemSet, Set.mem_Ico, ↓reduceIte] at h1 h2
    have hpw : packedWords 4 (12 + 12) 12 ≤ 90 := by decide
    omega

theorem fullWidth_smallEpoch_insert_native :
    let s₀ : Memory.State := ⟨fun _ => 0, 200⟩
    let s₁ := (Memory.spec 12).clientState s₀ (smallEpochInitProg fullDirL)
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 17 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₁.mem ∧ x.regs fr = 200 ∧
      x.regs ∘ src = WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ))
        (fullDirL, (4095, 4095)) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (smallEpochInsertProg (fullDirL, (4095, 4095)))
          (memoryState fr x) + 1)) ∧
      y.mem (fullDirL.metaBase + 1) = 1 := by
  intro s₀ s₁
  have hwf0 : Memory.WellFormed 12 s₀ := ⟨by decide, fun _ => by simp [s₀, Fits]⟩
  have hfr : fullDirL.inFrontier 200 := by
    refine ⟨by decide, ?_⟩
    unfold SlotIoLayout.inFrontier fullDirL fullDirIo directSlotIo
    rw [ite_eq_left rfl, ite_eq_left rfl]
    decide
  have hio0 : fullDirIo.StateInvWithSlack s₀.mem 0 0 := by
    unfold SlotIoLayout.StateInvWithSlack fullDirIo directSlotIo
    rw [ite_eq_left rfl]
    decide
  have h1 := smallEpochInitProg_framedTriple (U := 2 ^ 12) (V := 2 ^ 12) hwf0 valid_fullDirL
    hfr hio0
  obtain ⟨_, hwf1, hfr1, hinv1, _⟩ := h1.post
  have hns1 : s₁.mem (fullDirL.metaBase + 1) = 0 :=
    hinv1.nSide_eq_card.trans (by simp)
  have h2 := smallEpochInsertProg_framedTriple hwf1 valid_fullDirL (hfr1.symm ▸ hfr) hinv1
    le_rfl le_rfl ⟨4095, by decide⟩ ⟨4095, by decide⟩ (fun _ => by
      change fullDirL.io.AppendCap s₁.mem (s₁.mem (fullDirL.metaBase + 1))
      rw [hns1]
      simp only [SlotIoLayout.AppendCap, fullDirIo, directSlotIo]
      decide)
  have hfits : ∀ i : Fin 17, Fits 12
      (WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ)) (fullDirL, (4095, 4095)) i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hst, _⟩ :=
    runNativeBounded realizesBounded_smallEpochInsert (w := 12) (fr := 200)
      (d := (fullDirL, (4095, 4095))) (xMem := s₁.mem) (by decide) hwf1.mem_fits hfits
      ⟨valid_fullDirL, hfr⟩ (Eq.mpr (congrArg (fun st => (Memory.spec 12).ValidHistory st
        ((Memory.spec 12).clientHistory st (smallEpochInsertProg (fullDirL, (4095, 4095)))))
        (Memory.State.ext rfl hfr1.symm : (⟨s₁.mem, 200⟩ : Memory.State) = s₁)) h2.validHistory)
  have hm_eq : y.mem = ((Memory.spec 12).clientState s₁
      (smallEpochInsertProg (fullDirL, (4095, 4095)))).mem :=
    congrArg Memory.State.mem (hst.trans (congrArg (fun st => (Memory.spec 12).clientState st _)
      (Memory.State.ext hxmem (hxfr.trans hfr1.symm) : memoryState fr x = s₁)))
  have hcard1 : (Finset.univ.filter fun u : Fin (2 ^ 12) =>
      Function.update (fun _ : Fin (2 ^ 12) => (none : Option (Fin (2 ^ 12))))
        ⟨4095, by decide⟩ (some ⟨4095, by decide⟩) u ≠ none).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨⟨4095, by decide⟩, Finset.ext fun u => ?_⟩
    by_cases hu : u = ⟨4095, by decide⟩
    · subst hu
      simp
    · rw [Finset.mem_filter, Finset.mem_singleton, Function.update_of_ne hu]
      exact ⟨fun h => (h.2 rfl).elim, fun h => absurd h hu⟩
  exact ⟨r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hsrc, hy,
    hm_eq ▸ h2.post.2.2.2.1.nSide_eq_card.trans hcard1⟩

private abbrev testPagedIo : SlotIoLayout := pagedSlotIo 1 testPgL

private abbrev testSmallPagedL : SmallEpochLayout where
  metaBase := 540
  io := testPagedIo

private theorem valid_testPagedIo : testPagedIo.Valid 12 where
  hw := by decide
  hwEq := rfl
  hqBits := by decide
  hvBits := by decide
  hsplit := fun h0 => absurd h0 (by decide)
  hpaged := fun _ => valid_testPgL

private theorem valid_testSmallPagedL : testSmallPagedL.Valid 12 where
  hio := valid_testPagedIo
  hnCap := by decide
  hdisj := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [SlotIoLayout.ownedSet] at h1 h2
    rw [ite_eq_right (by decide)] at h2
    simp only [testPagedIo, pagedSlotIo, PageArenaLayout.ownedSet, PageArenaLayout.metaSet,
      PageArenaLayout.hdrSet, PageArenaLayout.dirSet, PageArenaLayout.tailSet,
      PageArenaLayout.itemSet, testPgL, Set.mem_union, Set.mem_Ico] at h1 h2
    have hpw1 : packedWords (4 * 4) 10 12 = 16 := by decide
    have hpw2 : packedWords (16 * 32) 10 12 = 429 := by decide
    have hpw3 : packedWords 64 (8 + 4) 12 = 66 := by decide
    omega

private theorem inFrontier_testSmallPagedL : testSmallPagedL.inFrontier 600 := by
  refine ⟨by decide, ?_⟩
  unfold SlotIoLayout.inFrontier testSmallPagedL testPagedIo pagedSlotIo
  rw [ite_eq_right (by decide)]
  exact inFrontier_testPgL

private theorem fits_insertPaged :
    ∀ i : Fin 17, Fits 12
      (WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ)) (testSmallPagedL, (99, 11)) i) :=
  fun i => by fin_cases i <;> decide

private abbrev pagedState₀ : Memory.State := ⟨Function.update oneItemMem 550 123, 600⟩

private abbrev pagedState₁ : Memory.State :=
  (Memory.spec 12).clientState pagedState₀ (smallEpochInitProg testSmallPagedL)

private theorem paged_550_not_owned : (550 : ℕ) ∉ testSmallPagedL.ownedSet := by
  simp only [SmallEpochLayout.ownedSet, SlotIoLayout.ownedSet]
  rw [ite_eq_right (by decide)]
  simp only [testPagedIo, pagedSlotIo, PageArenaLayout.ownedSet, PageArenaLayout.metaSet,
    PageArenaLayout.hdrSet, PageArenaLayout.dirSet, PageArenaLayout.tailSet,
    PageArenaLayout.itemSet, testPgL, Set.mem_union, Set.mem_Ico]
  have : packedWords (4 * 4) 10 12 = 16 ∧ packedWords (16 * 32) 10 12 = 429 ∧
      packedWords 64 (8 + 4) 12 = 66 := by decide
  omega

private theorem paged_state₀_setup :
    Memory.WellFormed 12 pagedState₀ ∧
    extractPageUnperm testPagedIo.pgL pagedState₀.mem = extractPageUnperm testPgL oneItemMem ∧
    testPagedIo.StateInvWithSlack pagedState₀.mem 0 0 := by
  have hu0 : extractPageUnperm testPagedIo.pgL pagedState₀.mem =
      extractPageUnperm testPgL oneItemMem :=
    extractPageUnperm_congr (by decide) fun a ha => Function.update_of_ne (fun (h : a = 550) =>
      paged_550_not_owned (Or.inr (Eq.mpr (congrArg (550 ∈ ·) (ite_eq_right (by decide) :
        testSmallPagedL.io.ownedSet = testPagedIo.pgL.ownedSet))
        (Or.inl (Eq.mp (congrArg (· ∈ testPagedIo.pgL.metaSet) h) ha))))) _ _
  have hwf0 : Memory.WellFormed 12 pagedState₀ := ⟨by decide, fun a =>
    if ha : a = 550 then ha ▸ (by decide : Fits 12 (pagedState₀.mem 550))
    else Eq.mpr (congrArg (Fits 12) (Function.update_of_ne ha 123 oneItemMem))
      (wellFormed_oneItemMem.mem_fits a)⟩
  have hinv_pg : testPagedIo.StateInvWithSlack pagedState₀.mem 0 0 := by
    rw [SlotIoLayout.StateInvWithSlack, ite_eq_right (by decide), hu0]
    exact ⟨inv_oneItemMem, rfl, by decide, by decide, fun h => absurd h (by decide), by decide⟩
  exact ⟨hwf0, hu0, hinv_pg⟩

theorem paged_smallEpoch_insert_partner_native :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 17 → Fin r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = pagedState₁.mem ∧ x.regs fr = 600 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ)) (testSmallPagedL, (99, 11)) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (smallEpochInsertProg (testSmallPagedL, (99, 11)))
          (memoryState fr x) + 1)) ∧
      y.mem (testSmallPagedL.metaBase + 1) = 1 ∧ y.mem 550 = 123 ∧
      (extractPagePair testPgL y.mem).virtLen testPagedIo.partner.side =
        (extractPagePair testPgL x.mem).virtLen testPagedIo.partner.side ∧
      (∀ idx < (extractPagePair testPgL x.mem).virtLen testPagedIo.partner.side,
        slotIoPairAt testPagedIo.partner y.mem idx = slotIoPairAt testPagedIo.partner x.mem idx) ∧
      y.mem ≠ x.mem ∧ y ≠ x := by
  obtain ⟨hwf0, hu0, hinv_pg⟩ := paged_state₀_setup
  have h1 := smallEpochInitProg_framedTriple (U := 256) (V := 16) hwf0 valid_testSmallPagedL
    inFrontier_testSmallPagedL hinv_pg
  obtain ⟨_, hwf1, hfr1, hinv1, hpart1⟩ := h1.post
  have hns1 : pagedState₁.mem 541 = 0 := hinv1.nSide_eq_card.trans (by decide)
  have h2 := smallEpochInsertProg_framedTriple hwf1 valid_testSmallPagedL
    (hfr1.symm ▸ inFrontier_testSmallPagedL) hinv1 (by decide) (by decide) ⟨99, by decide⟩
    ⟨11, by decide⟩ (fun _ => by
      have htot : (extractPagePair testPgL pagedState₁.mem).totalItems = 1 := by
        have hu1 : extractPageUnperm testPagedIo.pgL pagedState₁.mem =
            extractPageUnperm testPgL oneItemMem := (hpart1 (by decide)).1.trans hu0
        change (extractPageUnperm testPagedIo.pgL pagedState₁.mem).st.totalItems = 1
        rw [hu1]
        decide
      rw [SlotIoLayout.AppendCap, ite_eq_right (by decide)]
      exact Nat.le_trans (congrArg (· + 1) htot).le (by decide))
  let p := smallEpochInsertProg (testSmallPagedL, (99, 11))
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hst, _⟩ :=
    runNativeBounded realizesBounded_smallEpochInsert (w := 12) (fr := 600)
      (d := (testSmallPagedL, (99, 11))) (xMem := pagedState₁.mem) (by decide) hwf1.mem_fits
      fits_insertPaged ⟨valid_testSmallPagedL, inFrontier_testSmallPagedL⟩
      (Eq.mpr (congrArg (fun st => (Memory.spec 12).ValidHistory st
        ((Memory.spec 12).clientHistory st p))
        (Memory.State.ext rfl hfr1.symm : (⟨pagedState₁.mem, 600⟩ : Memory.State) = pagedState₁))
        h2.validHistory)
  have hm_eq : y.mem = ((Memory.spec 12).clientState pagedState₁ p).mem :=
    congrArg Memory.State.mem (hst.trans (congrArg (fun st => (Memory.spec 12).clientState st p)
      (Memory.State.ext hxmem (hxfr.trans hfr1.symm) : memoryState fr x = pagedState₁)))
  have hm1_2 : y.mem 541 = 1 := hm_eq ▸ h2.post.2.2.2.1.nSide_eq_card.trans (by decide)
  have hmem_ne : y.mem ≠ x.mem := fun heq => (by decide : 1 ≠ 0)
    (hm1_2.symm.trans ((congrFun heq _).trans ((congrFun hxmem _).trans hns1)))
  have hpart : (extractPagePair testPgL y.mem).virtLen testPagedIo.partner.side =
        (extractPagePair testPgL x.mem).virtLen testPagedIo.partner.side ∧
    ∀ idx < (extractPagePair testPgL x.mem).virtLen testPagedIo.partner.side,
      slotIoPairAt testPagedIo.partner y.mem idx = slotIoPairAt testPagedIo.partner x.mem idx := by
    rw [hm_eq, hxmem]
    exact ⟨(h2.post.2.2.2.2 (by decide)).2.1, (h2.post.2.2.2.2 (by decide)).2.2⟩
  exact ⟨r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hsrc, hy, hm1_2,
    hm_eq ▸ (h2.modifies.2 550 (hfr1.symm ▸ (by decide : 550 < 600)) paged_550_not_owned).trans
      ((h1.modifies.2 550 (by decide) paged_550_not_owned).trans
        (Function.update_self 550 123 oneItemMem)),
    hpart.1, hpart.2, hmem_ne, fun heq => hmem_ne (congrArg Data.mem heq)⟩

theorem paged_smallEpoch_init_insert_popAny_spec :
    let s₂ := (Memory.spec 12).clientState pagedState₁
      (smallEpochInsertProg (testSmallPagedL, (99, 11)))
    let r₃ := (Memory.spec 12).clientResult s₂ (smallEpochPopAnyProg testSmallPagedL)
    let s₃ := (Memory.spec 12).clientState s₂ (smallEpochPopAnyProg testSmallPagedL)
    r₃ = (99, 11) ∧ s₃.mem 541 = 0 ∧ s₃.mem 550 = 123 ∧
    (extractPageUnperm testPagedIo.pgL s₃.mem).cleanPhase = 0 ∧
    (extractPagePair testPgL s₃.mem).virtLen testPagedIo.partner.side =
      (extractPagePair testPgL pagedState₀.mem).virtLen testPagedIo.partner.side := by
  intro s₂ r₃ s₃
  obtain ⟨hwf0, hu0, hinv_pg⟩ := paged_state₀_setup
  have h1 := smallEpochInitProg_framedTriple (U := 256) (V := 16) hwf0 valid_testSmallPagedL
    inFrontier_testSmallPagedL hinv_pg
  obtain ⟨_, hwf1, hfr1, hinv1, hpart1⟩ := h1.post
  have hu1 : extractPageUnperm testPagedIo.pgL pagedState₁.mem =
      extractPageUnperm testPgL oneItemMem := (hpart1 (by decide)).1.trans hu0
  have hph1 : (extractPageUnperm testPagedIo.pgL pagedState₁.mem).cleanPhase = 0 := by
    rw [hu1]
    decide
  have h2 := smallEpochInsertProg_framedTriple hwf1 valid_testSmallPagedL
    (hfr1.symm ▸ inFrontier_testSmallPagedL) hinv1 (by decide) (by decide) ⟨99, by decide⟩
    ⟨11, by decide⟩ (fun _ => by
      have htot : (extractPagePair testPgL pagedState₁.mem).totalItems = 1 := by
        change (extractPageUnperm testPagedIo.pgL pagedState₁.mem).st.totalItems = 1
        rw [hu1]
        decide
      rw [SlotIoLayout.AppendCap, ite_eq_right (by decide)]
      exact Nat.le_trans (congrArg (· + 1) htot).le (by decide))
  obtain ⟨_, hwf2, hfr2, hinv2, hpart2⟩ := h2.post
  have hinv2' : testSmallPagedL.StateInv 256 16 0 s₂.mem
      (Function.update (fun _ : Fin 256 => none) ⟨99, by decide⟩ (some ⟨11, by decide⟩)) := by
    have hph1' : (extractPageUnperm testSmallPagedL.io.pgL
        ((Memory.spec testSmallPagedL.io.pgL.w).clientState pagedState₀
          (smallEpochInitProg testSmallPagedL)).mem).cleanPhase = 0 := hph1
    change testSmallPagedL.StateInv 256 16 _ s₂.mem _ at hinv2
    simpa [hph1'] using hinv2
  have hns2 : s₂.mem 541 = 1 := hinv2'.nSide_eq_card.trans (by decide)
  have h3 := smallEpochPopAnyProg_framedTriple hwf2 valid_testSmallPagedL
    ((hfr2.trans hfr1).symm ▸ inFrontier_testSmallPagedL) hinv2'
    (Eq.mpr (congrArg (0 < ·) hns2) Nat.one_pos)
  obtain ⟨_, _, hm1_3, ⟨u3, v3, hr3, hs3_u, _⟩, hpart3⟩ := h3.post
  have hu2 : extractPageUnperm testPagedIo.pgL s₂.mem =
      ((extractPageUnperm testPagedIo.pgL pagedState₁.mem).appendSlot testPagedIo.side).1 :=
    (hpart2 (by decide)).1
  have hph2 : (extractPageUnperm testPagedIo.pgL s₂.mem).cleanPhase = 0 := by
    rw [hu2]
    have hio1 := hinv1.2.1
    rw [SlotIoLayout.StateInvWithSlack, ite_eq_right (by decide)] at hio1
    exact (PageUnpermState.appendSlot_spec.{0} hio1.1 (fun _ => rfl) hio1.2.2.2.2.2).2.1 hph1
  have hu3 : extractPageUnperm testPagedIo.pgL s₃.mem =
      ((extractPageUnperm testPagedIo.pgL s₂.mem).popBackSlot testPagedIo.side).1 :=
    (hpart3 (by decide)).1
  have hph3 : (extractPageUnperm testPagedIo.pgL s₃.mem).cleanPhase = 0 := by
    rw [hu3]
    have hio2 := hinv2'.2.1
    rw [SlotIoLayout.StateInvWithSlack, ite_eq_right (by decide)] at hio2
    exact (PageUnpermState.popBackSlot_spec.{0} hio2.1
      (by rw [hio2.2.2.2.1, hns2]; exact Nat.one_pos) hio2.2.2.2.2.2).2.1 hph2
  have hr3_eq : r₃ = (99, 11) := by
    by_cases hu99 : u3 = ⟨99, by decide⟩
    · subst hu99
      have hv3 : v3 = ⟨11, by decide⟩ := Option.some.inj (by simpa using hs3_u.symm)
      have hr3' : r₃ = ((↑(⟨99, by decide⟩ : Fin 256) : ℕ), (↑v3 : ℕ)) := hr3
      exact hr3'.trans (by simp [hv3])
    · simp only [Function.update_of_ne hu99] at hs3_u
      cases hs3_u
  exact ⟨hr3_eq, hm1_3.trans (congrArg (· - 1) hns2),
    (h3.modifies.2 550 ((hfr2.trans hfr1).symm ▸ (by decide : 550 < 600))
      paged_550_not_owned).trans ((h2.modifies.2 550 (hfr1.symm ▸ (by decide : 550 < 600))
      paged_550_not_owned).trans ((h1.modifies.2 550 (by decide) paged_550_not_owned).trans
      (Function.update_self 550 123 oneItemMem))),
    hph3, (hpart3 (by decide)).2.1.trans ((hpart2 (by decide)).2.1.trans
      (congrArg (fun p => p.st.virtLen testPagedIo.partner.side) (hpart1 (by decide)).1))⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSmallEpoch
