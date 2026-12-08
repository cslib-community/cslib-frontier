/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Structure
import Mathlib.Logic.Function.Basic

/-!
# Page-Arena Initializers, Physical Swaps, and Side-Job Launcher (`PageArenaCoreProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena, its hysteresis thresholds, and all Word-RAM directory/tail initializers, physical
tail-slot swap, and side-job launcher programs and proofs in this module are **original**
constructions of this development.

Target consumers:
* `PageUnpermState.unpermStep` and downstream operational layers (`#5356`) consume
  `pageSwapPhysPagesDirProg`, `pageSwapTailSlotsProg`, and `pageMaybeStartJobProg`.
* `IncrementalRebuild` table allocation / Phase-1 arena initialization (`#3167`, `#5356`)
  consumes `pageInitDirBatchProg` and `pageInitTailBatchProg` (iterated across batches via
  their prefix- and tail-preserving `Memory.FramedTriple` contracts).

Built atop `PageArenaBaseProg`, all `5` public `Memory.Prog` operations carry
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`
memory-operation bounds (yielding native instruction bounds with a realization-dependent
multiplier):

1. **Directory swap and Phase-1 initializers (`pageSwapPhysPagesDirProg`,
   `pageInitDirBatchProg`, `pageInitTailBatchProg`)**.
2. **Physical tail-slot swap and job launcher (`pageSwapTailSlotsProg`,
   `pageMaybeStartJobProg`)**.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageSwapPhysPagesDirProg`,
  `pageInitDirBatchProg`, `pageInitTailQbMod`, `pageInitTailBatchProg`,
  `pageSwapTailSlotsProg`, `pageMaybeStartJobProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageSwapPhysPagesDir`
  with `rwConfined_pageSwapPhysPagesDirProg` and `pageSwapPhysPagesDirProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitDirBatch`,
  `rwConfined_pageInitDirBatchProg`, `pageInitDirBatchProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitTailBatch`,
  `rwConfined_pageInitTailBatchProg`, `pageInitTailBatchProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageSwapTailSlots`,
  `rwConfined_pageSwapTailSlotsProg`, `pageSwapTailSlotsProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageMaybeStartJob`,
  `rwConfined_pageMaybeStartJobProg`, `pageMaybeStartJobProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Pure `extractPageUnperm` Update Lemmas and Directory Swaps -/

private theorem readPacked_writePacked_at {base N k w idx val j : ℕ}
    (hw : 0 < w) (hidx : idx < N) (hval : val < 2 ^ k) (hj : j < N) (mem : ℕ → ℕ) :
    readPacked base k w (writePacked base k w mem idx val) j =
      if j = idx then val else readPacked base k w mem j := by
  have hb := congrFun
    (readPacked_writePacked_bounded (base := base) (N := N) hw hidx hval mem) j
  simp only [hj, ↓reduceIte, Function.update_apply] at hb
  exact hb

private theorem extractPageUnperm_of_fields {L : PageArenaLayout}
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (hpo : (extractPagePair L m₁).pageOf = po)
    (hos : (extractPagePair L m₁).ownerSide = os)
    (hov : (extractPagePair L m₁).ownerVp = ov)
    (htr : (extractPagePair L m₁).tailRes = tr)
    (htos : (extractPagePair L m₁).tailOwnerSide = tos)
    (htor : (extractPagePair L m₁).tailOwnerRing = tor) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  unfold extractPageUnperm
  unfold extractPagePair at hpo hos hov htr htos htor ⊢
  dsimp only at hpo hos hov htr htos htor ⊢
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, hh 0 (by decide), hh 1 (by decide), hh 12 (by decide)⟩
  rw [PagePairState.mk.injEq]
  refine ⟨hh 2 (by decide), ?_, ?_, ?_, hpo, hos, hov, htr, htos, htor,
    by rw [hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)]⟩
  all_goals
    ext s
    cases s <;> exact hh _ (by decide)

private theorem extractPageUnperm_of_dir_write {L : PageArenaLayout}
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (ht : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    (hpo : (extractPagePair L m₁).pageOf = po)
    (hos : (extractPagePair L m₁).ownerSide = os)
    (hov : (extractPagePair L m₁).ownerVp = ov) :
    extractPageUnperm L m₁ =
      { extractPageUnperm L m₂ with
        st := { extractPagePair L m₂ with pageOf := po, ownerSide := os, ownerVp := ov } } := by
  obtain ⟨htr, htos, htor⟩ := extractPagePair_tail_eq_of ht
  exact extractPageUnperm_of_fields hh hpo hos hov htr htos htor

private theorem extractPageUnperm_of_tail_write {L : PageArenaLayout}
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hd : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (htr : (extractPagePair L m₁).tailRes = tr)
    (htos : (extractPagePair L m₁).tailOwnerSide = tos)
    (htor : (extractPagePair L m₁).tailOwnerRing = tor) :
    extractPageUnperm L m₁ =
      { extractPageUnperm L m₂ with
        st := { extractPagePair L m₂ with
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  obtain ⟨hpo, hos, hov⟩ := extractPagePair_dir_eq_of hd
  exact extractPageUnperm_of_fields hh hpo hos hov htr htos htor

private theorem dir_tail_disjoint {L : PageArenaLayout} (hvL : L.Valid L.w) :
    Disjoint
      (Set.Ico (L.metaBase + L.offDir)
        (L.metaBase + L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w))
      (Set.Ico (L.metaBase + L.offTail)
        (L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w)) :=
  Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [Set.mem_Ico] at h1 h2
    have := hvL.hdirTail
    omega

private theorem extractPageUnperm_writePageOf {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + Bool.rec 0 1 side) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          pageOf := fun s' vp' =>
            if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp' } } := by
  dsimp only
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hmaxPagesCap
  have hidx : 4 * vp + Bool.rec 0 1 side < 4 * L.maxPages := by
    cases side <;> dsimp only <;> omega
  refine extractPageUnperm_of_dir_write
    (fun k hk => writePacked_outside hw mem hidx val fun hmem =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hmem ⟨Nat.le_add_right _ _, by omega⟩)
    (fun t ht => readPacked_writePacked_ico_disjoint hw ht hidx (dir_tail_disjoint hvL).symm)
    ?_ ?_ ?_
  · ext s' vp'
    unfold extractPagePair
    dsimp only
    by_cases hlt : vp' < L.maxPages
    · simp only [hlt, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by cases s' <;> dsimp only <;> omega)]
      have hiff : (4 * vp' + Bool.rec 0 1 s' = 4 * vp + Bool.rec 0 1 side) ↔
          (s' = side ∧ vp' = vp) := by
        cases s' <;> cases side
        · exact ⟨fun h => ⟨rfl, by change 4 * vp' + 0 = 4 * vp + 0 at h; omega⟩,
            fun ⟨_, h⟩ => by subst h; rfl⟩
        · exact ⟨fun h => by change 4 * vp' + 0 = 4 * vp + 1 at h; omega,
            fun ⟨h, _⟩ => by cases h⟩
        · exact ⟨fun h => by change 4 * vp' + 1 = 4 * vp + 0 at h; omega,
            fun ⟨h, _⟩ => by cases h⟩
        · exact ⟨fun h => ⟨rfl, by change 4 * vp' + 1 = 4 * vp + 1 at h; omega⟩,
            fun ⟨_, h⟩ => by subst h; rfl⟩
      simp only [hiff]
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : s' = side ∧ vp' = vp
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hvp hlt
      · simp [h1]
  · ext P
    unfold extractPagePair
    dsimp only
    by_cases hP : P < L.maxPages
    · simp only [hP, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by omega),
        ite_eq_right (by cases side <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hP, ↓reduceIte]
  · ext P
    unfold extractPagePair
    dsimp only
    by_cases hP : P < L.maxPages
    · simp only [hP, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by omega),
        ite_eq_right (by cases side <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hP, ↓reduceIte]

private theorem extractPageUnperm_writeOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) vp
    extractPageUnperm L m₂ =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          ownerSide := Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0))
          ownerVp := Function.update (extractPagePair L mem).ownerVp P vp } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hmaxPagesCap
  have hi2 : 4 * P + 2 < 4 * L.maxPages := by omega
  have hi3 : 4 * P + 3 < 4 * L.maxPages := by omega
  refine extractPageUnperm_of_dir_write
    (fun k hk => by
      rw [writePacked_outside hw _ hi3 vp fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
        writePacked_outside hw _ hi2 sb fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩])
    (fun t ht => (readPacked_writePacked_ico_disjoint hw ht hi3 (dir_tail_disjoint hvL).symm).trans
      (readPacked_writePacked_ico_disjoint hw ht hi2 (dir_tail_disjoint hvL).symm))
    ?_ ?_ ?_
  · ext s' vp'
    unfold extractPagePair
    dsimp only
    by_cases hlt : vp' < L.maxPages
    · have hlt' : 4 * vp' + Bool.rec 0 1 s' < 4 * L.maxPages := by
        cases s' <;> dsimp only [Bool.rec] <;> omega
      simp only [hlt, ↓reduceIte]
      rw [readPacked_writePacked_at hw hi3 hvp hlt', readPacked_writePacked_at hw hi2 hsb hlt',
        ite_eq_right (by cases s' <;> dsimp only [Bool.rec] <;> omega),
        ite_eq_right (by cases s' <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hlt, ↓reduceIte]
  · ext P'
    unfold extractPagePair
    dsimp only
    by_cases hlt : P' < L.maxPages
    · simp only [hlt, ↓reduceIte]
      rw [readPacked_writePacked_at hw hi3 hvp (by omega),
        readPacked_writePacked_at hw hi2 hsb (by omega), ite_eq_right (by omega)]
      by_cases heq : P' = P
      · subst heq
        simp [Function.update_self]
      · rw [ite_eq_right (by omega), Function.update_of_ne heq, ite_eq_left hlt]
    · by_cases heq : P' = P
      · subst heq
        exact absurd hP hlt
      · simp [hlt, Function.update_of_ne heq]
  · ext P'
    unfold extractPagePair
    dsimp only
    by_cases hlt : P' < L.maxPages
    · simp only [hlt, ↓reduceIte]
      rw [readPacked_writePacked_at hw hi3 hvp (by omega)]
      by_cases heq : P' = P
      · subst heq
        simp [Function.update_self]
      · rw [ite_eq_right (by omega), readPacked_writePacked_at hw hi2 hsb (by omega),
          ite_eq_right (by omega), Function.update_of_ne heq, ite_eq_left hlt]
    · by_cases heq : P' = P
      · subst heq
        exact absurd hP hlt
      · simp [hlt, Function.update_of_ne heq]

private theorem extractPageUnperm_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } } := by
  dsimp only
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hpgTail
  have hidx : 4 * L.pgB * Bool.rec 0 1 side + k < 16 * L.pgB := by
    cases side <;> dsimp only <;> omega
  refine extractPageUnperm_of_tail_write
    (fun j hj => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (fun d hd => readPacked_writePacked_ico_disjoint hw hd hidx (dir_tail_disjoint hvL))
    ?_ ?_ ?_
  · ext s' k'
    unfold extractPagePair
    dsimp only
    by_cases hlt : k' < 4 * L.pgB
    · simp only [hlt, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by cases s' <;> dsimp only <;> omega)]
      have hiff : (4 * L.pgB * Bool.rec 0 1 s' + k' = 4 * L.pgB * Bool.rec 0 1 side + k) ↔
          (s' = side ∧ k' = k) := by
        cases s' <;> cases side
        · exact ⟨fun h => ⟨rfl, by change 4 * L.pgB * 0 + k' = 4 * L.pgB * 0 + k at h; omega⟩,
            fun ⟨_, h⟩ => by subst h; rfl⟩
        · exact ⟨fun h => by change 4 * L.pgB * 0 + k' = 4 * L.pgB * 1 + k at h; omega,
            fun ⟨h, _⟩ => by cases h⟩
        · exact ⟨fun h => by change 4 * L.pgB * 1 + k' = 4 * L.pgB * 0 + k at h; omega,
            fun ⟨h, _⟩ => by cases h⟩
        · exact ⟨fun h => ⟨rfl, by change 4 * L.pgB * 1 + k' = 4 * L.pgB * 1 + k at h; omega⟩,
            fun ⟨_, h⟩ => by subst h; rfl⟩
      simp only [hiff]
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : s' = side ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hk hlt
      · simp [h1]
  · ext res
    unfold extractPagePair
    dsimp only
    by_cases hres : res < 8 * L.pgB
    · simp only [hres, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by omega),
        ite_eq_right (by cases side <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hres, ↓reduceIte]
  · ext res
    unfold extractPagePair
    dsimp only
    by_cases hres : res < 8 * L.pgB
    · simp only [hres, ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx hval (by omega),
        ite_eq_right (by cases side <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hres, ↓reduceIte]

private theorem extractPageUnperm_writeTailOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {res k : ℕ} (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 8 * L.pgB) :
    let enc := 2 * k + if side then 1 else 0
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) enc
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailOwnerSide := Function.update (extractPagePair L mem).tailOwnerSide res side
          tailOwnerRing := Function.update (extractPagePair L mem).tailOwnerRing res k } } := by
  dsimp only
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hidx : 8 * L.pgB + res < 16 * L.pgB := by omega
  have henc : 2 * k + (if side then 1 else 0) < 2 ^ L.ptrB := by
    have := hvL.hpgTail
    cases side <;> simp <;> omega
  refine extractPageUnperm_of_tail_write
    (fun j hj => writePacked_outside hw mem hidx _ fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (fun d hd => readPacked_writePacked_ico_disjoint hw hd hidx (dir_tail_disjoint hvL))
    ?_ ?_ ?_
  · ext s' k'
    unfold extractPagePair
    dsimp only
    by_cases hk' : k' < 4 * L.pgB
    · simp only [hk', ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx henc (by cases s' <;> dsimp only <;> omega),
        ite_eq_right (by cases s' <;> dsimp only [Bool.rec] <;> omega)]
    · simp only [hk', ↓reduceIte]
  · ext r'
    unfold extractPagePair
    dsimp only
    by_cases hr' : r' < 8 * L.pgB
    · simp only [hr', ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx henc (by omega)]
      by_cases heq : r' = res
      · subst heq
        simp only [Function.update_self]
        cases side <;> simp
      · rw [ite_eq_right (by omega), Function.update_of_ne heq, ite_eq_left hr']
    · by_cases heq : r' = res
      · subst heq
        exact absurd hres hr'
      · simp [hr', Function.update_of_ne heq]
  · ext r'
    unfold extractPagePair
    dsimp only
    by_cases hr' : r' < 8 * L.pgB
    · simp only [hr', ↓reduceIte]
      rw [readPacked_writePacked_at hw hidx henc (by omega)]
      by_cases heq : r' = res
      · subst heq
        rw [ite_eq_left (by omega), Function.update_self]
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          omega
      · rw [ite_eq_right (by omega), Function.update_of_ne heq, ite_eq_left hr']
    · by_cases heq : r' = res
      · subst heq
        exact absurd hres hr'
      · simp [hr', Function.update_of_ne heq]

private theorem extractPageUnperm_of_dir_tail_eq {L : PageArenaLayout} (hvL : L.Valid L.w)
    {m₁ m₂ : ℕ → ℕ} (hdir : ∀ a ∈ L.dirSet, m₁ a = m₂ a)
    (htail : ∀ a ∈ L.tailSet, m₁ a = m₂ a) (h2 : m₁ (L.hdrBase + 2) = m₂ (L.hdrBase + 2)) :
    extractPageUnperm L m₁ =
      { st := { extractPagePair L m₂ with
          fullPages := fun s => if s then m₁ (L.hdrBase + 4) else m₁ (L.hdrBase + 3)
          tailCount := fun s => if s then m₁ (L.hdrBase + 6) else m₁ (L.hdrBase + 5)
          tailHead := fun s => if s then m₁ (L.hdrBase + 8) else m₁ (L.hdrBase + 7)
          job := decodePageJob (m₁ (L.hdrBase + 9)) (m₁ (L.hdrBase + 10))
            (m₁ (L.hdrBase + 11)) }
        cleanPhase := m₁ (L.hdrBase + 0)
        cleanVp := m₁ (L.hdrBase + 1)
        cleanOff := m₁ (L.hdrBase + 12) } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  obtain ⟨hpo, hos, hov⟩ := extractPagePair_dir_eq_of (L := L)
    (fun _ hlt => readPacked_congr hw hdir hlt)
  obtain ⟨htr, htos, htor⟩ := extractPagePair_tail_eq_of (L := L)
    (fun _ hlt => readPacked_congr hw htail hlt)
  unfold extractPageUnperm
  unfold extractPagePair at hpo hos hov htr htos htor ⊢
  dsimp only at hpo hos hov htr htos htor ⊢
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [PagePairState.mk.injEq]
  exact ⟨h2, rfl, rfl, rfl, hpo, hos, hov, htr, htos, htor, rfl⟩

private theorem extractPageUnperm_writeJob {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (jk js jc : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 9) jk) (L.hdrBase + 10) js) (L.hdrBase + 11) jc
    extractPageUnperm L m' = { extractPageUnperm L mem with
      st := { extractPagePair L mem with job := decodePageJob jk js jc } } := by
  let m' := Function.update (Function.update (Function.update mem
    (L.hdrBase + 9) jk) (L.hdrBase + 10) js) (L.hdrBase + 11) jc
  have ha_ne : ∀ a, a ∉ L.hdrSet → ∀ k < 14, a ≠ L.hdrBase + k := fun a ha k hk heq =>
    ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
  have hne : ∀ k < 14, k ≠ 9 → k ≠ 10 → k ≠ 11 → m' (L.hdrBase + k) = mem (L.hdrBase + k) :=
    fun k _ h9 h10 h11 => by
      dsimp only [m']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  have hdir : ∀ a ∈ L.dirSet, m' a = mem a := fun a ha => by
    have hno := ha_ne a (Set.disjoint_right.mp hvL.hdisjHdrDir ha)
    dsimp only [m']
    rw [Function.update_of_ne (hno 11 (by decide)), Function.update_of_ne (hno 10 (by decide)),
      Function.update_of_ne (hno 9 (by decide))]
  have htail : ∀ a ∈ L.tailSet, m' a = mem a := fun a ha => by
    have hno := ha_ne a (Set.disjoint_right.mp hvL.hdisjHdrTail ha)
    dsimp only [m']
    rw [Function.update_of_ne (hno 11 (by decide)), Function.update_of_ne (hno 10 (by decide)),
      Function.update_of_ne (hno 9 (by decide))]
  change extractPageUnperm L m' = _
  rw [extractPageUnperm_of_dir_tail_eq hvL hdir htail (hne 2 (by decide) (by decide) (by decide)
    (by decide))]
  unfold extractPageUnperm extractPagePair
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, hne 0 (by decide) (by decide) (by decide) (by decide),
    hne 1 (by decide) (by decide) (by decide) (by decide),
    hne 12 (by decide) (by decide) (by decide) (by decide)⟩
  rw [PagePairState.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · ext s
    cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)
  · ext s
    cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)
  · ext s
    cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)
  · dsimp only [m']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega), Function.update_self, Function.update_self]

private def pageWriteJobProg (hb jk js jc : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 9, (hb + 10, hb + 11)), (jk, (js, jc)))

private theorem pageWriteJobProg_framedTriple {L : PageArenaLayout} {jk js jc : ℕ} {S : Set ℕ}
    {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hjk : Fits L.w jk) (hjs : Fits L.w js) (hjc : Fits L.w jc) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteJobProg L.hdrBase jk js jc) 3 S
      fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
          st := { extractPagePair L s.mem with job := decodePageJob jk js jc } } :=
  (pageWriteScalarTripleProg_framedTriple
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    hjk hjs hjc (hsub ⟨Nat.le_add_right _ _, by omega⟩)
    (hsub ⟨Nat.le_add_right _ _, by omega⟩) (hsub ⟨Nat.le_add_right _ _, by omega⟩)).mono
    le_rfl fun _ _ ⟨hr, ht⟩ => by
      subst ht
      exact ⟨hr, rfl, extractPageUnperm_writeJob hvL s.mem jk js jc⟩

/-- Swap two physical pages `p₁` and `p₂` inside the `offDir` directory (`pageOf`, `ownerSide`,
`ownerVp`), refining `PagePairState.swapPhysPages` (`¬ReadsWidth`, bounded by `≤ 32` memory
operations). -/
def pageSwapPhysPagesDirProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ < L.maxPages ∧ p₂ < L.maxPages then do
      let o₁ ← pageReadOwnerProg (L, p₁)
      let o₂ ← pageReadOwnerProg (L, p₂)
      pageWritePageOfProg ((L, o₁), p₂)
      pageWritePageOfProg ((L, o₂), p₁)
      pageWriteOwnerProg ((L, p₁), o₂)
      pageWriteOwnerProg ((L, p₂), o₁)
    else
      pure ()

theorem rwConfined_pageSwapPhysPagesDirProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) := by
  unfold pageSwapPhysPagesDirProg
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadOwnerProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadOwnerProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadOwnerProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadOwnerProg]
  refine Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hR hW) ?_
  refine Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hR hW) ?_
  refine Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hR hW) ?_
  exact rwConfined_pageWriteOwnerProg hw hR hW

theorem realizesBounded_pageSwapPhysPagesDir :
    RealizesBounded .exact pageSwapPhysPagesDirProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hro := realizesBounded_pageReadOwner
  have hwp := realizesBounded_pageWritePageOf
  have hwo := realizesBounded_pageWriteOwner
  realize
  all_goals (
    rcases d with ⟨L, p₁, p₂⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hcs_ro : ∀ P s', (Memory.spec 0).clientState s' (pageReadOwnerProg (L, P)) = s' :=
      fun P s' =>
        (rwConfined_pageReadOwnerProg (hv.hwEq ▸ hw) Set.Subset.rfl).clientState_eq_of_empty
    have hf_wp : ∀ o v s',
        ((Memory.spec 0).clientState s' (pageWritePageOfProg ((L, o), v))).frontier = s'.frontier :=
      fun o v s' =>
        (rwConfined_pageWritePageOfProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    have hf_wo : ∀ P o s',
        ((Memory.spec 0).clientState s' (pageWriteOwnerProg ((L, P), o))).frontier = s'.frontier :=
      fun P o s' =>
        (rwConfined_pageWriteOwnerProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    simp only [hcs_ro, hf_wp, hf_wo] at *
    first | exact hv | exact hfr)

private theorem swap2_bool_fun_eq (f : Bool → ℕ → ℕ) (s₁ : Bool) (k₁ v₁ : ℕ)
    (s₂ : Bool) (k₂ v₂ : ℕ) :
    (fun s' k' =>
      if s' = s₂ ∧ k' = k₂ then v₂ else if s' = s₁ ∧ k' = k₁ then v₁ else f s' k') =
      Function.update
        (Function.update f s₁ (Function.update (f s₁) k₁ v₁))
        s₂ (Function.update (if s₂ = s₁ then Function.update (f s₁) k₁ v₁ else f s₂) k₂ v₂) := by
  ext s' k'
  have hu := congrFun
    (Function.uncurry_update_update
      (Function.update f s₁ (Function.update (f s₁) k₁ v₁)) s₂ k₂ v₂) (s', k')
  symm
  have hs2 : (if s₂ = s₁ then Function.update (f s₁) k₁ v₁ else f s₂) =
      Function.update f s₁ (Function.update (f s₁) k₁ v₁) s₂ :=
    (Function.update_apply ..).symm
  rw [hs2]
  change Function.uncurry
    (Function.update (Function.update f s₁ (Function.update (f s₁) k₁ v₁)) s₂
      (Function.update (Function.update f s₁ (Function.update (f s₁) k₁ v₁) s₂) k₂ v₂))
    (s', k') = _
  rw [hu, Function.uncurry_update_update]
  simp only [Function.update_apply, Prod.ext_iff, Function.uncurry_apply_pair]

private theorem swapPhysPages_extract_eq {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L mem).ownerVp p₂ < L.maxPages) :
    let st := extractPagePair L mem
    let ho1_sb := if st.ownerSide p₁ then 1 else 0
    let ho2_sb := if st.ownerSide p₂ then 1 else 0
    let m1 := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * st.ownerVp p₁ + if ho1_sb = 0 then 0 else 1) p₂
    let m2 := writePacked (L.metaBase + L.offDir) L.ptrB L.w m1
      (4 * st.ownerVp p₂ + if ho2_sb = 0 then 0 else 1) p₁
    let m3 := writePacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w m2 (4 * p₁ + 2) ho2_sb)
      (4 * p₁ + 3) (st.ownerVp p₂)
    let m4 := writePacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w m3 (4 * p₂ + 2) ho1_sb)
      (4 * p₂ + 3) (st.ownerVp p₁)
    extractPageUnperm L m4 =
      { extractPageUnperm L mem with st := st.swapPhysPages p₁ p₂ } := by
  dsimp only
  set st := extractPagePair L mem
  have h1p : (1 : ℕ) < 2 ^ L.ptrB := by
    have := hvL.hpgTail
    have := hvL.hpgB
    omega
  have hvp_lt : ∀ v, v < L.maxPages → v < 2 ^ L.ptrB := fun v _ => by
    have := hvL.hmaxPagesCap
    omega
  have hsb_lt : ∀ b : Bool, (if b then 1 else 0) < 2 ^ L.ptrB := fun b => by
    cases b
    · exact Nat.zero_lt_of_lt h1p
    · exact h1p
  have hsb_fix : ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = Bool.rec 0 1 b := by
    rintro (_ | _) <;> rfl
  have hst_wo : ∀ (m : ℕ → ℕ) {P sb vp : ℕ}, P < L.maxPages → sb < 2 ^ L.ptrB →
      vp < 2 ^ L.ptrB →
      extractPagePair L (writePacked (L.metaBase + L.offDir) L.ptrB L.w
        (writePacked (L.metaBase + L.offDir) L.ptrB L.w m (4 * P + 2) sb) (4 * P + 3) vp) =
      { extractPagePair L m with
        ownerSide := Function.update (extractPagePair L m).ownerSide P (decide (sb ≠ 0))
        ownerVp := Function.update (extractPagePair L m).ownerVp P vp } :=
    fun m {P sb vp} hP hsb hvp =>
      congrArg PageUnpermState.st (extractPageUnperm_writeOwner hvL m hP hsb hvp)
  have hst_wp : ∀ (m : ℕ → ℕ) (side : Bool) {vp val : ℕ}, vp < L.maxPages → val < 2 ^ L.ptrB →
      extractPagePair L (writePacked (L.metaBase + L.offDir) L.ptrB L.w m
        (4 * vp + Bool.rec 0 1 side) val) =
      { extractPagePair L m with
        pageOf := fun s' vp' =>
          if s' = side ∧ vp' = vp then val else (extractPagePair L m).pageOf s' vp' } :=
    fun m side {vp val} hvp hval =>
      congrArg PageUnpermState.st (extractPageUnperm_writePageOf hvL m side hvp hval)
  simp only [hsb_fix]
  rw [extractPageUnperm_writeOwner hvL _ hp₂ (hsb_lt _) (hvp_lt _ hv₁),
    hst_wo _ hp₁ (hsb_lt _) (hvp_lt _ hv₂),
    extractPageUnperm_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt _ hv₂),
    hst_wp _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁),
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁),
    hst_wp _ (st.ownerSide p₁) hv₁ (hvp_lt p₂ hp₂),
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₁) hv₁ (hvp_lt p₂ hp₂)]
  dsimp only [PagePairState.swapPhysPages, st]
  congr 1
  congr 1
  · simpa [Function.update] using swap2_bool_fun_eq (extractPagePair L mem).pageOf
      ((extractPagePair L mem).ownerSide p₁) ((extractPagePair L mem).ownerVp p₁) p₂
      ((extractPagePair L mem).ownerSide p₂) ((extractPagePair L mem).ownerVp p₂) p₁
  · ext P
    cases st.ownerSide p₁ <;> cases st.ownerSide p₂ <;>
      by_cases h2 : P = p₂ <;> by_cases h1 : P = p₁ <;> simp [Function.update, h1, h2]

theorem pageSwapPhysPagesDirProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L s.mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L s.mem).ownerVp p₂ < L.maxPages) :
    Memory.FramedTriple L.w s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) 32 L.dirSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          { extractPageUnperm L s.mem with
            st := (extractPagePair L s.mem).swapPhysPages p₁ p₂ } := by
  have hwf_wp : ∀ {m idx val}, Memory.WellFormed L.w ⟨m, s.frontier⟩ →
      Memory.WellFormed L.w
        ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w m idx val, s.frontier⟩ :=
    fun h => wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) h
  set st := extractPagePair L s.mem
  have hro₁ := pageReadOwnerProg_framedTriple hvL hfr hp₁
  have hro₂ := pageReadOwnerProg_framedTriple hvL hfr hp₂
  have hwp₁ := pageWritePageOfProg_framedTriple hwf hvL hfr
    (sb := if st.ownerSide p₁ then 1 else 0) (val := p₂) hv₁ Set.Subset.rfl
  let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem
    (4 * st.ownerVp p₁ + if (if st.ownerSide p₁ then 1 else 0) = 0 then 0 else 1) p₂
  have hwf₁ : Memory.WellFormed L.w ⟨m₁, s.frontier⟩ := hwf_wp hwf
  have hwp₂ := pageWritePageOfProg_framedTriple hwf₁ hvL hfr
    (sb := if st.ownerSide p₂ then 1 else 0) (val := p₁) hv₂ Set.Subset.rfl
  let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁
    (4 * st.ownerVp p₂ + if (if st.ownerSide p₂ then 1 else 0) = 0 then 0 else 1) p₁
  have hwf₂ : Memory.WellFormed L.w ⟨m₂, s.frontier⟩ := hwf_wp hwf₁
  have hwo₁ := pageWriteOwnerProg_framedTriple (P := p₁)
    (sb := if st.ownerSide p₂ then 1 else 0) (vp := st.ownerVp p₂)
    hwf₂ hvL hfr hp₁ Set.Subset.rfl
  let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂ (4 * p₁ + 2)
      (if st.ownerSide p₂ then 1 else 0)) (4 * p₁ + 3) (st.ownerVp p₂)
  have hwf₃ : Memory.WellFormed L.w ⟨m₃, s.frontier⟩ := hwf_wp (hwf_wp hwf₂)
  have hwo₂ := pageWriteOwnerProg_framedTriple (P := p₂)
    (sb := if st.ownerSide p₁ then 1 else 0) (vp := st.ownerVp p₁)
    hwf₃ hvL hfr hp₂ Set.Subset.rfl
  unfold pageSwapPhysPagesDirProg
  dsimp only
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  framed_triple
  exact ⟨rfl, hwf_wp (hwf_wp hwf₃), rfl, swapPhysPages_extract_eq hvL s.mem hp₁ hp₂ hv₁ hv₂⟩

/-! ## Section 2: Phase-1 Initializers (`pageInitDirBatchProg`, `pageInitTailBatchProg`) -/

private def pageInitDirStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, cur) =>
    if cur < L.maxPages then do
      pageWritePageOfProg ((L, (0, cur)), cur)
      pageWritePageOfProg ((L, (1, cur)), 0)
      pageWriteOwnerProg ((L, cur), (0, cur))
      pure (cur + 1)
    else do
      let _ ← Memory.read L.hdrBase
      pure cur

private theorem memoryCost_pageInitDirStepProg_pos (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageInitDirStepProg x) s := by
  rcases x with ⟨L, cur⟩
  unfold pageInitDirStepProg
  dsimp only
  split_ifs with hc
  · rw [Realization.memoryCost_bind', memoryCost_pageWritePageOfProg hc]
    omega
  · rw [Realization.memoryCost_bind', memoryCost_read]
    omega

private theorem rwConfined_pageInitDirStepProg {L : PageArenaLayout} {cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageInitDirStepProg (L, cur)) := by
  have hRd : L.dirSet ⊆ R := fun a ha => hR (Or.inl (Or.inr ha))
  unfold pageInitDirStepProg
  refine Memory.RWConfined.ite (fun _ => ?_) fun _ =>
    Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (k := 0) hR (by decide))
      (Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hRd hW)
    (Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hRd hW)
      (Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hRd hW)
        (Memory.RWConfined.pure _)))

private theorem realizesBounded_pageInitDirStep :
    RealizesBounded .exact pageInitDirStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_pageWritePageOf
  have hwo := realizesBounded_pageWriteOwner
  realize
  all_goals (
    rcases d with ⟨L, cur⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hpow
    have hfr1 : ∀ sb vp val s',
        ((Memory.spec 0).clientState s' (pageWritePageOfProg ((L, (sb, vp)), val))).frontier =
          s'.frontier := fun sb vp val s' =>
      (rwConfined_pageWritePageOfProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    simp only [hfr1] at *
    first
      | exact hv
      | exact hfr
      | (have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
         have hfr_w := hmem.frontier_fits
         have hhdr := hfr.1
         omega))

/-- Batched Phase-1 directory initializer parameterized by `(cur, fuel)` (`¬ReadsWidth`,
bounded by `≤ 16 * fuel` memory operations). -/
def pageInitDirBatchProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((L, cur), fuel) => iterate pageInitDirStepProg L fuel cur

theorem rwConfined_pageInitDirBatchProg {L : PageArenaLayout} {cur fuel : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageInitDirBatchProg ((L, cur), fuel)) := by
  unfold pageInitDirBatchProg
  refine Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    (fun _ _ _ _ _ => ⟨rwConfined_pageInitDirStepProg hw hR hW, trivial⟩)

theorem realizesBounded_pageInitDirBatch :
    RealizesBounded .exact pageInitDirBatchProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  refine (RealizesBounded.iterate₀ (WordEncoding.encode (α := PageArenaLayout))
    (WordEncoding.encode (α := ℕ)) realizesBounded_pageInitDirStep
    memoryCost_pageInitDirStepProg_pos).consequence
    (fun w ((L, cur), fuel) s _ _ ⟨hv, hfr⟩ =>
      iterationSafe_of_stepInv pageInitDirStepProg _ w L
        (fun _ _ s' => L.Valid w ∧ L.inFrontier s'.frontier)
        (fun _ cur' s' ⟨hv', hfr'⟩ => ⟨⟨hv', hfr'⟩, hv',
          (rwConfined_pageInitDirStepProg (hv'.hwEq ▸ hv'.hw_pos) Set.Subset.rfl
            Set.Subset.rfl).frontier_eq.symm ▸ hfr'⟩)
        ⟨hv, hfr⟩)
    (fun _ _ => le_rfl)

private theorem pageInitDirStep_framed {L : PageArenaLayout} {s : Memory.State} {cur : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hcur : cur ≤ L.maxPages) :
    Memory.FramedTriple L.w s (pageInitDirStepProg (L, cur)) 16 L.dirSet
      fun r t => r = min L.maxPages (cur + 1) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ vp < L.maxPages, vp ≠ cur →
          (∀ side, (extractPagePair L t.mem).pageOf side vp =
            (extractPagePair L s.mem).pageOf side vp) ∧
          (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
          (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp) ∧
        (cur < L.maxPages →
          (extractPagePair L t.mem).pageOf false cur = cur ∧
          (extractPagePair L t.mem).pageOf true cur = 0 ∧
          (extractPagePair L t.mem).ownerSide cur = false ∧
          (extractPagePair L t.mem).ownerVp cur = cur) := by
  unfold pageInitDirStepProg
  dsimp only
  by_cases hc : cur < L.maxPages
  · rw [ite_eq_left hc]
    have hcur_p : cur < 2 ^ L.ptrB := by have := hvL.hmaxPagesCap; omega
    have h0_p : (0 : ℕ) < 2 ^ L.ptrB := Nat.pos_of_ne_zero (by positivity)
    have hwf_wp : ∀ {m idx val}, Memory.WellFormed L.w ⟨m, s.frontier⟩ →
        Memory.WellFormed L.w
          ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w m idx val, s.frontier⟩ :=
      fun h => wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) h
    let m1 := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * cur + 0) cur
    have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ := hwf_wp hwf
    let m2 := writePacked (L.metaBase + L.offDir) L.ptrB L.w m1 (4 * cur + 1) 0
    have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ := hwf_wp hwf1
    have hw1 := pageWritePageOfProg_framedTriple (sb := 0) (val := cur) hwf hvL hfr hc
      Set.Subset.rfl
    have hw2 := pageWritePageOfProg_framedTriple (sb := 1) (val := 0) hwf1 hvL hfr hc
      Set.Subset.rfl
    have hw3 := pageWriteOwnerProg_framedTriple (sb := 0) (vp := cur) hwf2 hvL hfr hc
      Set.Subset.rfl
    rw [show (if (0 : ℕ) = 0 then 0 else 1) = 0 from rfl] at hw1
    rw [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl] at hw2
    framed_triple
    have hwo := congrArg PageUnpermState.st (extractPageUnperm_writeOwner hvL m2 hc h0_p hcur_p)
    have hwp2 := congrArg PageUnpermState.st (extractPageUnperm_writePageOf hvL m1 true hc h0_p)
    have hwp1 := congrArg PageUnpermState.st
      (extractPageUnperm_writePageOf hvL s.mem false hc hcur_p)
    dsimp only [extractPageUnperm] at hwo hwp2 hwp1
    refine ⟨by omega, hwf_wp (hwf_wp hwf2), rfl, fun vp _ hne => ?_, fun _ => ?_⟩
    · simp only [m2, m1] at hwo hwp2 hwp1 ⊢
      rw [hwo, hwp2, hwp1]
      exact ⟨fun side => by cases side <;> simp [hne],
        by simp [Function.update_of_ne hne], by simp [Function.update_of_ne hne]⟩
    · simp only [m2, m1] at hwo hwp2 hwp1 ⊢
      rw [hwo, hwp2, hwp1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Function.update_self]
  · rw [ite_eq_right hc]
    refine (Memory.FramedTriple.read_bind (k := fun _ => pure cur) (S := L.dirSet)
      (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨le_rfl, by omega⟩))))
      (Memory.FramedTriple.pure (c := 0) (Q := fun r t => r = cur ∧ t = s) ⟨rfl, rfl⟩)).mono
      (by decide) fun _ _ ⟨rfl, rfl⟩ =>
        ⟨by omega, hwf, rfl, fun _ _ _ => ⟨fun _ => rfl, rfl, rfl⟩, fun h => absurd h hc⟩

theorem pageInitDirBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {cur : ℕ} (hcur : cur ≤ L.maxPages) (fuel : ℕ) :
    Memory.FramedTriple L.w s (pageInitDirBatchProg ((L, cur), fuel)) (16 * fuel) L.dirSet
      fun r t => r = min L.maxPages (cur + fuel) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ vp < L.maxPages, cur ≤ vp → vp < min L.maxPages (cur + fuel) →
          (extractPagePair L t.mem).pageOf false vp = vp ∧
          (extractPagePair L t.mem).pageOf true vp = 0 ∧
          (extractPagePair L t.mem).ownerSide vp = false ∧
          (extractPagePair L t.mem).ownerVp vp = vp) ∧
        (∀ vp < L.maxPages, vp < cur ∨ min L.maxPages (cur + fuel) ≤ vp →
          (∀ side, (extractPagePair L t.mem).pageOf side vp =
            (extractPagePair L s.mem).pageOf side vp) ∧
          (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
          (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp) := by
  unfold pageInitDirBatchProg
  dsimp only
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k c t => c = min L.maxPages (cur + k) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      (∀ vp < L.maxPages, cur ≤ vp → vp < min L.maxPages (cur + k) →
        (extractPagePair L t.mem).pageOf false vp = vp ∧
        (extractPagePair L t.mem).pageOf true vp = 0 ∧
        (extractPagePair L t.mem).ownerSide vp = false ∧
        (extractPagePair L t.mem).ownerVp vp = vp) ∧
      (∀ vp < L.maxPages, vp < cur ∨ min L.maxPages (cur + k) ≤ vp →
        (∀ side, (extractPagePair L t.mem).pageOf side vp =
          (extractPagePair L s.mem).pageOf side vp) ∧
        (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
        (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp))
    ⟨by omega, hwf, rfl, fun _ _ _ _ => by omega, fun _ _ _ => ⟨fun _ => rfl, rfl, rfl⟩⟩
    (fun k hk c t ⟨hc, hwf_t, hfr_t, hdone, hpres_prev⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitDirStep_framed hwf_t hvL (hfr_t ▸ hfr) (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', hpres, hnew⟩ => ?_⟩
  refine ⟨by
    rw [hr]
    omega, hwft', hfrt'.trans hfr_t, fun vp hvp hlo hhi => ?_, fun vp hvp hout => ?_⟩
  · by_cases heq : vp = min L.maxPages (cur + k)
    · subst heq
      exact hnew (by omega)
    · obtain ⟨hpo, hos, hov⟩ := hpres vp hvp heq
      rw [hpo false, hpo true, hos, hov]
      exact hdone vp hvp hlo (by omega)
  · have hne : vp ≠ min L.maxPages (cur + k) := by omega
    obtain ⟨hpo, hos, hov⟩ := hpres vp hvp hne
    obtain ⟨hpo0, hos0, hov0⟩ := hpres_prev vp hvp (by omega)
    exact ⟨fun side => (hpo side).trans (hpo0 side), hos.trans hos0, hov.trans hov0⟩

private def pageInitTailResSubProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog Unit
  | ((L, qbMod), cur) =>
    if cur < 4 * L.pgB then do
      let resV ← pure ((qbMod + cur) % (8 * L.pgB))
      pageWriteTailResProg ((L, (0, cur)), resV)
      pageWriteTailResProg ((L, (1, cur)), resV)
    else
      pure ()

private theorem rwConfined_pageInitTailResSubProg {L : PageArenaLayout} {qbMod cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailResSubProg ((L, qbMod), cur)) := by
  unfold pageInitTailResSubProg
  dsimp only
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hR hW)
    (rwConfined_pageWriteTailResProg hw hR hW)

private theorem realizesBounded_pageInitTailResSub :
    RealizesBounded .exact pageInitTailResSubProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, qbm), _) s => L.Valid w ∧ L.inFrontier s.frontier ∧ qbm < 8 * L.pgB)
      (fun _ _ => 0) := by
  have hwtr := realizesBounded_pageWriteTailRes
  realize
  all_goals (
    rcases d with ⟨⟨L, qbm⟩, cur⟩
    dsimp only at *
    obtain ⟨hv, hfr, hqb⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < L.pgB := by
      have := hv.hpgB
      omega
    have hmod8 : (qbm + cur) % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have hfr1 : ∀ sb k val s',
        ((Memory.spec 0).clientState s' (pageWriteTailResProg ((L, (sb, k)), val))).frontier =
          s'.frontier := fun sb k val s' =>
      (rwConfined_pageWriteTailResProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    simp only [hfr1] at *
    first | exact hv | exact hfr | omega)

private theorem pageInitTailResSub_framed {L : PageArenaLayout} {s : Memory.State}
    {qbMod cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) :
    Memory.FramedTriple L.w s (pageInitTailResSubProg ((L, qbMod), cur)) 8 L.tailSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        (∀ side k, k < 4 * L.pgB → k ≠ cur →
          (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
        (cur < 4 * L.pgB → ∀ side,
          (extractPagePair L t.mem).tailRes side cur = (qbMod + cur) % (8 * L.pgB)) ∧
        (∀ res, res < 8 * L.pgB →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hres_p : (qbMod + cur) % (8 * L.pgB) < 2 ^ L.ptrB := by
    have := Nat.mod_lt (qbMod + cur) (by omega : 0 < 8 * L.pgB)
    have := hvL.hpgTail
    omega
  unfold pageInitTailResSubProg
  dsimp only
  conv => enter [3]; simp only [pure_bind]
  by_cases hc : cur < 4 * L.pgB
  · rw [ite_eq_left hc]
    let resV := (qbMod + cur) % (8 * L.pgB)
    have hw1 := pageWriteTailResProg_framedTriple (sb := 0) (val := resV) hwf hvL hfr hc
      Set.Subset.rfl
    let m1 := writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem (4 * L.pgB * 0 + cur) resV
    have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf
    have hw2 := pageWriteTailResProg_framedTriple (sb := 1) (val := resV) hwf1 hvL hfr hc
      Set.Subset.rfl
    let m2 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m1 (4 * L.pgB * 1 + cur) resV
    rw [show (if (0 : ℕ) = 0 then 0 else 1) = 0 from rfl] at hw1
    rw [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl] at hw2
    framed_triple
    have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1
    have hwt2 := congrArg PageUnpermState.st
      (extractPageUnperm_writeTailRes hvL m1 true hc hres_p)
    have hwt1 := congrArg PageUnpermState.st
      (extractPageUnperm_writeTailRes hvL s.mem false hc hres_p)
    dsimp only [Bool.rec, extractPageUnperm] at hwt2 hwt1
    dsimp only [resV] at ⊢
    refine ⟨rfl, hwf2, rfl, fun side k _ hne => ?_, fun _ side => ?_, fun res _ => ?_⟩
    · simp only [m1, resV] at hwt2 hwt1 ⊢
      rw [hwt2, hwt1]
      simp [hne]
    · simp only [m1, resV] at hwt2 hwt1 ⊢
      rw [hwt2, hwt1]
      cases side <;> simp
    · simp only [m1, resV] at hwt2 hwt1 ⊢
      rw [hwt2, hwt1]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hc]
    exact Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, fun _ _ _ _ => rfl, fun h => absurd h hc, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Initial ring-buffer residue `q₀ * B mod (8 * B)` aligning the tail metadata table to `n₀`. -/
@[expose] def pageInitTailQbMod (L : PageArenaLayout) (n₀ : ℕ) : ℕ :=
  (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
    else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))

private theorem pageInitTailQbMod_lt {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) (n₀ : ℕ) :
    pageInitTailQbMod L n₀ < 8 * L.pgB := by
  have := hv.hpgB
  exact Nat.mod_lt _ (by omega)

private theorem pageInitTailQbMod_fits {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w)
    (n₀ : ℕ) : Fits w (pageInitTailQbMod L n₀) := by
  have := pageInitTailQbMod_lt hv n₀
  have := lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le
  dsimp only [Fits]
  omega

private def pageInitTailQbModProg (x : PageArenaLayout × ℕ) : Memory.Prog ℕ :=
  pure (pageInitTailQbMod x.1 x.2)

private theorem realizesBounded_pageInitTailQbMod :
    RealizesBounded .exact pageInitTailQbModProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, n₀) _ => L.Valid w ∧ n₀ ≤ L.nCap) (fun _ _ => 0) := by
  realize rewriting [pageInitTailQbModProg, pageInitTailQbMod]
  all_goals (
    rcases d with ⟨L, n₀⟩
    dsimp only at *
    obtain ⟨hv, hn₀⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < L.pgB := by
      have := hv.hpgB
      omega
    have := hv.hnCapFit
    have := Nat.div_mul_le_self (n₀ - (L.pgB + L.pgB / 2)) L.pgB
    have hlt : pageInitTailQbMod L n₀ < 8 * L.pgB := pageInitTailQbMod_lt hv n₀
    dsimp only [Fits, pageInitTailQbMod] at *
    split_ifs at * <;> omega)

private def pageInitTailStepProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((L, n₀), cur) =>
    if n₀ ≤ L.nCap ∧ cur < 8 * L.pgB then do
      let qbMod ← pageInitTailQbModProg (L, n₀)
      pageInitTailResSubProg ((L, qbMod), cur)
      let ringV ← pure ((cur + 8 * L.pgB - qbMod) % (8 * L.pgB))
      pageWriteTailOwnerProg ((L, cur), (0, ringV))
      pure (cur + 1)
    else do
      let _ ← Memory.read L.hdrBase
      pure cur

private theorem memoryCost_pageInitTailStepProg_pos
    (x : (PageArenaLayout × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageInitTailStepProg x) s := by
  rcases x with ⟨⟨L, n₀⟩, cur⟩
  unfold pageInitTailStepProg pageInitTailQbModProg
  dsimp only
  by_cases hcond : n₀ ≤ L.nCap ∧ cur < 8 * L.pgB
  · rw [ite_eq_left hcond]
    simp only [pure_bind, Realization.memoryCost_bind', memoryCost_pageWriteTailOwnerProg hcond.2]
    omega
  · rw [ite_eq_right hcond]
    simp [Realization.memoryCost_map, Realization.memoryCost_read]

private theorem rwConfined_pageInitTailStepProg {L : PageArenaLayout} {n₀ cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailStepProg ((L, n₀), cur)) := by
  have hRt : L.tailSet ⊆ R := fun a ha => hR (Or.inr ha)
  unfold pageInitTailStepProg pageInitTailQbModProg
  dsimp only
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => ?_) fun _ =>
    Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (k := 0) hR (by decide))
      (Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageInitTailResSubProg hw hRt hW)
    (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hW)
      (Memory.RWConfined.pure _))

private theorem realizesBounded_pageInitTailStep :
    RealizesBounded .exact pageInitTailStepProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hqb := realizesBounded_pageInitTailQbMod
  have hsub := realizesBounded_pageInitTailResSub
  have hwto := realizesBounded_pageWriteTailOwner
  realize
  all_goals (
    rcases d with ⟨⟨L, n₀⟩, cur⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < L.pgB := by
      have := hv.hpgB
      omega
    have hmod8 : ∀ x : ℕ, x % (8 * L.pgB) < 8 * L.pgB := fun x => Nat.mod_lt x (by omega)
    have hqb_lt := pageInitTailQbMod_lt hv n₀
    have hqb_fit := pageInitTailQbMod_fits hv n₀
    have hfr0 : ∀ x s',
        ((Memory.spec 0).clientState s' (pageInitTailQbModProg x)).frontier = s'.frontier :=
      fun _ _ => rfl
    have hres0 : ∀ x s',
        (Memory.spec 0).clientResult s' (pageInitTailQbModProg x) = pageInitTailQbMod x.1 x.2 :=
      fun _ _ => rfl
    have hfr1 : ∀ qbm c s',
        ((Memory.spec 0).clientState s' (pageInitTailResSubProg ((L, qbm), c))).frontier =
          s'.frontier := fun qbm c s' =>
      (rwConfined_pageInitTailResSubProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    simp only [hfr0, hres0, hfr1] at *
    try exact hv
    try exact hfr)
  all_goals first
    | omega
    | (have := hv.hpgTail; have := hv.hwEq; have := hfr.1; have hfr_w := hmem.frontier_fits
       have := hmod8 (cur + 8 * L.pgB - pageInitTailQbMod L n₀)
       omega)

/-- Batched Phase-1 tail initializer parameterized by `((n₀, cur), fuel)` (`¬ReadsWidth`,
bounded by `≤ 12 * fuel` memory operations). -/
def pageInitTailBatchProg : ((PageArenaLayout × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((L, n₀), cur), fuel) => iterate pageInitTailStepProg (L, n₀) fuel cur

theorem rwConfined_pageInitTailBatchProg {L : PageArenaLayout} {n₀ cur fuel : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailBatchProg (((L, n₀), cur), fuel)) := by
  unfold pageInitTailBatchProg
  refine Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    (fun _ _ _ _ _ => ⟨rwConfined_pageInitTailStepProg hw hR hW, trivial⟩)

theorem realizesBounded_pageInitTailBatch :
    RealizesBounded .exact pageInitTailBatchProg
      (WordEncoding.encode (α := ((PageArenaLayout × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((L, _), _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  refine (RealizesBounded.iterate₀ (WordEncoding.encode (α := PageArenaLayout × ℕ))
    (WordEncoding.encode (α := ℕ)) realizesBounded_pageInitTailStep
    memoryCost_pageInitTailStepProg_pos).consequence
    (fun w (((L, n₀), cur), fuel) s _ _ ⟨hv, hfr⟩ =>
      iterationSafe_of_stepInv pageInitTailStepProg _ w (L, n₀)
        (fun _ _ s' => L.Valid w ∧ L.inFrontier s'.frontier)
        (fun _ cur' s' ⟨hv', hfr'⟩ => ⟨⟨hv', hfr'⟩, hv',
          (rwConfined_pageInitTailStepProg (hv'.hwEq ▸ hv'.hw_pos) Set.Subset.rfl
            Set.Subset.rfl).frontier_eq.symm ▸ hfr'⟩)
        ⟨hv, hfr⟩)
    (fun _ _ => le_rfl)

private theorem pageInitTailStep_framed_done {L : PageArenaLayout} {s : Memory.State}
    {n₀ cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hcur : cur ≤ 8 * L.pgB) (hc : ¬(cur < 8 * L.pgB)) :
    let qbMod := pageInitTailQbMod L n₀
    Memory.FramedTriple L.w s (do let _ ← Memory.read L.hdrBase; pure cur) 12 L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + 1) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ side k, k < 4 * L.pgB → k ≠ cur →
          (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
        (∀ res, res < 8 * L.pgB → res ≠ cur →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) ∧
        (cur < 4 * L.pgB → ∀ side,
          (extractPagePair L t.mem).tailRes side cur = (qbMod + cur) % (8 * L.pgB)) ∧
        (cur < 8 * L.pgB →
          (extractPagePair L t.mem).tailOwnerSide cur = false ∧
          (extractPagePair L t.mem).tailOwnerRing cur =
            (cur + 8 * L.pgB - qbMod) % (8 * L.pgB)) := by
  have _ := hvL.hpgB
  have hr := hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨le_rfl, by omega⟩)))
  refine (Memory.FramedTriple.read_bind (k := fun _ => pure cur) (S := L.tailSet) hr
    (Memory.FramedTriple.pure (c := 0) (Q := fun r t => r = cur ∧ t = s) ⟨rfl, rfl⟩)).mono
    (by decide) fun _ _ h => ?_
  rcases h with ⟨h1, h2⟩
  subst h1 h2
  exact ⟨by omega, hwf, rfl, fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
    fun h => absurd (h.trans (by omega)) hc, fun h => absurd h hc⟩

private theorem pageInitTailStep_framed {L : PageArenaLayout} {s : Memory.State}
    {n₀ cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hn₀ : n₀ ≤ L.nCap) (hcur : cur ≤ 8 * L.pgB) :
    let qbMod := pageInitTailQbMod L n₀
    Memory.FramedTriple L.w s (pageInitTailStepProg ((L, n₀), cur)) 12 L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + 1) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ side k, k < 4 * L.pgB → k ≠ cur →
          (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
        (∀ res, res < 8 * L.pgB → res ≠ cur →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) ∧
        (cur < 4 * L.pgB → ∀ side,
          (extractPagePair L t.mem).tailRes side cur = (qbMod + cur) % (8 * L.pgB)) ∧
        (cur < 8 * L.pgB →
          (extractPagePair L t.mem).tailOwnerSide cur = false ∧
          (extractPagePair L t.mem).tailOwnerRing cur =
            (cur + 8 * L.pgB - qbMod) % (8 * L.pgB)) := by
  dsimp only
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  unfold pageInitTailStepProg pageInitTailQbModProg
  dsimp only
  simp only [pure_bind]
  by_cases hc : cur < 8 * L.pgB
  · rw [ite_eq_left (c := n₀ ≤ L.nCap ∧ cur < 8 * L.pgB) ⟨hn₀, hc⟩]
    let qbMod := pageInitTailQbMod L n₀
    let ringV := (cur + 8 * L.pgB - qbMod) % (8 * L.pgB)
    refine ((pageInitTailResSub_framed (qbMod := qbMod) (cur := cur) hwf hvL hfr).call
      (S := L.tailSet) Set.Subset.rfl
      (c₂ := 4) fun _ t₁ ⟨_, hwf₁, hfr₁, htr1, htr1c, htr1o⟩ _ =>
      ((pageWriteTailOwnerProg_framedTriple (sb := 0) (k := ringV) hwf₁ hvL (hfr₁ ▸ hfr) hc
        Set.Subset.rfl).call_eq Set.Subset.rfl (k := fun _ => pure (cur + 1))
        (Memory.FramedTriple.pure (c := 0) (Q := fun r t => r = cur + 1 ∧
          t = ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w t₁.mem (8 * L.pgB + cur)
            (2 * ringV + 0), t₁.frontier⟩) ⟨rfl, rfl⟩)).mono
        (by decide) fun _ t₂ ⟨hr₂, ht₂⟩ => ?_).mono (by decide) fun _ _ h => h
    subst hr₂ ht₂
    have hwf₂ : Memory.WellFormed L.w ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w t₁.mem
        (8 * L.pgB + cur) (2 * ringV + 0), t₁.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf₁
    have hupd := congrArg PageUnpermState.st
      (extractPageUnperm_writeTailOwner hvL t₁.mem (k := ringV) false hc (Nat.mod_lt _ (by omega)))
    dsimp only [Bool.rec, extractPageUnperm] at hupd
    rw [ite_eq_right Bool.false_ne_true] at hupd
    dsimp only
    refine ⟨by omega, hwf₂, hfr₁, fun side k hk hne => by rw [hupd]; exact htr1 side k hk hne,
      fun res hres hne => by rw [hupd]; simp only [Function.update_of_ne hne]; exact htr1o res hres,
      fun hc4 side => by rw [hupd]; exact htr1c hc4 side,
      fun _ => by rw [hupd]; exact ⟨Function.update_self .., Function.update_self ..⟩⟩
  · rw [ite_eq_right (c := n₀ ≤ L.nCap ∧ cur < 8 * L.pgB) (fun h => hc h.2)]
    exact pageInitTailStep_framed_done hwf hvL hfr hcur hc

theorem pageInitTailBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {n₀ : ℕ} (hn₀ : n₀ ≤ L.nCap) {cur : ℕ} (hcur : cur ≤ 8 * L.pgB) (fuel : ℕ) :
    let qbMod := pageInitTailQbMod L n₀
    Memory.FramedTriple L.w s (pageInitTailBatchProg (((L, n₀), cur), fuel)) (12 * fuel) L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + fuel) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + fuel) → ∀ side,
          (extractPagePair L t.mem).tailRes side k = (qbMod + k) % (8 * L.pgB)) ∧
        (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + fuel) →
          (extractPagePair L t.mem).tailOwnerSide res = false ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (res + 8 * L.pgB - qbMod) % (8 * L.pgB)) ∧
        (∀ k < 4 * L.pgB, k < cur ∨ min (4 * L.pgB) (cur + fuel) ≤ k → ∀ side,
          (extractPagePair L t.mem).tailRes side k =
            (extractPagePair L s.mem).tailRes side k) ∧
        (∀ res < 8 * L.pgB, res < cur ∨ min (8 * L.pgB) (cur + fuel) ≤ res →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) := by
  dsimp only
  unfold pageInitTailBatchProg
  dsimp only
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun m c t => c = min (8 * L.pgB) (cur + m) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + m) → ∀ side,
        (extractPagePair L t.mem).tailRes side k =
          (pageInitTailQbMod L n₀ + k) % (8 * L.pgB)) ∧
      (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + m) →
        (extractPagePair L t.mem).tailOwnerSide res = false ∧
        (extractPagePair L t.mem).tailOwnerRing res =
          (res + 8 * L.pgB - pageInitTailQbMod L n₀) % (8 * L.pgB)) ∧
      (∀ k < 4 * L.pgB, k < cur ∨ min (4 * L.pgB) (cur + m) ≤ k → ∀ side,
        (extractPagePair L t.mem).tailRes side k =
          (extractPagePair L s.mem).tailRes side k) ∧
      (∀ res < 8 * L.pgB, res < cur ∨ min (8 * L.pgB) (cur + m) ≤ res →
        (extractPagePair L t.mem).tailOwnerSide res =
          (extractPagePair L s.mem).tailOwnerSide res ∧
        (extractPagePair L t.mem).tailOwnerRing res =
          (extractPagePair L s.mem).tailOwnerRing res))
    ⟨by omega, hwf, rfl, fun _ _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    (fun m hm c t ⟨hc, hwf_t, hfr_t, hd1, hd2, hp1, hp2⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitTailStep_framed hwf_t hvL (hfr_t ▸ hfr) hn₀ (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', htr, hto, htr_c, hto_c⟩ => ?_⟩
  refine ⟨by
    rw [hr]
    omega, hwft', hfrt'.trans hfr_t, fun k hk1 hk2 side => ?_,
    fun res hr1 hr2 => ?_, fun k hk1 hk2 side => ?_, fun res hr1 hr2 => ?_⟩
  · by_cases heq : k = min (8 * L.pgB) (cur + m)
    · subst heq
      exact htr_c (by omega) side
    · rw [htr side k (by omega) heq]
      exact hd1 k hk1 (by omega) side
  · by_cases heq : res = min (8 * L.pgB) (cur + m)
    · subst heq
      exact hto_c (by omega)
    · obtain ⟨hs, hr⟩ := hto res (by omega) heq
      rw [hs, hr]
      exact hd2 res hr1 (by omega)
  · rw [htr side k hk1 (by omega)]
    exact hp1 k hk1 (by omega) side
  · obtain ⟨hs, hr⟩ := hto res hr1 (by omega)
    obtain ⟨hs0, hr0⟩ := hp2 res hr1 (by omega)
    exact ⟨hs.trans hs0, hr.trans hr0⟩

/-! ## Section 3: Tail-Slot Swap (`pageSwapTailSlotsProg`) and Job (`pageMaybeStartJobProg`) -/

/-- Swap physical tail slots `(p₁, p₂)` in both `offTail` metadata and physical `itemBase`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 44` memory operations). -/
def pageSwapTailSlotsProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else if p₁ < L.nCap ∧ p₂ < L.nCap then do
      let r₁ ← pure (p₁ % (8 * L.pgB))
      let r₂ ← pure (p₂ % (8 * L.pgB))
      let ow₁ ← pageReadTailOwnerProg (L, r₁)
      let ow₂ ← pageReadTailOwnerProg (L, r₂)
      pageWriteTailResProg ((L, ow₁), r₂)
      pageWriteTailResProg ((L, ow₂), r₁)
      pageWriteTailOwnerProg ((L, r₁), ow₂)
      pageWriteTailOwnerProg ((L, r₂), ow₁)
      pageSwapPhysProg (L, (p₁, p₂))
    else
      pure ()

theorem rwConfined_pageSwapTailSlotsProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w)
    (hR : L.tailSet ∪ L.itemSet ⊆ R) (hW : L.tailSet ∪ L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapTailSlotsProg (L, (p₁, p₂))) := by
  have hRt : L.tailSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hWt : L.tailSet ⊆ W := fun a ha => hW (Or.inl ha)
  have hRi : L.itemSet ⊆ R := fun a ha => hR (Or.inr ha)
  have hWi : L.itemSet ⊆ W := fun a ha => hW (Or.inr ha)
  unfold pageSwapTailSlotsProg
  dsimp only
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
    Memory.RWConfined.ite (fun _ => ?_) fun _ => Memory.RWConfined.pure _
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadTailOwnerProg hw hRt).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadTailOwnerProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadTailOwnerProg hw hRt).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadTailOwnerProg]
  exact Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
    (Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
      (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
        (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
          (rwConfined_pageSwapPhysProg hw hRi hWi))))

private theorem tailOwner_prog_bounds {L : PageArenaLayout} {w r : ℕ}
    (hv : L.Valid w) (s' : Memory.State) (hr : r < 8 * L.pgB) :
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).1 ≤ 1 ∧
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).2 < 2 ^ L.ptrB / 2 := by
  have hpow_even : 2 ∣ 2 ^ L.ptrB := dvd_pow_self 2 fun h0 => by
    have := hv.hpgTail
    have := hv.hpgB
    rw [h0, pow_zero] at *
    omega
  rw [clientResult_pageReadTailOwnerProg hr]
  refine ⟨by cases (extractPagePair L s'.mem).tailOwnerSide r <;> simp, ?_⟩
  unfold extractPagePair
  dsimp only
  rw [ite_eq_left hr]
  exact Nat.div_lt_div_of_lt_of_dvd hpow_even (readPacked_lt _ _ _ _ _)

theorem realizesBounded_pageSwapTailSlots :
    RealizesBounded .exact pageSwapTailSlotsProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrto := realizesBounded_pageReadTailOwner
  have hwtr := realizesBounded_pageWriteTailRes
  have hwto := realizesBounded_pageWriteTailOwner
  have hsp := realizesBounded_pageSwapPhys
  realize
  all_goals (
    rcases d with ⟨L, p₁, p₂⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < 8 * L.pgB := by have := hv.hpgB; omega
    have h1 := Nat.mod_lt p₁ hpg_pos
    have h2 := Nat.mod_lt p₂ hpg_pos
    have hf_wtr : ∀ sb k val s',
        ((Memory.spec 0).clientState s' (pageWriteTailResProg ((L, (sb, k)), val))).frontier =
          s'.frontier := fun _ _ _ _ =>
      (rwConfined_pageWriteTailResProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    have hf_wto : ∀ res sb ring s',
        ((Memory.spec 0).clientState s' (pageWriteTailOwnerProg ((L, res), (sb, ring)))).frontier =
          s'.frontier := fun _ _ _ _ =>
      (rwConfined_pageWriteTailOwnerProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    repeat (first
      | rw [clientState_pageReadTailOwnerProg] at *
      | rw [hf_wtr] at *
      | rw [hf_wto] at *)
    try exact hv
    try exact hfr)
  all_goals (
    have := hv.hnCapFit
    have := tailOwner_prog_bounds hv s h1
    have := tailOwner_prog_bounds hv s h2
    omega)

private noncomputable def swapTailSlotsMem4 (L : PageArenaLayout) (mem : ℕ → ℕ)
    (p₁ p₂ : ℕ) : ℕ → ℕ :=
  let st := extractPagePair L mem
  let r₁ := p₁ % (8 * L.pgB)
  let r₂ := p₂ % (8 * L.pgB)
  let m1 := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
    (4 * L.pgB * (if st.tailOwnerSide r₁ then 1 else 0) + st.tailOwnerRing r₁) r₂
  let m2 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m1
    (4 * L.pgB * (if st.tailOwnerSide r₂ then 1 else 0) + st.tailOwnerRing r₂) r₁
  let m3 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m2 (8 * L.pgB + r₁)
    (2 * st.tailOwnerRing r₂ + if st.tailOwnerSide r₂ then 1 else 0)
  writePacked (L.metaBase + L.offTail) L.ptrB L.w m3 (8 * L.pgB + r₂)
    (2 * st.tailOwnerRing r₁ + if st.tailOwnerSide r₁ then 1 else 0)

private theorem swapTailSlots_extract_eq {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hvL : L.Valid L.w) (hv : (extractPagePair L mem).Valid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂)
    (hp₁_lo : (extractPagePair L mem).totalPages * L.pgB ≤ p₁)
    (hp₁_hi : p₁ < (extractPagePair L mem).totalItems)
    (hp₂_lo : (extractPagePair L mem).totalPages * L.pgB ≤ p₂)
    (hp₂_hi : p₂ < (extractPagePair L mem).totalItems) :
    let st := extractPagePair L mem
    extractPageUnperm L (swapTailSlotsMem4 L mem p₁ p₂) =
      { extractPageUnperm L mem with st := (st.swapTailSlots p₁ p₂).1 } ∧
    ∀ {d}, d < L.nCap →
      arenaPairAt L (swapTailSlotsMem4 L mem p₁ p₂) d = arenaPairAt L mem d := by
  unfold swapTailSlotsMem4
  dsimp only
  set st := extractPagePair L mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hpgTail
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hm1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hm2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hto1 := hv.tail_owner p₁ (hps ▸ hp₁_lo) hp₁_hi
  have hto2 := hv.tail_owner p₂ (hps ▸ hp₂_lo) hp₂_hi
  rw [hps] at hto1 hto2
  refine ⟨?_, fun {d} hd => ?_⟩
  · have hsb_bool : ∀ b : Bool, (if b then 1 else 0) = Bool.rec 0 1 b := fun b => by
      cases b <;> rfl
    have hwo2 := extractPageUnperm_writeTailOwner hvL
      (writePacked (L.metaBase + L.offTail) L.ptrB L.w
        (writePacked (L.metaBase + L.offTail) L.ptrB L.w
          (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
            (4 * L.pgB * (if st.tailOwnerSide (p₁ % (8 * L.pgB)) then 1 else 0) +
              st.tailOwnerRing (p₁ % (8 * L.pgB))) (p₂ % (8 * L.pgB)))
          (4 * L.pgB * (if st.tailOwnerSide (p₂ % (8 * L.pgB)) then 1 else 0) +
            st.tailOwnerRing (p₂ % (8 * L.pgB))) (p₁ % (8 * L.pgB)))
        (8 * L.pgB + p₁ % (8 * L.pgB))
        (2 * st.tailOwnerRing (p₂ % (8 * L.pgB)) +
          if st.tailOwnerSide (p₂ % (8 * L.pgB)) then 1 else 0))
      (st.tailOwnerSide (p₁ % (8 * L.pgB))) hm2 (hto1.1.trans (by omega))
    have hwo1u := extractPageUnperm_writeTailOwner hvL
      (writePacked (L.metaBase + L.offTail) L.ptrB L.w
        (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
          (4 * L.pgB * (if st.tailOwnerSide (p₁ % (8 * L.pgB)) then 1 else 0) +
            st.tailOwnerRing (p₁ % (8 * L.pgB))) (p₂ % (8 * L.pgB)))
        (4 * L.pgB * (if st.tailOwnerSide (p₂ % (8 * L.pgB)) then 1 else 0) +
          st.tailOwnerRing (p₂ % (8 * L.pgB))) (p₁ % (8 * L.pgB)))
      (st.tailOwnerSide (p₂ % (8 * L.pgB))) hm1 (hto2.1.trans (by omega))
    have hwo1 := congrArg PageUnpermState.st hwo1u
    have hwr2u := extractPageUnperm_writeTailRes hvL
      (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
        (4 * L.pgB * (if st.tailOwnerSide (p₁ % (8 * L.pgB)) then 1 else 0) +
          st.tailOwnerRing (p₁ % (8 * L.pgB))) (p₂ % (8 * L.pgB)))
      (st.tailOwnerSide (p₂ % (8 * L.pgB))) hto2.1 (hm1.trans_le (by omega))
    have hwr2 := congrArg PageUnpermState.st hwr2u
    have hwr1u := extractPageUnperm_writeTailRes hvL mem
      (st.tailOwnerSide (p₁ % (8 * L.pgB))) hto1.1 (hm2.trans_le (by omega))
    have hwr1 := congrArg PageUnpermState.st hwr1u
    dsimp only [extractPageUnperm] at hwo1 hwr2 hwr1
    rw [← hsb_bool] at hwr2u hwr2 hwr1u hwr1
    rw [hwo2, hwo1, hwo1u, hwr2, hwr2u, hwr1, hwr1u]
    rw [congrArg Prod.fst (PagePairState.swapTailSlots_of_ne st hne)]
    dsimp only [st]
    rw [hps]
  · exact arenaPairAt_congr hw (fun a ha => by
      have hout : a ∉ L.tailSet := fun ht' =>
        Set.disjoint_left.mp hvL.disjoint_item_meta ha (Or.inr ht')
      rw [writePacked_outside hw _ (by omega : 8 * L.pgB + p₂ % (8 * L.pgB) < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (by omega : 8 * L.pgB + p₁ % (8 * L.pgB) < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (by cases st.tailOwnerSide (p₂ % (8 * L.pgB)) <;> simp <;> omega)
          _ hout,
        writePacked_outside hw _ (by cases st.tailOwnerSide (p₁ % (8 * L.pgB)) <;> simp <;> omega)
          _ hout]) hd

private theorem pageSwapTailSlotsProg_writes_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p₁ p₂ : ℕ} (hp1 : p₁ < L.nCap) (hp2 : p₂ < L.nCap)
    (hto1 : (extractPagePair L s.mem).tailOwnerRing (p₁ % (8 * L.pgB)) < 4 * L.pgB)
    (hto2 : (extractPagePair L s.mem).tailOwnerRing (p₂ % (8 * L.pgB)) < 4 * L.pgB) :
    let st := extractPagePair L s.mem
    let r₁ := p₁ % (8 * L.pgB)
    let r₂ := p₂ % (8 * L.pgB)
    let ow₁ := (if st.tailOwnerSide r₁ then 1 else 0, st.tailOwnerRing r₁)
    let ow₂ := (if st.tailOwnerSide r₂ then 1 else 0, st.tailOwnerRing r₂)
    Memory.FramedTriple L.w s
      (do
        pageWriteTailResProg ((L, ow₁), r₂)
        pageWriteTailResProg ((L, ow₂), r₁)
        pageWriteTailOwnerProg ((L, r₁), ow₂)
        pageWriteTailOwnerProg ((L, r₂), ow₁)
        pageSwapPhysProg (L, (p₁, p₂))) 40 (L.tailSet ∪ L.itemSet)
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧
        t = (Memory.spec 0).clientState ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩
          (pageSwapPhysProg (L, (p₁, p₂))) := by
  dsimp only
  set st := extractPagePair L s.mem
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hm1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hm2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  let r₁ := p₁ % (8 * L.pgB)
  let r₂ := p₂ % (8 * L.pgB)
  let m1 := writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
    (4 * L.pgB * (if st.tailOwnerSide r₁ then 1 else 0) + st.tailOwnerRing r₁) r₂
  have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf
  let m2 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m1
    (4 * L.pgB * (if st.tailOwnerSide r₂ then 1 else 0) + st.tailOwnerRing r₂) r₁
  have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1
  let m3 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m2 (8 * L.pgB + r₁)
    (2 * st.tailOwnerRing r₂ + if st.tailOwnerSide r₂ then 1 else 0)
  have hwf3 : Memory.WellFormed L.w ⟨m3, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf2
  have hwf4 : Memory.WellFormed L.w ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩ := by
    dsimp only [swapTailSlotsMem4]
    exact wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf3
  have hsw := pageSwapPhysProg_framedTriple (s := ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩)
    (S := L.tailSet ∪ L.itemSet) hwf4 hvL hfr hp1 hp2 Set.subset_union_right
  have hwtr1 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
    (val := r₂) hwf hvL hfr hto1 (Set.subset_union_left (t := L.itemSet))
  have hwtr2 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
    (val := r₁) hwf1 hvL hfr hto2 (Set.subset_union_left (t := L.itemSet))
  have hwto1 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
    (k := st.tailOwnerRing r₂) hwf2 hvL hfr hm1 (Set.subset_union_left (t := L.itemSet))
  have hwto2 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
    (k := st.tailOwnerRing r₁) hwf3 hvL hfr hm2 (Set.subset_union_left (t := L.itemSet))
  have hsb_fix : ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = if b then 1 else 0 :=
    by rintro (_ | _) <;> rfl
  rw [hsb_fix (st.tailOwnerSide r₁)] at hwtr1 hwto2
  rw [hsb_fix (st.tailOwnerSide r₂)] at hwtr2 hwto1
  dsimp only [swapTailSlotsMem4] at hsw
  framed_triple

private theorem pageSwapTailSlotsProg_framed_ne {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂)
    (hp₁_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤ p₁)
    (hp₁_hi : p₁ < (extractPagePair L s.mem).totalItems)
    (hp₂_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤ p₂)
    (hp₂_hi : p₂ < (extractPagePair L s.mem).totalItems) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    Memory.FramedTriple L.w s (pageSwapTailSlotsProg (L, (p₁, p₂))) 44 (L.tailSet ∪ L.itemSet)
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hp1 : p₁ < L.nCap := hp₁_hi.trans_le hti
  have hp2 : p₂ < L.nCap := hp₂_hi.trans_le hti
  have hm1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hm2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hto1 := hv.tail_owner p₁ (hps ▸ hp₁_lo) hp₁_hi
  have hto2 := hv.tail_owner p₂ (hps ▸ hp₂_lo) hp₂_hi
  rw [hps] at hto1 hto2
  unfold pageSwapTailSlotsProg
  dsimp only
  conv => enter [3]; simp only [pure_bind]
  rw [ite_eq_right hne, ite_eq_left ⟨hp1, hp2⟩]
  refine ((pageReadTailOwnerProg_framedTriple hvL hfr hm1).call_eq (Set.empty_subset _)
    ((pageReadTailOwnerProg_framedTriple hvL hfr hm2).call_eq (Set.empty_subset _)
      (pageSwapTailSlotsProg_writes_framed hwf hvL hfr hp1 hp2 hto1.1 hto2.1))).mono
    (by decide) fun _ t ⟨hr, hwft, ht⟩ => ?_
  have hrw := rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂)
    (s := ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩) hw Set.Subset.rfl Set.Subset.rfl
  obtain ⟨hex, har⟩ := swapTailSlots_extract_eq hvL hv hps hne hp₁_lo hp₁_hi hp₂_lo hp₂_hi
  refine ⟨hr, hwft, ht ▸ hrw.frontier_eq, ?_, fun d hd => ?_⟩
  · rw [ht, extractPageUnperm_of_modifies_disjoint
        (s := ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩)
        hw hfr hvL.disjoint_item_meta hrw.modifies, hex]
    rfl
  · rw [ht, arenaPairAt_pageSwapPhysProg hw _ hp1 hp2]
    dsimp only
    rw [congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ hne),
      applySwaps_cons, applySwaps_nil]
    by_cases h1 : d = p₁
    · rw [h1, PhysSwap.apply_p₁, PhysSwap.apply_p₁]
      exact har hp2
    · by_cases h2 : d = p₂
      · rw [h2, PhysSwap.apply_p₂, PhysSwap.apply_p₂]
        exact har hp1
      · rw [PhysSwap.apply_of_ne _ _ h1 h2, PhysSwap.apply_of_ne _ _ h1 h2]
        exact har hd

theorem pageSwapTailSlotsProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {p₁ p₂ : ℕ} (hp₁_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤ p₁)
    (hp₁_hi : p₁ < (extractPagePair L s.mem).totalItems)
    (hp₂_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤ p₂)
    (hp₂_hi : p₂ < (extractPagePair L s.mem).totalItems) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    Memory.FramedTriple L.w s (pageSwapTailSlotsProg (L, (p₁, p₂))) 44 (L.tailSet ∪ L.itemSet)
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  by_cases heq : p₁ = p₂
  · unfold pageSwapTailSlotsProg
    dsimp only
    subst heq
    rw [ite_eq_left rfl, PagePairState.swapTailSlots_self]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩
  · exact pageSwapTailSlotsProg_framed_ne hwf hvL hfr hv hps hti heq hp₁_lo hp₁_hi hp₂_lo hp₂_hi

/-- 3-word job specification returned by the side-job launcher checks (`kind = 0` for none;
`1 = promote`, `2 = demoteSwap`, `3 = demoteBuild`). -/
private structure PageJobWord where
  kind : ℕ
  side : ℕ
  cur : ℕ

private word_enc_structure encPageJobWord : PageJobWord where
  kind : wordWords, side : wordWords, cur : wordWords

private instance : WordEncoding PageJobWord := ⟨3, encPageJobWord⟩

private abbrev encodePageJobWord : Option PageJob → PageJobWord
  | none => ⟨0, 0, 0⟩
  | some j => ⟨encodePageJobKind j, encodePageJobSide j, encodePageJobCur j⟩

private abbrev pagePairSideJob (st : PagePairState) (s : Bool) : Option PageJob :=
  if 11 * st.pageSize ≤ 4 * st.tailCount s then some (.promote s 0)
  else if 0 < st.fullPages s ∧ 4 * st.tailCount s ≤ 5 * st.pageSize then
    if st.pageOf s (st.fullPages s - 1) = st.totalPages - 1 then some (.demoteBuild s 0)
    else some (.demoteSwap s 0)
  else none

private def pageStartDemoteCheckProg :
    PageArenaLayout × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | (L, ((sb, qs), qTot)) => do
    let pLast ← pageReadPageOfProg (L, (sb, qs - 1))
    if pLast = qTot - 1 then
      pure ⟨3, sb, 0⟩
    else
      pure ⟨2, sb, 0⟩

private theorem rwConfined_pageStartDemoteCheckProg {L : PageArenaLayout} {sb qs qTot : ℕ}
    {R : Set ℕ} {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartDemoteCheckProg (L, ((sb, qs), qTot))) := by
  unfold pageStartDemoteCheckProg
  refine Memory.RWConfined.bind_same (rwConfined_pageReadPageOfProg hw hR) ?_
  rw [clientState_pageReadPageOfProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageStartDemoteCheck :
    RealizesBounded .exact pageStartDemoteCheckProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, ((_, qs), qTot)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < qs ∧ 0 < qTot) (fun _ _ => 0) := by
  have hrpo := realizesBounded_pageReadPageOf
  realize
  all_goals (
    rcases d with ⟨L, ⟨sb, qs⟩, qTot⟩
    obtain ⟨hv, hfr, hqs, hqt⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg32 : 32 ≤ L.pgB := hv.hpgB
    have h2_w : 2 < 2 ^ w := by omega
    have h3_w : 3 < 2 ^ w := by omega
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
    dsimp only [Fits] at *
    first | exact hv | exact hfr | assumption)

private def pageStartSideCheckProg :
    (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | ((L, sb), ((q0, q1), r)) =>
    if 11 * L.pgB ≤ 4 * r then
      pure ⟨1, sb, 0⟩
    else
      let qs := if sb = 0 then q0 else q1
      if 0 < qs ∧ 4 * r ≤ 5 * L.pgB then
        pageStartDemoteCheckProg (L, ((sb, qs), q0 + q1))
      else
        pure ⟨0, 0, 0⟩

private theorem rwConfined_pageStartSideCheckProg {L : PageArenaLayout} {sb q0 q1 r : ℕ}
    {R : Set ℕ} {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideCheckProg ((L, sb), ((q0, q1), r))) := by
  unfold pageStartSideCheckProg
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.ite (fun _ => rwConfined_pageStartDemoteCheckProg hw hR)
      (fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageStartSideCheck :
    RealizesBounded .exact pageStartSideCheckProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w ((L, _), ((q0, q1), r)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 ≤ L.maxPages ∧ r < 4 * L.pgB)
      (fun _ _ => 0) := by
  have hdmk := realizesBounded_pageStartDemoteCheck
  realize
  all_goals (
    rcases d with ⟨⟨L, sb⟩, ⟨⟨q0, q1⟩, r⟩⟩
    obtain ⟨hv, hfr, hsum, hr_lt⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg32 : 32 ≤ L.pgB := hv.hpgB
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hpow
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h3_w : 3 < 2 ^ w := by omega
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega | (split_ifs at * <;> omega))

private def pageStartSideProg : PageArenaLayout × ℕ → Memory.Prog PageJobWord
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r ← Memory.read (L.hdrBase + if sb = 0 then 5 else 6)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages ∧ r < 4 * L.pgB then
      pageStartSideCheckProg ((L, sb), (fp, r))
    else
      pure ⟨0, 0, 0⟩

private theorem rwConfined_pageStartSideProg {L : PageArenaLayout} {sb : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideProg (L, sb)) := by
  have hh : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk => hdr_mem_of_meta_sub hR hk
  unfold pageStartSideProg
  refine Memory.RWConfined.bind_same
    (rwConfined_pageReadScalarPairProg _ _ (hh 3 (by decide)) (hh 4 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.read_bind (by
    split_ifs
    · exact hh 5 (by decide)
    · exact hh 6 (by decide)) ?_
  exact Memory.RWConfined.ite
    (fun _ => rwConfined_pageStartSideCheckProg hw fun a ha => hR (Or.inl (Or.inr ha)))
    (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageStartSide :
    RealizesBounded .exact pageStartSideProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hchk := realizesBounded_pageStartSideCheck
  realize
  all_goals (
    rcases d with ⟨L, sb⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hpow
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try rw [clientState_pageReadScalarPairProg] at *
    first | exact hv | exact hfr | assumption | omega)

/-- Realize `PagePairState.maybeStartJob` in `Memory.Prog` (`¬ReadsWidth`, bounded by `≤ 14`
memory operations).

The launcher guards on strict per-side page bounds (`fullPages false < L.maxPages` and
`fullPages true < L.maxPages`, with `fullPages false + fullPages true ≤ L.maxPages`); callers with
`totalItems ≤ L.nCap` satisfy `totalPages + 2 ≤ L.maxPages` via
`PageArenaLayout.totalPages_add_two_le` and hence the stronger `totalPages < L.maxPages` premise of
`pageMaybeStartJobProg_framedTriple`. -/
def pageMaybeStartJobProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let j0 ← pageStartSideProg (L, 0)
      if j0.kind ≠ 0 then
        pageWriteJobProg L.hdrBase j0.kind j0.side j0.cur
      else do
        let j1 ← pageStartSideProg (L, 1)
        if j1.kind ≠ 0 then
          pageWriteJobProg L.hdrBase j1.kind j1.side j1.cur
        else
          pure ()
    else
      pure ()

theorem rwConfined_pageMaybeStartJobProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageMaybeStartJobProg L) := by
  have hh : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk => hW ⟨Nat.le_add_right _ _, by omega⟩
  have hst : ∀ sb, (Memory.spec 0).clientState s (pageStartSideProg (L, sb)) = s := fun sb =>
    (rwConfined_pageStartSideProg hw hR).clientState_eq_of_empty
  unfold pageMaybeStartJobProg
  refine Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hR (by decide)) ?_
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageStartSideProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [hst 0]
  refine Memory.RWConfined.ite (fun _ => ?_) fun _ => ?_
  · exact rwConfined_pageWriteScalarTripleProg (hh 9 (by decide)) (hh 10 (by decide))
      (hh 11 (by decide))
  · refine Memory.RWConfined.bind_same
      ((rwConfined_pageStartSideProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
    rw [hst 1]
    exact Memory.RWConfined.ite (fun _ => rwConfined_pageWriteScalarTripleProg
      (hh 9 (by decide)) (hh 10 (by decide)) (hh 11 (by decide)))
      (fun _ => Memory.RWConfined.pure _)

theorem realizesBounded_pageMaybeStartJob :
    RealizesBounded .exact pageMaybeStartJobProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hss := realizesBounded_pageStartSide
  have hwj := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have hst : ∀ sb, (Memory.spec 0).clientState s (pageStartSideProg (d, sb)) = s := fun sb =>
      (rwConfined_pageStartSideProg (hv.hwEq ▸ hw) Set.Subset.rfl).clientState_eq_of_empty
    dsimp only [Fits] at *
    simp only [hst] at *
    first | exact hv | exact hfr | omega)

private theorem pageStartSideProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool)
    (htc : (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    Memory.FramedTriple L.w s (pageStartSideProg (L, if side then 1 else 0)) 5 ∅
      fun r t => r = encodePageJobWord (pagePairSideJob (extractPagePair L s.mem) side) ∧
        t = s := by
  set st := extractPagePair L s.mem
  have hsum : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hq0 : st.fullPages false < L.maxPages := by omega
  have hq1 : st.fullPages true < L.maxPages := by omega
  have hqs : st.fullPages side < L.maxPages := by cases side <;> assumption
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hrp := pageReadScalarPairProg_framedTriple (w := L.w) (a₁ := L.hdrBase + 3)
    (a₂ := L.hdrBase + 4) (s := s) (by omega) (by omega)
  unfold pageStartSideProg pageStartSideCheckProg pageStartDemoteCheckProg pagePairSideJob
  refine (hrp.call_eq (Set.empty_subset _)
    (?_ : Memory.FramedTriple L.w s _ 3 ∅ _)).mono (by decide) fun _ _ h => h
  refine (Memory.FramedTriple.read_bind (by cases side <;> simp <;> omega)
    (?_ : Memory.FramedTriple L.w s _ 2 ∅ _)).mono (by decide) fun _ _ h => h
  have hcond : st.fullPages false < L.maxPages ∧ st.fullPages true < L.maxPages ∧
      st.fullPages false + st.fullPages true ≤ L.maxPages ∧ st.tailCount side < 4 * L.pgB :=
    ⟨hq0, hq1, by omega, htc⟩
  have hq_eq : (s.mem (L.hdrBase + 3), s.mem (L.hdrBase + 4)) =
      (st.fullPages false, st.fullPages true) := rfl
  have hr_eq : s.mem (L.hdrBase + if (if side then 1 else 0) = 0 then 5 else 6) =
      st.tailCount side := by cases side <;> rfl
  rw [hq_eq, hr_eq]
  dsimp only
  rw [ite_eq_left hcond, hps]
  by_cases hpr : 11 * L.pgB ≤ 4 * st.tailCount side
  · rw [ite_eq_left hpr, ite_eq_left hpr]
    exact Memory.FramedTriple.pure ⟨by cases side <;> rfl, rfl⟩
  · rw [ite_eq_right hpr, ite_eq_right hpr,
      show (if (if side then 1 else 0) = 0 then st.fullPages false else st.fullPages true) =
        st.fullPages side by cases side <;> rfl]
    by_cases hdm : 0 < st.fullPages side ∧ 4 * st.tailCount side ≤ 5 * L.pgB
    · rw [ite_eq_left hdm, ite_eq_left hdm]
      refine (pageReadPageOfProg_framedTriple hvL hfr side (vp := st.fullPages side - 1)
        (by omega)).call_eq (Set.empty_subset _) (?_ : Memory.FramedTriple L.w s _ 0 ∅ _)
      by_cases hp : st.pageOf side (st.fullPages side - 1) =
          st.fullPages false + st.fullPages true - 1
      · have hp' : st.pageOf side (st.fullPages side - 1) = st.totalPages - 1 := hsum ▸ hp
        rw [ite_eq_left (hp : (extractPagePair L s.mem).pageOf _ _ = _), ite_eq_left hp']
        exact Memory.FramedTriple.pure ⟨by cases side <;> rfl, rfl⟩
      · have hp' : ¬(st.pageOf side (st.fullPages side - 1) = st.totalPages - 1) := hsum ▸ hp
        rw [ite_eq_right (hp : ¬((extractPagePair L s.mem).pageOf _ _ = _)), ite_eq_right hp']
        exact Memory.FramedTriple.pure ⟨by cases side <;> rfl, rfl⟩
    · rw [ite_eq_right hdm, ite_eq_right hdm]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem pageWriteJobProg_framed_of_startSide {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {side : Bool} {j : PageJob}
    (hj : pagePairSideJob (extractPagePair L s.mem) side = some j) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s
      (pageWriteJobProg L.hdrBase (encodePageJobKind j) (encodePageJobSide j) (encodePageJobCur j))
      3 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have h3_w : Fits L.w 3 := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    have := hvL.hpgB
    dsimp only [Fits]
    omega
  have hj_fit : Fits L.w (encodePageJobKind j) ∧ Fits L.w (encodePageJobSide j) ∧
      Fits L.w (encodePageJobCur j) := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    have := hvL.hpgB
    unfold pagePairSideJob at hj
    split_ifs at hj <;> cases hj <;> cases side <;>
      exact ⟨by dsimp only [Fits, encodePageJobKind]; omega,
        by dsimp only [Fits, encodePageJobSide]; split_ifs <;> omega, h0_w⟩
  refine ((pageWriteJobProg_framedTriple hvL hfr hj_fit.1 hj_fit.2.1 hj_fit.2.2
    Set.Subset.rfl).wellFormed hwf).mono le_rfl fun _ t ⟨⟨hr, hft, hut⟩, hwft⟩ => ?_
  refine ⟨hr, hwft, hft, ?_⟩
  rw [hut, decodePageJob_encodePageJob]
  rfl

private theorem job_idle_iff_hdr9 {L : PageArenaLayout} {mem : ℕ → ℕ} :
    (extractPagePair L mem).job = .idle ↔
      mem (L.hdrBase + 9) = 0 ∨ 4 ≤ mem (L.hdrBase + 9) := by
  change decodePageJob (mem (L.hdrBase + 9)) (mem (L.hdrBase + 10)) (mem (L.hdrBase + 11)) =
    .idle ↔ _
  unfold decodePageJob
  split_ifs <;> simp_all
  omega

/-- Framed refinement of `PagePairState.maybeStartJob` (bounded by `≤ 14` memory operations).

The `hmp : totalPages < L.maxPages` hypothesis ensures both `fullPages false` and `fullPages true`
lie strictly below `L.maxPages`, matching the launcher's guard (`totalItems ≤ L.nCap` implies
`totalPages + 2 ≤ L.maxPages` by `PageArenaLayout.totalPages_add_two_le`). -/
theorem pageMaybeStartJobProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (htc : ∀ side, (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageMaybeStartJobProg L) 14 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.maybeStartJob, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hs0 := pageStartSideProg_framed hvL hfr false (htc false) hps hmp
  have hs1 := pageStartSideProg_framed hvL hfr true (htc true) hps hmp
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageMaybeStartJobProg
  refine (Memory.FramedTriple.read_bind (by omega)
    (?_ : Memory.FramedTriple L.w s _ 13 L.hdrSet _)).mono (by decide) fun _ _ h => h
  by_cases hidle : u.st.job = .idle
  · rw [PagePairState.maybeStartJob_of_idle hidle, ite_eq_left (job_idle_iff_hdr9.mp hidle)]
    change Memory.FramedTriple L.w s _ 13 L.hdrSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧ extractPageUnperm L t.mem =
        ⟨match pagePairSideJob u.st false with
          | some j => { u.st with job := j }
          | none =>
            match pagePairSideJob u.st true with
            | some j => { u.st with job := j }
            | none => u.st, u.cleanPhase, u.cleanVp, u.cleanOff⟩
    refine (hs0.call_eq (Set.empty_subset _)
      (?_ : Memory.FramedTriple L.w s _ 8 L.hdrSet _)).mono (by decide) fun _ _ h => h
    cases hst0 : pagePairSideJob u.st false with
    | some j =>
      have hj_ne : encodePageJobKind j ≠ 0 := by
        unfold pagePairSideJob at hst0
        split_ifs at hst0 <;> cases hst0 <;> decide
      rw [show pagePairSideJob (extractPagePair L s.mem) false = some j from hst0]
      dsimp only [encodePageJobWord]
      rw [ite_eq_left hj_ne]
      exact (pageWriteJobProg_framed_of_startSide hwf hvL hfr hst0).mono
        (by decide : 3 ≤ 8) fun _ _ h => h
    | none =>
      rw [show pagePairSideJob (extractPagePair L s.mem) false = none from hst0]
      dsimp only [encodePageJobWord]
      rw [ite_eq_right (by decide)]
      refine (hs1.call_eq (Set.empty_subset _)
        (?_ : Memory.FramedTriple L.w s _ 3 L.hdrSet _)).mono (by decide) fun _ _ h => h
      cases hst1 : pagePairSideJob u.st true with
      | none =>
        rw [show pagePairSideJob (extractPagePair L s.mem) true = none from hst1]
        dsimp only [encodePageJobWord]
        rw [ite_eq_right (by decide)]
        exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩
      | some j =>
        have hj_ne : encodePageJobKind j ≠ 0 := by
          unfold pagePairSideJob at hst1
          split_ifs at hst1 <;> cases hst1 <;> decide
        rw [show pagePairSideJob (extractPagePair L s.mem) true = some j from hst1]
        dsimp only [encodePageJobWord]
        rw [ite_eq_left hj_ne]
        exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst1
  · rw [PagePairState.maybeStartJob_of_ne_idle hidle,
      ite_eq_right (fun h => hidle (job_idle_iff_hdr9.mpr h))]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
