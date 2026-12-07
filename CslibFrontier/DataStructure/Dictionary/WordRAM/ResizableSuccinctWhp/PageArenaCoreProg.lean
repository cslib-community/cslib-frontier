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

/-!
# Page-Arena Initializers, Physical Swaps, and Side-Job Launcher (`PageArenaCoreProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].
All definitions and theorems in this module are **original** adaptations of the SOSA 2024
page-arena directory/tail initialization, physical tail-slot swap, and side-job launcher to
bit-packed arrays on the Resizable Word RAM.

Built atop `PageArenaBaseProg`, it certifies each subroutine with `RealizesBounded .exact`
(`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`:

1. **Header writer and metadata congruence (`pageWriteJobProg`, `extractPageUnperm_write*`)**.
2. **Directory swap and phase-1 initializers (`pageSwapPhysPagesDirProg`, `pageInitDirBatchProg`,
   `pageInitTailBatchProg`)**.
3. **Physical tail-slot swap and job launcher (`pageSwapTailSlotsProg`, `pageMaybeStartJobProg`)**.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageWriteJobProg`,
  `pageSwapPhysPagesDirProg`, `pageInitDirBatchProg`, `pageInitTailBatchProg`,
  `pageSwapTailSlotsProg`, `pageMaybeStartJobProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageWriteJobProg_framedTriple`,
  `extractPageUnperm_writePageOf`, `extractPageUnperm_writeOwner`,
  `extractPageUnperm_writeTailRes`, `extractPageUnperm_writeTailOwner`,
  `extractPageUnperm_writeJob`, `extractPageUnperm_writeClean`,
  `extractPageUnperm_writeSideMeta`, `extractPageUnperm_writeTailCount`.
* `realizesBounded_pageSwapPhysPagesDir`, `rwConfined_pageSwapPhysPagesDirProg`,
  `pageSwapPhysPagesDirProg_framedTriple`.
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

private theorem mem_dir_not_tail {L : PageArenaLayout} {w a : ℕ} (hv : L.Valid w)
    (ha : a ∈ L.dirSet) : a ∉ L.tailSet := by
  intro ht
  simp only [PageArenaLayout.dirSet, PageArenaLayout.tailSet, Set.mem_Ico] at ha ht
  have := hv.hdirTail
  omega

private theorem extractPagePair_eq_of {L : PageArenaLayout} {m : ℕ → ℕ} {st : PagePairState}
    (hps : m (L.hdrBase + 2) = st.pageSize)
    (hfp : ∀ side, (if side then m (L.hdrBase + 4) else m (L.hdrBase + 3)) = st.fullPages side)
    (htc : ∀ side, (if side then m (L.hdrBase + 6) else m (L.hdrBase + 5)) = st.tailCount side)
    (hth : ∀ side, (if side then m (L.hdrBase + 8) else m (L.hdrBase + 7)) = st.tailHead side)
    (hpo : ∀ side vp, (if vp < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m (4 * vp + Bool.rec 0 1 side) else 0) =
      st.pageOf side vp)
    (hos : ∀ P, (if P < L.maxPages then
        decide (readPacked (L.metaBase + L.offDir) L.ptrB L.w m (4 * P + 2) ≠ 0) else false) =
      st.ownerSide P)
    (hov : ∀ P, (if P < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m (4 * P + 3) else 0) = st.ownerVp P)
    (htr : ∀ side k, (if k < 4 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m (4 * L.pgB * Bool.rec 0 1 side + k)
      else 0) = st.tailRes side k)
    (htos : ∀ res, (if res < 8 * L.pgB then
        decide (readPacked (L.metaBase + L.offTail) L.ptrB L.w m (8 * L.pgB + res) % 2 = 1)
      else false) = st.tailOwnerSide res)
    (htor : ∀ res, (if res < 8 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m (8 * L.pgB + res) / 2 else 0) =
      st.tailOwnerRing res)
    (hjob : decodePageJob (m (L.hdrBase + 9)) (m (L.hdrBase + 10)) (m (L.hdrBase + 11)) = st.job) :
    extractPagePair L m = st := by
  cases st
  unfold extractPagePair
  congr 1
  · exact funext hfp
  · exact funext htc
  · exact funext hth
  · exact funext fun side => funext (hpo side)
  · exact funext hos
  · exact funext hov
  · exact funext fun side => funext (htr side)
  · exact funext htos
  · exact funext htor

private theorem extractPageUnperm_of_hdr_eq {L : PageArenaLayout}
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (hpo : ∀ side vp, (if vp < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * vp + Bool.rec 0 1 side) else 0) =
      po side vp)
    (hos : ∀ P, (if P < L.maxPages then
        decide (readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 2) ≠ 0) else false) =
      os P)
    (hov : ∀ P, (if P < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) else 0) = ov P)
    (htr : ∀ side k, (if k < 4 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (4 * L.pgB * Bool.rec 0 1 side + k)
      else 0) = tr side k)
    (htos : ∀ res, (if res < 8 * L.pgB then
        decide (readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (8 * L.pgB + res) % 2 = 1)
      else false) = tos res)
    (htor : ∀ res, (if res < 8 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (8 * L.pgB + res) / 2 else 0) =
      tor res) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  unfold extractPageUnperm
  dsimp only
  congr 1
  · refine extractPagePair_eq_of (hh 2 (by decide))
      (fun s => by cases s <;> exact hh _ (by decide))
      (fun s => by cases s <;> exact hh _ (by decide))
      (fun s => by cases s <;> exact hh _ (by decide))
      hpo hos hov htr htos htor
      (by unfold extractPagePair; rw [hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)])
  all_goals first | exact hh 0 (by decide) | exact hh 1 (by decide) | exact hh 12 (by decide)

private theorem extractPageUnperm_of_dir_write {L : PageArenaLayout} (hvL : L.Valid L.w)
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (ht : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    (hpo : ∀ side vp, (if vp < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * vp + Bool.rec 0 1 side) else 0) =
      po side vp)
    (hos : ∀ P, (if P < L.maxPages then
        decide (readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 2) ≠ 0) else false) =
      os P)
    (hov : ∀ P, (if P < L.maxPages then
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) else 0) = ov P) :
    extractPageUnperm L m₁ =
      { extractPageUnperm L m₂ with
        st := { extractPagePair L m₂ with pageOf := po, ownerSide := os, ownerVp := ov } } := by
  have _ := hvL.hw_pos
  exact extractPageUnperm_of_hdr_eq hh hpo hos hov
    (fun s k => by
      unfold extractPagePair
      dsimp only
      split_ifs with hk
      · cases s
        · exact ht _ (by dsimp only; omega)
        · exact ht _ (by dsimp only; omega)
      · rfl)
    (fun res => by
      unfold extractPagePair
      dsimp only
      split_ifs with hr
      · exact congrArg (fun x => decide (x % 2 = 1)) (ht (8 * L.pgB + res) (by omega))
      · rfl)
    (fun res => by
      unfold extractPagePair
      dsimp only
      split_ifs with hr
      · exact congrArg (· / 2) (ht (8 * L.pgB + res) (by omega))
      · rfl)

private theorem extractPageUnperm_of_tail_write {L : PageArenaLayout} (hvL : L.Valid L.w)
    {m₁ m₂ : ℕ → ℕ} (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hd : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (htr : ∀ side k, (if k < 4 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (4 * L.pgB * Bool.rec 0 1 side + k)
      else 0) = tr side k)
    (htos : ∀ res, (if res < 8 * L.pgB then
        decide (readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (8 * L.pgB + res) % 2 = 1)
      else false) = tos res)
    (htor : ∀ res, (if res < 8 * L.pgB then
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ (8 * L.pgB + res) / 2 else 0) =
      tor res) :
    extractPageUnperm L m₁ =
      { extractPageUnperm L m₂ with
        st := { extractPagePair L m₂ with
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  have _ := hvL.hw_pos
  exact extractPageUnperm_of_hdr_eq hh
    (fun s vp => by
      unfold extractPagePair
      dsimp only
      split_ifs with hvp
      · cases s
        · exact hd _ (by dsimp only; omega)
        · exact hd _ (by dsimp only; omega)
      · rfl)
    (fun P => by
      unfold extractPagePair
      dsimp only
      split_ifs with hP
      · exact congrArg (fun x => decide (x ≠ 0)) (hd (4 * P + 2) (by omega))
      · rfl)
    (fun P => by
      unfold extractPagePair
      dsimp only
      split_ifs with hP
      · exact hd (4 * P + 3) (by omega)
      · rfl)
    htr htos htor

theorem extractPageUnperm_writePageOf {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + if side then 1 else 0) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          pageOf := fun s' vp' =>
            if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp' } } := by
  dsimp only
  rw [show (if side then 1 else 0) = Bool.rec 0 1 side by cases side <;> rfl]
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hmaxPagesCap
  have hidx : 4 * vp + Bool.rec 0 1 side < 4 * L.maxPages := by
    cases side <;> dsimp only <;> omega
  have hbf : (Bool.rec 0 1 false : ℕ) = 0 := rfl
  have hbt : (Bool.rec 0 1 true : ℕ) = 1 := rfl
  refine extractPageUnperm_of_dir_write hvL
    (fun k hk => writePacked_outside hw mem hidx val fun hmem =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hmem ⟨Nat.le_add_right _ _, by omega⟩)
    (fun t ht => readPacked_congr hw (fun a ha =>
      writePacked_outside hw mem hidx val (mem_dir_not_tail hvL · ha)) ht)
    (fun s' vp' => by
      by_cases hlt : vp' < L.maxPages
      · rw [ite_eq_left hlt]
        by_cases hs : s' = side
        · subst hs
          by_cases hv : vp' = vp
          · subst hv
            simp only [and_self, ↓reduceIte]
            exact readPacked_writePacked_self _ _ _ _ _ hval
          · rw [ite_eq_right fun h => hv h.2, readPacked_writePacked_of_ne hw mem
              (by cases s' <;> dsimp only <;> omega) val]
            cases s' <;> simp [extractPagePair, hlt]
        · rw [ite_eq_right fun h => hs h.1, readPacked_writePacked_of_ne hw mem _ val]
          · cases s' <;> simp [extractPagePair, hlt]
          · cases s' <;> cases side <;> first | exact absurd rfl hs | (rw [hbf, hbt]; omega)
      · rw [ite_eq_right hlt, ite_eq_right fun ⟨_, he⟩ => hlt (he ▸ hvp)]
        simp [extractPagePair, hlt])
    (fun P => by
      unfold extractPagePair
      dsimp only
      split_ifs with hP
      · rw [readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega)]
      · rfl)
    (fun P => by
      unfold extractPagePair
      dsimp only
      split_ifs with hP
      · rw [readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega)]
      · rfl)

theorem extractPageUnperm_writeOwner {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB) (hvp : vp < 2 ^ L.ptrB) :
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
  refine extractPageUnperm_of_dir_write hvL
    (fun k hk => by
      rw [writePacked_outside hw _ hi3 vp fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
        writePacked_outside hw _ hi2 sb fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩])
    (fun t ht => readPacked_congr hw (fun a ha => by
      rw [writePacked_outside hw _ hi3 vp (mem_dir_not_tail hvL · ha),
        writePacked_outside hw _ hi2 sb (mem_dir_not_tail hvL · ha)]) ht)
    (fun s' vp' => ?_) (fun P' => ?_) (fun P' => ?_)
  · by_cases hlt : vp' < L.maxPages
    · rw [ite_eq_left hlt,
        readPacked_writePacked_of_ne hw _ (by cases s' <;> simp <;> omega) vp,
        readPacked_writePacked_of_ne hw _ (by cases s' <;> simp <;> omega) sb]
      simp [extractPagePair, hlt]
    · rw [ite_eq_right hlt]
      simp [extractPagePair, hlt]
  · by_cases hlt : P' < L.maxPages
    · rw [ite_eq_left hlt, readPacked_writePacked_of_ne hw _ (by omega) vp]
      by_cases heq : P' = P
      · subst heq
        rw [readPacked_writePacked_self _ _ _ _ _ hsb, Function.update_self]
      · rw [readPacked_writePacked_of_ne hw _ (by omega) sb, Function.update_of_ne heq]
        simp [extractPagePair, hlt]
    · rw [ite_eq_right hlt, Function.update_of_ne (fun he => by subst he; exact hlt hP)]
      simp [extractPagePair, hlt]
  · by_cases hlt : P' < L.maxPages
    · rw [ite_eq_left hlt]
      by_cases heq : P' = P
      · subst heq
        rw [readPacked_writePacked_self _ _ _ _ _ hvp, Function.update_self]
      · rw [readPacked_writePacked_of_ne hw _ (by omega) vp,
          readPacked_writePacked_of_ne hw _ (by omega) sb, Function.update_of_ne heq]
        simp [extractPagePair, hlt]
    · rw [ite_eq_right hlt, Function.update_of_ne (fun he => by subst he; exact hlt hP)]
      simp [extractPagePair, hlt]

theorem extractPageUnperm_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * (if side then 1 else 0) + k) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } } := by
  dsimp only
  rw [show (if side then 1 else 0) = Bool.rec 0 1 side by cases side <;> rfl]
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hpgTail
  have hidx : 4 * L.pgB * Bool.rec 0 1 side + k < 16 * L.pgB := by
    cases side <;> dsimp only <;> omega
  have hbf : (Bool.rec 0 1 false : ℕ) = 0 := rfl
  have hbt : (Bool.rec 0 1 true : ℕ) = 1 := rfl
  refine extractPageUnperm_of_tail_write hvL
    (fun j hj => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (fun d hd => readPacked_congr hw (fun a ha =>
      writePacked_outside hw mem hidx val fun ht => mem_dir_not_tail hvL ha ht) hd)
    (fun s' k' => by
      by_cases hlt : k' < 4 * L.pgB
      · rw [ite_eq_left hlt]
        by_cases hs : s' = side
        · subst hs
          by_cases hke : k' = k
          · subst hke
            simp only [and_self, ↓reduceIte]
            exact readPacked_writePacked_self _ _ _ _ _ hval
          · rw [ite_eq_right fun h => hke h.2, readPacked_writePacked_of_ne hw mem
              (by cases s' <;> dsimp only <;> omega) val]
            cases s' <;> simp [extractPagePair, hlt]
        · rw [ite_eq_right fun h => hs h.1, readPacked_writePacked_of_ne hw mem _ val]
          · cases s' <;> simp [extractPagePair, hlt]
          · cases s' <;> cases side <;> first | exact absurd rfl hs | (rw [hbf, hbt]; omega)
      · rw [ite_eq_right hlt, ite_eq_right fun ⟨_, he⟩ => hlt (he ▸ hk)]
        simp [extractPagePair, hlt])
    (fun res => by
      unfold extractPagePair
      dsimp only
      split_ifs with hres
      · rw [readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega)]
      · rfl)
    (fun res => by
      unfold extractPagePair
      dsimp only
      split_ifs with hres
      · rw [readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega)]
      · rfl)

private theorem readPacked_writePacked_update_if {α : Type} {base k w : ℕ} (hw : 0 < w)
    (_hk : k ≤ w) (mem : ℕ → ℕ) {res enc : ℕ} (N : ℕ) (hres : res < N) (henc : enc < 2 ^ k)
    {off : ℕ} {f : ℕ → α} {dflt : α} {newVal : α}
    (hf_self : f enc = newVal)
    (oldFn : ℕ → α)
    (hold : ∀ r, r < N → oldFn r = f (readPacked base k w mem (off + r)))
    (hold_out : ∀ r, ¬(r < N) → oldFn r = dflt) :
    ∀ r', (if r' < N then f (readPacked base k w
        (writePacked base k w mem (off + res) enc) (off + r')) else dflt) =
      Function.update oldFn res newVal r' := by
  intro r'
  by_cases hlt : r' < N
  · rw [ite_eq_left hlt]
    by_cases heq : r' = res
    · subst heq
      rw [readPacked_writePacked_self base k w mem (off + r') henc,
        Function.update_self, hf_self]
    · rw [readPacked_writePacked_of_ne hw mem (by omega) enc, Function.update_of_ne heq,
        hold r' hlt]
  · rw [ite_eq_right hlt, Function.update_of_ne (fun he => by subst he; exact hlt hres),
      hold_out r' hlt]

theorem extractPageUnperm_writeTailOwner {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {res k : ℕ} (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 8 * L.pgB) :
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
  refine extractPageUnperm_of_tail_write hvL
    (fun j hj => writePacked_outside hw mem hidx _ fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (fun d hd => readPacked_congr hw (fun a ha =>
      writePacked_outside hw mem hidx _ fun ht => mem_dir_not_tail hvL ha ht) hd)
    (fun s' k' => by
      unfold extractPagePair
      dsimp only
      by_cases hk' : k' < 4 * L.pgB
      · rw [ite_eq_left hk', ite_eq_left hk',
          readPacked_writePacked_of_ne hw mem (by cases s' <;> dsimp only <;> omega)]
      · rw [ite_eq_right hk', ite_eq_right hk'])
    (readPacked_writePacked_update_if hw (hvL.hwEq ▸ hvL.hptrB) mem (8 * L.pgB) hres henc
      (off := 8 * L.pgB) (f := fun x => decide (x % 2 = 1)) (dflt := false)
      (by cases side <;> simp) (extractPagePair L mem).tailOwnerSide
      (fun r hr => by simp [extractPagePair, hr]) (fun r hr => by simp [extractPagePair, hr]))
    (readPacked_writePacked_update_if hw (hvL.hwEq ▸ hvL.hptrB) mem (8 * L.pgB) hres henc
      (off := 8 * L.pgB) (f := (· / 2)) (dflt := 0)
      (by
        cases side
        · simp
        · simp
          omega)
      (extractPagePair L mem).tailOwnerRing
      (fun r hr => by simp [extractPagePair, hr]) (fun r hr => by simp [extractPagePair, hr]))

private theorem extractPagePair_writePageOf {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    extractPagePair L
        (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * vp + if side then 1 else 0) val) =
      { extractPagePair L mem with
        pageOf := fun s' vp' =>
          if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp' } :=
  congrArg PageUnpermState.st (extractPageUnperm_writePageOf hvL mem side hvp hval)

private theorem extractPagePair_writeOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    extractPagePair L (writePacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb) (4 * P + 3) vp) =
      { extractPagePair L mem with
        ownerSide := Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0))
        ownerVp := Function.update (extractPagePair L mem).ownerVp P vp } :=
  congrArg PageUnpermState.st (extractPageUnperm_writeOwner hvL mem hP hsb hvp)

private theorem extractPagePair_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    extractPagePair L (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * (if side then 1 else 0) + k) val) =
      { extractPagePair L mem with
        tailRes := fun s' k' =>
          if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } :=
  congrArg PageUnpermState.st (extractPageUnperm_writeTailRes hvL mem side hk hval)

private theorem extractPagePair_writeTailOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {res k : ℕ} (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 8 * L.pgB) :
    extractPagePair L (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res)
      (2 * k + if side then 1 else 0)) =
      { extractPagePair L mem with
        tailOwnerSide := Function.update (extractPagePair L mem).tailOwnerSide res side
        tailOwnerRing := Function.update (extractPagePair L mem).tailOwnerRing res k } :=
  congrArg PageUnpermState.st (extractPageUnperm_writeTailOwner hvL mem side hres hk)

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
  unfold extractPageUnperm
  congr 1
  refine extractPagePair_eq_of h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun s vp => ?_) (fun P => ?_) (fun P => ?_)
    (fun s k => ?_) (fun res => ?_) (fun res => ?_) rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hvp
    · cases s <;> exact readPacked_congr (N := 4 * L.maxPages) hw hdir
        (by dsimp only [Bool.rec]; omega)
    · rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hP
    · exact congrArg (fun v => decide (v ≠ 0))
        (readPacked_congr (N := 4 * L.maxPages) hw hdir (by omega))
    · rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hP
    · exact readPacked_congr (N := 4 * L.maxPages) hw hdir (by omega)
    · rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hk
    · cases s <;> exact readPacked_congr (N := 16 * L.pgB) hw htail
        (by dsimp only [Bool.rec]; omega)
    · rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hr
    · exact congrArg (fun v => decide (v % 2 = 1))
        (readPacked_congr (N := 16 * L.pgB) hw htail (by omega))
    · rfl
  · unfold extractPagePair
    dsimp only
    split_ifs with hr
    · exact congrArg (· / 2) (readPacked_congr (N := 16 * L.pgB) hw htail (by omega))
    · rfl

private theorem extractPageUnperm_hdr_update3_eq {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {i₀ i₁ i₂ : ℕ} (hi₀ : i₀ < 14) (hi₁ : i₁ < 14) (hi₂ : i₂ < 14)
    (v₀ v₁ v₂ : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + i₀) v₀) (L.hdrBase + i₁) v₁) (L.hdrBase + i₂) v₂
    (∀ k < 14, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ → m' (L.hdrBase + k) = mem (L.hdrBase + k)) ∧
    (∀ a ∈ L.dirSet, m' a = mem a) ∧
    (∀ a ∈ L.tailSet, m' a = mem a) := by
  have ha_ne : ∀ a, a ∉ L.hdrSet → ∀ k < 14, a ≠ L.hdrBase + k := fun a ha k hk heq =>
    ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
  refine ⟨fun k _ h0 h1 h2 => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)],
    fun a ha => ?_, fun a ha => ?_⟩
  · have hno := ha_ne a (Set.disjoint_right.mp hvL.hdisjHdrDir ha)
    rw [Function.update_of_ne (hno i₂ hi₂), Function.update_of_ne (hno i₁ hi₁),
      Function.update_of_ne (hno i₀ hi₀)]
  · have hno := ha_ne a (Set.disjoint_right.mp hvL.hdisjHdrTail ha)
    rw [Function.update_of_ne (hno i₂ hi₂), Function.update_of_ne (hno i₁ hi₁),
      Function.update_of_ne (hno i₀ hi₀)]

private theorem extractPageUnperm_of_hdr_scalars {L : PageArenaLayout} (hvL : L.Valid L.w)
    {m₁ m₂ : ℕ → ℕ} (hdir : ∀ a ∈ L.dirSet, m₁ a = m₂ a)
    (htail : ∀ a ∈ L.tailSet, m₁ a = m₂ a) (h2 : m₁ (L.hdrBase + 2) = m₂ (L.hdrBase + 2))
    {fp tc th : Bool → ℕ} {jb : PageJob} {cp cv co : ℕ}
    (hfp : ∀ s, (if s then m₁ (L.hdrBase + 4) else m₁ (L.hdrBase + 3)) = fp s)
    (htc : ∀ s, (if s then m₁ (L.hdrBase + 6) else m₁ (L.hdrBase + 5)) = tc s)
    (hth : ∀ s, (if s then m₁ (L.hdrBase + 8) else m₁ (L.hdrBase + 7)) = th s)
    (hjb : decodePageJob (m₁ (L.hdrBase + 9)) (m₁ (L.hdrBase + 10)) (m₁ (L.hdrBase + 11)) = jb)
    (hcp : m₁ (L.hdrBase + 0) = cp) (hcv : m₁ (L.hdrBase + 1) = cv)
    (hco : m₁ (L.hdrBase + 12) = co) :
    extractPageUnperm L m₁ =
      { st := { extractPagePair L m₂ with
          fullPages := fp, tailCount := tc, tailHead := th, job := jb }
        cleanPhase := cp, cleanVp := cv, cleanOff := co } := by
  rw [extractPageUnperm_of_dir_tail_eq hvL hdir htail h2,
    funext hfp, funext htc, funext hth, hjb, hcp, hcv, hco]

theorem extractPageUnperm_writeJob {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (jk js jc : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 9) jk) (L.hdrBase + 10) js) (L.hdrBase + 11) jc
    extractPageUnperm L m' = { extractPageUnperm L mem with
      st := { extractPagePair L mem with job := decodePageJob jk js jc } } := by
  obtain ⟨hne, hdir, htail⟩ :=
    extractPageUnperm_hdr_update3_eq hvL mem (i₀ := 9) (i₁ := 10) (i₂ := 11)
      (by decide) (by decide) (by decide) jk js jc
  refine extractPageUnperm_of_hdr_scalars hvL hdir htail
    (hne 2 (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)) ?_
    (hne 0 (by decide) (by decide) (by decide) (by decide))
    (hne 1 (by decide) (by decide) (by decide) (by decide))
    (hne 12 (by decide) (by decide) (by decide) (by decide))
  rw [Function.update_of_ne (by omega) _ (Function.update _ _ _),
    Function.update_of_ne (by omega) _ (Function.update _ _ _), Function.update_self,
    Function.update_of_ne (by omega), Function.update_self, Function.update_self]

theorem extractPageUnperm_writeClean {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (ph cvp coff : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 0) ph) (L.hdrBase + 1) cvp) (L.hdrBase + 12) coff
    extractPageUnperm L m' =
      { extractPageUnperm L mem with cleanPhase := ph, cleanVp := cvp, cleanOff := coff } := by
  obtain ⟨hne, hdir, htail⟩ := extractPageUnperm_hdr_update3_eq hvL mem
    (i₀ := 0) (i₁ := 1) (i₂ := 12) (by decide) (by decide) (by decide) ph cvp coff
  refine extractPageUnperm_of_hdr_scalars hvL hdir htail
    (hne 2 (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)) ?_
    (by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self])
    (by
      rw [Function.update_of_ne (by omega), Function.update_self])
    (Function.update_self ..)
  rw [hne 9 (by decide) (by decide) (by decide) (by decide),
    hne 10 (by decide) (by decide) (by decide) (by decide),
    hne 11 (by decide) (by decide) (by decide) (by decide)]

theorem extractPageUnperm_writeSideMeta {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (side : Bool) (qv rv thv : ℕ) :
    let sb := if side then 1 else 0
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + if sb = 0 then 3 else 4) qv)
      (L.hdrBase + if sb = 0 then 5 else 6) rv)
      (L.hdrBase + if sb = 0 then 7 else 8) thv
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          fullPages := Function.update (extractPagePair L mem).fullPages side qv
          tailCount := Function.update (extractPagePair L mem).tailCount side rv
          tailHead := Function.update (extractPagePair L mem).tailHead side thv } } := by
  obtain ⟨hne, hdir, htail⟩ := extractPageUnperm_hdr_update3_eq hvL mem
    (i₀ := if (if side then 1 else 0) = 0 then 3 else 4)
    (i₁ := if (if side then 1 else 0) = 0 then 5 else 6)
    (i₂ := if (if side then 1 else 0) = 0 then 7 else 8)
    (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide) qv rv thv
  have hne' : ∀ k < 14, k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 →
      _ = mem (L.hdrBase + k) := fun k hk h3 h4 h5 h6 h7 h8 =>
    hne k hk (by cases side <;> simp <;> omega) (by cases side <;> simp <;> omega)
      (by cases side <;> simp <;> omega)
  refine extractPageUnperm_of_hdr_scalars hvL hdir htail
    (hne' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update])
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update])
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update]) ?_
    (hne' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hne' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hne' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hne' 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hne' 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hne' 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

theorem extractPageUnperm_writeTailCount {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (side : Bool) (rv : ℕ) :
    let m' := Function.update mem (L.hdrBase + if side then 6 else 5) rv
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailCount := Function.update (extractPagePair L mem).tailCount side rv } } := by
  dsimp only
  have ha : (L.hdrBase + if side then 6 else 5) ∈ L.hdrSet := by
    cases side <;> exact ⟨Nat.le_add_right _ _, by split_ifs <;> omega⟩
  have hnot : ∀ a, a ∉ L.hdrSet →
      Function.update mem (L.hdrBase + if side then 6 else 5) rv a = mem a := fun a h =>
    Function.update_of_ne (fun e => by subst e; exact h ha) rv mem
  refine extractPageUnperm_of_hdr_scalars hvL
    (fun _ ha' => hnot _ (Set.disjoint_right.mp hvL.hdisjHdrDir ha'))
    (fun _ ha' => hnot _ (Set.disjoint_right.mp hvL.hdisjHdrTail ha'))
    (Function.update_of_ne (by cases side <;> simp) rv mem)
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update_of_ne])
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update])
    (fun s => by cases side <;> cases s <;> simp [extractPagePair, Function.update_of_ne])
    (by
      unfold extractPagePair
      dsimp only
      rw [Function.update_of_ne (by cases side <;> simp),
        Function.update_of_ne (by cases side <;> simp),
        Function.update_of_ne (by cases side <;> simp)])
    (Function.update_of_ne (by cases side <;> simp) rv mem)
    (Function.update_of_ne (by cases side <;> simp) rv mem)
    (Function.update_of_ne (by cases side <;> simp) rv mem)

private theorem pageWriteTriple_hdr_framed {L : PageArenaLayout} {i₀ i₁ i₂ v₀ v₁ v₂ : ℕ}
    {S : Set ℕ} {s : Memory.State} (hfr : L.inFrontier s.frontier)
    (hi₀ : i₀ < 14) (hi₁ : i₁ < 14) (hi₂ : i₂ < 14)
    (hv₀ : Fits L.w v₀) (hv₁ : Fits L.w v₁) (hv₂ : Fits L.w v₂) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s
      (pageWriteScalarTripleProg
        ((L.hdrBase + i₀, L.hdrBase + i₁, L.hdrBase + i₂), (v₀, v₁, v₂))) 3 S
      fun r t => r = () ∧ t =
        ⟨Function.update (Function.update (Function.update s.mem
          (L.hdrBase + i₀) v₀) (L.hdrBase + i₁) v₁) (L.hdrBase + i₂) v₂, s.frontier⟩ :=
  pageWriteScalarTripleProg_framedTriple
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    hv₀ hv₁ hv₂ (hsub ⟨Nat.le_add_right _ _, by omega⟩)
    (hsub ⟨Nat.le_add_right _ _, by omega⟩) (hsub ⟨Nat.le_add_right _ _, by omega⟩)

/-- Write `(jobKind, jobSide, jobCur)` to scalar words `hb + 9 .. hb + 11`. -/
def pageWriteJobProg (hb jk js jc : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 9, (hb + 10, hb + 11)), (jk, (js, jc)))

theorem pageWriteJobProg_framedTriple {L : PageArenaLayout} {jk js jc : ℕ} {S : Set ℕ}
    {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hjk : Fits L.w jk) (hjs : Fits L.w js) (hjc : Fits L.w jc) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteJobProg L.hdrBase jk js jc) 3 S
      fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
          st := { extractPagePair L s.mem with job := decodePageJob jk js jc } } :=
  (pageWriteTriple_hdr_framed hfr (by decide) (by decide) (by decide) hjk hjs hjc hsub).mono
    le_rfl fun _ _ ⟨hr, ht⟩ => by
      subst ht
      exact ⟨hr, rfl, extractPageUnperm_writeJob hvL s.mem jk js jc⟩

/-- Swap two physical pages `p₁` and `p₂` inside the `offDir` directory (`pageOf`, `ownerSide`,
`ownerVp`), refining `PagePairState.swapPhysPages`. -/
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
  by_cases h12 : s₁ = s₂
  · rw [h12]
    by_cases hs : s' = s₂
    · by_cases hk2 : k' = k₂ <;> by_cases hk1 : k' = k₁ <;>
        simp [Function.update, hs, hk2, hk1]
    · simp [Function.update, hs]
  · by_cases hs2 : s' = s₂
    · by_cases hk2 : k' = k₂ <;> simp [Function.update, hs2, Ne.symm h12, hk2]
    · by_cases hs1 : s' = s₁
      · by_cases hk1 : k' = k₁ <;> simp [Function.update, hs1, h12, hk1]
      · simp [Function.update, hs2, hs1]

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
  have hsb_fix : ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = if b then 1 else 0 := by
    rintro (_ | _) <;> rfl
  simp only [hsb_fix]
  rw [extractPageUnperm_writeOwner hvL _ hp₂ (hsb_lt _) (hvp_lt _ hv₁),
    extractPagePair_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt _ hv₂),
    extractPageUnperm_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt _ hv₂),
    extractPagePair_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁),
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁),
    extractPagePair_writePageOf hvL _ (st.ownerSide p₁) hv₁ (hvp_lt p₂ hp₂),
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
  have hvp_lt : ∀ v, v < L.maxPages → v < 2 ^ L.ptrB := fun v _ => by
    have := hvL.hmaxPagesCap
    omega
  have hro₁ := pageReadOwnerProg_framedTriple hvL hfr hp₁
  have hro₂ := pageReadOwnerProg_framedTriple hvL hfr hp₂
  unfold pageSwapPhysPagesDirProg
  dsimp only
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  refine (hro₁.call_eq (Set.empty_subset _) (hro₂.call_eq (Set.empty_subset _)
    (?_ : Memory.FramedTriple L.w s _ 24 L.dirSet _))).mono (by decide) fun _ _ h => h
  set st := extractPagePair L s.mem
  have hwp₁ := pageWritePageOfProg_framedTriple hwf hvL hfr
    (sb := if st.ownerSide p₁ then 1 else 0) (val := p₂) hv₁ Set.Subset.rfl
  let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem
    (4 * st.ownerVp p₁ + if (if st.ownerSide p₁ then 1 else 0) = 0 then 0 else 1) p₂
  have hwf₁ : Memory.WellFormed L.w ⟨m₁, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf
  have hwp₂ := pageWritePageOfProg_framedTriple hwf₁ hvL hfr
    (sb := if st.ownerSide p₂ then 1 else 0) (val := p₁) hv₂ Set.Subset.rfl
  let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁
    (4 * st.ownerVp p₂ + if (if st.ownerSide p₂ then 1 else 0) = 0 then 0 else 1) p₁
  have hwf₂ : Memory.WellFormed L.w ⟨m₂, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf₁
  let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂ (4 * p₁ + 2)
      (if st.ownerSide p₂ then 1 else 0)) (4 * p₁ + 3) (st.ownerVp p₂)
  have hwf₃ : Memory.WellFormed L.w ⟨m₃, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB)
      (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf₂)
  have hwo₂ := pageWriteOwnerProg_framedTriple (P := p₂)
    (sb := if st.ownerSide p₁ then 1 else 0) (vp := st.ownerVp p₁) hwf₃ hvL hfr hp₂ Set.Subset.rfl
  let m₄ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₃ (4 * p₂ + 2)
      (if st.ownerSide p₁ then 1 else 0)) (4 * p₂ + 3) (st.ownerVp p₁)
  refine (hwp₁.call_eq Set.Subset.rfl (hwp₂.call_eq Set.Subset.rfl
    ((pageWriteOwnerProg_framedTriple hwf₂ hvL hfr hp₁ Set.Subset.rfl).call_eq
      Set.Subset.rfl hwo₂))).mono le_rfl fun _ _ ⟨hr, ht⟩ => ?_
  subst ht
  have hwf₄ : Memory.WellFormed L.w ⟨m₄, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB)
      (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf₃)
  exact ⟨hr, hwf₄, rfl, swapPhysPages_extract_eq hvL s.mem hp₁ hp₂ hv₁ hv₂⟩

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
    Memory.RWConfined.read_bind (hR (Or.inl (Or.inl ⟨le_rfl, by omega⟩))) (Memory.RWConfined.pure _)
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
cost `≤ 16 * fuel`). -/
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
    (fun _ ((L, cur), fuel) s hwords hmem ⟨hv, hfr⟩ => ?_) (fun _ _ => le_rfl)
  clear hwords hmem
  induction fuel generalizing cur s with
  | zero => trivial
  | succ fuel ih =>
    have hfe : ((Memory.spec 0).clientState s (pageInitDirStepProg (L, cur))).frontier =
        s.frontier :=
      (rwConfined_pageInitDirStepProg (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl
        Set.Subset.rfl).frontier_eq
    have hfr' :
        L.inFrontier ((Memory.spec 0).clientState s (pageInitDirStepProg (L, cur))).frontier :=
      hfe.symm ▸ hfr
    exact ⟨⟨hv, hfr⟩, ih ((Memory.spec 0).clientState s (pageInitDirStepProg (L, cur)))
      ((Memory.spec 0).clientResult s (pageInitDirStepProg (L, cur))) ⟨hv, hfr'⟩ hfr'⟩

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
    let m1 := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * cur + 0) cur
    let m2 := writePacked (L.metaBase + L.offDir) L.ptrB L.w m1 (4 * cur + 1) 0
    let m3 := writePacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w m2 (4 * cur + 2) 0) (4 * cur + 3) cur
    have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf
    have hw1 := pageWritePageOfProg_framedTriple (sb := 0) (val := cur) hwf hvL hfr hc
      Set.Subset.rfl
    have hw2 := pageWritePageOfProg_framedTriple (sb := 1) (val := 0) hwf1 hvL hfr hc
      Set.Subset.rfl
    let m2a := writePacked (L.metaBase + L.offDir) L.ptrB L.w m1 (4 * cur + 1) 0
    have hw3 := pageWriteOwnerProg_framedTriple (sb := 0) (vp := cur)
      (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1 : Memory.WellFormed L.w ⟨m2a, s.frontier⟩)
      hvL hfr hc Set.Subset.rfl
    rw [show (if (0 : ℕ) = 0 then 0 else 1) = 0 from rfl] at hw1
    rw [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl] at hw2
    refine (hw1.call_eq Set.Subset.rfl (hw2.call_eq Set.Subset.rfl
      (hw3.call_eq Set.Subset.rfl (Memory.FramedTriple.pure (c := 0)
        (Q := fun r t => r = cur + 1 ∧ t = ⟨m3, s.frontier⟩) ⟨rfl, rfl⟩)))).mono
      (by decide) fun _ _ ⟨hr, ht⟩ => ?_
    subst hr ht
    have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1
    have hwf2b : Memory.WellFormed L.w
        ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w m2 (4 * cur + 2) 0, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf2
    have hwf3 : Memory.WellFormed L.w ⟨m3, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf2b
    have hwo := extractPagePair_writeOwner hvL m2 hc h0_p hcur_p
    have hwp2 := extractPagePair_writePageOf hvL m1 true hc h0_p
    have hwp1 := extractPagePair_writePageOf hvL s.mem false hc hcur_p
    rw [ite_eq_left rfl] at hwp2
    rw [ite_eq_right Bool.false_ne_true] at hwp1
    refine ⟨by omega, hwf3, rfl, fun vp _ hne => ?_, fun _ => ?_⟩
    · simp only [m3, m2, m1] at hwo hwp2 hwp1 ⊢
      rw [hwo, hwp2, hwp1]
      exact ⟨fun side => by cases side <;> simp [hne],
        by simp [Function.update_of_ne hne], by simp [Function.update_of_ne hne]⟩
    · simp only [m3, m2, m1] at hwo hwp2 hwp1 ⊢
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
          (extractPagePair L t.mem).ownerVp vp = vp) := by
  unfold pageInitDirBatchProg
  dsimp only
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k c t => c = min L.maxPages (cur + k) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      ∀ vp < L.maxPages, cur ≤ vp → vp < min L.maxPages (cur + k) →
        (extractPagePair L t.mem).pageOf false vp = vp ∧
        (extractPagePair L t.mem).pageOf true vp = 0 ∧
        (extractPagePair L t.mem).ownerSide vp = false ∧
        (extractPagePair L t.mem).ownerVp vp = vp)
    ⟨by omega, hwf, rfl, fun _ _ _ _ => by omega⟩
    (fun k hk c t ⟨hc, hwf_t, hfr_t, hdone⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitDirStep_framed hwf_t hvL (hfr_t ▸ hfr) (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', hpres, hnew⟩ => ?_⟩
  refine ⟨by
    rw [hr]
    omega, hwft', hfrt'.trans hfr_t, fun vp hvp hlo hhi => ?_⟩
  by_cases heq : vp = min L.maxPages (cur + k)
  · subst heq
    exact hnew (by omega)
  · obtain ⟨hpo, hos, hov⟩ := hpres vp hvp heq
    rw [hpo false, hpo true, hos, hov]
    exact hdone vp hvp hlo (by omega)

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
    refine (hw1.call_eq Set.Subset.rfl hw2).mono le_rfl fun _ _ ⟨hr, ht⟩ => ?_
    subst ht
    have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1
    have hwt2 := extractPagePair_writeTailRes hvL m1 true hc hres_p
    have hwt1 := extractPagePair_writeTailRes hvL s.mem false hc hres_p
    rw [ite_eq_left rfl] at hwt2
    rw [ite_eq_right Bool.false_ne_true] at hwt1
    dsimp only [resV] at ⊢
    refine ⟨hr, hwf2, rfl, fun side k _ hne => ?_, fun _ side => ?_, fun res _ => ?_⟩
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

private def pageInitTailStepProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((L, n₀), cur) =>
    if n₀ ≤ L.nCap ∧ cur < 8 * L.pgB then do
      let qbMod ← pure (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
        else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))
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
  unfold pageInitTailStepProg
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
  unfold pageInitTailStepProg
  dsimp only
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => ?_) fun _ =>
    Memory.RWConfined.read_bind (hR (Or.inl (Or.inl ⟨le_rfl, by omega⟩))) (Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageInitTailResSubProg hw hRt hW)
    (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hW)
      (Memory.RWConfined.pure _))

private theorem realizesBounded_pageInitTailStep :
    RealizesBounded .exact pageInitTailStepProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsub := realizesBounded_pageInitTailResSub
  have hwto := realizesBounded_pageWriteTailOwner
  realize
  all_goals (
    rcases d with ⟨⟨L, n₀⟩, cur⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < L.pgB := by
      have := hv.hpgB
      omega
    have hmod8 : ∀ x : ℕ, x % (8 * L.pgB) < 8 * L.pgB := fun x => Nat.mod_lt x (by omega)
    have hfr1 : ∀ qbm c s',
        ((Memory.spec 0).clientState s' (pageInitTailResSubProg ((L, qbm), c))).frontier =
          s'.frontier := fun qbm c s' =>
      (rwConfined_pageInitTailResSubProg (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
    dsimp only [Fits] at *
    simp only [hfr1] at *
    try exact hv
    try exact hfr)
  all_goals first
    | omega
    | (have := hv.hnCapFit
       have := Nat.div_mul_le_self (n₀ - (L.pgB + L.pgB / 2)) L.pgB
       have := Nat.mod_lt (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
         else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB)) (by omega : 0 < 8 * L.pgB)
       split_ifs at * <;> omega)
    | (have := hv.hpgTail; have := hv.hwEq; have := hfr.1; have hfr_w := hmem.frontier_fits
       have := hmod8 (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
         else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB))
       have := hmod8 (cur + 8 * L.pgB - (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
         else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB)))
       omega)

/-- Batched Phase-1 tail initializer parameterized by `((n₀, cur), fuel)` (`¬ReadsWidth`,
cost `≤ 12 * fuel`). -/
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
    (fun _ (((L, n₀), cur), fuel) s hwords hmem ⟨hv, hfr⟩ => ?_) (fun _ _ => le_rfl)
  clear hwords hmem
  induction fuel generalizing cur s with
  | zero => trivial
  | succ fuel ih =>
    have hfe : ((Memory.spec 0).clientState s (pageInitTailStepProg ((L, n₀), cur))).frontier =
        s.frontier :=
      (rwConfined_pageInitTailStepProg (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl
        Set.Subset.rfl).frontier_eq
    have hfr' : L.inFrontier
        ((Memory.spec 0).clientState s (pageInitTailStepProg ((L, n₀), cur))).frontier :=
      hfe.symm ▸ hfr
    exact ⟨⟨hv, hfr⟩, ih ((Memory.spec 0).clientState s (pageInitTailStepProg ((L, n₀), cur)))
      ((Memory.spec 0).clientResult s (pageInitTailStepProg ((L, n₀), cur))) ⟨hv, hfr'⟩ hfr'⟩

private theorem pageInitTailStep_framed_done {L : PageArenaLayout} {s : Memory.State}
    {n₀ cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hcur : cur ≤ 8 * L.pgB) (hc : ¬(cur < 8 * L.pgB)) :
    let qbMod := (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
      else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))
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
    let qbMod := (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
      else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))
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
  unfold pageInitTailStepProg
  dsimp only
  simp only [pure_bind]
  by_cases hc : cur < 8 * L.pgB
  · rw [ite_eq_left (c := n₀ ≤ L.nCap ∧ cur < 8 * L.pgB) ⟨hn₀, hc⟩]
    let qbMod := (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
      else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))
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
    have hupd := extractPagePair_writeTailOwner hvL t₁.mem (k := ringV) false hc
      (Nat.mod_lt _ (by omega))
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
    let qbMod := (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
      else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))
    Memory.FramedTriple L.w s (pageInitTailBatchProg (((L, n₀), cur), fuel)) (12 * fuel) L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + fuel) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + fuel) → ∀ side,
          (extractPagePair L t.mem).tailRes side k = (qbMod + k) % (8 * L.pgB)) ∧
        (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + fuel) →
          (extractPagePair L t.mem).tailOwnerSide res = false ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (res + 8 * L.pgB - qbMod) % (8 * L.pgB)) := by
  dsimp only
  unfold pageInitTailBatchProg
  dsimp only
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun m c t => c = min (8 * L.pgB) (cur + m) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + m) → ∀ side,
        (extractPagePair L t.mem).tailRes side k =
          ((((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
            else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB)) + k) %
            (8 * L.pgB)) ∧
      (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + m) →
        (extractPagePair L t.mem).tailOwnerSide res = false ∧
        (extractPagePair L t.mem).tailOwnerRing res =
          (res + 8 * L.pgB - (((if n₀ < L.pgB + (L.pgB + L.pgB / 2) then 0
            else (n₀ - (L.pgB + L.pgB / 2)) / L.pgB) * L.pgB) % (8 * L.pgB))) % (8 * L.pgB)))
    ⟨by omega, hwf, rfl, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
    (fun m hm c t ⟨hc, hwf_t, hfr_t, hd1, hd2⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitTailStep_framed hwf_t hvL (hfr_t ▸ hfr) hn₀ (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', htr, hto, htr_c, hto_c⟩ => ?_⟩
  refine ⟨by
    rw [hr]
    omega, hwft', hfrt'.trans hfr_t, fun k hk1 hk2 side => ?_,
    fun res hr1 hr2 => ?_⟩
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

/-! ## Section 3: Tail-Slot Swap (`pageSwapTailSlotsProg`) and Job (`pageMaybeStartJobProg`) -/

/-- Swap physical tail slots `(p₁, p₂)` in both `offTail` metadata and physical `itemBase`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 44`). -/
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
  · rw [extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide (p₁ % (8 * L.pgB))) hm2
        (hto1.1.trans (by omega)),
      extractPagePair_writeTailOwner hvL _ (st.tailOwnerSide (p₂ % (8 * L.pgB))) hm1
        (hto2.1.trans (by omega)),
      extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide (p₂ % (8 * L.pgB))) hm1
        (hto2.1.trans (by omega)),
      extractPagePair_writeTailRes hvL _ (st.tailOwnerSide (p₂ % (8 * L.pgB))) hto2.1
        (hm1.trans_le (by omega)),
      extractPageUnperm_writeTailRes hvL _ (st.tailOwnerSide (p₂ % (8 * L.pgB))) hto2.1
        (hm1.trans_le (by omega)),
      extractPagePair_writeTailRes hvL _ (st.tailOwnerSide (p₁ % (8 * L.pgB))) hto1.1
        (hm2.trans_le (by omega)),
      extractPageUnperm_writeTailRes hvL _ (st.tailOwnerSide (p₁ % (8 * L.pgB))) hto1.1
        (hm2.trans_le (by omega))]
    unfold PagePairState.swapTailSlots
    rw [ite_eq_right hne]
    dsimp only [PagePairState.swapTailSlotsState, st]
    rw [hps]
    congr 1
    congr 1
    simpa [set2, Function.update] using swap2_bool_fun_eq (extractPagePair L mem).tailRes
      ((extractPagePair L mem).tailOwnerSide (p₁ % (8 * L.pgB)))
      ((extractPagePair L mem).tailOwnerRing (p₁ % (8 * L.pgB))) (p₂ % (8 * L.pgB))
      ((extractPagePair L mem).tailOwnerSide (p₂ % (8 * L.pgB)))
      ((extractPagePair L mem).tailOwnerRing (p₂ % (8 * L.pgB))) (p₁ % (8 * L.pgB))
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
  refine (hwtr1.call_eq Set.Subset.rfl (hwtr2.call_eq Set.Subset.rfl
    (hwto1.call_eq Set.Subset.rfl (hwto2.call_eq Set.Subset.rfl
      (k := fun _ => pageSwapPhysProg (L, (p₁, p₂))) hsw)))).mono (by decide)
    fun _ _ h => h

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
    unfold PagePairState.swapTailSlots
    rw [ite_eq_right hne, applySwaps_cons, applySwaps_nil]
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
  · unfold pageSwapTailSlotsProg PagePairState.swapTailSlots
    dsimp only
    rw [ite_eq_left heq, ite_eq_left heq]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩
  · exact pageSwapTailSlotsProg_framed_ne hwf hvL hfr hv hps hti heq hp₁_lo hp₁_hi hp₂_lo hp₂_hi

private def pageStartDemoteCheckProg :
    PageArenaLayout × ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, ((sb, qs), qTot)) => do
    let pLast ← pageReadPageOfProg (L, (sb, qs - 1))
    if pLast = qTot - 1 then
      pure (1, (3, (sb, 0)))
    else
      pure (1, (2, (sb, 0)))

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
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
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
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have h3_w : 3 < 2 ^ w := by omega
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
    dsimp only [Fits] at *
    first | exact hv | exact hfr | assumption)

private def pageStartSideCheckProg :
    (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | ((L, sb), ((q0, q1), r)) =>
    if 11 * L.pgB ≤ 4 * r then
      pure (1, (1, (sb, 0)))
    else
      let qs := if sb = 0 then q0 else q1
      if 0 < qs ∧ 4 * r ≤ 5 * L.pgB then
        pageStartDemoteCheckProg (L, ((sb, qs), q0 + q1))
      else
        pure (0, (0, (0, 0)))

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
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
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

private def pageStartSideProg : PageArenaLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r ← Memory.read (L.hdrBase + if sb = 0 then 5 else 6)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages ∧ r < 4 * L.pgB then
      pageStartSideCheckProg ((L, sb), (fp, r))
    else
      pure (0, (0, (0, 0)))

private theorem rwConfined_pageStartSideProg {L : PageArenaLayout} {sb : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideProg (L, sb)) := by
  have hh : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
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
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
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

/-- Realize `PagePairState.maybeStartJob` in `Memory.Prog` (`¬ReadsWidth`, cost `≤ 14`). -/
def pageMaybeStartJobProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let (ok0, (jk0, js0, jc0)) ← pageStartSideProg (L, 0)
      if ok0 = 1 then
        pageWriteJobProg L.hdrBase jk0 js0 jc0
      else do
        let (ok1, (jk1, js1, jc1)) ← pageStartSideProg (L, 1)
        if ok1 = 1 then
          pageWriteJobProg L.hdrBase jk1 js1 jc1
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
  refine Memory.RWConfined.read_bind (hR (Or.inl (Or.inl ⟨by omega, by omega⟩))) ?_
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
      fun r t =>
        r = (match (extractPagePair L s.mem).startSideJob side with
          | none => (0, (0, (0, 0)))
          | some j => (1, encodePageJob j)) ∧ t = s := by
  set st := extractPagePair L s.mem
  have hsum : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hq0 : st.fullPages false < L.maxPages := by omega
  have hq1 : st.fullPages true < L.maxPages := by omega
  have hqs : st.fullPages side < L.maxPages := by cases side <;> assumption
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hrp := pageReadScalarPairProg_framedTriple (w := L.w) (a₁ := L.hdrBase + 3)
    (a₂ := L.hdrBase + 4) (s := s) (by omega) (by omega)
  unfold pageStartSideProg pageStartSideCheckProg pageStartDemoteCheckProg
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
  rw [ite_eq_left hcond]
  unfold PagePairState.startSideJob
  rw [hps]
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
        refine Memory.FramedTriple.pure ?_
        exact ⟨by cases side <;> rfl, rfl⟩
      · have hp' : ¬(st.pageOf side (st.fullPages side - 1) = st.totalPages - 1) := hsum ▸ hp
        rw [ite_eq_right (hp : ¬((extractPagePair L s.mem).pageOf _ _ = _)), ite_eq_right hp']
        refine Memory.FramedTriple.pure ?_
        exact ⟨by cases side <;> rfl, rfl⟩
    · rw [ite_eq_right hdm, ite_eq_right hdm]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem pageWriteJobProg_framed_of_startSide {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {sb : ℕ} {j : PageJob}
    (hj : (extractPagePair L s.mem).startSideJob (decide (sb ≠ 0)) = some j) :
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
    unfold PagePairState.startSideJob at hj
    split_ifs at hj <;> cases hj <;> cases decide (sb ≠ 0) <;>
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
  unfold pageMaybeStartJobProg PagePairState.maybeStartJob
  refine (Memory.FramedTriple.read_bind (by omega)
    (?_ : Memory.FramedTriple L.w s _ 13 L.hdrSet _)).mono (by decide) fun _ _ h => h
  by_cases hidle : u.st.job = .idle
  · rw [hidle, ite_eq_left (job_idle_iff_hdr9.mp hidle)]
    refine (hs0.call_eq (Set.empty_subset _)
      (?_ : Memory.FramedTriple L.w s _ 8 L.hdrSet _)).mono (by decide) fun _ _ h => h
    cases hst0 : u.st.startSideJob false with
    | some j =>
      rw [show (extractPagePair L s.mem).startSideJob false = some j from hst0]
      dsimp only
      rw [ite_eq_left rfl]
      exact (pageWriteJobProg_framed_of_startSide (sb := 0) hwf hvL hfr hst0).mono
        (by decide : 3 ≤ 8) fun _ _ h => h
    | none =>
      rw [show (extractPagePair L s.mem).startSideJob false = none from hst0]
      dsimp only
      rw [ite_eq_right (by decide)]
      refine (hs1.call_eq (Set.empty_subset _)
        (?_ : Memory.FramedTriple L.w s _ 3 L.hdrSet _)).mono (by decide) fun _ _ h => h
      cases hst1 : u.st.startSideJob true with
      | none =>
        rw [show (extractPagePair L s.mem).startSideJob true = none from hst1]
        dsimp only
        rw [ite_eq_right (by decide)]
        exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩
      | some j =>
        rw [show (extractPagePair L s.mem).startSideJob true = some j from hst1]
        dsimp only
        rw [ite_eq_left rfl]
        exact pageWriteJobProg_framed_of_startSide (sb := 1) hwf hvL hfr hst1
  · rw [ite_eq_right (fun h => hidle (job_idle_iff_hdr9.mpr h))]
    cases hjob : u.st.job with
    | idle => exact absurd hjob hidle
    | promote _ _ | demoteSwap _ _ | demoteBuild _ _ =>
      exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
