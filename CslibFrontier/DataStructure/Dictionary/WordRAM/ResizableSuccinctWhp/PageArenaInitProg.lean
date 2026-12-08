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

/-!
# Phase-1 Batched Page-Arena Directory and Tail Initializers (`PageArenaInitProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and all Word-RAM directory and tail initializer programs and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` table allocation and Phase-1 arena initialization (`#3167`, `#5356`)
  consume `pageInitDirBatchProg`, `pageInitTailQbMod`, and `pageInitTailBatchProg` (iterated
  across batches via their prefix- and tail-preserving `Memory.FramedTriple` contracts).

Built atop `PageArenaBaseProg`, both batched `Memory.Prog` initializers carry
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`
memory-operation bounds (`≤ 16 * fuel` memory operations for directory batches and `≤ 12 * fuel`
memory operations for tail batches, yielding native instruction bounds with a
realization-dependent multiplier):

1. **Batched directory initializer (`pageInitDirBatchProg`)**: initializes `pageOf` and reverse
   owner slots across `[cur, min L.maxPages (cur + fuel))`.
2. **Batched tail initializer (`pageInitTailQbMod`, `pageInitTailBatchProg`)**: computes the
   initial ring-buffer residue `q₀ * B mod (8 * B)` aligning the tail metadata table to `n₀`, and
   initializes `tailRes` across `[cur, min (4 * L.pgB) (cur + fuel))` and `tailOwnerSide` /
   `tailOwnerRing` across `[cur, min (8 * L.pgB) (cur + fuel))`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageInitDirBatchProg`,
  `pageInitTailQbMod`, `pageInitTailBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitDirBatch`,
  `rwConfined_pageInitDirBatchProg`, `pageInitDirBatchProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitTailBatch`,
  `rwConfined_pageInitTailBatchProg`, `pageInitTailBatchProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Pure `extractPageUnperm` Update Lemmas for Initializer Writes -/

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
  have hread (c : ℕ) (hc : c = 2 ∨ c = 3) (P : ℕ) :
      readPacked (L.metaBase + L.offDir) L.ptrB L.w
          (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * vp + Bool.rec 0 1 side) val)
          (4 * P + c) =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + c) :=
    readPacked_writePacked_of_ne hw mem
      (by rcases hc with rfl | rfl <;> cases side <;> dsimp only <;> omega) val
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
      by_cases heq : s' = side ∧ vp' = vp
      · obtain ⟨rfl, rfl⟩ := heq
        simp only [and_self, ↓reduceIte]
        exact readPacked_writePacked_self _ _ _ mem _ hval
      · simp only [heq, ↓reduceIte]
        have hne : 4 * vp' + Bool.rec 0 1 s' ≠ 4 * vp + Bool.rec 0 1 side := fun h =>
          heq (by cases s' <;> cases side <;> dsimp only [Bool.rec] at h <;>
            first | exact ⟨rfl, by omega⟩ | exact absurd h (by omega))
        exact readPacked_writePacked_of_ne hw mem hne val
    · simp only [hlt, ↓reduceIte]
      rw [ite_eq_right fun ⟨_, h⟩ => hlt (h ▸ hvp)]
  · ext P
    dsimp only [extractPagePair]
    simp only [hread 2 (Or.inl rfl)]
  · ext P
    dsimp only [extractPagePair]
    simp only [hread 3 (Or.inr rfl)]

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
  dsimp only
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
    dsimp only [extractPagePair]
    rw [readPacked_writePacked_of_ne hw _ (by cases s' <;> dsimp only <;> omega) vp,
      readPacked_writePacked_of_ne hw mem (by cases s' <;> dsimp only <;> omega) sb]
  · ext P'
    dsimp only [extractPagePair]
    by_cases heq : P' = P
    · subst heq
      simp only [hP, ↓reduceIte, Function.update_self]
      rw [readPacked_writePacked_of_ne hw _ (by omega) vp,
        readPacked_writePacked_self _ _ _ mem _ hsb]
    · simp only [Function.update_of_ne heq]
      rw [readPacked_writePacked_of_ne hw _ (by omega) vp,
        readPacked_writePacked_of_ne hw mem (by omega) sb]
  · ext P'
    dsimp only [extractPagePair]
    by_cases heq : P' = P
    · subst heq
      simp only [hP, ↓reduceIte, Function.update_self,
        readPacked_writePacked_self _ _ _ _ _ hvp]
    · simp only [Function.update_of_ne heq]
      rw [readPacked_writePacked_of_ne hw _ (by omega) vp,
        readPacked_writePacked_of_ne hw mem (by omega) sb]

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
  have hread (res : ℕ) :
      readPacked (L.metaBase + L.offTail) L.ptrB L.w
          (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
            (4 * L.pgB * Bool.rec 0 1 side + k) val)
          (8 * L.pgB + res) =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) :=
    readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega) val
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
      by_cases heq : s' = side ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := heq
        simp only [and_self, ↓reduceIte]
        exact readPacked_writePacked_self _ _ _ mem _ hval
      · simp only [heq, ↓reduceIte]
        have hne : 4 * L.pgB * Bool.rec 0 1 s' + k' ≠ 4 * L.pgB * Bool.rec 0 1 side + k :=
          fun h => heq (by cases s' <;> cases side <;> dsimp only [Bool.rec] at h <;>
            first | exact ⟨rfl, by omega⟩ | exact absurd h (by omega))
        exact readPacked_writePacked_of_ne hw mem hne val
    · simp only [hlt, ↓reduceIte]
      rw [ite_eq_right fun ⟨_, h⟩ => hlt (h ▸ hk)]
  · ext res
    dsimp only [extractPagePair]
    simp only [hread]
  · ext res
    dsimp only [extractPagePair]
    simp only [hread]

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
    cases side <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  have hread_r' (r' : ℕ) :
      readPacked (L.metaBase + L.offTail) L.ptrB L.w
          (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res)
            (2 * k + if side then 1 else 0))
          (8 * L.pgB + r') =
        if r' = res then 2 * k + if side then 1 else 0
        else readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + r') := by
    by_cases heq : r' = res
    · subst heq
      rw [ite_eq_left rfl]
      exact readPacked_writePacked_self _ _ _ mem _ henc
    · rw [ite_eq_right heq]
      exact readPacked_writePacked_of_ne hw mem (by omega) _
  have hside_enc : decide ((2 * k + if side then 1 else 0) % 2 = 1) = side := by
    cases side
    · rw [ite_eq_right Bool.false_ne_true, decide_eq_false (by omega)]
    · rw [ite_eq_left rfl, decide_eq_true (by omega)]
  have hring_enc : (2 * k + if side then 1 else 0) / 2 = k := by
    cases side
    · rw [ite_eq_right Bool.false_ne_true]
      omega
    · rw [ite_eq_left rfl]
      omega
  refine extractPageUnperm_of_tail_write
    (fun j hj => writePacked_outside hw mem hidx _ fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (fun d hd => readPacked_writePacked_ico_disjoint hw hd hidx (dir_tail_disjoint hvL))
    ?_ ?_ ?_
  · ext s' k'
    dsimp only [extractPagePair]
    by_cases hk' : k' < 4 * L.pgB
    · simp only [hk', ↓reduceIte]
      exact readPacked_writePacked_of_ne hw mem (by cases s' <;> dsimp only <;> omega) _
    · simp only [hk', ↓reduceIte]
  · ext r'
    dsimp only [extractPagePair]
    by_cases heq : r' = res
    · subst heq
      simp only [hres, ↓reduceIte, Function.update_self, hread_r', hside_enc]
    · simp only [Function.update_of_ne heq, hread_r', heq, ↓reduceIte]
  · ext r'
    dsimp only [extractPagePair]
    by_cases heq : r' = res
    · subst heq
      simp only [hres, ↓reduceIte, Function.update_self, hread_r', hring_enc]
    · simp only [Function.update_of_ne heq, hread_r', heq, ↓reduceIte]

/-! ## Section 2: Batched Phase-1 Directory Initializer (`pageInitDirBatchProg`) -/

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
    obtain ⟨hw, hmp_w, _, _⟩ := hv.dirBounds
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
    have hcur_p : cur < 2 ^ L.ptrB :=
      hc.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans_lt hvL.hmaxPagesCap)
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

/-- Framing and initialization certificate for `pageInitDirBatchProg` (`≤ 16 * fuel` memory
operations within `L.dirSet`): initializes `[cur, min L.maxPages (cur + fuel))` and preserves
all directory slots outside that interval. -/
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

/-! ## Section 3: Batched Phase-1 Tail Initializer (`pageInitTailQbMod`, `pageInitTailBatchProg`) -/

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
    obtain ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have hpg_pos := hv.pgB_pos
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
  have hpg_pos := hvL.pgB_pos
  have hres_p : (qbMod + cur) % (8 * L.pgB) < 2 ^ L.ptrB :=
    (Nat.mod_lt (qbMod + cur) (by omega)).trans
      ((by omega : 8 * L.pgB < 16 * L.pgB).trans hvL.hpgTail)
  unfold pageInitTailResSubProg
  dsimp only
  conv =>
    enter [3]
    simp only [pure_bind]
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
    pageInitTailQbMod L n₀ < 8 * L.pgB :=
  Nat.mod_lt _ (Nat.mul_pos (by decide) hv.pgB_pos)

private theorem pageInitTailQbMod_fits {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w)
    (n₀ : ℕ) : Fits w (pageInitTailQbMod L n₀) := by
  have := pageInitTailQbMod_lt hv n₀
  have := hv.tailBounds.2.1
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
    obtain ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have hpg_pos := hv.pgB_pos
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
    obtain ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have hpg_pos := hv.pgB_pos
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
    | (have := hv.hpgTail
       have := hv.hwEq
       have := hfr.1
       have hfr_w := hmem.frontier_fits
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
  have hpg_pos := hvL.pgB_pos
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
    refine ⟨by omega, hwf₂, hfr₁,
      fun side k hk hne => by
        rw [hupd]
        exact htr1 side k hk hne,
      fun res hres hne => by
        rw [hupd]
        simp only [Function.update_of_ne hne]
        exact htr1o res hres,
      fun hc4 side => by
        rw [hupd]
        exact htr1c hc4 side,
      fun _ => by
        rw [hupd]
        exact ⟨Function.update_self .., Function.update_self ..⟩⟩
  · rw [ite_eq_right (c := n₀ ≤ L.nCap ∧ cur < 8 * L.pgB) (fun h => hc h.2)]
    have hr := hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨le_rfl, by omega⟩)))
    refine (Memory.FramedTriple.read_bind (k := fun _ => pure cur) (S := L.tailSet) hr
      (Memory.FramedTriple.pure (c := 0) (Q := fun r t => r = cur ∧ t = s) ⟨rfl, rfl⟩)).mono
      (by decide) fun _ _ ⟨h1, h2⟩ => ?_
    subst h1 h2
    exact ⟨by omega, hwf, rfl, fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
      fun h => absurd (h.trans (by omega)) hc, fun h => absurd h hc⟩

/-- Framing and initialization certificate for `pageInitTailBatchProg` (`≤ 12 * fuel` memory
operations within `L.tailSet`): aligns the tail table via `pageInitTailQbMod L n₀`, writes
`tailRes` on `[cur, min (4 * L.pgB) (cur + fuel))`, initializes `tailOwnerSide`/`tailOwnerRing`
on `[cur, min (8 * L.pgB) (cur + fuel))`, and preserves all entries outside those intervals. -/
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

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
