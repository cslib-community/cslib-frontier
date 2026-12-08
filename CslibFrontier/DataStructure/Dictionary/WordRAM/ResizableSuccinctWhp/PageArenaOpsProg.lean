/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaInitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Structure

/-!
# Page-Arena Directory/Tail Swaps and Side-Job Launcher (`PageArenaOpsProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and all Word-RAM swap and side-job launcher programs and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` physical page/tail permutation and job scheduling (`#3167`, `#5356`) consume
  `pageSwapPhysPagesDirProg`, `pageSwapTailSlotsProg`, and `pageMaybeStartJobProg` together with
  their `Memory.FramedTriple` / `RealizesBounded .exact` / `Memory.RWConfined` certificates.

Built atop `PageArenaBaseProg`, all three `Memory.Prog` operations satisfy
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`:

1. **Directory page swap (`pageSwapPhysPagesDirProg`)**: transposes two physical pages `(p₁, p₂)`
   in the packed `offDir` directory (`pageOf`, `ownerSide`, `ownerVp`), refining
   `PagePairState.swapPhysPages` (`≤ 32` memory operations).
2. **Tail-slot swap (`pageSwapTailSlotsProg`)**: transposes two tail slots `(p₁, p₂)` across
   `offTail` (`tailRes`, `tailOwnerSide`, `tailOwnerRing`) and `itemBase` (`pageSwapPhysProg`),
   refining `PagePairState.swapTailSlots` (`≤ 44` memory operations).
3. **Side-job launcher (`pageMaybeStartJobProg`)**: inspects the header job word and hysteresis
   thresholds to launch `.promote`, `.demoteBuild`, or `.demoteSwap`, refining
   `PagePairState.maybeStartJob` (`≤ 14` memory operations).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageSwapPhysPagesDirProg`,
  `pageSwapTailSlotsProg`, `pageMaybeStartJobProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.rwConfined_pageSwapPhysPagesDirProg`,
  `realizesBounded_pageSwapPhysPagesDir`, `pageSwapPhysPagesDirProg_framedTriple`.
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

/-! ## Section 1: Packed Write & Header Job Writer Helpers -/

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

private theorem extractPageUnperm_of_parts {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : (extractPagePair L m₁).tailRes = tr ∧
      (extractPagePair L m₁).tailOwnerSide = tos ∧
      (extractPagePair L m₁).tailOwnerRing = tor) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  unfold extractPageUnperm
  unfold extractPagePair at hdir htail ⊢
  dsimp only at hdir htail ⊢
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, hh 0 (by decide), hh 1 (by decide), hh 12 (by decide)⟩
  rw [PagePairState.mk.injEq]
  refine ⟨hh 2 (by decide), ?_, ?_, ?_, hdir.1, hdir.2.1, hdir.2.2,
    htail.1, htail.2.1, htail.2.2, by rw [hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)]⟩
  all_goals
    ext s
    cases s <;> exact hh _ (by decide)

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
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hidx : 4 * vp + Bool.rec 0 1 side < 4 * L.maxPages := by
    cases side <;> dsimp only <;> omega
  exact extractPageUnperm_of_parts
    (fun k hk => writePacked_outside hw mem hidx val fun hmem =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hmem ⟨Nat.le_add_right _ _, by omega⟩)
    (extractPagePair_writePageOf hvL mem side hvp hval)
    (extractPagePair_tail_eq_of fun _ ht =>
      readPacked_writePacked_ico_disjoint hw ht hidx (dir_tail_disjoint hvL).symm)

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
  have hi2 : 4 * P + 2 < 4 * L.maxPages := by omega
  have hi3 : 4 * P + 3 < 4 * L.maxPages := by omega
  exact extractPageUnperm_of_parts
    (fun k hk => by
      rw [writePacked_outside hw _ hi3 vp fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
        writePacked_outside hw _ hi2 sb fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩])
    (extractPagePair_writeOwner hvL mem hP hsb hvp)
    (extractPagePair_tail_eq_of fun _ ht =>
      (readPacked_writePacked_ico_disjoint hw ht hi3 (dir_tail_disjoint hvL).symm).trans
        (readPacked_writePacked_ico_disjoint hw ht hi2 (dir_tail_disjoint hvL).symm))

private theorem extractPageUnperm_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hidx : 4 * L.pgB * Bool.rec 0 1 side + k < 16 * L.pgB := by
    cases side <;> dsimp only <;> omega
  exact extractPageUnperm_of_parts
    (fun j hj => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (extractPagePair_dir_eq_of fun _ hd =>
      readPacked_writePacked_ico_disjoint hw hd hidx (dir_tail_disjoint hvL))
    (extractPagePair_writeTailRes hvL mem side hk hval)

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
            (2 * k + if side then 1 else 0)) (8 * L.pgB + r') =
        if r' = res then 2 * k + if side then 1 else 0
        else readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + r') := by
    by_cases heq : r' = res
    · subst heq
      rw [ite_eq_left rfl]
      exact readPacked_writePacked_self _ _ _ mem _ henc
    · rw [ite_eq_right heq]
      exact readPacked_writePacked_of_ne hw mem (by omega) _
  refine extractPageUnperm_of_parts
    (fun j hj => writePacked_outside hw mem hidx _ fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩)
    (extractPagePair_dir_eq_of fun _ hd =>
      readPacked_writePacked_ico_disjoint hw hd hidx (dir_tail_disjoint hvL))
    ⟨?_, ?_, ?_⟩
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
      have hmod : decide ((2 * k + if side then 1 else 0) % 2 = 1) = side := by
        cases side
        · rw [ite_eq_right Bool.false_ne_true, decide_eq_false (by omega)]
        · rw [ite_eq_left rfl, decide_eq_true (by omega)]
      simp only [hres, ↓reduceIte, Function.update_self, hread_r', hmod]
    · simp only [Function.update_of_ne heq, hread_r', heq, ↓reduceIte]
  · ext r'
    dsimp only [extractPagePair]
    by_cases heq : r' = res
    · subst heq
      have hdiv : (2 * k + if side then 1 else 0) / 2 = k := by
        cases side
        · rw [ite_eq_right Bool.false_ne_true]
          omega
        · rw [ite_eq_left rfl]
          omega
      simp only [hres, ↓reduceIte, Function.update_self, hread_r', hdiv]
    · simp only [Function.update_of_ne heq, hread_r', heq, ↓reduceIte]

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
  have hout_eq : ∀ {A : Set ℕ}, Disjoint L.hdrSet A → ∀ a ∈ A, m' a = mem a :=
    fun hA a ha => by
      have hno := ha_ne a (Set.disjoint_right.mp hA ha)
      dsimp only [m']
      rw [Function.update_of_ne (hno 11 (by decide)), Function.update_of_ne (hno 10 (by decide)),
        Function.update_of_ne (hno 9 (by decide))]
  change extractPageUnperm L m' = _
  rw [extractPageUnperm_of_dir_tail_eq hvL (hout_eq hvL.hdisjHdrDir) (hout_eq hvL.hdisjHdrTail)
    (hne 2 (by decide) (by decide) (by decide) (by decide))]
  unfold extractPageUnperm extractPagePair
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, hne 0 (by decide) (by decide) (by decide) (by decide),
    hne 1 (by decide) (by decide) (by decide) (by decide),
    hne 12 (by decide) (by decide) (by decide) (by decide)⟩
  rw [PagePairState.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, by
    dsimp only [m']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega), Function.update_self, Function.update_self]⟩
  all_goals
    ext s
    cases s <;> exact hne _ (by decide) (by decide) (by decide) (by decide)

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

/-! ## Section 2: Directory Physical Page Swap (`pageSwapPhysPagesDirProg`) -/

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

/-- Confine reads and writes of `pageSwapPhysPagesDirProg` to `L.dirSet`. -/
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

/-- Exact width-oblivious Word-RAM realization of `pageSwapPhysPagesDirProg`. -/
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

private theorem extractPagePair_of_unperm {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    {s₂ : PagePairState}
    (h : extractPageUnperm L m₁ = { extractPageUnperm L m₂ with st := s₂ }) :
    extractPagePair L m₁ = s₂ :=
  congrArg PageUnpermState.st h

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
  have ⟨_, _, _, h32⟩ := hvL.tailBounds
  have h1p : (1 : ℕ) < 2 ^ L.ptrB := by
    have := hvL.hpgTail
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
  simp only [hsb_fix]
  rw [extractPageUnperm_writeOwner hvL _ hp₂ (hsb_lt _) (hvp_lt _ hv₁),
    extractPagePair_of_unperm
      (extractPageUnperm_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt _ hv₂)),
    extractPageUnperm_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt _ hv₂),
    extractPagePair_of_unperm
      (extractPageUnperm_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁)),
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt p₁ hp₁),
    extractPagePair_of_unperm
      (extractPageUnperm_writePageOf hvL _ (st.ownerSide p₁) hv₁ (hvp_lt p₂ hp₂)),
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

/-- Framed refinement of `PagePairState.swapPhysPages` on `L.dirSet` (bounded by `≤ 32`
memory operations). -/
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
  let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem
    (4 * st.ownerVp p₁ + if (if st.ownerSide p₁ then 1 else 0) = 0 then 0 else 1) p₂
  let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁
    (4 * st.ownerVp p₂ + if (if st.ownerSide p₂ then 1 else 0) = 0 then 0 else 1) p₁
  let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂ (4 * p₁ + 2)
      (if st.ownerSide p₂ then 1 else 0)) (4 * p₁ + 3) (st.ownerVp p₂)
  have hwf₁ : Memory.WellFormed L.w ⟨m₁, s.frontier⟩ := hwf_wp hwf
  have hwf₂ : Memory.WellFormed L.w ⟨m₂, s.frontier⟩ := hwf_wp hwf₁
  have hwf₃ : Memory.WellFormed L.w ⟨m₃, s.frontier⟩ := hwf_wp (hwf_wp hwf₂)
  have hro₁ := pageReadOwnerProg_framedTriple hvL hfr hp₁
  have hro₂ := pageReadOwnerProg_framedTriple hvL hfr hp₂
  have hwp₁ := pageWritePageOfProg_framedTriple hwf hvL hfr
    (sb := if st.ownerSide p₁ then 1 else 0) (val := p₂) hv₁ Set.Subset.rfl
  have hwp₂ := pageWritePageOfProg_framedTriple hwf₁ hvL hfr
    (sb := if st.ownerSide p₂ then 1 else 0) (val := p₁) hv₂ Set.Subset.rfl
  have hwo₁ := pageWriteOwnerProg_framedTriple (P := p₁)
    (sb := if st.ownerSide p₂ then 1 else 0) (vp := st.ownerVp p₂)
    hwf₂ hvL hfr hp₁ Set.Subset.rfl
  have hwo₂ := pageWriteOwnerProg_framedTriple (P := p₂)
    (sb := if st.ownerSide p₁ then 1 else 0) (vp := st.ownerVp p₁)
    hwf₃ hvL hfr hp₂ Set.Subset.rfl
  unfold pageSwapPhysPagesDirProg
  dsimp only
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  framed_triple
  exact ⟨rfl, hwf_wp (hwf_wp hwf₃), rfl, swapPhysPages_extract_eq hvL s.mem hp₁ hp₂ hv₁ hv₂⟩

/-! ## Section 3: `pageSwapTailSlotsProg` and `pageMaybeStartJobProg` -/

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

/-- Confine reads and writes of `pageSwapTailSlotsProg` to `L.tailSet ∪ L.itemSet`. -/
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

/-- Exact width-oblivious Word-RAM realization of `pageSwapTailSlotsProg`. -/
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
    have hpg_pos : 0 < 8 * L.pgB := Nat.mul_pos (by decide) hv.pgB_pos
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

private noncomputable abbrev swapTailSlotsMem4 (L : PageArenaLayout) (mem : ℕ → ℕ)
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

private theorem swapTailSlots_extract_eq {L : PageArenaLayout} {s t : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) (hp1 : p₁ < L.nCap) (hp2 : p₂ < L.nCap)
    (hm1 : p₁ % (8 * L.pgB) < 8 * L.pgB) (hm2 : p₂ % (8 * L.pgB) < 8 * L.pgB)
    (hto1 : (extractPagePair L s.mem).tailOwnerRing (p₁ % (8 * L.pgB)) < 4 * L.pgB)
    (hto2 : (extractPagePair L s.mem).tailOwnerRing (p₂ % (8 * L.pgB)) < 4 * L.pgB)
    {r_swap : Unit} (hr_swap : r_swap = ()) (hwft : Memory.WellFormed L.w t)
    (ht : t = (Memory.spec 0).clientState ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩
      (pageSwapPhysProg (L, (p₁, p₂)))) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    r_swap = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  set st := extractPagePair L s.mem
  set r₁ := p₁ % (8 * L.pgB)
  set r₂ := p₂ % (8 * L.pgB)
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hpgTail
  have := hvL.hpgB
  have hsb_bool : ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 := by rintro (_ | _) <;> rfl
  let s4 : Memory.State := ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩
  have hrw := rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂) (s := s4)
    hw Set.Subset.rfl Set.Subset.rfl
  have hex : extractPageUnperm L s4.mem =
      { extractPageUnperm L s.mem with st := (st.swapTailSlots p₁ p₂).1 } := by
    dsimp only [s4, swapTailSlotsMem4]
    rw [extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide r₁) hm2 (hto1.trans (by omega)),
      extractPagePair_of_unperm (extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide r₂)
        hm1 (hto2.trans (by omega))),
      extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide r₂) hm1 (hto2.trans (by omega))]
    simp only [← hsb_bool]
    rw [extractPagePair_of_unperm (extractPageUnperm_writeTailRes hvL _
        (st.tailOwnerSide r₂) hto2 (hm1.trans_le (by omega))),
      extractPageUnperm_writeTailRes hvL _ (st.tailOwnerSide r₂) hto2 (hm1.trans_le (by omega)),
      extractPagePair_of_unperm (extractPageUnperm_writeTailRes hvL s.mem
        (st.tailOwnerSide r₁) hto1 (hm2.trans_le (by omega))),
      extractPageUnperm_writeTailRes hvL s.mem (st.tailOwnerSide r₁) hto1 (hm2.trans_le (by omega)),
      congrArg Prod.fst (PagePairState.swapTailSlots_of_ne st hne)]
    dsimp only [st]
    rw [hps]
  have har : ∀ {d}, d < L.nCap → arenaPairAt L s4.mem d = arenaPairAt L s.mem d := fun {d} hd =>
    arenaPairAt_congr hw (fun a ha => by
      have hout : a ∉ L.tailSet := fun ht' =>
        Set.disjoint_left.mp hvL.disjoint_item_meta ha (Or.inr ht')
      have hlim : ∀ (s : Bool) k, k < 4 * L.pgB →
          4 * L.pgB * (if s then 1 else 0) + k < 16 * L.pgB := fun s k hk => by
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      dsimp only [s4, swapTailSlotsMem4]
      rw [writePacked_outside hw _ (by omega : 8 * L.pgB + r₂ < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (by omega : 8 * L.pgB + r₁ < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (hlim (st.tailOwnerSide r₂) _ hto2) _ hout,
        writePacked_outside hw _ (hlim (st.tailOwnerSide r₁) _ hto1) _ hout]) hd
  refine ⟨hr_swap, hwft, ht ▸ hrw.frontier_eq, ?_, fun d hd => ?_⟩
  · rw [ht, extractPageUnperm_of_modifies_disjoint (s := s4) hw hfr
      hvL.disjoint_item_meta hrw.modifies, hex]
    rfl
  · rw [ht, arenaPairAt_pageSwapPhysProg hw _ hp1 hp2,
      congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ hne), applySwaps_cons, applySwaps_nil]
    unfold PhysSwap.apply
    simp only [ite_eq_right hne, Function.update_apply]
    split_ifs <;> first | exact har hp2 | exact har hp1 | exact har hd

/-- Framed refinement of `PagePairState.swapTailSlots` on `L.tailSet ∪ L.itemSet` (bounded by
`≤ 44` memory operations). -/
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
  · dsimp only
    set st := extractPagePair L s.mem
    set r₁ := p₁ % (8 * L.pgB)
    set r₂ := p₂ % (8 * L.pgB)
    have hm1 : r₁ < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hm2 : r₂ < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hp1 : p₁ < L.nCap := hp₁_hi.trans_le hti
    have hp2 : p₂ < L.nCap := hp₂_hi.trans_le hti
    have hto1 := (hps ▸ hv.tail_owner p₁ (hps ▸ hp₁_lo) hp₁_hi).1
    have hto2 := (hps ▸ hv.tail_owner p₂ (hps ▸ hp₂_lo) hp₂_hi).1
    have hwb := hvL.hwEq ▸ hvL.hptrB
    let m1 := writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
      (4 * L.pgB * (if st.tailOwnerSide r₁ then 1 else 0) + st.tailOwnerRing r₁) r₂
    let m2 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m1
      (4 * L.pgB * (if st.tailOwnerSide r₂ then 1 else 0) + st.tailOwnerRing r₂) r₁
    let m3 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m2 (8 * L.pgB + r₁)
      (2 * st.tailOwnerRing r₂ + if st.tailOwnerSide r₂ then 1 else 0)
    have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ := wellFormed_writePacked hwb hwf
    have hwf2 : Memory.WellFormed L.w ⟨m2, s.frontier⟩ := wellFormed_writePacked hwb hwf1
    have hwf3 : Memory.WellFormed L.w ⟨m3, s.frontier⟩ := wellFormed_writePacked hwb hwf2
    have hro1 := pageReadTailOwnerProg_framedTriple hvL hfr hm1
    have hro2 := pageReadTailOwnerProg_framedTriple hvL hfr hm2
    have hwtr1 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
      (val := r₂) hwf hvL hfr hto1 (Set.subset_union_left (t := L.itemSet))
    have hwtr2 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
      (val := r₁) hwf1 hvL hfr hto2 (Set.subset_union_left (t := L.itemSet))
    have hwto1 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
      (k := st.tailOwnerRing r₂) hwf2 hvL hfr hm1 (Set.subset_union_left (t := L.itemSet))
    have hwto2 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
      (k := st.tailOwnerRing r₁) hwf3 hvL hfr hm2 (Set.subset_union_left (t := L.itemSet))
    obtain ⟨r_swap, _, _, ht_eq, hsw, _, hr_swap, hwft, _⟩ :=
      (pageSwapPhysProg_framedTriple (s := ⟨swapTailSlotsMem4 L s.mem p₁ p₂, s.frontier⟩)
        (S := L.tailSet ∪ L.itemSet) (wellFormed_writePacked hwb hwf3) hvL hfr
        hp1 hp2 Set.subset_union_right).exists_eq
    have hsb_fix : ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = if b then 1 else 0 :=
      by rintro (_ | _) <;> rfl
    rw [hsb_fix (st.tailOwnerSide r₁)] at hwtr1 hwto2
    rw [hsb_fix (st.tailOwnerSide r₂)] at hwtr2 hwto1
    dsimp only [swapTailSlotsMem4] at hsw ht_eq
    unfold pageSwapTailSlotsProg
    dsimp only
    rw [pure_bind, pure_bind, ite_eq_right heq, ite_eq_left ⟨hp1, hp2⟩]
    framed_triple
    exact swapTailSlots_extract_eq hvL hfr hps heq hp1 hp2
      hm1 hm2 hto1 hto2 hr_swap hwft ht_eq.symm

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
    have ⟨hw, hpg_w, _, hpg32⟩ := hv.tailBounds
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
    have ⟨hw, hpg_w, _, hpg32⟩ := hv.tailBounds
    have ⟨_, hmp_w, _, _⟩ := hv.dirBounds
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
    have ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have ⟨_, hmp_w, _, _⟩ := hv.dirBounds
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try rw [clientState_pageReadScalarPairProg] at *
    first | exact hv | exact hfr | assumption | omega)

/-- Realize `PagePairState.maybeStartJob` in `Memory.Prog` (`¬ReadsWidth`, bounded by `≤ 14`
memory operations).

The launcher guards on strict per-side page bounds (`fullPages false < L.maxPages` and
`fullPages true < L.maxPages`, with `fullPages false + fullPages true ≤ L.maxPages`); callers with
`totalItems ≤ L.nCap` satisfy `totalPages + 2 ≤ L.maxPages` via `totalPages_add_two_le`
and hence the stronger `totalPages < L.maxPages` premise of `pageMaybeStartJobProg_framedTriple`. -/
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

/-- Confine reads of `pageMaybeStartJobProg` to `L.metaSet` and writes to `L.hdrSet`. -/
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

/-- Exact width-oblivious Word-RAM realization of `pageMaybeStartJobProg`. -/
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

private theorem pagePairSideJob_spec {L : PageArenaLayout} (hvL : L.Valid L.w)
    {st : PagePairState} {side : Bool} {j : PageJob}
    (hj : pagePairSideJob st side = some j) :
    encodePageJobKind j ≠ 0 ∧
    Fits L.w (encodePageJobKind j) ∧
    Fits L.w (encodePageJobSide j) ∧
    Fits L.w (encodePageJobCur j) := by
  have ⟨_, _, _, h32⟩ := hvL.tailBounds
  have := hvL.hpgTail
  have := hvL.pow_ptrB_le
  unfold pagePairSideJob at hj
  split_ifs at hj <;> cases hj <;> cases side <;>
    refine ⟨by decide, ?_, ?_, Nat.two_pow_pos _⟩
  all_goals first
    | (dsimp only [Fits, encodePageJobKind]
       omega)
    | (dsimp only [Fits, encodePageJobSide]
       split_ifs <;> omega)

private theorem pageWriteJobProg_framed_of_startSide {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {side : Bool} {j : PageJob}
    (hj : pagePairSideJob (extractPagePair L s.mem) side = some j) {k : ℕ} (hk : 3 ≤ k)
    (elseBranch : Memory.Prog Unit) :
    let u := extractPageUnperm L s.mem
    let jw := encodePageJobWord (some j)
    Memory.FramedTriple L.w s
      (if jw.kind ≠ 0 then pageWriteJobProg L.hdrBase jw.kind jw.side jw.cur else elseBranch)
      k L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  obtain ⟨hne, hjk, hjs, hjc⟩ := pagePairSideJob_spec hvL hj
  dsimp only [encodePageJobWord]
  rw [ite_eq_left hne]
  refine ((pageWriteJobProg_framedTriple hvL hfr hjk hjs hjc
    Set.Subset.rfl).wellFormed hwf).mono hk fun _ t ⟨⟨hr, hft, hut⟩, hwft⟩ => ?_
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
`totalPages + 2 ≤ L.maxPages` by `totalPages_add_two_le`). -/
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
      rw [show pagePairSideJob (extractPagePair L s.mem) false = some j from hst0]
      exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst0 (k := 8) (by decide) _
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
        rw [show pagePairSideJob (extractPagePair L s.mem) true = some j from hst1]
        exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst1 le_rfl _
  · rw [PagePairState.maybeStartJob_of_ne_idle hidle,
      ite_eq_right (fun h => hidle (job_idle_iff_hdr9.mpr h))]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
