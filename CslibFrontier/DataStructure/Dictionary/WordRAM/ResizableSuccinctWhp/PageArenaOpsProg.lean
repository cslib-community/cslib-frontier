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
# Page-Arena Directory Physical Page Swap (`PageArenaOpsProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and the Word-RAM directory physical page swap program and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` physical page permutation (`#3167`, `#5356`) consumes
  `pageSwapPhysPagesDirProg` together with its `Memory.FramedTriple`, `RealizesBounded .exact`,
  and `Memory.RWConfined` certificates; follow-up work adds tail-slot swaps and side-job
  scheduling in this module.

Built atop `PageArenaBaseProg`, `pageSwapPhysPagesDirProg` transposes two physical pages
`(p₁, p₂)` in the packed `offDir` directory (`pageOf`, `ownerSide`, `ownerVp`), refining
`PagePairState.swapPhysPages` (`RealizesBounded .exact` with `¬ReadsWidth`, `Memory.RWConfined`,
and `Memory.FramedTriple` within `PageArenaLayout.dirSet` in `≤ 32` memory operations).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageSwapPhysPagesDirProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.rwConfined_pageSwapPhysPagesDirProg`,
  `realizesBounded_pageSwapPhysPagesDir`, `pageSwapPhysPagesDirProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Directory Packed-Write Bridge Lemmas -/

private theorem extractPageUnperm_of_dir {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov } } := by
  unfold extractPageUnperm
  unfold extractPagePair at hdir ⊢
  dsimp only at hdir ⊢
  rw [PageUnpermState.mk.injEq]
  refine ⟨?_, hh 0 (by decide), hh 1 (by decide), hh 12 (by decide)⟩
  rw [PagePairState.mk.injEq]
  refine ⟨hh 2 (by decide), ?_, ?_, ?_, hdir.1, hdir.2.1, hdir.2.2, ?_, ?_, ?_,
    by rw [hh 9 (by decide), hh 10 (by decide), hh 11 (by decide)]⟩
  · ext s
    cases s <;> exact hh _ (by decide)
  · ext s
    cases s <;> exact hh _ (by decide)
  · ext s
    cases s <;> exact hh _ (by decide)
  · ext s k
    split_ifs with hk
    · cases s <;> exact htail _ (by
        dsimp only [Bool.rec]
        omega)
    · rfl
  · ext res
    split_ifs with hr
    · rw [htail _ (by omega)]
    · rfl
  · ext res
    split_ifs with hr
    · exact congrArg (· / 2) (htail _ (by omega))
    · rfl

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
  exact extractPageUnperm_of_dir
    (fun k hk => writePacked_outside hw mem hidx val fun hmem =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hmem ⟨Nat.le_add_right _ _, by omega⟩)
    (extractPagePair_writePageOf hvL mem side hvp hval)
    fun _ ht => readPacked_writePacked_disjoint hw ht hidx (Or.inr (by
      have := hvL.hdirTail
      omega))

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
  exact extractPageUnperm_of_dir
    (fun k hk => by
      rw [writePacked_outside hw _ hi3 vp fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
        writePacked_outside hw _ hi2 sb fun hm =>
          Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩])
    (extractPagePair_writeOwner hvL mem hP hsb hvp)
    fun _ ht =>
      (readPacked_writePacked_disjoint hw ht hi3 (Or.inr (by
        have := hvL.hdirTail
        omega))).trans
        (readPacked_writePacked_disjoint hw ht hi2 (Or.inr (by
          have := hvL.hdirTail
          omega)))

private theorem extractPagePair_of_unperm {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    {s₂ : PagePairState}
    (h : extractPageUnperm L m₁ = { extractPageUnperm L m₂ with st := s₂ }) :
    extractPagePair L m₁ = s₂ :=
  congrArg PageUnpermState.st h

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

/-- Four-step packed-memory state chain shared between swap framing and extraction proofs. -/
private structure SwapMemChain where
  m₁ : ℕ → ℕ
  m₂ : ℕ → ℕ
  m₃ : ℕ → ℕ
  m₄ : ℕ → ℕ

private noncomputable abbrev swapPhysMemChain (L : PageArenaLayout) (mem : ℕ → ℕ)
    (p₁ p₂ : ℕ) : SwapMemChain :=
  let st := extractPagePair L mem
  let sb₁ := if st.ownerSide p₁ then 1 else 0
  let sb₂ := if st.ownerSide p₂ then 1 else 0
  let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
    (4 * st.ownerVp p₁ + if sb₁ = 0 then 0 else 1) p₂
  let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁
    (4 * st.ownerVp p₂ + if sb₂ = 0 then 0 else 1) p₁
  let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂ (4 * p₁ + 2) sb₂) (4 * p₁ + 3)
    (st.ownerVp p₂)
  let m₄ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₃ (4 * p₂ + 2) sb₁) (4 * p₂ + 3)
    (st.ownerVp p₁)
  ⟨m₁, m₂, m₃, m₄⟩

private theorem swapPhysPages_extract_eq {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L mem).ownerVp p₂ < L.maxPages) :
    extractPageUnperm L (swapPhysMemChain L mem p₁ p₂).m₄ =
      { extractPageUnperm L mem with st := (extractPagePair L mem).swapPhysPages p₁ p₂ } := by
  dsimp only [swapPhysMemChain]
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
  · ext s' k'
    simp only [Function.update]
    split_ifs <;> simp_all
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
  let mc := swapPhysMemChain L s.mem p₁ p₂
  have hwf₁ : Memory.WellFormed L.w ⟨mc.m₁, s.frontier⟩ := hwf_wp hwf
  have hwf₂ : Memory.WellFormed L.w ⟨mc.m₂, s.frontier⟩ := hwf_wp hwf₁
  have hwf₃ : Memory.WellFormed L.w ⟨mc.m₃, s.frontier⟩ := hwf_wp (hwf_wp hwf₂)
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
  dsimp only [mc, swapPhysMemChain] at hwp₂ hwo₁ hwo₂
  unfold pageSwapPhysPagesDirProg
  dsimp only
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  framed_triple
  exact ⟨rfl, hwf_wp (hwf_wp hwf₃), rfl, swapPhysPages_extract_eq hvL s.mem hp₁ hp₂ hv₁ hv₂⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
