/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg

/-!
# Deamortized Background Rebalance Ticks (`PageArenaTickProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations, adapting the deamortized background promotion and
demotion ticks of `PagePairState` (`PagePairState.tick` and `iterSwaps PagePairState.tick fuel`)
to concrete Word-RAM programs over `PageArenaLayout`. It does not yet expose the full resizable
dictionary API (`append`, `popBack`, `query`).

Specifically, it defines `pageTickBoundedProg` (bounded by `≤ 80` memory operations) and
`pageRunTicksBatchProg` (bounded by `≤ 80 * fuel` memory operations) atop `PageArenaOpsProg`,
certified with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageTickBoundedProg`,
  `pageRunTicksBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageTick`,
  `rwConfined_pageTickBoundedProg`, `pageTickBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageRunTicksBatch`,
  `rwConfined_pageRunTicksBatchProg`, `pageRunTicksBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Background Promotion & Demotion Step Programs -/

private def pageWriteSideMetaProg (hb sb qv rv thv : ℕ) : Memory.Prog Unit :=
  let a₁ := hb + if sb = 0 then 3 else 4
  let a₂ := hb + if sb = 0 then 5 else 6
  let a₃ := hb + if sb = 0 then 7 else 8
  pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (qv, (rv, thv)))

private theorem extractPageUnperm_writeSideMeta {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) (qv rv thv : ℕ) :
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
  let sb := if side then 1 else 0
  let i₀ := if sb = 0 then 3 else 4
  let i₁ := if sb = 0 then 5 else 6
  let i₂ := if sb = 0 then 7 else 8
  let m' := Function.update (Function.update (Function.update mem
    (L.hdrBase + i₀) qv) (L.hdrBase + i₁) rv) (L.hdrBase + i₂) thv
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout : ∀ {A : Set ℕ}, Disjoint L.hdrSet A → ∀ a ∈ A, m' a = mem a := fun hA a ha => by
    have hno : ∀ k < 14, a ≠ L.hdrBase + k := fun k hk heq =>
      Set.disjoint_right.mp hA ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    have h2 := hno i₂ (by cases side <;> decide)
    have h1 := hno i₁ (by cases side <;> decide)
    have h0 := hno i₀ (by cases side <;> decide)
    dsimp only [m']
    update_simp
  have hne : ∀ k < 14, k < 3 ∨ 8 < k → m' (L.hdrBase + k) = mem (L.hdrBase + k) :=
    fun k _ hk => by
    have h2 : L.hdrBase + k ≠ L.hdrBase + i₂ := by
      cases side <;>
        (dsimp only [i₂, sb]
         split_ifs <;> omega)
    have h1 : L.hdrBase + k ≠ L.hdrBase + i₁ := by
      cases side <;>
        (dsimp only [i₁, sb]
         split_ifs <;> omega)
    have h0 : L.hdrBase + k ≠ L.hdrBase + i₀ := by
      cases side <;>
        (dsimp only [i₀, sb]
         split_ifs <;> omega)
    dsimp only [m']
    update_simp
  have hfp : (extractPagePair L m').fullPages =
      Function.update (extractPagePair L mem).fullPages side qv := by
    ext s
    cases side <;> cases s <;> simp [m', i₀, i₁, i₂, sb, extractPagePair, Function.update]
  have htc : (extractPagePair L m').tailCount =
      Function.update (extractPagePair L mem).tailCount side rv := by
    ext s
    cases side <;> cases s <;> simp [m', i₀, i₁, i₂, sb, extractPagePair, Function.update]
  have hth : (extractPagePair L m').tailHead =
      Function.update (extractPagePair L mem).tailHead side thv := by
    ext s
    cases side <;> cases s <;> simp [m', i₀, i₁, i₂, sb, extractPagePair, Function.update]
  exact extractPageUnperm_of_sideMeta hne
    (fun _ hd => readPacked_congr hw (hout hvL.hdisjHdrDir) hd)
    (fun _ ht => readPacked_congr hw (hout hvL.hdisjHdrTail) ht)
    hfp htc hth

private theorem side_if_eq {α : Type*} (side : Bool) (a b : α) :
    (if (if side then 1 else 0) = 0 then a else b) = if side then b else a := by
  cases side <;> rfl

private theorem hdr_pair_defs (L : PageArenaLayout) (mem : ℕ → ℕ) (side : Bool) :
    mem (L.hdrBase + 3) = (extractPagePair L mem).fullPages false ∧
    mem (L.hdrBase + 4) = (extractPagePair L mem).fullPages true ∧
    (if side then mem (L.hdrBase + 4) else mem (L.hdrBase + 3)) =
      (extractPagePair L mem).fullPages side ∧
    mem (L.hdrBase + 3) + mem (L.hdrBase + 4) = (extractPagePair L mem).totalPages ∧
    (if side then mem (L.hdrBase + 6) else mem (L.hdrBase + 5)) =
      (extractPagePair L mem).tailCount side ∧
    (if side then mem (L.hdrBase + 8) else mem (L.hdrBase + 7)) =
      (extractPagePair L mem).tailHead side :=
  ⟨rfl, rfl, by cases side <;> rfl, rfl, by cases side <;> rfl, by cases side <;> rfl⟩

private theorem hdrReadPairs {L : PageArenaLayout} {s : Memory.State}
    (hfr : L.inFrontier s.frontier) :
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 3), s.mem (L.hdrBase + 4)) ∧ t = s) ∧
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 5), s.mem (L.hdrBase + 6)) ∧ t = s) ∧
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 7), s.mem (L.hdrBase + 8)) ∧ t = s) := by
  have hhdr := hfr.1
  exact ⟨pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega),
    pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega),
    pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega)⟩

private theorem pageWriteSideMetaProg_framedTriple {L : PageArenaLayout} {qv rv thv : ℕ}
    {S : Set ℕ} {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hq : Fits L.w qv) (hr_fit : Fits L.w rv) (hth : Fits L.w thv)
    (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteSideMetaProg L.hdrBase (if side then 1 else 0) qv rv thv)
      3 S fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          { extractPageUnperm L s.mem with
            st := { extractPagePair L s.mem with
              fullPages := Function.update (extractPagePair L s.mem).fullPages side qv
              tailCount := Function.update (extractPagePair L s.mem).tailCount side rv
              tailHead := Function.update (extractPagePair L s.mem).tailHead side thv } } := by
  have hi₀ : (if (if side then 1 else 0) = 0 then 3 else 4) < 14 := by cases side <;> decide
  have hi₁ : (if (if side then 1 else 0) = 0 then 5 else 6) < 14 := by cases side <;> decide
  have hi₂ : (if (if side then 1 else 0) = 0 then 7 else 8) < 14 := by cases side <;> decide
  refine (pageWriteScalarTripleProg_framedTriple
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₀ _⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₁ _⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₂ _⟩))))
    hq hr_fit hth (hsub ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₀ _⟩)
    (hsub ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₁ _⟩)
    (hsub ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi₂ _⟩)).mono
    le_rfl fun _ _ ⟨hr, ht⟩ => by
      subst ht
      exact ⟨hr, rfl, extractPageUnperm_writeSideMeta hvL s.mem side qv rv thv⟩

private theorem mul_add_lt_of_div_le {x pgB jc nCap : ℕ} (hpg : 0 < pgB)
    (hx : x ≤ (nCap - 1 - jc) / pgB) (hjc : jc < nCap) : x * pgB + jc < nCap := by
  stride_omega

private theorem frontier_pageWriteSideMetaProg {L : PageArenaLayout} {sb qv rv thv : ℕ}
    {s : Memory.State} :
    ((Memory.spec 0).clientState s (pageWriteSideMetaProg L.hdrBase sb qv rv thv)).frontier =
      s.frontier :=
  (rwConfined_pageWriteScalarTripleProg (R := Set.univ) (W := Set.univ)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).frontier_eq

private theorem frontier_pageWriteTailResProg {L : PageArenaLayout} {sb k v : ℕ} {s : Memory.State}
    (hw : 0 < L.w) :
    ((Memory.spec 0).clientState s (pageWriteTailResProg ((L, (sb, k)), v))).frontier =
      s.frontier :=
  (rwConfined_pageWriteTailResProg (R := Set.univ) (W := Set.univ) hw
    (Set.subset_univ _) (Set.subset_univ _)).frontier_eq

private theorem frontier_pageWriteTailOwnerProg {L : PageArenaLayout} {res sb k : ℕ}
    {s : Memory.State} (hw : 0 < L.w) :
    ((Memory.spec 0).clientState s (pageWriteTailOwnerProg ((L, res), (sb, k)))).frontier =
      s.frontier :=
  (rwConfined_pageWriteTailOwnerProg (R := Set.univ) (W := Set.univ) hw
    (Set.subset_univ _) (Set.subset_univ _)).frontier_eq

private def pageTickPromoteStepProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (qTot, (js, jc))) => do
    let p₁ ← pageTailPhysBoundedProg (L, (js, jc))
    if jc < L.nCap ∧ p₁ < L.nCap ∧ qTot ≤ (L.nCap - 1 - jc) / L.pgB then do
      pageSwapTailSlotsProg (L, (p₁, qTot * L.pgB + jc))
      pageWriteJobProg L.hdrBase 1 js (jc + 1)
    else
      pure ()

private theorem rwConfined_pageTickPromoteStepProg {L : PageArenaLayout} {qTot js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteStepProg (L, (qTot, (js, jc)))) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hmW : L.metaSet ⊆ W := fun a ha => hW (Or.inl ha)
  have hhW := fun k hk => hdr_mem_of_meta_sub hmW (k := k) hk
  have hti : L.tailSet ∪ L.itemSet ⊆ R := fun a ha => by
    rcases ha with ha | ha
    · exact hmR (Or.inr ha)
    · exact hR (Or.inr ha)
  have htiW : L.tailSet ∪ L.itemSet ⊆ W := fun a ha => by
    rcases ha with ha | ha
    · exact hmW (Or.inr ha)
    · exact hW (Or.inr ha)
  unfold pageTickPromoteStepProg
  have htp : Memory.RWConfined R ∅ s (pageTailPhysBoundedProg (L, (js, jc))) :=
    rwConfined_pageTailPhysBoundedProg hw hmR
  refine Memory.RWConfined.bind_same (htp.mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [htp.clientState_eq_of_empty]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same (rwConfined_pageSwapTailSlotsProg hw hti htiW) ?_
  exact rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
    (hhW 11 (by decide))

private theorem realizesBounded_pageTickPromoteStep :
    RealizesBounded .exact pageTickPromoteStepProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (qTot, (_, jc))) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ qTot < L.maxPages ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  have htp := realizesBounded_pageTailPhys
  have hsw := realizesBounded_pageSwapTailSlots
  have hwj := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, qTot, js, jc⟩
    dsimp only at *
    obtain ⟨hv, hfr, hqt, hjc⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have hnc := hv.hnCapFit
    dsimp only [Fits] at *
    try exact hv
    try exact hfr)
  all_goals try (
    try rw [(rwConfined_pageSwapTailSlotsProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
    try rw [(rwConfined_pageTailPhysBoundedProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl).frontier_eq (w := 0)]
    first | exact hfr | omega)
  (
    have := mul_add_lt_of_div_le hpg_pos (by omega : qTot ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have := hv.hwEq
    have := hwords 13
    omega)

private def pageTickPromoteCommitProg : PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, ((q0, q1), (js, _))) => do
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then q0 else q1
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    let qTot := q0 + q1
    if qs < L.maxPages ∧ L.pgB ≤ rs ∧ rs - L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs + 1) (rs - L.pgB) ((ths + L.pgB) % (4 * L.pgB))
      pageWritePageOfProg ((L, (js, qs)), qTot)
      pageWriteOwnerProg ((L, qTot), (js, qs))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem rwConfined_pageTickPromoteCommitProg {L : PageArenaLayout} {fp : ℕ × ℕ}
    {js jc : ℕ} {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteCommitProg (L, (fp, (js, jc)))) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hmW : L.metaSet ⊆ W := fun a ha => hW (Or.inl ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  have hhW := fun k hk => hdr_mem_of_meta_sub hmW (k := k) hk
  have hdR : L.dirSet ⊆ R := fun a ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun a ha => hmW (Or.inl (Or.inr ha))
  unfold pageTickPromoteCommitProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 5 (by decide)) (hhR 6 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 7 (by decide)) (hhR 8 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same (rwConfined_pageWriteScalarTripleProg
    (hhW _ (by split_ifs <;> decide)) (hhW _ (by split_ifs <;> decide))
    (hhW _ (by split_ifs <;> decide))) ?_
  exact Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hdR hdW)
    (Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hdR hdW)
      (rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
        (hhW 11 (by decide))))

private theorem realizesBounded_pageTickPromoteCommit :
    RealizesBounded .exact pageTickPromoteCommitProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((q0, q1), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 < L.maxPages)
      (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hwj := realizesBounded_pageWriteScalarTriple
  have hwp := realizesBounded_pageWritePageOf
  have hwo := realizesBounded_pageWriteOwner
  realize
  all_goals (
    rcases d with ⟨L, ⟨q0, q1⟩, js, jc⟩
    dsimp only at *
    obtain ⟨hv, hfr, hqt⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hpow
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    repeat rw [clientState_pageReadScalarPairProg] at *
    try exact hv)
  all_goals try (
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
    omega)
  all_goals try (
    split_ifs at *
    omega)
  all_goals try rw [frontier_pageWriteSideMetaProg]
  all_goals try exact hfr
  all_goals try (
    rw [(rwConfined_pageWritePageOfProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
    rw [frontier_pageWriteSideMetaProg]
    exact hfr)
  all_goals try rw [(rwConfined_pageWriteOwnerProg (L := L) (hv.hwEq ▸ hw)
    Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
  all_goals try rw [(rwConfined_pageWritePageOfProg (L := L) (hv.hwEq ▸ hw)
    Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
  all_goals try rw [frontier_pageWriteSideMetaProg]
  all_goals try split_ifs at *
  all_goals omega

private def pageTickPromoteProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 < L.maxPages then
      if jc < L.pgB then
        pageTickPromoteStepProg (L, (fp.1 + fp.2, (js, jc)))
      else
        pageTickPromoteCommitProg (L, (fp, (js, jc)))
    else
      pure ()

private theorem rwConfined_pageTickPromoteProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteProg (L, (js, jc))) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  unfold pageTickPromoteProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 3 (by decide)) (hhR 4 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
    (fun _ => rwConfined_pageTickPromoteStepProg hw hR hW)
    (fun _ => rwConfined_pageTickPromoteCommitProg hw hR hW)) (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickPromote :
    RealizesBounded .exact pageTickPromoteProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hst := realizesBounded_pageTickPromoteStep
  have hcm := realizesBounded_pageTickPromoteCommit
  realize
  all_goals (
    rcases d with ⟨L, js, jc⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try rw [clientState_pageReadScalarPairProg] at *)
  all_goals try exact hv
  all_goals try exact hfr
  all_goals omega

private theorem pageTickPromoteProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots (u.st.tailPhys side jc) (u.st.totalPages * L.pgB + jc)
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 56 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          ⟨{ res.1 with job := .promote side (jc + 1) }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  obtain ⟨hf0, hf1, _, _, _, _⟩ := hdr_pair_defs L s.mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hp1_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤
      (extractPagePair L s.mem).tailPhys side jc := hps ▸ denseOfCirc_ge _ _ _
  have hp1_hi : (extractPagePair L s.mem).tailPhys side jc <
      (extractPagePair L s.mem).totalItems := hv.tail_lt side jc (hjc.trans hjv'.2.1)
  have hp2_hi : (extractPagePair L s.mem).totalPages * L.pgB + jc <
      (extractPagePair L s.mem).totalItems := by
    have := (extractPagePair L s.mem).totalItems_eq
    rw [hps] at this
    cases side <;> omega
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hq01 : (extractPagePair L s.mem).fullPages false < L.maxPages ∧
      (extractPagePair L s.mem).fullPages true < L.maxPages := by omega
  have hlim : (extractPagePair L s.mem).totalPages ≤ (L.nCap - 1 - jc) / L.pgB :=
    (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have hjc_w : Fits L.w (jc + 1) := by have := hvL.pow_ptrB_le; have := hvL.hpgTail; fits
  have hfp := pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)
  have htp := pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side (hjc.trans hjv'.2.1)
  obtain ⟨_, t₁, _, _, hsw, _, _, hwft1, hfrt1, hut1, har1⟩ :=
    (pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps (hp1_hi.trans_le hti)
      (hp2_hi.trans_le hti) (hps ▸ hv.tail_owner _ (hps ▸ hp1_lo) hp1_hi).1
      (hps ▸ hv.tail_owner _ (by rw [hps]; exact Nat.le_add_right _ _) hp2_hi).1).exists_eq
  obtain ⟨_, t₂, _, _, hwj, hmod2, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    ((pageWriteJobProg_framedTriple (js := if side then 1 else 0) (S := L.metaSet) hvL
      (hfrt1 ▸ hfr) h1_w (by cases side <;> first | exact Nat.two_pow_pos _ | exact h1_w) hjc_w
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwft1).exists_eq
  have hcond1 : s.mem (L.hdrBase + 3) < L.maxPages ∧ s.mem (L.hdrBase + 4) < L.maxPages ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) < L.maxPages := ⟨hq01.1, hq01.2, by omega⟩
  have hcond2 : jc < L.nCap ∧ (extractPagePair L s.mem).tailPhys side jc < L.nCap ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨by omega, hp1_hi.trans_le hti, hlim⟩
  unfold pageTickPromoteProg pageTickPromoteStepProg
  dsimp only
  framed_triple [hcond1, hjc, hcond2]
  · exact fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr
  · exact Set.subset_union_left
  · refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
    · have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
      rw [hut2, hut1, ht1_st]
      cases side <;> simp [extractPageUnperm, decodePageJob]
    · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
        hvL.disjoint_item_meta.symm hmod2 hd, har1 d hd]
      rfl

private def setPageUnpermJob (u : PageUnpermState) (j : PageJob) : PageUnpermState :=
  ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩

private theorem setPageUnpermJob_eq (L : PageArenaLayout) (m : ℕ → ℕ) (j : PageJob) :
    { extractPageUnperm L m with st := { extractPagePair L m with job := j } } =
      setPageUnpermJob (extractPageUnperm L m) j := rfl

private theorem pageTickPromoteProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 56 L.metaSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, htc_side, hth_side⟩ := hdr_pair_defs L s.mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  simp only [PagePairState.JobValid, hj, hps] at hjv
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hqs_lt : (extractPagePair L s.mem).fullPages side < L.maxPages := by cases side <;> omega
  have hbw : 4 * L.maxPages < 2 ^ L.w ∧ 16 * L.pgB < 2 ^ L.w :=
    ⟨lt_of_lt_of_le hvL.hmaxPagesCap hvL.pow_ptrB_le, lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le⟩
  have hrs_lt := hps ▸ hv.tailCount_lt side
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  obtain ⟨_, t₁, _, _, hws, _, ⟨_, hfrt1, hut1⟩, hwft1⟩ := ((pageWriteSideMetaProg_framedTriple
      (qv := (extractPagePair L s.mem).fullPages side + 1)
      (rv := (extractPagePair L s.mem).tailCount side - L.pgB)
      (thv := ((extractPagePair L s.mem).tailHead side + L.pgB) % (4 * L.pgB)) (S := L.metaSet)
      hvL hfr side (show _ < 2 ^ L.w from by omega) (show _ < 2 ^ L.w from by omega)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)) (by omega))
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwf).exists_eq
  have hwp := pageWritePageOfProg_framedTriple (S := L.metaSet) hwft1 hvL (hfrt1 ▸ hfr) hqs_lt
    (fun _ ha => Or.inl (Or.inr ha)) (sb := if side then 1 else 0)
    (val := (extractPagePair L s.mem).totalPages)
  let wp := writePacked (L.metaBase + L.offDir) L.ptrB L.w
  let t₂m := wp t₁.mem (4 * (extractPagePair L s.mem).fullPages side +
    if (if side then 1 else 0) = 0 then 0 else 1) (extractPagePair L s.mem).totalPages
  have hwb := hvL.hwEq ▸ hvL.hptrB
  have hwo := pageWriteOwnerProg_framedTriple (S := L.metaSet) (s := ⟨t₂m, t₁.frontier⟩)
    (wellFormed_writePacked hwb hwft1) hvL (hfrt1 ▸ hfr) (P := (extractPagePair L s.mem).totalPages)
    (by omega) (fun _ ha => Or.inl (Or.inr ha)) (sb := if side then 1 else 0)
    (vp := (extractPagePair L s.mem).fullPages side)
  let t₄s : Memory.State := ⟨wp (wp t₂m (4 * (extractPagePair L s.mem).totalPages + 2)
    (if side then 1 else 0)) (4 * (extractPagePair L s.mem).totalPages + 3)
    ((extractPagePair L s.mem).fullPages side), t₁.frontier⟩
  obtain ⟨_, t₄, _, _, _, _, ⟨hr4, hft4, hut4⟩, hwft4⟩ := ((pageWriteJobProg_framedTriple
      (s := t₄s) (S := L.metaSet) hvL (hfrt1 ▸ hfr) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (Nat.two_pow_pos _) (fun _ ha => Or.inl (Or.inl ha))).wellFormed (wellFormed_writePacked hwb
        (wellFormed_writePacked hwb (wellFormed_writePacked hwb hwft1)))).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) < L.maxPages ∧ s.mem (L.hdrBase + 4) < L.maxPages ∧
      (extractPagePair L s.mem).totalPages < L.maxPages := by omega
  unfold pageTickPromoteProg pageTickPromoteCommitProg
  framed_triple [side_if_eq, hc1, hfp_side, htc_side, hth_side, hqt_eq, hjc, hqs_lt, hjv.2.1.le,
    (by omega : (extractPagePair L s.mem).tailCount side - L.pgB < 4 * L.pgB),
    hps ▸ hv.tailHead_lt side]
  refine ⟨hr4, hwft4, hft4.trans hfrt1, ?_⟩
  have hq_p {n : ℕ} (hn : n < L.maxPages) : n < 2 ^ L.ptrB := lt_trans (by omega) hvL.hmaxPagesCap
  have hsb_bool : ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 := by rintro (_ | _) <;> rfl
  have hpo := extractPageUnperm_writePageOf hvL t₁.mem side hqs_lt (hq_p (by omega))
    (val := (extractPagePair L s.mem).totalPages)
  have hpo_st : extractPagePair L _ = _ := congrArg PageUnpermState.st hpo
  simp only [hut4, setPageUnpermJob_eq, t₄s, t₂m, wp, side_if_eq]
  rw [extractPageUnperm_writeOwner hvL _ (P := (extractPagePair L s.mem).totalPages)
      (sb := if side then 1 else 0) (vp := (extractPagePair L s.mem).fullPages side) (by omega)
      (by cases side <;> first | exact Nat.two_pow_pos _ |
        exact show (1 : ℕ) < 2 ^ L.ptrB from hq_p (by omega)) (hq_p hqs_lt)]
  simp only [← hsb_bool] at hpo hpo_st ⊢
  rw [hpo, hpo_st, hut1, (show extractPagePair L t₁.mem = _ from congrArg PageUnpermState.st hut1)]
  simp only [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne, hj, hps,
    ite_eq_right hjc, PagePairState.commitPromoteState]
  congr 1
  congr 1 <;> funext x <;> (try funext y) <;> cases side <;>
    simp [Function.update] <;> split_ifs <;> simp_all

private def pageTickDemoteSwapProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let qs := if js = 0 then fp.1 else fp.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ 0 < qs ∧
        0 < fp.1 + fp.2 ∧ fp.1 + fp.2 ≤ L.maxPages then do
      let qTot := fp.1 + fp.2
      let pDem ← pageReadPageOfProg (L, (js, qs - 1))
      if pDem < L.maxPages then
        if jc < L.pgB then
          if jc < L.nCap ∧ pDem ≤ (L.nCap - 1 - jc) / L.pgB ∧
              qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
            pageSwapPhysProg (L, (pDem * L.pgB + jc, (qTot - 1) * L.pgB + jc))
            pageWriteJobProg L.hdrBase 2 js (jc + 1)
          else
            pure ()
        else do
          pageSwapPhysPagesDirProg (L, (pDem, qTot - 1))
          pageWriteJobProg L.hdrBase 3 js 0
      else
        pure ()
    else
      pure ()

private theorem rwConfined_pageTickDemoteSwapProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteSwapProg (L, (js, jc))) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hmW : L.metaSet ⊆ W := fun a ha => hW (Or.inl ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  have hhW := fun k hk => hdr_mem_of_meta_sub hmW (k := k) hk
  have hdR : L.dirSet ⊆ R := fun a ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun a ha => hmW (Or.inl (Or.inr ha))
  have hiR : L.itemSet ⊆ R := fun a ha => hR (Or.inr ha)
  have hiW : L.itemSet ⊆ W := fun a ha => hW (Or.inr ha)
  unfold pageTickDemoteSwapProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 3 (by decide)) (hhR 4 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadPageOfProg hw hdR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadPageOfProg]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
    (fun _ => Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
    (fun _ => ?_)) (fun _ => Memory.RWConfined.pure _)
  · exact Memory.RWConfined.bind_same (rwConfined_pageSwapPhysProg hw hiR hiW)
      (rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
        (hhW 11 (by decide)))
  · exact Memory.RWConfined.bind_same (rwConfined_pageSwapPhysPagesDirProg hw hdR hdW)
      (rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
        (hhW 11 (by decide)))

private theorem realizesBounded_pageTickDemoteSwap :
    RealizesBounded .exact pageTickDemoteSwapProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hrpo := realizesBounded_pageReadPageOf
  have hsp := realizesBounded_pageSwapPhys
  have hspd := realizesBounded_pageSwapPhysPagesDir
  have hwj := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, js, jc⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpow := hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hpow
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hpow
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try rw [clientState_pageReadScalarPairProg] at *
    try rw [clientState_pageReadPageOfProg] at *
    try exact hv
    try exact hfr)
  all_goals try split_ifs at *
  all_goals try (
    have hbw : ∀ x, x ≤ (L.nCap - 1 - jc) / L.pgB → jc < L.nCap →
        x * L.pgB + jc < 2 ^ w := fun x hx hjc =>
      lt_trans (mul_add_lt_of_div_le hpg_pos hx hjc) hv.hnCapFit
    apply hbw <;> omega)
  all_goals (
    try rw [(rwConfined_pageSwapPhysProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
    try rw [(rwConfined_pageSwapPhysPagesDirProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)]
    have := hv.hwEq
    have := hwords 12
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have h3_w : 3 < 2 ^ w := by omega
    omega)

private theorem demoteSwap_common_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteSwap side jc) :
    let st := extractPagePair L mem
    (mem (L.hdrBase + 3) ≤ L.maxPages ∧ mem (L.hdrBase + 4) ≤ L.maxPages ∧ 0 < st.fullPages side ∧
      0 < st.totalPages ∧ st.totalPages ≤ L.maxPages) ∧
    0 < st.totalPages ∧ st.totalPages < L.maxPages ∧
    st.pageOf side (st.fullPages side - 1) < L.maxPages := by
  have ⟨hf0, hf1, _, _, _, _⟩ := hdr_pair_defs L mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have htp_eq : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hqs_pos : 0 < (extractPagePair L mem).fullPages side := hjv'.2.1
  have hpdem : (extractPagePair L mem).pageOf side ((extractPagePair L mem).fullPages side - 1) <
      L.maxPages := (hv.page_lt side _ (by omega)).trans_le (by omega)
  exact ⟨⟨by omega, by omega, hqs_pos, by cases side <;> omega, by omega⟩,
    by cases side <;> omega, by omega, hpdem⟩

private theorem pageTickDemoteSwapProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 41
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, _⟩ := hdr_pair_defs L s.mem side
  obtain ⟨hc1, htp_pos, _, hpdem⟩ := demoteSwap_common_bounds hvL s.mem hv hjv hps hti hj
  have hti_eq := hps ▸ (extractPagePair L s.mem).totalItems_eq
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have htp_cap : (extractPagePair L s.mem).totalPages * L.pgB ≤ L.nCap := by
    have := hvL.hnCapPages
    omega
  have hp1_lt : (extractPagePair L s.mem).pageOf side
      ((extractPagePair L s.mem).fullPages side - 1) * L.pgB + jc < L.nCap := by
    have := hv.page_lt side _ (Nat.sub_lt hc1.2.2.1 Nat.zero_lt_one)
    stride_omega
  have hp2_lt : ((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc < L.nCap := by
    have := Nat.sub_lt htp_pos Nat.zero_lt_one
    stride_omega
  have hw := hvL.hw_pos
  have hpg_w : 16 * L.pgB < 2 ^ L.w := lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le
  have h32 := hvL.hpgB
  obtain ⟨hrp34, _, _⟩ := hdrReadPairs hfr
  have hrpo := pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
    (by have := hc1.2.2.1; cases side <;> omega)
  obtain ⟨_, t₁, _, ht1, hsp, _, _, hwft1, _⟩ :=
    (pageSwapPhysProg_framedTriple hwf hvL hfr hp1_lt hp2_lt Set.subset_union_right).exists_eq
  have hfrt1 : t₁.frontier = s.frontier := ht1 ▸
    (rwConfined_pageSwapPhysProg (hvL.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
  obtain ⟨_, t₂, _, _, hwj, hmod2, ⟨hr2, hft2, hut2⟩, hwft2⟩ := ((pageWriteJobProg_framedTriple
      (jk := 2) (js := if side then 1 else 0) (jc := jc + 1) (S := L.metaSet) hvL (hfrt1 ▸ hfr)
      (show (2 : ℕ) < 2 ^ L.w from by omega)
      (by cases side <;> first | exact Nat.two_pow_pos _ | exact Nat.one_lt_two_pow hw.ne')
      (show jc + 1 < 2 ^ L.w from by omega)
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwft1).exists_eq
  have hc2 : jc < L.nCap ∧
      (extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1) ≤
        (L.nCap - 1 - jc) / L.pgB ∧
      (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨by omega, (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega),
      (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)⟩
  unfold pageTickDemoteSwapProg
  dsimp only
  framed_triple [side_if_eq, hfp_side, hqt_eq, hc1, hpdem, hjc, hc2]
  · exact Set.subset_union_left
  · have hu1 : extractPageUnperm L t₁.mem = extractPageUnperm L s.mem := ht1 ▸
      extractPageUnperm_of_modifies_disjoint (hvL.hwEq ▸ hw) hfr hvL.disjoint_item_meta
        (rwConfined_pageSwapPhysProg (hvL.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).modifies
    have hu1_st : extractPagePair L t₁.mem = extractPagePair L s.mem :=
      congrArg PageUnpermState.st hu1
    refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
    · rw [hut2, hu1, hu1_st]
      dsimp only [extractPageUnperm, PagePairState.tickOne]
      rw [hj]
      cases side <;> simp [decodePageJob, hps, hjc]
    · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hw) (hfrt1 ▸ hfr)
        hvL.disjoint_item_meta.symm hmod2 hd, ← ht1,
        arenaPairAt_pageSwapPhysProg (hvL.hwEq ▸ hw) _ hp1_lt hp2_lt]
      simp only [extractPageUnperm, PagePairState.tickOne, hj, hps, ite_eq_left hjc,
        applySwaps_cons, applySwaps_nil]

private theorem pageTickDemoteSwapProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 41
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, _⟩ := hdr_pair_defs L s.mem side
  obtain ⟨hc1, htp_pos, htp_lt, hpdem⟩ := demoteSwap_common_bounds hvL s.mem hv hjv hps hti hj
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hv1 : (extractPagePair L s.mem).ownerVp
      ((extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1)) <
      L.maxPages := by
    have := (hv.owner_pageOf side _ (Nat.sub_lt hc1.2.2.1 Nat.zero_lt_one)).2
    have hq0 := hc1.1
    have hq1 := hc1.2.1
    cases side <;> omega
  have hv2 : (extractPagePair L s.mem).ownerVp ((extractPagePair L s.mem).totalPages - 1) <
      L.maxPages := by
    have := (hv.pageOf_owner ((extractPagePair L s.mem).totalPages - 1) (by omega)).1
    cases h_os : (extractPagePair L s.mem).ownerSide ((extractPagePair L s.mem).totalPages - 1)
    · rw [h_os] at this; exact lt_of_lt_of_le this hc1.1
    · rw [h_os] at this; exact lt_of_lt_of_le this hc1.2.1
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have h3_w : Fits L.w 3 := show (3 : ℕ) < 2 ^ L.w from by
    have := hvL.pow_ptrB_le; have := hvL.hpgTail; have := hvL.hpgB; omega
  obtain ⟨hrp34, _, _⟩ := hdrReadPairs hfr
  have hrpo := pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
    (by have := hc1.2.2.1; cases side <;> omega)
  obtain ⟨_, t₁, _, _, hspd, _, _, hwft1, hfrt1, hut1⟩ :=
    (pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr hpdem (by omega) hv1 hv2).exists_eq
  obtain ⟨_, t₂, _, _, hwj, _, ⟨hr2, hft2, hut2⟩, hwft2⟩ := ((pageWriteJobProg_framedTriple
      (jk := 3) (js := if side then 1 else 0) (jc := 0) (S := L.metaSet) hvL (hfrt1 ▸ hfr)
      h3_w (by cases side <;> first | exact h0_w | exact h1_w) h0_w
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwft1).exists_eq
  unfold pageTickDemoteSwapProg
  dsimp only
  framed_triple [side_if_eq, hfp_side, hqt_eq, hc1, hpdem, hjc]
  · exact fun _ ha => Or.inl (Or.inr ha)
  · refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_⟩
    have ht1_st := congrArg PageUnpermState.st hut1
    dsimp only [extractPageUnperm] at ht1_st
    rw [hut2, hut1, ht1_st]
    dsimp only [extractPageUnperm, PagePairState.tickOne, PagePairState.commitDemoteSwapState]
    rw [hj]
    cases side <;> simp [decodePageJob, hps, hjc]

private def pageTickDemoteBuildStepProg :
    PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, ((js, jc), (qs, (qTot, ths)))) =>
    if 0 < qs ∧ 0 < qTot ∧ qTot ≤ L.maxPages ∧ ths < 4 * L.pgB ∧
        jc < L.nCap ∧ qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
      let kCur := (ths + 3 * L.pgB + jc) % (4 * L.pgB)
      let resCur := ((qTot - 1) * L.pgB + jc) % (8 * L.pgB)
      pageWriteTailResProg ((L, (js, kCur)), resCur)
      pageWriteTailOwnerProg ((L, resCur), (js, kCur))
      pageWriteJobProg L.hdrBase 3 js (jc + 1)
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildStepProg {L : PageArenaLayout} {js jc qs qTot ths : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildStepProg (L, ((js, jc), (qs, (qTot, ths))))) := by
  have hhW := fun k hk => hdr_mem_of_meta_sub hW (k := k) hk
  have htR : L.tailSet ⊆ R := fun a ha => hR (Or.inr ha)
  have htW : L.tailSet ⊆ W := fun a ha => hW (Or.inr ha)
  unfold pageTickDemoteBuildStepProg
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw htR htW)
    (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw htR htW)
      (rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
        (hhW 11 (by decide))))

private theorem realizesBounded_pageTickDemoteBuildStep :
    RealizesBounded .exact pageTickDemoteBuildStepProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((_, jc), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  have hwtr := realizesBounded_pageWriteTailRes
  have hwto := realizesBounded_pageWriteTailOwner
  have hwj := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, ⟨js, jc⟩, qs, qTot, ths⟩
    dsimp only at *
    obtain ⟨hv, hfr, hjc⟩ := h
    have hw := hv.hw_pos
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have hnc := hv.hnCapFit
    dsimp only [Fits] at *
    try exact hv
    try exact hfr)
  all_goals try rw [frontier_pageWriteTailOwnerProg (hv.hwEq ▸ hw)]
  all_goals try rw [frontier_pageWriteTailResProg (hv.hwEq ▸ hw)]
  all_goals try exact hfr
  all_goals (
    try
      have := mul_add_lt_of_div_le hpg_pos
        (by omega : qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)
    have hk_lt := Nat.mod_lt (ths + 3 * L.pgB + jc) (by omega : 0 < 4 * L.pgB)
    have hr_lt := Nat.mod_lt ((qTot - 1) * L.pgB + jc) (by omega : 0 < 8 * L.pgB)
    have := hv.hwEq
    have := hwords 12
    have h3_w : 3 < 2 ^ w := by omega
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    omega)

private def pageTickDemoteBuildCommitProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (js, (qs, (rs, ths)))) =>
    if 0 < qs ∧ rs < 4 * L.pgB ∧ rs + L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs - 1) (rs + L.pgB) ((ths + 3 * L.pgB) % (4 * L.pgB))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildCommitProg {L : PageArenaLayout} {js qs rs ths : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildCommitProg (L, (js, (qs, (rs, ths))))) := by
  have hhW := fun k hk => hdr_mem_of_meta_sub hW (k := k) hk
  unfold pageTickDemoteBuildCommitProg
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_pageWriteScalarTripleProg
    (hhW _ (by split_ifs <;> decide)) (hhW _ (by split_ifs <;> decide))
    (hhW _ (by split_ifs <;> decide)))
    (rwConfined_pageWriteScalarTripleProg (hhW 9 (by decide)) (hhW 10 (by decide))
      (hhW 11 (by decide)))

private theorem realizesBounded_pageTickDemoteBuildCommit :
    RealizesBounded .exact pageTickDemoteBuildCommitProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwj := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, js, qs, rs, ths⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *)
  all_goals try (
    have := hwords 12
    have := hwords 13
    have := hwords 14
    have := hwords 15
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
    have := hv.hwEq
    omega)
  all_goals try (split_ifs <;> omega)
  all_goals (
    rw [frontier_pageWriteSideMetaProg]
    omega)

private def pageTickDemoteBuildProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then fp.1 else fp.2
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages then
      if jc < L.pgB then
        pageTickDemoteBuildStepProg (L, ((js, jc), (qs, (fp.1 + fp.2, ths))))
      else
        pageTickDemoteBuildCommitProg (L, (js, (qs, (rs, ths))))
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildProg (L, (js, jc))) := by
  have hhR := fun k hk => hdr_mem_of_meta_sub hR (k := k) hk
  unfold pageTickDemoteBuildProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 3 (by decide)) (hhR 4 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 5 (by decide)) (hhR 6 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 7 (by decide)) (hhR 8 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
    (fun _ => rwConfined_pageTickDemoteBuildStepProg hw hR hW)
    (fun _ => rwConfined_pageTickDemoteBuildCommitProg hW))
    (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickDemoteBuild :
    RealizesBounded .exact pageTickDemoteBuildProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hst := realizesBounded_pageTickDemoteBuildStep
  have hcm := realizesBounded_pageTickDemoteBuildCommit
  realize
  all_goals (
    rcases d with ⟨L, js, jc⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hmp_w : 4 * L.maxPages < 2 ^ w := lt_of_lt_of_le hv.hmaxPagesCap hv.pow_ptrB_le
    have hpg_w : 16 * L.pgB < 2 ^ w := lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    repeat rw [clientState_pageReadScalarPairProg] at *)
  all_goals try exact hv
  all_goals try exact hfr
  all_goals omega

private theorem demoteBuild_common_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteBuild side jc) :
    let st := extractPagePair L mem
    st.totalPages + 2 ≤ L.maxPages ∧ 0 < st.fullPages side ∧ st.fullPages side < L.maxPages ∧
    st.tailHead side < 4 * L.pgB ∧ 0 < st.totalPages := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have htp_eq : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hqs_max : (extractPagePair L mem).fullPages side < L.maxPages := by cases side <;> omega
  have htp_pos : 0 < (extractPagePair L mem).totalPages := by cases side <;> omega
  exact ⟨htp2, hjv'.2.1, hqs_max, hps ▸ hv.tailHead_lt side, htp_pos⟩

private theorem pageTickDemoteBuildProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteBuild side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteBuildProg (L, (if side then 1 else 0, jc))) 17
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, hth_side⟩ := hdr_pair_defs L s.mem side
  obtain ⟨htp2, hqs_pos, _, hths, htp_pos⟩ := demoteBuild_common_bounds hvL s.mem hv hjv hps hti hj
  have hpg_w : 16 * L.pgB < 2 ^ L.w := lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le
  have h32 := hvL.hpgB
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hti_eq := hps ▸ (extractPagePair L s.mem).totalItems_eq
  let kCur := ((extractPagePair L s.mem).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB)
  let resCur := (((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc) % (8 * L.pgB)
  have hk_lt : kCur < 4 * L.pgB := Nat.mod_lt _ (by omega)
  have hr_lt : resCur < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hlim : (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB := by
    have hsub := Nat.sub_mul (extractPagePair L s.mem).totalPages 1 L.pgB
    have := hvL.hnCapPages
    exact (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)
  have hwb := hvL.hwEq ▸ hvL.hptrB
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  have hwtr := pageWriteTailResProg_framedTriple (S := L.metaSet) hwf hvL hfr hk_lt
    (fun _ ha => Or.inr ha) (sb := if side then 1 else 0) (val := resCur)
  let wp : (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ) := writePacked (L.metaBase + L.offTail) L.ptrB L.w
  let m₁ := wp s.mem (4 * L.pgB * (if (if side then 1 else 0) = 0 then 0 else 1) + kCur) resCur
  let m₂ := wp m₁ (8 * L.pgB + resCur) (2 * kCur + if (if side then 1 else 0) = 0 then 0 else 1)
  have hwto := pageWriteTailOwnerProg_framedTriple (S := L.metaSet) (s := ⟨m₁, s.frontier⟩)
    (wellFormed_writePacked hwb hwf) hvL hfr hr_lt (fun _ ha => Or.inr ha)
    (sb := if side then 1 else 0) (k := kCur)
  obtain ⟨_, t₃, _, _, hwj, _, ⟨hr3, hft3, hut3⟩, hwft3⟩ :=
    ((pageWriteJobProg_framedTriple (s := ⟨m₂, s.frontier⟩) (jk := 3) (js := if side then 1 else 0)
      (jc := jc + 1) (S := L.metaSet) hvL hfr (show (3 : ℕ) < 2 ^ L.w from by omega)
      (by cases side <;> first | exact Nat.two_pow_pos _ | exact Nat.one_lt_two_pow hvL.hw_pos.ne')
      (show jc + 1 < 2 ^ L.w from by omega) (fun _ ha => Or.inl (Or.inl ha))).wellFormed
      (wellFormed_writePacked hwb (wellFormed_writePacked hwb hwf))).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) ≤ L.maxPages ∧ s.mem (L.hdrBase + 4) ≤ L.maxPages ∧
      (extractPagePair L s.mem).totalPages ≤ L.maxPages := by omega
  have hjc_cap : jc < L.nCap := by have := Nat.le_mul_of_pos_left L.pgB htp_pos; omega
  have hc2 : 0 < (extractPagePair L s.mem).fullPages side ∧
      0 < (extractPagePair L s.mem).totalPages ∧
      (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB ∧
      (extractPagePair L s.mem).tailHead side < 4 * L.pgB ∧ jc < L.nCap ∧
      (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨hqs_pos, htp_pos, hlim, hths, hjc_cap, hlim⟩
  unfold pageTickDemoteBuildProg pageTickDemoteBuildStepProg
  dsimp only
  framed_triple [side_if_eq, hfp_side, hqt_eq, hth_side, hc1, hjc, hc2]
  refine ⟨hr3, hwft3, hft3, ?_⟩
  have hsb_bool : ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 := by rintro (_ | _) <;> rfl
  have htr := extractPageUnperm_writeTailRes hvL s.mem side hk_lt
    (Nat.lt_trans hr_lt (Nat.lt_trans (by omega) hvL.hpgTail))
  have htr_st := congrArg PageUnpermState.st htr
  dsimp only [extractPageUnperm] at htr_st
  simp only [hsb_bool] at htr htr_st
  rw [hut3, setPageUnpermJob_eq]
  simp only [m₂, m₁, wp, kCur, side_if_eq]
  rw [extractPageUnperm_writeTailOwner hvL _ side hr_lt (by omega), htr, htr_st]
  simp only [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne, hj, hps, ite_eq_left hjc]
  congr 1
  congr 1 <;> (try funext x) <;> (try funext y) <;> cases side <;>
    simp [kCur, resCur, decodePageJob, Function.update] <;> split_ifs <;> simp_all

private theorem pageTickDemoteBuildProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteBuild side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteBuildProg (L, (if side then 1 else 0, jc))) 17
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, htc_side, hth_side⟩ := hdr_pair_defs L s.mem side
  obtain ⟨htp2, hqs_pos, hqs_max, hths, _⟩ :=
    demoteBuild_common_bounds hvL s.mem hv hjv hps hti hj
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hpg_pos := hvL.pgB_pos
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hqs_lt : (extractPagePair L s.mem).tailCount side < 4 * L.pgB := hps ▸ hv.tailCount_lt side
  have hrs_le : (extractPagePair L s.mem).tailCount side + L.pgB < 4 * L.pgB := by
    have := hjv'.2.2.2.1; omega
  have hmod4 : ((extractPagePair L s.mem).tailHead side + 3 * L.pgB) % (4 * L.pgB) < 4 * L.pgB :=
    Nat.mod_lt _ (by omega)
  obtain ⟨_, hmp_w, _, _⟩ := hvL.dirBounds
  obtain ⟨_, hpg_w, _, _⟩ := hvL.tailBounds
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  obtain ⟨hrp34, hrp56, hrp78⟩ := hdrReadPairs hfr
  let qv := (extractPagePair L s.mem).fullPages side - 1
  let rv := (extractPagePair L s.mem).tailCount side + L.pgB
  let thv := ((extractPagePair L s.mem).tailHead side + 3 * L.pgB) % (4 * L.pgB)
  obtain ⟨_, t₁, _, _, hws, _, ⟨_, hfrt1, hut1⟩, hwft1⟩ :=
    ((pageWriteSideMetaProg_framedTriple (qv := qv) (rv := rv) (thv := thv) (S := L.metaSet)
      hvL hfr side (by fits) (by fits) (hmod4.trans (by omega))
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwf).exists_eq
  obtain ⟨_, t₂, _, _, hwj, _, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    ((pageWriteJobProg_framedTriple (S := L.metaSet) hvL (hfrt1 ▸ hfr) h0_w h0_w h0_w
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwft1).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) ≤ L.maxPages ∧ s.mem (L.hdrBase + 4) ≤ L.maxPages ∧
      (extractPagePair L s.mem).totalPages ≤ L.maxPages := by omega
  have hc2 : 0 < (extractPagePair L s.mem).fullPages side ∧
      (extractPagePair L s.mem).tailCount side < 4 * L.pgB ∧
      (extractPagePair L s.mem).tailCount side + L.pgB < 4 * L.pgB ∧
      (extractPagePair L s.mem).tailHead side < 4 * L.pgB := ⟨hqs_pos, hqs_lt, hrs_le, hths⟩
  unfold pageTickDemoteBuildProg pageTickDemoteBuildCommitProg
  dsimp only
  framed_triple [side_if_eq, hfp_side, hqt_eq, htc_side, hth_side, hc1, hjc, hc2]
  refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_⟩
  have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
  rw [hut2, hut1, ht1_st]
  dsimp only [extractPageUnperm]
  unfold PagePairState.tickOne
  rw [hj]
  dsimp only
  rw [ite_eq_right (hps ▸ hjc)]
  dsimp only [PagePairState.commitDemoteBuildState]
  rw [hps]
  rfl

private def pageTickOneProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    let js ← Memory.read (L.hdrBase + 10)
    let jc ← Memory.read (L.hdrBase + 11)
    let jsb := if js = 0 then 0 else 1
    if jk = 1 then
      pageTickPromoteProg (L, (jsb, jc))
    else if jk = 2 then
      pageTickDemoteSwapProg (L, (jsb, jc))
    else if jk = 3 then
      pageTickDemoteBuildProg (L, (jsb, jc))
    else
      pure ()

private theorem rwConfined_pageTickOneProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickOneProg L) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  unfold pageTickOneProg
  refine Memory.RWConfined.read_bind (hhR 9 (by decide)) (Memory.RWConfined.read_bind
    (hhR 10 (by decide)) (Memory.RWConfined.read_bind (hhR 11 (by decide)) ?_))
  exact Memory.RWConfined.ite (fun _ => rwConfined_pageTickPromoteProg hw hR hW) fun _ =>
    Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteSwapProg hw hR hW) fun _ =>
      Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteBuildProg hw
        hmR (fun _ ha => hW (Or.inl ha))) (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickOne :
    RealizesBounded .exact pageTickOneProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hpr := realizesBounded_pageTickPromote
  have hds := realizesBounded_pageTickDemoteSwap
  have hdb := realizesBounded_pageTickDemoteBuild
  realize
  all_goals (
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega)

/-- Single deamortized background rebalance tick refining `PagePairState.tick` (`RealizesBounded
.exact`, `¬ReadsWidth`, bounded by `≤ 80` memory operations). -/
def pageTickBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    pageTickOneProg L
    pageMaybeStartJobProg L

/-- Confine reads and writes of `pageTickBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageTickBoundedProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickBoundedProg L) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hmW : L.metaSet ⊆ W := fun a ha => hW (Or.inl ha)
  unfold pageTickBoundedProg
  exact Memory.RWConfined.bind_same (rwConfined_pageTickOneProg hw hR hW)
    (rwConfined_pageMaybeStartJobProg hw (fun _ ha => hmR (Or.inl ha))
      fun _ ha => hmW (Or.inl (Or.inl ha)))

/-- Exact width-oblivious Word-RAM realization of `pageTickBoundedProg`. -/
theorem realizesBounded_pageTick :
    RealizesBounded .exact pageTickBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have ht1 := realizesBounded_pageTickOne
  have hms := realizesBounded_pageMaybeStartJob
  realize
  all_goals (
    obtain ⟨hv, hfr⟩ := h
    have hfr1 := (rwConfined_pageTickOneProg (L := d) (hv.hwEq ▸ hv.hw_pos)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (s := s) (w := 0)
    first
      | exact hv
      | exact hfr
      | (rw [hfr1]
         exact hfr))

private theorem pageTickOne_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickOneProg L) 66 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  let u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  let P (t : Memory.State) := Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
    extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩
  have hmeta {p : Memory.Prog Unit} {c' : ℕ} (hc' : c' ≤ 63)
      (ht : Memory.FramedTriple L.w s p c' L.metaSet fun r t => r = () ∧ P t)
      (hsw : u.st.tickOne.2 = []) : Memory.FramedTriple L.w s p 63 L.ownedSet fun _ t =>
        Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d :=
    (ht.weaken Set.subset_union_left fun _ _ ⟨_, hp⟩ hm => ⟨hp.1, hp.2.1, hp.2.2, fun d hd =>
      (arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr
        hvL.disjoint_item_meta.symm hm hd).trans (hsw.symm ▸ rfl)⟩).mono hc' fun _ _ h => h
  let side := decide (s.mem (L.hdrBase + 10) ≠ 0)
  let jc := s.mem (L.hdrBase + 11)
  have hjs : (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = if side then 1 else 0 := by
    cases h : s.mem (L.hdrBase + 10) <;> simp [side, h]
  unfold pageTickOneProg
  refine Memory.FramedTriple.mono ?_ (by decide : 1 + (1 + (1 + 63)) ≤ 66) fun _ _ => id
  iterate 3 framed_triple_step
  by_cases h1 : s.mem (L.hdrBase + 9) = 1
  · have hjob : (extractPagePair L s.mem).job = .promote side jc := by
      simp [extractPagePair, decodePageJob, h1, side, jc]
    rw [ite_eq_left h1, hjs]
    by_cases hjc : jc < L.pgB
    · exact (pageTickPromoteProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
        (by decide) fun _ _ ⟨_, a, b, c, d⟩ => ⟨a, b,
          by simpa [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc] using c,
          fun i hi => by
            simpa [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc] using d i hi⟩
    · exact hmeta (by decide)
        (pageTickPromoteProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
        (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
  · by_cases h2 : s.mem (L.hdrBase + 9) = 2
    · have hjob : (extractPagePair L s.mem).job = .demoteSwap side jc := by
        simp [extractPagePair, decodePageJob, h2, side, jc]
      rw [ite_eq_right h1, ite_eq_left h2, hjs]
      by_cases hjc : jc < L.pgB
      · exact (pageTickDemoteSwapProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
          (by decide) fun _ _ ⟨_, h⟩ => h
      · exact hmeta (by decide)
          (pageTickDemoteSwapProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
          (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
    · by_cases h3 : s.mem (L.hdrBase + 9) = 3
      · have hjob : (extractPagePair L s.mem).job = .demoteBuild side jc := by
          simp [extractPagePair, decodePageJob, h3, side, jc]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hjs]
        by_cases hjc : jc < L.pgB
        · exact hmeta (by decide)
            (pageTickDemoteBuildProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc)
            (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
        · exact hmeta (by decide)
            (pageTickDemoteBuildProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
            (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
      · have hjob : (extractPagePair L s.mem).job = .idle := by
          simp [extractPagePair, decodePageJob, h1, h2, h3]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        exact hmeta (by decide) (Memory.FramedTriple.pure (c := 0) ⟨rfl, hwf, rfl,
          by simp [u, extractPageUnperm, PagePairState.tickOne, hjob]⟩)
          (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob])

private theorem tickOne_meta_bounds {L : PageArenaLayout} {mem : ℕ → ℕ}
    (_hvL : L.Valid L.w) (hv : (extractPagePair L mem).Valid)
    (hjv : (extractPagePair L mem).JobValid) (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    let st := extractPagePair L mem
    st.tickOne.1.pageSize = L.pgB ∧ (∀ side, st.tickOne.1.tailCount side < 4 * L.pgB) ∧
    st.tickOne.1.totalItems ≤ L.nCap := by
  set st := extractPagePair L mem
  have hps_st : st.pageSize = L.pgB := hps
  have htc : ∀ sd, st.tailCount sd < 4 * L.pgB := fun sd => hps ▸ hv.tailCount_lt sd
  have hti_eq := st.totalItems_eq
  have htp_st : st.totalPages = st.fullPages false + st.fullPages true := rfl
  cases hjob : st.job with
  | idle =>
    simp only [PagePairState.tickOne, hjob]
    exact ⟨hps_st, htc, hti⟩
  | promote s cur =>
    have hjv' : st.pageSize < st.tailCount s :=
      (fun h : st.JobValid => by simp only [PagePairState.JobValid, hjob] at h; exact h.2.1) hjv
    simp only [PagePairState.tickOne, hjob]
    split_ifs
    · obtain ⟨hps', hfp', htc', _⟩ := PagePairState.swapTailSlots_meta_eq
        st (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
      refine ⟨hps'.trans hps_st, fun sd => htc' ▸ htc sd, ?_⟩
      rw [PagePairState.totalItems_eq, hps', hfp', htc']
      dsimp only [PagePairState.totalPages] at hti_eq ⊢
      rw [← hti_eq]
      exact hti
    · refine ⟨hps_st, fun sd => ?_, ?_⟩
      · have := htc sd
        by_cases hs : sd = s
        · subst hs
          simp only [PagePairState.commitPromoteState, Function.update_self]
          omega
        · simp only [PagePairState.commitPromoteState, Function.update_of_ne hs]
          exact this
      · rw [PagePairState.totalItems_eq]
        have := htc s
        cases s <;> simp only [PagePairState.commitPromoteState, PagePairState.totalPages,
          Function.update_self, Function.update_of_ne Bool.false_ne_true,
          Function.update_of_ne Bool.false_ne_true.symm, hps_st, Nat.add_mul,
          Nat.one_mul] at hti_eq ⊢ <;> omega
  | demoteSwap s cur =>
    simp only [PagePairState.tickOne, hjob]
    split_ifs <;> exact ⟨hps_st, htc, hti⟩
  | demoteBuild s cur =>
    unfold PagePairState.JobValid at hjv
    simp only [hjob] at hjv
    simp only [PagePairState.tickOne, hjob]
    split_ifs
    · exact ⟨hps_st, htc, hti⟩
    · refine ⟨hps_st, fun sd => ?_, ?_⟩
      · have := htc sd
        by_cases hs : sd = s
        · subst hs
          simp only [PagePairState.commitDemoteBuildState, Function.update_self]
          omega
        · simp only [PagePairState.commitDemoteBuildState, Function.update_of_ne hs]
          exact this
      · rw [PagePairState.totalItems_eq]
        have hq_pg := (Nat.one_mul L.pgB) ▸ Nat.mul_le_mul_right L.pgB hjv.2.1
        cases s <;> simp only [PagePairState.commitDemoteBuildState, PagePairState.totalPages,
          Function.update_self, Function.update_of_ne Bool.false_ne_true,
          Function.update_of_ne Bool.false_ne_true.symm, hps_st, Nat.add_mul, Nat.sub_mul,
          Nat.one_mul] at hti_eq ⊢ <;> omega

/-- Framed refinement of `PagePairState.tick` on `L.ownedSet` (bounded by `≤ 80` memory
operations). -/
theorem pageTickBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.st.tick
    Memory.FramedTriple L.w s (pageTickBoundedProg L) 80 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  let st := extractPagePair L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have h1_bounds := tickOne_meta_bounds hvL hv hjv hps hti
  unfold pageTickBoundedProg
  refine ((pageTickOne_step_framed hwf hvL hfr hv hjv hps hti).call (c₂ := 14) Set.Subset.rfl
    fun _ t₁ ⟨hwft1, hfrt1, hut1, har1⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have ht1_eq : extractPagePair L t₁.mem = st.tickOne.1 := congrArg PageUnpermState.st hut1
  have htp1_lt : (extractPagePair L t₁.mem).totalPages < L.maxPages := by
    have := totalPages_add_two_le hvL (ht1_eq ▸ h1_bounds.1) (ht1_eq ▸ h1_bounds.2.2); omega
  refine (pageMaybeStartJobProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr)
    (fun side => ht1_eq ▸ h1_bounds.2.1 side) (ht1_eq ▸ h1_bounds.1) htp1_lt).weaken
    (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun r t₂ ⟨hr2, hwft2, hft2, hut2⟩ hm => ⟨hr2, hwft2, hft2.trans hfrt1,
      by rw [hut2, hut1]; rfl, fun d hd => by
        rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm
          (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd]
        rfl⟩

private def pageTickIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageTickBoundedProg L
    pure 0

private theorem memoryCost_pageTickIterStepProg_pos (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageTickIterStepProg x) s := by
  rcases x with ⟨L, _⟩
  unfold pageTickIterStepProg pageTickBoundedProg pageTickOneProg
  dsimp only
  prog_cost

/-- Batched deamortized background rebalance ticks refining `iterSwaps PagePairState.tick fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 80 * fuel` memory operations). -/
def pageRunTicksBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageTickIterStepProg L fuel 0
    pure ()

/-- Confine reads and writes of `pageRunTicksBatchProg` to `L.ownedSet`. -/
theorem rwConfined_pageRunTicksBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunTicksBatchProg (L, fuel)) := by
  unfold pageRunTicksBatchProg
  refine Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    (fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same (rwConfined_pageTickBoundedProg hw hR hW)
      (Memory.RWConfined.pure _), trivial⟩)) (Memory.RWConfined.pure _)

/-- Exact width-oblivious Word-RAM realization of `pageRunTicksBatchProg`. -/
theorem realizesBounded_pageRunTicksBatch :
    RealizesBounded .exact pageRunTicksBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have htick := realizesBounded_pageTick
  have hstep : RealizesBounded .exact pageTickIterStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
    realize
    all_goals (
      rcases d with ⟨L, _⟩
      obtain ⟨hv, hfr⟩ := h
      have hw := hv.hw_pos
      dsimp only [Fits] at *
      first | exact hv | exact hfr)
  have hiter := (RealizesBounded.iterate₀ (WordEncoding.encode (α := PageArenaLayout))
    (WordEncoding.encode (α := ℕ)) hstep memoryCost_pageTickIterStepProg_pos).consequence
    (safe' := fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (work' := fun _ _ => 0)
    (fun _ ((L, _), fuel) s _ _ ⟨hv, hfr⟩ =>
      iterationSafe_of_stepInv pageTickIterStepProg _ _ L
        (fun _ _ s' => L.Valid _ ∧ L.inFrontier s'.frontier)
        (fun _ _ s' ⟨hv', hfr'⟩ => ⟨⟨hv', hfr'⟩, hv', by
          unfold pageTickIterStepProg
          rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
            (rwConfined_pageTickBoundedProg (hv'.hwEq ▸ hv'.hw_pos)
              Set.Subset.rfl Set.Subset.rfl).frontier_eq]
          exact hfr'⟩)
        ⟨hv, hfr⟩)
    (fun _ _ => le_rfl)
  realize
  all_goals (
    rcases d with ⟨L, fuel⟩
    dsimp only at h
    first | exact h.1 | exact h.2)

/-- Framed refinement of `iterSwaps PagePairState.tick fuel` on `L.ownedSet` (bounded by
`≤ 80 * fuel` memory operations). -/
theorem pageRunTicksBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PagePairState.tick fuel u.st
    Memory.FramedTriple L.w s (pageRunTicksBatchProg (L, fuel)) (80 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  unfold pageRunTicksBatchProg
  dsimp only
  have h80 : 80 * fuel + 0 ≤ 80 * fuel := by omega
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (Q := fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem =
        ⟨(iterSwaps PagePairState.tick fuel u.st).1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PagePairState.tick fuel u.st).2 (arenaPairAt L s.mem) d)
    (fun k _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem =
        ⟨(iterSwaps PagePairState.tick k u.st).1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      (∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PagePairState.tick k u.st).2 (arenaPairAt L s.mem) d) ∧
      PagePairState.DriftInv (extractPagePair L t.mem) (slack - k) ∧
      (extractPagePair L t.mem).pageSize = L.pgB ∧
      (extractPagePair L t.mem).totalItems ≤ L.nCap)
    ⟨hwf, rfl, rfl, fun _ _ => rfl, hd, hps, hti⟩
    (fun k hk _ t ⟨hwft, hfrt, hut, hart, hdt, hpst, htit⟩ _ => ?_)
    fun _ t ⟨hwft, hfrt, hut, hart, _⟩ _ => ⟨hwft, hfrt, hut, hart⟩).2.call
    Set.Subset.rfl fun _ _ ⟨hwft, hfrt, hut, hart⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hwft, hfrt, hut, hart⟩).mono h80
    fun _ _ h => h
  refine ⟨trivial, ?_⟩
  unfold pageTickIterStepProg
  dsimp only
  refine ((pageTickBoundedProg_framedTriple hwft hvL (hfrt ▸ hfr) hdt.valid hdt.jobValid hpst
    htit).call Set.Subset.rfl fun _ t' ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
      Memory.FramedTriple.pure (a := (0 : ℕ)) ?_).mono (by decide : 80 + 0 ≤ 80)
    fun _ _ h => h
  have hst' : extractPagePair L t'.mem = (extractPagePair L t.mem).tick.1 :=
    congrArg PageUnpermState.st hut'
  obtain ⟨hdt', hpst', _, htit', _, hsw', _⟩ := PagePairState.tick_driftInv.{0} hdt
  rw [iterSwaps_add (k₁ := k) (k₂ := 1)]
  rcases h_it : iterSwaps PagePairState.tick k u.st with ⟨s₁, sws₁⟩
  simp only [iterSwaps, List.append_nil]
  rw [h_it] at hut hart
  refine ⟨hwft', hfrt'.trans hfrt, ?_, fun d hd_lt => ?_, ?_, by rw [hst', hpst', hpst], by
      rw [hst', htit']
      exact htit⟩
  · rw [hut', hut]
  · rw [hart' d hd_lt]
    dsimp only [extractPageUnperm]
    have ht_st : extractPagePair L t.mem = s₁ := congrArg PageUnpermState.st hut
    rw [applySwaps_eqOn hart (fun sw hsw =>
      ⟨(hsw' sw hsw).1.trans_le htit, (hsw' sw hsw).2.trans_le htit⟩) hd_lt,
      ← applySwaps_append, ht_st]
  · rw [hst', show slack - (k + 1) = slack - k - 1 from by omega]
    exact hdt'

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
