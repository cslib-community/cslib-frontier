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

Specifically, it defines `pageTickBoundedProg` (cost `≤ 80`) and `pageRunTicksBatchProg`
(cost `≤ 80 * fuel`) atop `PageArenaOpsProg`, certified with `RealizesBounded .exact`
(`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`.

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
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  have hti : L.tailSet ∪ L.itemSet ⊆ R := fun a ha => by
    rcases ha with ha | ha
    · exact hmR (Or.inr ha)
    · exact hR (Or.inr ha)
  have htiW : L.tailSet ∪ L.itemSet ⊆ W := fun a ha => by
    rcases ha with ha | ha
    · exact hW (Or.inl (Or.inr ha))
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
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  have hdR : L.dirSet ⊆ R := fun a ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun a ha => hW (Or.inl (Or.inl (Or.inr ha)))
  unfold pageTickPromoteCommitProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_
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
  unfold pageTickPromoteProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_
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

private theorem pageTickPromoteProg_step_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .promote side jc)
    (hjc : jc < L.pgB) :
    let st := extractPagePair L mem
    st.totalPages * L.pgB ≤ st.tailPhys side jc ∧ st.tailPhys side jc < st.totalItems ∧
    st.totalPages * L.pgB + jc < st.totalItems ∧ jc < st.tailCount side ∧
    st.fullPages false < L.maxPages ∧ st.fullPages true < L.maxPages ∧
    st.totalPages + 2 ≤ L.maxPages ∧ st.totalPages ≤ (L.nCap - 1 - jc) / L.pgB := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hp1_lo : (extractPagePair L mem).totalPages * L.pgB ≤
      (extractPagePair L mem).tailPhys side jc := hps ▸ denseOfCirc_ge _ _ _
  have hp1_hi : (extractPagePair L mem).tailPhys side jc <
      (extractPagePair L mem).totalItems := hv.tail_lt side jc (hjc.trans hjv'.2.1)
  have hp2_hi : (extractPagePair L mem).totalPages * L.pgB + jc <
      (extractPagePair L mem).totalItems := by
    have hti_eq := (extractPagePair L mem).totalItems_eq
    rw [hps] at hti_eq
    cases side <;> omega
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  have htp_sum : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hq01 : (extractPagePair L mem).fullPages false < L.maxPages ∧
      (extractPagePair L mem).fullPages true < L.maxPages := by omega
  have hlim : (extractPagePair L mem).totalPages ≤ (L.nCap - 1 - jc) / L.pgB :=
    (Nat.le_div_iff_mul_le hpg_pos).mpr (by omega)
  exact ⟨hp1_lo, hp1_hi, hp2_hi, hjc.trans hjv'.2.1, hq01.1, hq01.2, htp2, hlim⟩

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
  set u := extractPageUnperm L s.mem
  obtain ⟨hp1_lo, hp1_hi, hp2_hi, hjc_tc, hq0, hq1, htp2, hlim⟩ :=
    pageTickPromoteProg_step_bounds hvL s.mem hv hjv hps hti hj hjc
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hfp := pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)
  have htp := pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side hjc_tc
  have hsw := pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps
    (hp1_hi.trans_le hti) (hp2_hi.trans_le hti)
    (hps ▸ hv.tail_owner _ (hps ▸ hp1_lo) hp1_hi).1
    (hps ▸ hv.tail_owner _ (by
      rw [hps]
      exact Nat.le_add_right _ _) hp2_hi).1
  have h56 : 2 + 54 ≤ 56 := by decide
  have h54 : 7 + (44 + 3) ≤ 54 := by decide
  unfold pageTickPromoteProg
  refine (hfp.call_eq (Set.empty_subset _) ?_).mono h56 fun _ _ h => h
  have hqt : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) =
      (extractPagePair L s.mem).totalPages := rfl
  rw [ite_eq_left ⟨hq0, hq1, hqt ▸ (by omega)⟩, ite_eq_left hjc]
  unfold pageTickPromoteStepProg
  dsimp only
  refine (htp.call_eq (Set.empty_subset _) ?_).mono h54 fun _ _ h => h
  rw [ite_eq_left ⟨by omega, hp1_hi.trans_le hti, hqt ▸ hlim⟩]
  refine hsw.call (S := L.ownedSet) (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have hjc_w : Fits L.w (jc + 1) := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    fits
  refine ((pageWriteJobProg_framedTriple hvL (hfrt1 ▸ hfr) h1_w
    (by cases side <;> first | exact Nat.two_pow_pos _ | exact h1_w) hjc_w
    Set.Subset.rfl).wellFormed hwft1).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun _ t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm => ?_
  refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
  · have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
    rw [hut2, hut1, ht1_st]
    cases side <;> simp [u, extractPageUnperm, decodePageJob]
  · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
      hvL.disjoint_item_meta.symm (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd]
    rfl

private theorem pageTickPromoteProg_commit_extract {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem₀ mem₁ : ℕ → ℕ) {side : Bool} {jc : ℕ}
    (hps : (extractPagePair L mem₀).pageSize = L.pgB)
    (hj : (extractPagePair L mem₀).job = .promote side jc) (hjc : ¬jc < L.pgB)
    (hqs_lt : (extractPagePair L mem₀).fullPages side < L.maxPages)
    (htp_lt : (extractPagePair L mem₀).totalPages < L.maxPages)
    (hqp_p : (extractPagePair L mem₀).totalPages < 2 ^ L.ptrB)
    (hqs_p : (extractPagePair L mem₀).fullPages side < 2 ^ L.ptrB)
    (hut1 : extractPageUnperm L mem₁ =
      ⟨{ extractPagePair L mem₀ with
          fullPages := Function.update (extractPagePair L mem₀).fullPages side
            ((extractPagePair L mem₀).fullPages side + 1)
          tailCount := Function.update (extractPagePair L mem₀).tailCount side
            ((extractPagePair L mem₀).tailCount side - L.pgB)
          tailHead := Function.update (extractPagePair L mem₀).tailHead side
            (((extractPagePair L mem₀).tailHead side + L.pgB) % (4 * L.pgB)) },
        (extractPageUnperm L mem₀).cleanPhase, (extractPageUnperm L mem₀).cleanVp,
        (extractPageUnperm L mem₀).cleanOff⟩) :
    let u := extractPageUnperm L mem₀
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem₁
      (4 * (extractPagePair L mem₀).fullPages side + if side then 1 else 0)
      (extractPagePair L mem₀).totalPages
    let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂
        (4 * (extractPagePair L mem₀).totalPages + 2) (if side then 1 else 0))
      (4 * (extractPagePair L mem₀).totalPages + 3) ((extractPagePair L mem₀).fullPages side)
    extractPageUnperm L m₃ =
      ⟨{ u.st.tickOne.1 with job := .promote side jc }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  have h1_p : (1 : ℕ) < 2 ^ L.ptrB := by
    have := hvL.hpgTail
    have := hvL.hpgB
    omega
  have hsb_bool : ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 := by rintro (_ | _) <;> rfl
  have hust : (extractPageUnperm L mem₀).st = extractPagePair L mem₀ := rfl
  have hpo_st := congrArg PageUnpermState.st
    (extractPageUnperm_writePageOf hvL mem₁ side hqs_lt hqp_p)
  have hm1_st : extractPagePair L mem₁ = _ := congrArg PageUnpermState.st hut1
  dsimp only [extractPageUnperm] at hpo_st hm1_st
  dsimp only
  simp only [← hsb_bool] at hpo_st ⊢
  rw [hust, extractPageUnperm_writeOwner hvL _ htp_lt (by
      cases side
      · exact Nat.pos_of_ne_zero (by positivity)
      · exact h1_p) hqs_p,
    extractPageUnperm_writePageOf hvL _ side hqs_lt hqp_p, hut1, hpo_st, hm1_st]
  have hnot : ¬jc < (extractPagePair L mem₀).pageSize := by
    rw [hps]
    exact hjc
  unfold PagePairState.tickOne
  rw [hj]
  dsimp only
  rw [ite_eq_right hnot]
  dsimp only [PagePairState.commitPromoteState]
  rw [hps]
  congr 1
  congr 1
  · ext s' vp'
    by_cases hs : s' = side <;> by_cases hv : vp' = (extractPagePair L mem₀).fullPages side <;>
      simp [set2, hs, hv]
  · ext P
    by_cases hP : P = (extractPagePair L mem₀).totalPages
    · subst hP
      cases side <;> simp
    · simp [Function.update_of_ne hP]

private def setPageUnpermJob (u : PageUnpermState) (j : PageJob) : PageUnpermState :=
  ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩

private theorem setPageUnpermJob_eq (L : PageArenaLayout) (m : ℕ → ℕ) (j : PageJob) :
    { extractPageUnperm L m with st := { extractPagePair L m with job := j } } =
      setPageUnpermJob (extractPageUnperm L m) j := rfl

private theorem pageTickPromoteProg_commit_bounds {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hv : (extractPagePair L s.mem).Valid)
    (hjv : (extractPagePair L s.mem).JobValid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc) :
    let st := extractPagePair L s.mem
    st.totalPages + 2 ≤ L.maxPages ∧ st.fullPages side < L.maxPages ∧
    st.tailCount side < 4 * L.pgB ∧ st.tailHead side < 4 * L.pgB ∧
    L.pgB ≤ st.tailCount side ∧ st.totalPages < 2 ^ L.ptrB ∧
    (st.tailHead side + L.pgB) % (4 * L.pgB) < 4 * L.pgB ∧ 16 * L.pgB < 2 ^ L.w ∧
    4 * L.maxPages < 2 ^ L.w := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hqs_lt : (extractPagePair L s.mem).fullPages side < L.maxPages := by cases side <;> omega
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  exact ⟨htp2, hqs_lt, hps ▸ hv.tailCount_lt side, hps ▸ hv.tailHead_lt side, hjv'.2.1.le,
    lt_trans (by omega) hvL.hmaxPagesCap, Nat.mod_lt _ (by omega),
    lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le, lt_of_lt_of_le hvL.hmaxPagesCap hvL.pow_ptrB_le⟩

private theorem pageTickPromoteProg_commit_meta {L : PageArenaLayout} {s : Memory.State}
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
  set u := extractPageUnperm L s.mem
  obtain ⟨htp2, hqs_lt, hrs_lt, hths_lt, hge, hqp_p, hmod4, hpg_w, hmp_w⟩ :=
    pageTickPromoteProg_commit_bounds hvL hv hjv hps hti hj
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have hhdr := hfr.1
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  refine ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_).mono
    (by decide : 2 + (2 + (2 + (3 + (4 + (8 + 3))))) ≤ 56) fun _ _ h => h
  rw [show s.mem (L.hdrBase + 3) = (extractPagePair L s.mem).fullPages false from rfl,
    show s.mem (L.hdrBase + 4) = (extractPagePair L s.mem).fullPages true from rfl,
    show (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true =
      (extractPagePair L s.mem).totalPages from rfl,
    ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right hjc]
  unfold pageTickPromoteCommitProg
  dsimp only
  refine (pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 5) (a₂ := L.hdrBase + 6)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 7) (a₂ := L.hdrBase + 8)
      (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_)
  rw [show (if (if side then 1 else 0) = 0 then (extractPagePair L s.mem).fullPages false else
      (extractPagePair L s.mem).fullPages true) =
      (extractPagePair L s.mem).fullPages side by cases side <;> rfl,
    show (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true =
      (extractPagePair L s.mem).totalPages from rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      (extractPagePair L s.mem).tailCount side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7) else s.mem (L.hdrBase + 8)) =
      (extractPagePair L s.mem).tailHead side by cases side <;> rfl,
    ite_eq_left ⟨hqs_lt, hge, by omega, hths_lt⟩]
  refine ((pageWriteSideMetaProg_framedTriple hvL hfr side (by fits)
    (by fits) (by fits) Set.Subset.rfl).wellFormed
    hwf).call (fun _ ha => Or.inl (Or.inl ha)) fun _ t₁ ⟨⟨_, hfrt1, hut1⟩, hwft1⟩ _ => ?_
  refine (pageWritePageOfProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr) hqs_lt
    (fun _ ha => Or.inl (Or.inr ha))).call_eq Set.Subset.rfl ?_
  refine (pageWriteOwnerProg_framedTriple (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwft1)
    hvL (hfrt1 ▸ hfr) (by omega) (fun _ ha => Or.inl (Or.inr ha))).call_eq Set.Subset.rfl ?_
  refine ((pageWriteJobProg_framedTriple hvL (hfrt1 ▸ hfr) h0_w h0_w h0_w
    (fun _ ha => Or.inl (Or.inl ha))).wellFormed (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB)
    (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) (wellFormed_writePacked
      (hvL.hwEq ▸ hvL.hptrB) hwft1)))).mono le_rfl
    fun _ t₄ ⟨⟨hr4, hft4, hut4⟩, hwft4⟩ => ?_
  have hm3 := pageTickPromoteProg_commit_extract hvL s.mem t₁.mem hps hj hjc hqs_lt (by omega)
    hqp_p (lt_trans (by omega) hvL.hmaxPagesCap) hut1
  refine ⟨hr4, hwft4, hft4.trans hfrt1, ?_⟩
  rw [hut4]
  dsimp only [Memory.State.mem, Memory.State.frontier]
  rw [setPageUnpermJob_eq, show (if (if side = true then 1 else 0) = 0 then 0 else 1) =
    if side then 1 else 0 by cases side <;> rfl, hm3]
  dsimp only [u, extractPageUnperm, setPageUnpermJob, PagePairState.tickOne,
    PagePairState.commitPromoteState, decodePageJob]
  rw [hj]
  dsimp only
  rw [ite_eq_right (hps ▸ hjc)]
  rfl

private theorem pageTickPromoteProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 56 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  refine (pageTickPromoteProg_commit_meta hwf hvL hfr hv hjv hps hti hj hjc).weaken
    Set.subset_union_left fun r t ⟨hr, hwft, hft, hut⟩ hm =>
    ⟨hr, hwft, hft, hut, fun d hd => arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos)
      hfr hvL.disjoint_item_meta.symm hm hd⟩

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
  have hdR : L.dirSet ⊆ R := fun a ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun a ha => hW (Or.inl (Or.inl (Or.inr ha)))
  have hiR : L.itemSet ⊆ R := fun a ha => hR (Or.inr ha)
  have hiW : L.itemSet ⊆ W := fun a ha => hW (Or.inr ha)
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageTickDemoteSwapProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      (hmR (Or.inl (Or.inl ⟨by omega, by omega⟩)))).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_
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

private theorem pageTickDemoteSwapProg_step_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteSwap side jc)
    (hjc : jc < L.pgB) :
    let st := extractPagePair L mem
    0 < st.fullPages side ∧ st.fullPages side ≤ L.maxPages ∧
    st.totalPages < L.maxPages ∧ st.pageOf side (st.fullPages side - 1) < L.maxPages ∧
    st.pageOf side (st.fullPages side - 1) * L.pgB + jc < L.nCap ∧
    (st.totalPages - 1) * L.pgB + jc < L.nCap := by
  set st := extractPagePair L mem
  have htp_eq : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hti_eq := st.totalItems_eq
  dsimp only [st] at *
  rw [hps] at hti_eq
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hqs_pos : 0 < (extractPagePair L mem).fullPages side := hjv'.2.1
  have hqs_le : (extractPagePair L mem).fullPages side ≤ L.maxPages := by cases side <;> omega
  have hpdem : (extractPagePair L mem).pageOf side ((extractPagePair L mem).fullPages side - 1) <
      L.maxPages := (hv.page_lt side ((extractPagePair L mem).fullPages side - 1)
        (by omega)).trans_le (by omega)
  have hp1_lt : (extractPagePair L mem).pageOf side ((extractPagePair L mem).fullPages side - 1) *
      L.pgB + jc < L.nCap := by
    have h1 := hv.page_lt side ((extractPagePair L mem).fullPages side - 1) (by omega)
    have := Nat.mul_le_mul_right L.pgB (by omega :
      (extractPagePair L mem).pageOf side ((extractPagePair L mem).fullPages side - 1) + 1 ≤
      (extractPagePair L mem).totalPages)
    rw [Nat.add_mul, Nat.one_mul] at this
    have := hvL.hnCapPages
    omega
  have hp2_lt : ((extractPagePair L mem).totalPages - 1) * L.pgB + jc < L.nCap := by
    have htp_pos : 0 < (extractPagePair L mem).totalPages := by cases side <;> omega
    have : (extractPagePair L mem).totalPages * L.pgB ≤ L.nCap := by omega
    stride_omega
  exact ⟨hqs_pos, hqs_le, by omega, hpdem, hp1_lt, hp2_lt⟩

private theorem pageTickDemoteSwapProg_step_post {L : PageArenaLayout} (hvL : L.Valid L.w)
    (s t₁ t₂ : Memory.State) (hfr : L.inFrontier s.frontier)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : jc < L.pgB)
    (hp1_lt : (extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1) *
      L.pgB + jc < L.nCap)
    (hp2_lt : ((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc < L.nCap)
    (ht1 : t₁ = (Memory.spec 0).clientState s (pageSwapPhysProg (L,
      ((extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1) *
        L.pgB + jc,
      ((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc))))
    (hfrt1 : t₁.frontier = s.frontier)
    (hut2 : extractPageUnperm L t₂.mem = { extractPageUnperm L t₁.mem with
      st := { extractPagePair L t₁.mem with
        job := decodePageJob 2 (if side then 1 else 0) (jc + 1) } })
    (hm : Memory.Modifies L.hdrSet t₁ t₂) :
    let u := extractPageUnperm L s.mem
    extractPageUnperm L t₂.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
    ∀ d < L.nCap, arenaPairAt L t₂.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  have hw := hvL.hw_pos
  have hu1 : extractPageUnperm L t₁.mem = extractPageUnperm L s.mem := ht1 ▸
    extractPageUnperm_of_modifies_disjoint (hvL.hwEq ▸ hw) hfr hvL.disjoint_item_meta
      (rwConfined_pageSwapPhysProg (hvL.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).modifies
  refine ⟨?_, fun d hd => ?_⟩
  · rw [hut2, hu1, show extractPagePair L t₁.mem = extractPagePair L s.mem from
      congrArg PageUnpermState.st hu1]
    dsimp only [extractPageUnperm, PagePairState.tickOne]
    rw [hj]
    cases side <;> simp [decodePageJob, hps, hjc]
  · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hw) (hfrt1 ▸ hfr)
      hvL.disjoint_item_meta.symm (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd,
      ht1, arenaPairAt_pageSwapPhysProg (hvL.hwEq ▸ hw) _ hp1_lt hp2_lt]
    dsimp only [extractPageUnperm]
    unfold PagePairState.tickOne
    rw [hj]
    dsimp only
    rw [ite_eq_left (hps ▸ hjc), hps, applySwaps_cons, applySwaps_nil]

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
  obtain ⟨hqs_pos, hqs_le, htp_lt, hpdem, hp1_lt, hp2_lt⟩ :=
    pageTickDemoteSwapProg_step_bounds hvL s.mem hv hjv hps hti hj hjc
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hw := hvL.hw_pos
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hw.ne'
  have hjc_w : Fits L.w (jc + 1) := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    fits
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  have h41 : 2 + 39 ≤ 41 := by decide
  have h39 : 2 + (32 + 3) ≤ 39 := by decide
  unfold pageTickDemoteSwapProg
  refine ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_).mono
    h41 fun _ _ h => h
  have htp_sum : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have htp_pos : 0 < (extractPagePair L s.mem).totalPages := by cases side <;> omega
  have hq01 : (extractPagePair L s.mem).fullPages false ≤ L.maxPages ∧
      (extractPagePair L s.mem).fullPages true ≤ L.maxPages := by omega
  rw [show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 3) else s.mem (L.hdrBase + 4)) =
      (extractPagePair L s.mem).fullPages side by cases side <;> rfl,
    show s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) =
      (extractPagePair L s.mem).totalPages from rfl,
    ite_eq_left ⟨hq01.1, hq01.2, hqs_pos, htp_pos, by omega⟩]
  refine ((pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
    (by omega)).call_eq (Set.empty_subset _) ?_).mono h39 fun _ _ h => h
  rw [ite_eq_left hpdem, ite_eq_left hjc, ite_eq_left ⟨by omega,
    (Nat.le_div_iff_mul_le hpg_pos).mpr (by omega),
    (Nat.le_div_iff_mul_le hpg_pos).mpr (by omega)⟩]
  refine ((pageSwapPhysProg_framedTriple hwf hvL hfr hp1_lt hp2_lt Set.subset_union_right).call
    (fun _ ha => ha) fun _ t₁ ⟨_, hwft1, ht1⟩ _ => ?_).mono (by decide : 24 + 3 ≤ 32 + 3)
    fun _ _ h => h
  have hfrt1 : t₁.frontier = s.frontier := ht1 ▸
    (rwConfined_pageSwapPhysProg (hvL.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
  have h2_w : Fits L.w 2 := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    fits
  refine ((pageWriteJobProg_framedTriple hvL (hfrt1 ▸ hfr) h2_w
    (by cases side <;> first | exact Nat.two_pow_pos _ | exact h1_w) hjc_w
    Set.Subset.rfl).wellFormed hwft1).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun _ t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm => ?_
  have hp := pageTickDemoteSwapProg_step_post hvL s t₁ t₂ hfr hps hj hjc hp1_lt hp2_lt ht1 hfrt1
    (by cases side <;> exact hut2) hm
  exact ⟨hr2, hwft2, hft2.trans hfrt1, hp.1, hp.2⟩

private theorem pageTickDemoteSwapProg_commit_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteSwap side jc) :
    let st := extractPagePair L mem
    st.fullPages false ≤ L.maxPages ∧ st.fullPages true ≤ L.maxPages ∧
    0 < st.fullPages side ∧ st.totalPages < L.maxPages ∧
    st.pageOf side (st.fullPages side - 1) < L.maxPages ∧ st.totalPages - 1 < L.maxPages ∧
    st.ownerVp (st.pageOf side (st.fullPages side - 1)) < L.maxPages ∧
    st.ownerVp (st.totalPages - 1) < L.maxPages := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have htp_eq : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hq01 : (extractPagePair L mem).fullPages false ≤ L.maxPages ∧
      (extractPagePair L mem).fullPages true ≤ L.maxPages := by omega
  have hqs_pos : 0 < (extractPagePair L mem).fullPages side := hjv'.2.1
  have hpdem : (extractPagePair L mem).pageOf side ((extractPagePair L mem).fullPages side - 1) <
      L.maxPages := (hv.page_lt side _ (by omega)).trans_le (by omega)
  have hv1 : (extractPagePair L mem).ownerVp ((extractPagePair L mem).pageOf side
      ((extractPagePair L mem).fullPages side - 1)) < L.maxPages := by
    have hq0 := hq01.1
    have hq1 := hq01.2
    have := (hv.owner_pageOf side ((extractPagePair L mem).fullPages side - 1) (by omega)).2
    cases side <;> omega
  have hv2 : (extractPagePair L mem).ownerVp ((extractPagePair L mem).totalPages - 1) <
      L.maxPages := by
    have := (hv.pageOf_owner ((extractPagePair L mem).totalPages - 1) (by omega)).1
    cases h_os : (extractPagePair L mem).ownerSide ((extractPagePair L mem).totalPages - 1)
    · rw [h_os] at this
      exact lt_of_lt_of_le this hq01.1
    · rw [h_os] at this
      exact lt_of_lt_of_le this hq01.2
  exact ⟨hq01.1, hq01.2, hqs_pos, by omega, hpdem, by omega, hv1, hv2⟩

private theorem pageTickDemoteSwapProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 41
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  dsimp only
  obtain ⟨hq0, hq1, hqs_pos, htp_lt, hpdem, hplast, hv1, hv2⟩ :=
    pageTickDemoteSwapProg_commit_bounds hvL s.mem hv hjv hps hti hj
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h41 : 2 + (2 + (32 + 3)) ≤ 41 := by decide
  have h3_w : Fits L.w 3 := by
    have := hvL.pow_ptrB_le
    have := hvL.hpgTail
    have := hvL.hpgB
    fits
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  unfold pageTickDemoteSwapProg
  refine ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_).mono
    h41 fun _ _ h => h
  have htp_pos : 0 < (extractPagePair L s.mem).totalPages := by cases side <;> omega
  rw [show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 3) else s.mem (L.hdrBase + 4)) =
      (extractPagePair L s.mem).fullPages side by cases side <;> rfl,
    show s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) =
      (extractPagePair L s.mem).totalPages from rfl,
    ite_eq_left ⟨hq0, hq1, hqs_pos, htp_pos, by omega⟩]
  refine (pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
    (by cases side <;> omega)).call_eq (Set.empty_subset _) ?_
  rw [ite_eq_left hpdem, ite_eq_right hjc]
  refine (pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr hpdem hplast hv1 hv2).call
    (fun _ ha => Or.inl (Or.inl (Or.inr ha))) fun _ t₁ ⟨_, hwft1, hfrt1, hut1⟩ hm1 => ?_
  refine ((pageWriteJobProg_framedTriple hvL (hfrt1 ▸ hfr) h3_w
    (by cases side <;> first | exact h0_w | exact h1_w) h0_w Set.Subset.rfl).wellFormed
    hwft1).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun r t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm => ?_
  refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd =>
    arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr hvL.disjoint_item_meta.symm
      ((hm1.mono fun _ ha => Or.inl (Or.inr ha)).trans (hm.mono fun _ ha => Or.inl (Or.inl ha)))
      hd⟩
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
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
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
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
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
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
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

private theorem pageTickDemoteBuildProg_step_extract {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem₀ mem₃ : ℕ → ℕ) {side : Bool} {jc : ℕ}
    (hps : (extractPagePair L mem₀).pageSize = L.pgB)
    (hj : (extractPagePair L mem₀).job = .demoteBuild side jc) (hjc : jc < L.pgB)
    (hk_lt : ((extractPagePair L mem₀).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB) < 4 * L.pgB)
    (hut3 : extractPageUnperm L mem₃ =
      { extractPageUnperm L (writePacked (L.metaBase + L.offTail) L.ptrB L.w
          (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem₀
            (4 * L.pgB * (if side then 1 else 0) +
              ((extractPagePair L mem₀).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB))
            ((((extractPagePair L mem₀).totalPages - 1) * L.pgB + jc) % (8 * L.pgB)))
          (8 * L.pgB + (((extractPagePair L mem₀).totalPages - 1) * L.pgB + jc) % (8 * L.pgB))
          (2 * (((extractPagePair L mem₀).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB)) +
            if side then 1 else 0)) with
        st := { extractPagePair L (writePacked (L.metaBase + L.offTail) L.ptrB L.w
          (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem₀
            (4 * L.pgB * (if side then 1 else 0) +
              ((extractPagePair L mem₀).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB))
            ((((extractPagePair L mem₀).totalPages - 1) * L.pgB + jc) % (8 * L.pgB)))
          (8 * L.pgB + (((extractPagePair L mem₀).totalPages - 1) * L.pgB + jc) % (8 * L.pgB))
          (2 * (((extractPagePair L mem₀).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB)) +
            if side then 1 else 0)) with
          job := decodePageJob 3 (if (if side then 1 else 0) = 0 then 0 else 1) (jc + 1) } }) :
    let u := extractPageUnperm L mem₀
    extractPageUnperm L mem₃ = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  have hr_lt' : (((extractPagePair L mem₀).totalPages - 1) * L.pgB + jc) % (8 * L.pgB) <
      8 * L.pgB := by
    have := hvL.hpgB
    exact Nat.mod_lt _ (by omega)
  have hsb_bool : ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 := by rintro (_ | _) <;> rfl
  have htr := extractPageUnperm_writeTailRes hvL mem₀ side hk_lt
    (hr_lt'.trans (by
      have := hvL.hpgTail
      omega))
  have htr_st := congrArg PageUnpermState.st htr
  dsimp only [extractPageUnperm] at htr_st
  simp only [hsb_bool] at htr htr_st
  rw [hut3, setPageUnpermJob_eq, show (if (if side then 1 else 0) = 0 then 0 else 1) =
      if side then 1 else 0 by cases side <;> rfl,
    extractPageUnperm_writeTailOwner hvL _ side hr_lt' (hk_lt.trans (by omega)), htr, htr_st]
  dsimp only [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne]
  rw [hj]
  cases side
  on_goal 1 => simp only [Bool.false_eq_true]
  all_goals simp only [hps, hjc, decodePageJob, set2, ↓reduceIte, add_zero,
    PageUnpermState.mk.injEq, PagePairState.mk.injEq, and_self, and_true, true_and]
  all_goals refine ⟨funext fun s' => funext fun k' => ?_, by split_ifs <;> simp_all⟩
  all_goals simp only [Function.update_apply]
  all_goals split_ifs <;> simp_all

private theorem pageTickDemoteBuildProg_step_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteBuild side jc)
    (hjc : jc < L.pgB) :
    let st := extractPagePair L mem
    st.totalPages + 2 ≤ L.maxPages ∧ 0 < st.fullPages side ∧ st.tailHead side < 4 * L.pgB ∧
    (st.tailHead side + 3 * L.pgB + jc) % (4 * L.pgB) < 4 * L.pgB ∧
    ((st.totalPages - 1) * L.pgB + jc) % (8 * L.pgB) < 8 * L.pgB ∧
    0 < st.totalPages ∧ st.totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB ∧ jc < st.totalItems := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  have htp_eq : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hti_eq := hps ▸ (extractPagePair L mem).totalItems_eq
  have htp_pos : 0 < (extractPagePair L mem).totalPages := by cases side <;> omega
  have hlim : (extractPagePair L mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB :=
    (Nat.le_div_iff_mul_le hpg_pos).mpr (by
      have := Nat.mul_le_mul_right L.pgB (by omega :
        (extractPagePair L mem).totalPages - 1 + 1 ≤ (extractPagePair L mem).totalPages)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega)
  have hle := Nat.le_mul_of_pos_left L.pgB htp_pos
  exact ⟨htp2, hjv'.2.1, hps ▸ hv.tailHead_lt side, Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), htp_pos, hlim, by omega⟩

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
  obtain ⟨htp2, hqs_pos, hths, hk_lt, hr_lt, htp_pos, hlim, hjc_ti⟩ :=
    pageTickDemoteBuildProg_step_bounds hvL s.mem hv hjv hps hti hj hjc
  have hhdr := hfr.1
  have hpg_w := lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  unfold pageTickDemoteBuildProg
  refine ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 5) (a₂ := L.hdrBase + 6)
      (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _)
      ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 7) (a₂ := L.hdrBase + 8)
        (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_))).mono
    (by decide : 2 + (2 + (2 + (4 + (4 + 3)))) ≤ 17) fun _ _ h => h
  rw [show s.mem (L.hdrBase + 3) = (extractPagePair L s.mem).fullPages false from rfl,
    show s.mem (L.hdrBase + 4) = (extractPagePair L s.mem).fullPages true from rfl,
    show (if (if side then 1 else 0) = 0 then (extractPagePair L s.mem).fullPages false else
      (extractPagePair L s.mem).fullPages true) =
      (extractPagePair L s.mem).fullPages side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7) else s.mem (L.hdrBase + 8)) =
      (extractPagePair L s.mem).tailHead side by cases side <;> rfl,
    ← htp_eq, ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_left hjc]
  unfold pageTickDemoteBuildStepProg
  dsimp only
  rw [ite_eq_left ⟨hqs_pos, htp_pos, by omega, hths, hjc_ti.trans_le hti, hlim⟩]
  refine (pageWriteTailResProg_framedTriple hwf hvL hfr hk_lt (fun _ ha => Or.inr ha)).call_eq
    Set.Subset.rfl ?_
  refine (pageWriteTailOwnerProg_framedTriple (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf)
    hvL hfr hr_lt (fun _ ha => Or.inr ha)).call_eq Set.Subset.rfl ?_
  refine ((pageWriteJobProg_framedTriple (jk := 3) (js := if side then 1 else 0) (jc := jc + 1)
    hvL (by exact hfr) (by
      have := hvL.hpgB
      dsimp only [Fits]
      omega)
    (by cases side <;> first | exact Nat.two_pow_pos _ | exact Nat.one_lt_two_pow hvL.hw_pos.ne')
    (by
      dsimp only [Fits]
      omega) (fun _ ha => Or.inl (Or.inl ha))).wellFormed
    (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB)
      (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf))).mono le_rfl
    fun _ t₃ ⟨⟨hr3, hft3, hut3⟩, hwft3⟩ =>
    ⟨hr3, hwft3, hft3, pageTickDemoteBuildProg_step_extract hvL s.mem t₃.mem hps hj hjc hk_lt
      (by cases side <;> exact hut3)⟩

private theorem pageTickDemoteBuildProg_commit_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteBuild side jc) :
    let st := extractPagePair L mem
    st.totalPages + 2 ≤ L.maxPages ∧ 0 < st.fullPages side ∧ st.fullPages side < L.maxPages ∧
    st.tailCount side < 4 * L.pgB ∧ st.tailCount side + L.pgB < 4 * L.pgB ∧
    st.tailHead side < 4 * L.pgB ∧
    (st.tailHead side + 3 * L.pgB) % (4 * L.pgB) < 4 * L.pgB ∧
    16 * L.pgB < 2 ^ L.w ∧ 4 * L.maxPages < 2 ^ L.w := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hjv' := hjv
  unfold PagePairState.JobValid at hjv'
  rw [hj, hps] at hjv'
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  have htp_eq : (extractPagePair L mem).totalPages =
      (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
  have hqs_max : (extractPagePair L mem).fullPages side < L.maxPages := by cases side <;> omega
  have hrs_le : (extractPagePair L mem).tailCount side + L.pgB < 4 * L.pgB := by
    have := hjv'.2.2.2.1
    omega
  exact ⟨htp2, hjv'.2.1, hqs_max, hps ▸ hv.tailCount_lt side, hrs_le, hps ▸ hv.tailHead_lt side,
    Nat.mod_lt _ (by omega), lt_of_lt_of_le hvL.hpgTail hvL.pow_ptrB_le,
    lt_of_lt_of_le hvL.hmaxPagesCap hvL.pow_ptrB_le⟩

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
  set u := extractPageUnperm L s.mem
  obtain ⟨htp2, hqs_pos, hqs_max, hqs_lt, hrs_le, hths, hmod4, hpg_w, hmp_w⟩ :=
    pageTickDemoteBuildProg_commit_bounds hvL s.mem hv hjv hps hti hj
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have htp_eq : (extractPagePair L s.mem).totalPages =
      (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
  have h17 : 2 + (2 + (2 + (3 + 3))) ≤ 17 := by decide
  unfold pageTickDemoteBuildProg
  refine ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 3) (a₂ := L.hdrBase + 4)
    (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 5) (a₂ := L.hdrBase + 6)
      (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _)
      ((pageReadScalarPairProg_framedTriple (a₁ := L.hdrBase + 7) (a₂ := L.hdrBase + 8)
        (w := L.w) (s := s) (by omega) (by omega)).call_eq (Set.empty_subset _) ?_))).mono
    h17 fun _ _ h => h
  rw [show s.mem (L.hdrBase + 3) = (extractPagePair L s.mem).fullPages false from rfl,
    show s.mem (L.hdrBase + 4) = (extractPagePair L s.mem).fullPages true from rfl,
    show (if (if side then 1 else 0) = 0 then (extractPagePair L s.mem).fullPages false else
      (extractPagePair L s.mem).fullPages true) =
      (extractPagePair L s.mem).fullPages side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      (extractPagePair L s.mem).tailCount side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7) else s.mem (L.hdrBase + 8)) =
      (extractPagePair L s.mem).tailHead side by cases side <;> rfl,
    ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right hjc]
  unfold pageTickDemoteBuildCommitProg
  dsimp only
  rw [ite_eq_left ⟨hqs_pos, hqs_lt, hrs_le, hths⟩]
  refine ((pageWriteSideMetaProg_framedTriple hvL hfr side (by
      dsimp only [Fits]
      omega)
    (by
      dsimp only [Fits]
      omega)
    (by
      dsimp only [Fits]
      omega) Set.Subset.rfl).wellFormed
    hwf).call (fun _ ha => Or.inl (Or.inl ha)) fun _ t₁ ⟨⟨_, hfrt1, hut1⟩, hwft1⟩ _ => ?_
  refine ((pageWriteJobProg_framedTriple hvL (hfrt1 ▸ hfr) h0_w h0_w h0_w
    (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwft1).mono le_rfl
    fun _ t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ => ⟨hr2, hwft2, hft2.trans hfrt1, ?_⟩
  have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
  rw [hut2, hut1, ht1_st]
  dsimp only [u, extractPageUnperm]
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
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageTickOneProg
  refine Memory.RWConfined.read_bind (hhR 9 (by decide)) (Memory.RWConfined.read_bind
    (hhR 10 (by decide)) (Memory.RWConfined.read_bind (hhR 11 (by decide)) ?_))
  exact Memory.RWConfined.ite (fun _ => rwConfined_pageTickPromoteProg hw hR hW) fun _ =>
    Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteSwapProg hw hR hW) fun _ =>
      Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteBuildProg hw
        (fun _ ha => hR (Or.inl ha)) (fun _ ha => hW (Or.inl ha)))
        (fun _ => Memory.RWConfined.pure _)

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
.exact`, `¬ReadsWidth`, cost `≤ 80`). -/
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

private theorem pageTickOne_step_demote {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ}
    (hdb : (extractPagePair L s.mem).job = .demoteBuild side jc) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickOneProg L) 66 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hj3 : s.mem (L.hdrBase + 9) = 3 ∧
      (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = (if side then 1 else 0) ∧
      jc = s.mem (L.hdrBase + 11) := by
    have : u.st.job = decodePageJob (s.mem (L.hdrBase + 9)) (s.mem (L.hdrBase + 10))
        (s.mem (L.hdrBase + 11)) := rfl
    dsimp only [u, extractPageUnperm] at this
    rw [hdb] at this
    unfold decodePageJob at this
    split_ifs at this
    cases side <;> simp_all
  have h66 : 1 + (1 + (1 + 63)) ≤ 66 := by decide
  have h63 : 17 ≤ 63 := by decide
  unfold pageTickOneProg
  refine (Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
    (Memory.FramedTriple.read_bind (by omega)
      (?_ : Memory.FramedTriple L.w s _ 63 L.ownedSet _)))).mono h66 fun _ _ h => h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj3.1, hj3.2.1, ← hj3.2.2]
  by_cases hjc : jc < L.pgB
  · exact ((pageTickDemoteBuildProg_step_framed hwf hvL hfr hd.valid hd.jobValid hps hti hdb
      hjc).weaken Set.subset_union_left fun _ _ ⟨_, a, b, c⟩ hm => ⟨a, b, c, fun d hd_lt => by
      rw [arenaPairAt_of_modifies_disjoint hw hfr hvL.disjoint_item_meta.symm hm hd_lt]
      dsimp only [u, extractPageUnperm]
      unfold PagePairState.tickOne
      rw [hdb]
      dsimp only
      rw [ite_eq_left (hps ▸ hjc)]
      rfl⟩).mono h63 fun _ _ h => h
  · exact ((pageTickDemoteBuildProg_commit_framed hwf hvL hfr hd.valid hd.jobValid hps hti hdb
      hjc).weaken Set.subset_union_left fun _ _ ⟨_, a, b, c⟩ hm => ⟨a, b, c, fun d hd_lt => by
      rw [arenaPairAt_of_modifies_disjoint hw hfr hvL.disjoint_item_meta.symm hm hd_lt]
      dsimp only [u, extractPageUnperm]
      unfold PagePairState.tickOne
      rw [hdb]
      dsimp only
      rw [ite_eq_right (hps ▸ hjc)]
      rfl⟩).mono h63 fun _ _ h => h

private theorem pageTickOne_step_promote {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hjob : (extractPagePair L s.mem).job = .promote side jc) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickOneProg L) 66 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hv := hd.valid
  have hjv := hd.jobValid
  have h66 : 1 + (1 + (1 + 63)) ≤ 66 := by decide
  have h63 : 56 ≤ 63 := by decide
  have hj1 : s.mem (L.hdrBase + 9) = 1 ∧
      (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = (if side then 1 else 0) ∧
      jc = s.mem (L.hdrBase + 11) := by
    have : (extractPagePair L s.mem).job = decodePageJob (s.mem (L.hdrBase + 9))
        (s.mem (L.hdrBase + 10)) (s.mem (L.hdrBase + 11)) := rfl
    rw [hjob] at this
    unfold decodePageJob at this
    split_ifs at this
    cases side <;> simp_all
  unfold pageTickOneProg
  refine (Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
    (Memory.FramedTriple.read_bind (by omega)
      (?_ : Memory.FramedTriple L.w s _ 63 L.ownedSet _)))).mono h66 fun _ _ h => h
  rw [ite_eq_left hj1.1, hj1.2.1, ← hj1.2.2]
  by_cases hjc : jc < L.pgB
  · exact (pageTickPromoteProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
      h63 fun _ _ ⟨_, a, b, c, d⟩ => ⟨a, b,
        by
          dsimp only [u, extractPageUnperm] at c ⊢
          unfold PagePairState.tickOne
          rw [hjob]
          dsimp only
          rw [ite_eq_left (hps ▸ hjc), hps]
          exact c,
        fun i hi => by
          simpa [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc] using d i hi⟩
  · exact (pageTickPromoteProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
      h63 fun _ _ ⟨_, a, b, c, d⟩ => ⟨a, b,
        by
          dsimp only [u, extractPageUnperm] at c ⊢
          exact c,
        fun i hi => by
          simpa [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc] using d i hi⟩

private theorem pageTickOne_step_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickOneProg L) 66 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hv := hd.valid
  have hjv := hd.jobValid
  have h66 : 1 + (1 + (1 + 63)) ≤ 66 ∧ 1 + (1 + (1 + 0)) ≤ 66 := by decide
  have h63 : 41 ≤ 63 := by decide
  have hjob_eq : decodePageJob (s.mem (L.hdrBase + 9)) (s.mem (L.hdrBase + 10))
      (s.mem (L.hdrBase + 11)) = (extractPagePair L s.mem).job := rfl
  cases hjob : (extractPagePair L s.mem).job with
  | demoteBuild side jc => exact pageTickOne_step_demote hwf hvL hfr hd hps hti hjob
  | promote side jc => exact pageTickOne_step_promote hwf hvL hfr hd hps hti hjob
  | idle =>
    unfold pageTickOneProg
    refine (Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
      (Memory.FramedTriple.read_bind (by omega) ?_))).mono h66.2 fun _ _ h => h
    rw [hjob] at hjob_eq
    unfold decodePageJob at hjob_eq
    have hjk : s.mem (L.hdrBase + 9) ≠ 1 ∧ s.mem (L.hdrBase + 9) ≠ 2 ∧
        s.mem (L.hdrBase + 9) ≠ 3 := by
      split_ifs at hjob_eq
      simp_all
    rw [ite_eq_right hjk.1, ite_eq_right hjk.2.1, ite_eq_right hjk.2.2]
    exact Memory.FramedTriple.pure ⟨hwf, rfl,
      by
        dsimp only [u, extractPageUnperm]
        unfold PagePairState.tickOne
        rw [hjob],
      fun _ _ => by
        dsimp only [u, extractPageUnperm]
        unfold PagePairState.tickOne
        rw [hjob]
        rfl⟩
  | demoteSwap side jc =>
    unfold pageTickOneProg
    refine (Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega)
      (Memory.FramedTriple.read_bind (by omega)
        (?_ : Memory.FramedTriple L.w s _ 63 L.ownedSet _)))).mono h66.1 fun _ _ h => h
    rw [hjob] at hjob_eq
    unfold decodePageJob at hjob_eq
    have hj2 : s.mem (L.hdrBase + 9) = 2 ∧
        (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = (if side then 1 else 0) ∧
        jc = s.mem (L.hdrBase + 11) := by
      split_ifs at hjob_eq
      cases side <;> simp_all
    rw [ite_eq_right (by omega), ite_eq_left hj2.1, hj2.2.1, ← hj2.2.2]
    by_cases hjc : jc < L.pgB
    · exact (pageTickDemoteSwapProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
        h63 fun _ _ ⟨_, a, b, c, d⟩ => ⟨a, b, c, d⟩
    · exact (pageTickDemoteSwapProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
        h63 fun _ _ ⟨_, a, b, c, d⟩ => ⟨a, b,
          by
            dsimp only [u, extractPageUnperm] at c ⊢
            exact c,
          fun i hi => by
            simpa [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc] using d i hi⟩

/-- Framed refinement of `PagePairState.tick` on `L.ownedSet` (bounded by `≤ 80` memory
operations). -/
theorem pageTickBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.st.tick
    Memory.FramedTriple L.w s (pageTickBoundedProg L) 80 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  obtain ⟨hd', hps', _, hti', _⟩ := PagePairState.tick_driftInv.{0} hd
  have hms := PagePairState.maybeStartJob_meta (extractPagePair L s.mem).tickOne.1
  have htick_eq : (extractPagePair L s.mem).tick.1 =
      (extractPagePair L s.mem).tickOne.1.maybeStartJob := rfl
  have hps1 : (extractPagePair L s.mem).tickOne.1.pageSize = L.pgB := by
    rw [← hms.1, ← htick_eq, hps', hps]
  have htc1 : ∀ side, (extractPagePair L s.mem).tickOne.1.tailCount side < 4 * L.pgB :=
    fun side => by
      rw [← hms.2.2.1, ← htick_eq, ← hps, ← hps']
      exact hd'.valid.tailCount_lt side
  have hmp1 : (extractPagePair L s.mem).tickOne.1.totalPages < L.maxPages := by
    have hB : 0 < L.pgB := by
      have := hvL.hpgB
      omega
    have htp2 := totalPages_add_two_le hvL hps hti
    have hti1 : (extractPagePair L s.mem).tickOne.1.totalItems ≤ L.nCap := by
      rw [← hms.2.2.2.2.2, ← htick_eq, hti']
      exact hti
    have htp1 : (extractPagePair L s.mem).tickOne.1.totalPages * L.pgB ≤
        (L.maxPages - 2) * L.pgB := by
      have h1 := (extractPagePair L s.mem).tickOne.1.totalItems_eq
      have := hvL.hnCapPages
      rw [hps1] at h1
      omega
    have := (Nat.mul_le_mul_right_iff hB).mp htp1
    omega
  have h80 : 66 + 14 ≤ 80 := by decide
  unfold pageTickBoundedProg
  refine ((pageTickOne_step_framed hwf hvL hfr hd hps hti).call (c₂ := 14) Set.Subset.rfl
    fun _ t₁ ⟨hwft1, hfrt1, hut1, har1⟩ _ => ?_).mono h80 fun _ _ h => h
  have ht1_eq : extractPagePair L t₁.mem = (extractPagePair L s.mem).tickOne.1 :=
    congrArg PageUnpermState.st hut1
  refine (pageMaybeStartJobProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr)
    (fun s => by
      rw [ht1_eq]
      exact htc1 s)
    (by rw [ht1_eq, hps1])
    (by
      rw [ht1_eq]
      exact hmp1)).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun r t₂ ⟨hr2, hwft2, hft2, hut2⟩ hm => ?_
  refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
  · rw [hut2, hut1]
    rfl
  · rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm
      (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd]
    rfl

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
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 80 * fuel`). -/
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

private theorem iterationSafe_pageTick {w : ℕ} {L : PageArenaLayout} (fuel : ℕ)
    {a : ℕ} {s : Memory.State} (hv : L.Valid w) (hfr : L.inFrontier s.frontier) :
    iterationSafe pageTickIterStepProg
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) w L fuel a s := by
  induction fuel generalizing a s with
  | zero => trivial
  | succ fuel ih =>
    have hfr1 : ((Memory.spec 0).clientState s (pageTickIterStepProg (L, a))).frontier =
        s.frontier := by
      unfold pageTickIterStepProg
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      exact (rwConfined_pageTickBoundedProg (hv.hwEq ▸ hv.hw_pos)
        Set.Subset.rfl Set.Subset.rfl).frontier_eq
    exact ⟨⟨hv, hfr⟩, ih (by
      rw [hfr1]
      exact hfr)⟩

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
    (fun _ ((_, _), fuel) _ _ _ ⟨hv, hfr⟩ => iterationSafe_pageTick fuel hv hfr)
    (fun _ _ => le_rfl)
  realize
  all_goals (
    rcases d with ⟨L, fuel⟩
    dsimp only at h
    first | exact h.1 | exact h.2)

private theorem applySwaps_eqOn {α : Type*} {n : ℕ} {f g : ℕ → α} (hfg : ∀ d < n, f d = g d)
    {sws : List PhysSwap} (hsw : ∀ sw ∈ sws, sw.p₁ < n ∧ sw.p₂ < n) {d : ℕ} (hd : d < n) :
    applySwaps sws f d = applySwaps sws g d := by
  induction sws generalizing f g d with
  | nil => exact hfg d hd
  | cons sw rest ih =>
    have ⟨h1, h2⟩ := hsw sw List.mem_cons_self
    refine ih (fun j hj => ?_) (fun s hs => hsw s (List.mem_cons_of_mem _ hs)) hd
    by_cases hj2 : j = sw.p₂
    · subst hj2
      simp only [PhysSwap.apply_p₂]
      exact hfg _ h1
    · by_cases hj1 : j = sw.p₁
      · subst hj1
        simp only [PhysSwap.apply_p₁]
        exact hfg _ h2
      · simp only [PhysSwap.apply_of_ne _ _ hj1 hj2]
        exact hfg _ hj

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
  refine ((pageTickBoundedProg_framedTriple hwft hvL (hfrt ▸ hfr) hdt hpst htit).call
    Set.Subset.rfl fun _ t' ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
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
