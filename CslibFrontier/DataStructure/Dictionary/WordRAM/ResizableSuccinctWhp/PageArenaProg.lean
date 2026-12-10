/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaUnpermProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Deamortized Virtual Append and PopBack (`PageArenaProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It completes the concurrent two-sided `PageUnpermState`
arena Word-RAM realization atop `PageArenaTickProg`, certifying deamortized virtual append and
pop-back with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`. The top-level program definitions (`pageAppendBoundedProg`,
`pagePopBackBoundedProg`) are kept opaque outside this module. Downstream `SlotIoProg`, `query`, and
the top-level dictionary state live in subsequent modules.

1. **Deamortized virtual append (`pageAppendBoundedProg`, cost `≤ 1328`)** refining
   `PageUnpermState.appendSlot` and writing `(q, v)` to the allocated slot.
2. **Deamortized virtual pop-back (`pagePopBackBoundedProg`, cost `≤ 1370`)** refining
   `PageUnpermState.popBackSlot`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageAppendBoundedProg`,
  `pagePopBackBoundedProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageAppendBounded`,
  `rwConfined_pageAppendBoundedProg`, `pageAppendBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pagePopBackBounded`,
  `rwConfined_pagePopBackBoundedProg`, `pagePopBackBoundedProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem extractPageUnperm_writeTailCount {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) (rv : ℕ) :
    extractPageUnperm L (Function.update mem (L.hdrBase + if side then 6 else 5) rv) =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailCount := Function.update (extractPagePair L mem).tailCount side rv } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout : ∀ {A : Set ℕ}, Disjoint L.hdrSet A → ∀ a ∈ A,
      Function.update mem (L.hdrBase + if side then 6 else 5) rv a = mem a := fun hA a ha =>
    Function.update_of_ne (fun heq => Set.disjoint_right.mp hA ha (by
      rw [heq]
      exact ⟨Nat.le_add_right _ _, by cases side <;> dsimp <;> omega⟩)) _ _
  refine extractPageUnperm_of_sideMeta (fun k _ hk => Function.update_of_ne (by
      cases side <;> dsimp <;> omega) _ _)
    (fun _ hd => readPacked_congr hw (hout hvL.hdisjHdrDir) hd)
    (fun _ ht => readPacked_congr hw (hout hvL.hdisjHdrTail) ht) ?_ ?_ ?_ <;>
    · ext s
      cases side <;> cases s <;> simp [extractPagePair, Function.update]

private def pageRebalanceSyncCleanProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, ph) => do
    pageMaybeStartJobProg L
    pageRunTicksBatchProg (L, 16)
    if ph = 0 then
      pageWriteCleanProg L.hdrBase 0 0 0
    else do
      let jk' ← Memory.read (L.hdrBase + 9)
      let q1' ← Memory.read (L.hdrBase + 4)
      let cvp ← Memory.read (L.hdrBase + 1)
      pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min cvp q1') 0

private theorem rwConfined_pageRebalanceSyncCleanProg {L : PageArenaLayout} {ph : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRebalanceSyncCleanProg (L, ph)) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hmR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageRebalanceSyncCleanProg
  refine Memory.RWConfined.bind_same (rwConfined_pageMaybeStartJobProg hw
    (fun _ ha => hmR (Or.inl ha)) fun _ ha => hW (Or.inl (Or.inl (Or.inl ha)))) ?_
  refine Memory.RWConfined.bind_same (rwConfined_pageRunTicksBatchProg hw hR hW) ?_
  refine Memory.RWConfined.ite (fun _ => rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide))
    (hhW 1 (by decide)) (hhW 12 (by decide))) fun _ =>
    Memory.RWConfined.read_bind (hhR 9 (by decide)) (Memory.RWConfined.read_bind
      (hhR 4 (by decide)) (Memory.RWConfined.read_bind (hhR 1 (by decide))
        (rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
          (hhW 12 (by decide)))))

private theorem realizesBounded_pageRebalanceSyncClean :
    RealizesBounded .exact pageRebalanceSyncCleanProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hms := realizesBounded_pageMaybeStartJob
  have hrt := realizesBounded_pageRunTicksBatch
  have hwc := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, ph⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, hB32⟩ := hv.tailBounds
    have h0_w : 0 < 2 ^ w := Nat.two_pow_pos _
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have hfr1 := (rwConfined_pageMaybeStartJobProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    dsimp only [Fits] at *
    try exact hv
    try exact hfr
    try omega)
  · rw [hfr1]
    exact hfr
  all_goals (
    have hfr2 := (rwConfined_pageRunTicksBatchProg (L := L) (fuel := 16)
      (s := (Memory.spec 0).clientState s (pageMaybeStartJobProg L))
      (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    rw [hfr2, hfr1]
    omega)

private theorem pageRebalanceSyncCleanProg_framed {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem).maybeStartJob slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (ph : ℕ) :
    let u := extractPageUnperm L s.mem
    let wbRes := iterSwaps PagePairState.tick 16 u.st.maybeStartJob
    let u' := if ph = 0 then ⟨wbRes.1, 0, 0, 0⟩
      else ⟨wbRes.1, if wbRes.1.job = .idle then 2 else 1,
        min u.cleanVp (wbRes.1.fullPages true), 0⟩
    Memory.FramedTriple L.w s (pageRebalanceSyncCleanProg (L, ph)) 1300 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = u' ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps wbRes.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hms := PagePairState.maybeStartJob_meta u.st
  have htp := totalPages_add_two_le hvL hps hti
  unfold pageRebalanceSyncCleanProg
  refine ((pageMaybeStartJobProg_framedTriple hwf hvL hfr (fun side => by
      change u.st.tailCount side < 4 * L.pgB
      rw [← (show u.st.pageSize = L.pgB from hps), ← hms.1, ← hms.2.2.1]
      exact hd.valid.tailCount_lt side) hps (by omega)).call (c₂ := 1286)
    (fun _ ha => Or.inl (Or.inl (Or.inl ha))) fun _ t₁ ⟨_, hwft1, hfrt1, hut1⟩ hm1 => ?_).mono
    (by decide) fun _ _ h => h
  have hst1 : extractPagePair L t₁.mem = u.st.maybeStartJob := congrArg PageUnpermState.st hut1
  have hst1' : (extractPageUnperm L t₁.mem).st = u.st.maybeStartJob := hst1
  have hart1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d = arenaPairAt L s.mem d := fun d hd_lt =>
    arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr hvL.disjoint_item_meta.symm
      (hm1.mono fun _ ha => Or.inl (Or.inl ha)) hd_lt
  refine (pageRunTicksBatchProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr) (hst1 ▸ hd)
    (hst1 ▸ hms.1.trans hps) (hst1 ▸ (hms.2.2.2.2.2 ▸ hti)) 16).call (c₂ := 6)
    Set.Subset.rfl fun _ t₂ ⟨_, hwft2, hfrt2, hut2, hart2⟩ _ => ?_
  set wb := (iterSwaps PagePairState.tick 16 u.st.maybeStartJob).1
  have hwbe : extractPagePair L t₂.mem = wb :=
    (congrArg PageUnpermState.st hut2).trans (hst1' ▸ rfl)
  have hart2' : ∀ d < L.nCap, arenaPairAt L t₂.mem d =
      applySwaps (iterSwaps PagePairState.tick 16 u.st.maybeStartJob).2 (arenaPairAt L s.mem) d :=
    fun d hd_lt => (hart2 d hd_lt).trans (hst1' ▸ applySwaps_eqOn hart1 (fun sw h =>
      let hsw := (PagePairState.iterTicks_driftInv.{0} 16 hd).2.2.2.2.2.1 sw h
      ⟨hsw.1.trans_le (hms.2.2.2.2.2 ▸ hti), hsw.2.trans_le (hms.2.2.2.2.2 ▸ hti)⟩) hd_lt)
  by_cases hp0 : ph = 0
  · rw [ite_eq_left hp0, ite_eq_left hp0]
    exact (pageWriteClean_owned_framed (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
      (c := 6) (by decide) hwft2 hvL (hfrt2 ▸ hfrt1 ▸ hfr) (Nat.two_pow_pos _)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mono le_rfl
      fun _ t₃ ⟨hr3, hwft3, hft3, hut3, har3⟩ => ⟨hr3, hwft3, hft3.trans (hfrt2.trans hfrt1),
        hut3.trans (congrArg (fun st => (⟨st, 0, 0, 0⟩ : PageUnpermState)) hwbe),
        fun d hd_lt => (har3 d hd_lt).trans (hart2' d hd_lt)⟩
  · rw [ite_eq_right hp0, ite_eq_right hp0]
    have hhdr2 : L.hdrBase + 14 ≤ t₂.frontier := hfrt2 ▸ hfrt1 ▸ hfr.1
    have hph_w : Fits L.w
        (if t₂.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ t₂.mem (L.hdrBase + 9) then 2 else 1) :=
      lt_of_le_of_lt (by split_ifs <;> omega)
        ((Nat.lt_of_lt_of_le (by decide : 2 < 16)
          (Nat.le_mul_of_pos_right 16 hvL.pgB_pos)).trans hvL.tailBounds.2.1)
    eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
    · iterate 3 framed_triple_step
      refine (pageWriteClean_owned_framed (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
        le_rfl hwft2 hvL (hfrt2 ▸ hfrt1 ▸ hfr) hph_w
        (lt_of_le_of_lt (min_le_left _ _) (hwft2.mem_fits _)) (Nat.two_pow_pos _)).mono le_rfl
        fun _ t₃ ⟨hr3, hwft3, hft3, hut3, har3⟩ =>
          ⟨hr3, hwft3, hft3.trans (hfrt2.trans hfrt1), ?_,
            fun d hd_lt => (har3 d hd_lt).trans (hart2' d hd_lt)⟩
      have hj_iff :=
        (show decodePageJob (t₂.mem (L.hdrBase + 9)) (t₂.mem (L.hdrBase + 10))
          (t₂.mem (L.hdrBase + 11)) = wb.job from hwbe ▸ rfl) ▸
          (decodePageJob_eq_idle_iff _ _ _).symm
      rw [hut3, show t₂.mem (L.hdrBase + 4) = wb.fullPages true from
          congrArg (fun x => x.fullPages true) hwbe,
        show t₂.mem (L.hdrBase + 1) = u.cleanVp by
          change (extractPageUnperm L t₂.mem).cleanVp = u.cleanVp
          rw [hut2, hut1],
        hwbe]
      by_cases hid : wb.job = .idle <;> simp [hid, hj_iff]
    · decide

private def pageRawAppendBodyProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog Unit
  | (L, (sb, (tot, (rs, (ths, (q, v)))))) =>
    if tot < L.nCap ∧ rs < 4 * L.pgB - 1 ∧ ths < 4 * L.pgB then do
      writePairGenProg ((L.pairCfg, tot), (q, v))
      let kNew := (ths + rs) % (4 * L.pgB)
      let resNew := tot % (8 * L.pgB)
      pageWriteTailResProg ((L, (sb, kNew)), resNew)
      pageWriteTailOwnerProg ((L, resNew), (sb, kNew))
      Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs + 1)
    else pure ()

private theorem rwConfined_pageRawAppendBodyProg {L : PageArenaLayout} {sb tot rs ths q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawAppendBodyProg (L, (sb, (tot, (rs, (ths, (q, v))))))) := by
  have htR : L.tailSet ⊆ R := fun a ha => hR (Or.inl (Or.inr ha))
  have htW : L.tailSet ⊆ W := fun a ha => hW (Or.inl (Or.inr ha))
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageRawAppendBodyProg
  refine Memory.RWConfined.ite (fun ⟨h1, _⟩ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_writePairGen hw h1 (fun a ha => hR (Or.inr ha))
    (fun a ha => hW (Or.inr ha))) (Memory.RWConfined.bind_same
    (rwConfined_pageWriteTailResProg hw htR htW) (Memory.RWConfined.bind_same
      (rwConfined_pageWriteTailOwnerProg hw htR htW)
      (Memory.RWConfined.write (by split_ifs <;> exact hhW _ (by omega)))))

private theorem realizesBounded_pageRawAppendBody :
    RealizesBounded .exact pageRawAppendBodyProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_writePairGen
  have hwtr := realizesBounded_pageWriteTailRes
  have hwto := realizesBounded_pageWriteTailOwner
  realize
  all_goals (
    rcases d with ⟨L, sb, tot, rs, ths, q, v⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have hpg_pos := hv.pgB_pos
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try exact hv)
  all_goals try omega
  all_goals try (
    have := hv.hnCapFit
    omega)
  all_goals try (
    have hlt := ResizableSuccinct.wOffV_add_one_lt_packedWords (n := L.nCap)
      (q_bits := L.qBits) (v_bits := L.vBits) hw (by assumption)
    have hitem := hfr.2.2.2
    rw [← hv.hwEq] at hitem
    exact ⟨hw, hv.hwEq, hv.hqBits, hv.hvBits, by
      dsimp only [PageArenaLayout.pairCfg]
      omega⟩)
  all_goals try (
    rw [clientState_writePairGenProg]
    exact hfr)
  all_goals try (
    rw [(rwConfined_pageWriteTailResProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0), clientState_writePairGenProg]
    exact hfr)
  (have := Nat.mod_lt (ths + rs) (by omega : 0 < 4 * L.pgB)
   have := hv.hwEq
   omega)

private def pageRawAppendProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, (q, v))) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let rs := if sb = 0 then rc.1 else rc.2
    let ths := if sb = 0 then th.1 else th.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        pageRawAppendBodyProg (L, (sb, (pageTot + rc.1 + rc.2, (rs, (ths, (q, v))))))
      else pure ()
    else pure ()

private theorem rwConfined_pageRawAppendProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawAppendProg (L, (sb, (q, v)))) := by
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageRawAppendProg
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
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    rwConfined_pageRawAppendBodyProg hw hR hW) (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageRawAppend :
    RealizesBounded .exact pageRawAppendProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hbd := realizesBounded_pageRawAppendBody
  realize
  all_goals (
    rcases d with ⟨L, sb, ⟨q, v⟩⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpg_pos := hv.pgB_pos
    have hdiv_w : L.nCap / L.pgB < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hv.hnCapFit
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try repeat rw [clientResult_pageReadScalarPairProg] at *
    try dsimp only at *
    try exact hv
    try exact hfr)
  all_goals try (
    have hle := Nat.mul_le_mul_right L.pgB
      (by omega : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap / L.pgB)
    have hdiv := hle.trans (Nat.div_mul_le_self L.nCap L.pgB)
    have := hv.hnCapFit
    omega)
  all_goals (
    have := hv.hnCapFit
    omega)

private theorem pageRawAppendBodyProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hr_lt : (extractPagePair L s.mem).tailCount side + 1 < 4 * L.pgB)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    let sb := if side then 1 else 0
    Memory.FramedTriple L.w s
      (pageRawAppendBodyProg (L, (sb, (u.st.totalItems, (u.st.tailCount side,
        (u.st.tailHead side, (q, v))))))) 17 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        (∀ d < L.nCap, arenaPairAt L t.mem d =
          if d = u.st.totalItems then (q, v) else arenaPairAt L s.mem d) := by
  dsimp only
  set u := extractPageUnperm L s.mem
  set st := u.st
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hk_lt := Nat.mod_lt (st.tailHead side + st.tailCount side) (by omega : 0 < 4 * L.pgB)
  have hr_mod := Nat.mod_lt st.totalItems (by omega : 0 < 8 * L.pgB)
  have hwp := writePairGenProg_framedTriple (cfg := L.pairCfg) (n := L.nCap) (d := st.totalItems)
    (q := q) (v := v) hwf hvL.hqBits hvL.hvBits hcap (by
      have hltV := ResizableSuccinct.wOffV_add_one_lt_packedWords
        (n := L.nCap) (q_bits := L.qBits) (v_bits := L.vBits) hw hcap
      have := hfr.2.2.2
      dsimp only [PageArenaLayout.pairCfg] at *
      rw [show st.totalItems = (extractPagePair L s.mem).totalItems from rfl]
      omega)
  dsimp only [PageArenaLayout.pairCfg] at hwp
  dsimp only [pageRawAppendBodyProg]
  rw [ite_eq_left ⟨hcap, Nat.lt_sub_of_add_lt hr_lt, hps ▸ hv.tailHead_lt side⟩]
  refine (hwp.wellFormed hwf).call (c₂ := 9) (fun _ ha => Or.inr ha)
    fun _ t₁ ⟨⟨_, ht1⟩, hwft1⟩ _ => ?_
  have ht1_fr : t₁.frontier = s.frontier := by rw [ht1]
  have hu1 : extractPageUnperm L t₁.mem = u :=
    ht1 ▸ extractPageUnperm_congr hw fun a ha =>
      writePair_outside hw hcap s.mem fun hm => Set.disjoint_left.mp hvL.disjoint_item_meta hm ha
  have ha1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d =
      if d = st.totalItems then (q, v) else arenaPairAt L s.mem d := fun d _ => by
    by_cases heq : d = st.totalItems <;> simp [ht1, arenaPairAt, heq, pairQuotAt_writePair_self hw
      s.mem hq, pairValAt_writePair_self s.mem hv_lt, pairQuotAt_writePair_of_ne hw s.mem,
      pairValAt_writePair_of_ne hw s.mem]
  refine ((?_ : Memory.FramedTriple L.w t₁ _ 9 L.metaSet fun _ t => t.frontier = t₁.frontier ∧
      extractPageUnperm L t.mem = ⟨st.rawAppend side, u.cleanPhase, u.cleanVp,
        u.cleanOff⟩).wellFormed hwft1).weaken (fun _ ha => Or.inl ha) fun _ t₄ ⟨⟨hft4, hu4⟩, hwft4⟩
      hm24 => ⟨rfl, hwft4, hft4.trans ht1_fr, hu4, fun d hd =>
        (arenaPairAt_of_modifies_disjoint hw (ht1_fr ▸ hfr) hvL.disjoint_item_meta.symm hm24
          hd).trans (ha1 d hd)⟩
  refine (pageWriteTailResProg_framedTriple hwft1 hvL (ht1_fr ▸ hfr) hk_lt
    (fun _ ha => Or.inr ha)).call_eq (c₂ := 5) Set.Subset.rfl ?_
  refine (pageWriteTailOwnerProg_framedTriple
    (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwft1)
    hvL (ht1_fr ▸ hfr) hr_mod (fun _ ha => Or.inr ha)).call_eq (c₂ := 1) Set.Subset.rfl ?_
  simp only [show (if (if side then 1 else 0) = 0 then (0 : ℕ) else 1) = if side then 1 else 0 by
      cases side <;> rfl,
    show L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) =
      L.hdrBase + if side then 6 else 5 from by cases side <;> rfl]
  have hfr1 := (ht1_fr ▸ hfr).1
  refine Memory.FramedTriple.write (by cases side <;> dsimp <;> omega)
    ((hr_lt.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos)).trans hvL.tailBounds.2.1)
    (Or.inl (Or.inl ⟨by cases side <;> dsimp <;> omega, by cases side <;> dsimp <;> omega⟩))
    ⟨rfl, ?_⟩
  have hu2 := extractPageUnperm_writeTailRes hvL t₁.mem side hk_lt
    ((hr_mod.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos)).trans hvL.hpgTail)
  rw [hu1, show extractPagePair L t₁.mem = st from congrArg PageUnpermState.st hu1,
    show Bool.rec 0 1 side = if side then 1 else 0 by cases side <;> rfl] at hu2
  let m2 := writePacked (L.metaBase + L.offTail) L.ptrB L.w t₁.mem
    (4 * L.pgB * (if side then 1 else 0) + (st.tailHead side + st.tailCount side) % (4 * L.pgB))
    (st.totalItems % (8 * L.pgB))
  have hu3 := extractPageUnperm_writeTailOwner hvL m2 side (res := st.totalItems % (8 * L.pgB))
    hr_mod (hk_lt.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos))
  rw [show extractPagePair L m2 = (extractPageUnperm L m2).st from rfl, hu2] at hu3
  let m3 := writePacked (L.metaBase + L.offTail) L.ptrB L.w m2
    (8 * L.pgB + st.totalItems % (8 * L.pgB))
    (2 * ((st.tailHead side + st.tailCount side) % (4 * L.pgB)) + if side then 1 else 0)
  have hu4 := extractPageUnperm_writeTailCount hvL m3 side (st.tailCount side + 1)
  rw [show extractPagePair L m3 = (extractPageUnperm L m3).st from rfl, hu3] at hu4
  rw [hu4, PagePairState.rawAppend_eq, PagePairState.ringSlot]
  dsimp only
  rw [(show st.pageSize = L.pgB from hps)]

private theorem pageRawAppendProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hr_lt : (extractPagePair L s.mem).tailCount side + 1 < 4 * L.pgB)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageRawAppendProg (L, (if side then 1 else 0, (q, v)))) 23
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        (∀ d < L.nCap, arenaPairAt L t.mem d =
          if d = u.st.totalItems then (q, v) else arenaPairAt L s.mem d) := by
  dsimp only
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageRawAppendProg
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 21) (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
      (by omega)).call_eq (c₂ := 19) (Set.empty_subset _)
      ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
        (by omega)).call_eq (c₂ := 17) (Set.empty_subset _)
        (?_ : Memory.FramedTriple L.w s _ 17 L.ownedSet _)))).mono (by decide) fun _ _ h => h
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps (Nat.le_of_lt hcap)
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le, htot_eq,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5)
      else s.mem (L.hdrBase + 6)) = (extractPagePair L s.mem).tailCount side from by
      cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7)
      else s.mem (L.hdrBase + 8)) = (extractPagePair L s.mem).tailHead side from by
      cases side <;> rfl]
  exact pageRawAppendBodyProg_framed hwf hvL hfr hv hps hcap side hr_lt hq hv_lt

private def pageRawPopBackProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let rs := if sb = 0 then rc.1 else rc.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        let tot := pageTot + rc.1 + rc.2
        if 0 < rs ∧ 0 < tot ∧ tot ≤ L.nCap then do
          let p₁ ← pageTailPhysBoundedProg (L, (sb, rs - 1))
          pageSwapTailSlotsProg (L, (p₁, tot - 1))
          Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs - 1)
        else pure ()
      else pure ()
    else pure ()

private theorem rwConfined_pageRawPopBackProg {L : PageArenaLayout} {sb : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawPopBackProg (L, sb)) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hmR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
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
  unfold pageRawPopBackProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 3 (by decide)) (hhR 4 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 5 (by decide)) (hhR 6 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageTailPhysBoundedProg hw hmR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  refine Memory.RWConfined.bind_same (rwConfined_pageSwapTailSlotsProg hw hti htiW) ?_
  exact Memory.RWConfined.write (by
    split_ifs
    · exact hhW 5 (by decide)
    · exact hhW 6 (by decide))

private theorem realizesBounded_pageRawPopBack :
    RealizesBounded .exact pageRawPopBackProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have htp := realizesBounded_pageTailPhys
  have hsw := realizesBounded_pageSwapTailSlots
  realize
  all_goals (
    rcases d with ⟨L, sb⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw_pos
    have hpg_pos := hv.pgB_pos
    have hdiv_w : L.nCap / L.pgB < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hv.hnCapFit
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try repeat rw [clientResult_pageReadScalarPairProg] at *
    try dsimp only at *
    try exact hv
    try exact hfr)
  all_goals try (
    have hle := Nat.mul_le_mul_right L.pgB
      (by omega : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap / L.pgB)
    have hdiv := hle.trans (Nat.div_mul_le_self L.nCap L.pgB)
    have := hv.hnCapFit
    omega)
  all_goals try (
    rw [(rwConfined_pageTailPhysBoundedProg (L := L) (hv.hwEq ▸ hw) Set.Subset.rfl).frontier_eq
      (w := 0)]
    exact hfr)
  all_goals try omega
  all_goals (
    split_ifs at *
    omega)

private theorem pageRawPopBackProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) (hr_pos : 0 < (extractPagePair L s.mem).tailCount side) :
    let u := extractPageUnperm L s.mem
    let res := u.st.rawPopBack side
    Memory.FramedTriple L.w s (pageRawPopBackProg (L, if side then 1 else 0)) 56 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  set st := u.st
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hB := hvL.pgB_pos
  have hp1_lo : st.totalPages * L.pgB ≤ st.tailPhys side (st.tailCount side - 1) :=
    hps ▸ denseOfCirc_ge _ _ _
  have hp1_hi : st.tailPhys side (st.tailCount side - 1) < st.totalItems :=
    hv.tail_lt side (st.tailCount side - 1) (Nat.sub_lt hr_pos Nat.one_pos)
  have htot_pos : 0 < st.totalItems := lt_of_le_of_lt (Nat.zero_le _) hp1_hi
  have hp2_lo : st.totalPages * L.pgB ≤ st.totalItems - 1 := by
    have := st.totalItems_eq
    have hps' : st.pageSize = L.pgB := hps
    rw [hps'] at this
    cases side <;> omega
  unfold pageRawPopBackProg
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 54) (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
      (by omega)).call_eq (c₂ := 52) (Set.empty_subset _)
      (?_ : Memory.FramedTriple L.w s _ 52 L.ownedSet _))).mono (by decide) fun _ _ h => h
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hB hps hti
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5)
      else s.mem (L.hdrBase + 6)) = st.tailCount side from by cases side <;> rfl,
    htot_eq, ite_eq_left ⟨hr_pos, htot_pos, hti⟩]
  refine (pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side
    (Nat.sub_lt hr_pos Nat.one_pos)).call_eq (c₂ := 45) (Set.empty_subset _) ?_
  have hps' : st.pageSize = L.pgB := hps
  rw [← hps'] at hp1_lo hp2_lo
  refine (pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps
    (hp1_hi.trans_le hti) ((Nat.sub_lt htot_pos Nat.one_pos).trans_le hti)
    (hps' ▸ (hv.tail_owner _ hp1_lo hp1_hi).1)
    (hps' ▸ (hv.tail_owner _ hp2_lo (Nat.sub_lt htot_pos Nat.one_pos)).1)).call (c₂ := 1)
    (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_
  have hrs_w : Fits L.w (st.tailCount side - 1) := lt_of_le_of_lt (Nat.sub_le _ _)
    (by cases side <;> exact hwf.mem_fits _ : Fits L.w (st.tailCount side))
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hhdr
  rw [show L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) =
      L.hdrBase + if side then 6 else 5 from by cases side <;> rfl]
  refine ((Memory.FramedTriple.write (S := L.hdrSet)
    (Q := fun _ t => t = ⟨Function.update t₁.mem (L.hdrBase + if side then 6 else 5)
      (st.tailCount side - 1), t₁.frontier⟩)
    (by cases side <;> dsimp <;> omega) hrs_w
    ⟨by cases side <;> dsimp <;> omega, by cases side <;> dsimp <;> omega⟩
    rfl).wellFormed hwft1).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun _ t₂ ⟨ht2, hwft2⟩ hm2 => ⟨rfl, hwft2, by rw [ht2, hfrt1], ?_, fun d hd_lt => ?_⟩
  · have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
    rw [ht2, extractPageUnperm_writeTailCount hvL t₁.mem side (st.tailCount side - 1),
      hut1, ht1_st, PagePairState.rawPopBack_eq]
  · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
      hvL.hdisjHdrItem hm2 hd_lt, PagePairState.rawPopBack_eq]
    exact har1 d hd_lt

/-- Deamortized virtual append refining `PageUnpermState.appendSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1328` memory operations). -/
def pageAppendBoundedProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, qv)) => do
    pageRawAppendProg (L, (sb, qv))
    let ph ← Memory.read (L.hdrBase + 0)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ coff = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else
      pure ()

/-- Read/write confinement of `pageAppendBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageAppendBoundedProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageAppendBoundedProg (L, (sb, (q, v)))) := by
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageAppendBoundedProg
  refine Memory.RWConfined.bind_same (rwConfined_pageRawAppendProg hw hR hW) ?_
  refine Memory.RWConfined.read_bind (hhR 0 (by decide)) (Memory.RWConfined.read_bind
    (hhR 12 (by decide)) ?_)
  exact Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW)
    (fun _ => Memory.RWConfined.pure _)

/-- Exact width-oblivious Word-RAM realization of `pageAppendBoundedProg`. -/
theorem realizesBounded_pageAppendBounded :
    RealizesBounded .exact pageAppendBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hra := realizesBounded_pageRawAppend
  have hrb := realizesBounded_pageRebalanceSyncClean
  realize
  all_goals (
    rcases d with ⟨L, sb, ⟨q, v⟩⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, _, _, hB32⟩ := hv.tailBounds
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have h1 := (rwConfined_pageRawAppendProg (L := L) (sb := sb) (q := q) (v := v)
      (hv.hwEq ▸ hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    dsimp only [Fits] at *
    first
      | exact hv
      | exact hfr
      | (rw [h1]
         exact hfr)
      | omega)

private theorem appendSlot_wbRes (u : PageUnpermState) (side : Bool)
    (hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) :
    let wb := u.st.stepAppend side
    u.appendSlot side = (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩ else
      ⟨wb.1, if wb.1.job = .idle then 2 else 1,
        min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2) := by
  rw [PageUnpermState.appendSlot_def]
  rcases hbr with h0 | h1 | ⟨h2, hc0⟩ <;> simp [*]

private theorem popBackSlot_wbRes (u : PageUnpermState) (side : Bool)
    (hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) :
    let wb := u.st.stepPopBack side
    u.popBackSlot side = (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩ else
      ⟨wb.1, if wb.1.job = .idle then 2 else 1,
        min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2) := by
  rw [PageUnpermState.popBackSlot_def]
  rcases hbr with h0 | h1 | ⟨h2, hc0⟩ <;> simp [*]

/-- `Memory.FramedTriple` specification for `pageAppendBoundedProg` (`cost ≤ 1328` memory
operations, modifies at most `L.ownedSet`). -/
theorem pageAppendBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    let res := u.appendSlot side
    Memory.FramedTriple L.w s (pageAppendBoundedProg (L, (if side then 1 else 0, (q, v)))) 1328
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps res.2 (fun p => if p = u.st.totalItems then (q, v)
            else arenaPairAt L s.mem p) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hr_lt := hps ▸ hi.tailCount_succ_lt hph_lt side
  unfold pageAppendBoundedProg
  refine ((pageRawAppendProg_framed hwf hvL hfr hi.valid hps hcap side hr_lt hq hv_lt).call
    (c₂ := 1302) Set.Subset.rfl fun _ t₁ ⟨_, hwft1, hfrt1, hut1, hat1⟩ _ => ?_).mono (by decide)
    fun _ _ h => h
  have hph1 : t₁.mem (L.hdrBase + 0) = u.cleanPhase := by
    change (extractPageUnperm L t₁.mem).cleanPhase = u.cleanPhase
    rw [hut1]
  have hco1 : t₁.mem (L.hdrBase + 12) = u.cleanOff := by
    change (extractPageUnperm L t₁.mem).cleanOff = u.cleanOff
    rw [hut1]
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hhdr
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · framed_triple_step
    framed_triple_step
    rw [hph1, hco1]
    by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
    · have hwb := hi.wb_boundary (by omega)
      obtain ⟨hd_ms, _, _, hti_r⟩ := PagePairState.rawAppend_driftInv hwb side
      have hst1 : extractPagePair L t₁.mem = u.st.rawAppend side := congrArg PageUnpermState.st hut1
      have hps1 : (extractPagePair L t₁.mem).pageSize = L.pgB := by
        rw [hst1, (PagePairState.rawAppend_valid_spec hi.valid (hps ▸ hr_lt)).2.2.1]
        exact hps
      have hti1 : (extractPagePair L t₁.mem).totalItems ≤ L.nCap := by
        rw [hst1, hti_r]
        exact hcap
      have hst1' : (extractPageUnperm L t₁.mem).st = u.st.rawAppend side := hst1
      have hcvp1 : (extractPageUnperm L t₁.mem).cleanVp =
          (extractPageUnperm L s.mem).cleanVp := by rw [hut1]
      rw [ite_eq_left (by omega)]
      have hsync := pageRebalanceSyncCleanProg_framed hwft1 hvL (hfrt1 ▸ hfr) (hst1 ▸ hd_ms)
        hps1 hti1 u.cleanPhase
      refine hsync.mono le_rfl fun _ t₂ ⟨hr2, hwft2, hft2, hut2, hat2⟩ => ?_
      refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd_lt => ?_⟩
      · rw [hut2, hst1', hcvp1, appendSlot_wbRes u side hbr, PagePairState.stepAppend_eq]
      · rw [hat2 d hd_lt, hst1', appendSlot_wbRes u side hbr, PagePairState.stepAppend_eq]
        have hms_ti : (u.st.rawAppend side).maybeStartJob.totalItems ≤ L.nCap := by
          rw [(PagePairState.maybeStartJob_meta _).2.2.2.2.2, hti_r]
          exact hcap
        exact applySwaps_eqOn hat1 (fun sw hsw =>
          ⟨((PagePairState.iterTicks_driftInv.{0} 16 hd_ms).2.2.2.2.2.1 sw hsw).1.trans_le hms_ti,
           ((PagePairState.iterTicks_driftInv.{0} 16 hd_ms).2.2.2.2.2.1 sw hsw).2.trans_le hms_ti⟩)
          hd_lt
    · rw [ite_eq_right (by omega)]
      refine (Memory.FramedTriple.pure ⟨rfl, hwft1, hfrt1, ?_, fun d hd_lt => ?_⟩).mono
        (Nat.zero_le _) fun _ _ h => h
      · rw [hut1, PageUnpermState.appendSlot_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [PageUnpermState.appendSlot_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), applySwaps_nil, hat1 d hd_lt]
  · decide

/-- Deamortized virtual popBack refining `PageUnpermState.popBackSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1370` memory operations). -/
def pagePopBackBoundedProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    pageRawPopBackProg (L, sb)
    let ph ← Memory.read (L.hdrBase + 0)
    let co ← pageReadScalarPairProg (L.hdrBase + 1, L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ co.2 = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else if ph = 2 then
      pure ()
    else do
      let r1New ← Memory.read (L.hdrBase + 6)
      pageWriteCleanProg L.hdrBase ph (min co.1 r1New) 0

/-- Read/write confinement of `pagePopBackBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pagePopBackBoundedProg {L : PageArenaLayout} {sb : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pagePopBackBoundedProg (L, sb)) := by
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk =>
    hR (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pagePopBackBoundedProg
  refine Memory.RWConfined.bind_same (rwConfined_pageRawPopBackProg hw hR hW) ?_
  refine Memory.RWConfined.read_bind (hhR 0 (by decide)) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 1 (by decide)) (hhR 12 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW)
    fun _ => Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ => ?_
  exact Memory.RWConfined.read_bind (hhR 6 (by decide))
    (rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
      (hhW 12 (by decide)))

/-- Exact width-oblivious Word-RAM realization of `pagePopBackBoundedProg`. -/
theorem realizesBounded_pagePopBackBounded :
    RealizesBounded .exact pagePopBackBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageRawPopBack
  have hsp := realizesBounded_pageReadScalarPair
  have hrb := realizesBounded_pageRebalanceSyncClean
  have hwc := realizesBounded_pageWriteScalarTriple
  have hraw : RealizesBounded .exact pagePopBackBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, sb) s => (L.Valid w ∧ L.inFrontier s.frontier) ∧
        Memory.WellFormed w ((Memory.spec 0).clientState s (pageRawPopBackProg (L, sb))))
      (fun _ _ => 0) := by
    realize
    all_goals (
      rcases d with ⟨L, sb⟩
      obtain ⟨⟨hv, hfr⟩, hwf1⟩ := h
      have hw := hv.hw_pos
      have hfr_w := hmem.frontier_fits
      have hhdr := hfr.1
      have h0_w : 0 < 2 ^ w := Nat.two_pow_pos _
      have h1 := (rwConfined_pageRawPopBackProg (L := L) (sb := sb) (hv.hwEq ▸ hw)
        Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
      dsimp only [Fits] at *
      try repeat rw [clientState_pageReadScalarPairProg] at *
      first
        | exact hv
        | exact hfr
        | (rw [h1]
           exact hfr)
        | omega)
  refine hraw.consequence_work (fun w ⟨L, sb⟩ s _ hmem hv ⟨hvL, hfr⟩ => ?_)
    (fun _ _ _ _ _ _ _ => le_rfl)
  unfold pagePopBackBoundedProg at hv
  dsimp only at hv
  rw [Realization.validHistory_bind'] at hv
  have hwf1 := hmem.run hv.1
  rw [StateTransitionSpec.run_runClient, Realization.clientState_width] at hwf1
  exact ⟨⟨hvL, hfr⟩, hwf1⟩

/-- `Memory.FramedTriple` specification for `pagePopBackBoundedProg` (`cost ≤ 1370` memory
operations, modifies at most `L.ownedSet`). -/
theorem pagePopBackBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool)
    (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    (hpos : 0 < (extractPagePair L s.mem).virtLen side) :
    let u := extractPageUnperm L s.mem
    let res := u.popBackSlot side
    Memory.FramedTriple L.w s (pagePopBackBoundedProg (L, if side then 1 else 0)) 1370 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  unfold pagePopBackBoundedProg
  refine ((pageRawPopBackProg_framed hwf hvL hfr hi.valid hps hti side
    (hi.tailCount_pos_of_virtLen hph_lt hpos)).call (c₂ := 1303)
    Set.Subset.rfl fun _ t₁ ⟨_, hwft1, hfrt1, hut1, hat1⟩ _ => ?_).mono (by decide)
    fun _ _ h => h
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hfr.1
  have hst1 : extractPagePair L t₁.mem = (u.st.rawPopBack side).1 :=
    congrArg PageUnpermState.st hut1
  have hst1' : (extractPageUnperm L t₁.mem).st = (u.st.rawPopBack side).1 := hst1
  refine (Memory.FramedTriple.read_bind (c := 1302) (by omega)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := t₁) (by omega) (by omega)).call_eq
      (c₂ := 1300) (Set.empty_subset _) ?_)).mono (by decide : 1 + 1302 ≤ 1303) fun _ _ h => h
  rw [show t₁.mem (L.hdrBase + 0) = u.cleanPhase from congrArg PageUnpermState.cleanPhase hut1,
    show (t₁.mem (L.hdrBase + 1), t₁.mem (L.hdrBase + 12)) = (u.cleanVp, u.cleanOff) from
      Prod.ext (congrArg PageUnpermState.cleanVp hut1) (congrArg PageUnpermState.cleanOff hut1)]
  by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
  · obtain ⟨hd_ms, hps1, _, _, hti_r, _⟩ :=
      PagePairState.rawPopBack_driftInv.{0} (hi.wb_boundary (by omega)) hpos
    rw [ite_eq_left hbr]
    refine (pageRebalanceSyncCleanProg_framed hwft1 hvL (hfrt1 ▸ hfr) (hst1 ▸ hd_ms)
      (hst1 ▸ hps1.trans hps)
      (hst1 ▸ (hti_r ▸ Nat.le_trans (Nat.sub_le _ _) hti)) u.cleanPhase).mono
      le_rfl fun _ t₂ ⟨hr2, hwft2, hft2, hut2, hat2⟩ =>
        ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd_lt => ?_⟩
    · rw [hut2, hst1', show (extractPageUnperm L t₁.mem).cleanVp = u.cleanVp by rw [hut1],
        popBackSlot_wbRes u side hbr, PagePairState.stepPopBack_eq]
    · rw [hat2 d hd_lt, hst1', popBackSlot_wbRes u side hbr, PagePairState.stepPopBack_eq,
        applySwaps_append]
      have hms_ti : (u.st.rawPopBack side).1.maybeStartJob.totalItems ≤ L.nCap :=
        (le_of_eq (PagePairState.maybeStartJob_meta _).2.2.2.2.2).trans
          (hti_r ▸ (Nat.sub_le _ _).trans hti)
      exact applySwaps_eqOn hat1 (fun sw h =>
        let hsw := (PagePairState.iterTicks_driftInv.{0} 16 hd_ms).2.2.2.2.2.1 sw h
        ⟨hsw.1.trans_le hms_ti, hsw.2.trans_le hms_ti⟩) hd_lt
  · rw [ite_eq_right hbr]
    have hp0 : u.cleanPhase ≠ 0 := fun h => hbr (Or.inl h)
    have hp1 : u.cleanPhase ≠ 1 := fun h => hbr (Or.inr (Or.inl h))
    simp only [PageUnpermState.popBackSlot_def, hp0, hp1, false_or, ite_false]
    by_cases hp2 : u.cleanPhase = 2
    · rw [ite_eq_left hp2]
      have hco_ne : u.cleanOff ≠ 0 := fun h => hbr (Or.inr (Or.inr ⟨hp2, h⟩))
      exact Memory.FramedTriple.pure ⟨trivial, hwft1, hfrt1,
        by simp [u, hut1, hp2, hco_ne], fun d hd_lt => by simp [u, hp2, hco_ne, hat1 d hd_lt]⟩
    · rw [ite_eq_right hp2]
      simp only [hp2, false_and, ite_false]
      refine (Memory.FramedTriple.read_bind (c := 3) (by omega)
        ((pageWriteClean_owned_framed (fun _ ha => Or.inl (Or.inl (Or.inl ha))) le_rfl
          hwft1 hvL (hfrt1 ▸ hfr) (show Fits L.w u.cleanPhase from hwf.mem_fits _)
          (lt_of_le_of_lt (min_le_right _ _) (hwft1.mem_fits _))
          (Nat.two_pow_pos _)).mono le_rfl fun _ t₂ ⟨_, hwft2, hft2, hut2, har2⟩ =>
          ⟨trivial, hwft2, hft2.trans hfrt1, ?_, fun d hd_lt => ?_⟩)).mono
        (by decide : 3 + 1 ≤ 1300) fun _ _ h => h
      · rw [hut2, hst1, show t₁.mem (L.hdrBase + 6) = (u.st.rawPopBack side).1.tailCount true from
          congrArg (fun x => x.st.tailCount true) hut1]
      · exact (har2 d hd_lt).trans (hat1 d hd_lt)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
