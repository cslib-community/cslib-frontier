/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg

/-!
# In-Place Page-Arena Unpermutation (`PageArenaUnpermProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It implements the 4-stage in-place `PageUnpermState`
unpermutation operations atop `PageArenaTickProg`, certifying all programs with
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`. The
program definitions (`pageBeginUnpermBoundedProg`, `pageUnpermStepBoundedProg`,
`pageRunUnpermBatchProg`) are kept opaque outside this module. Concurrent `appendSlot` and
`popBackSlot` operations, `SlotIoProg`, `query`, and the top-level dictionary state live downstream.

1. `pageBeginUnpermBoundedProg` (cost `≤ 10` memory operations): refines
   `PageUnpermState.beginUnperm`.
2. `pageUnpermStepBoundedProg` (cost `≤ 100` memory operations): refines
   `PageUnpermState.unpermStep`.
3. `pageRunUnpermBatchProg` (cost `≤ 100 * fuel` memory operations): refines
   `iterSwaps PageUnpermState.unpermStep fuel`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageBeginUnpermBoundedProg`,
  `pageUnpermStepBoundedProg`, `pageRunUnpermBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageBeginUnperm`,
  `rwConfined_pageBeginUnpermBoundedProg`, `pageBeginUnpermBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageUnpermStep`,
  `rwConfined_pageUnpermStepBoundedProg`, `pageUnpermStepBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageRunUnpermBatch`,
  `rwConfined_pageRunUnpermBatchProg`, `pageRunUnpermBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem fits_of_lt_tail {L : PageArenaLayout} (hv : L.Valid L.w) {k : ℕ}
    (hk : k < 16 * L.pgB) : Fits L.w k :=
  hk.trans hv.tailBounds.2.1

private def pageWriteCleanProg (hb ph cvp coff : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 0, (hb + 1, hb + 12)), (ph, (cvp, coff)))

private theorem decodePageJob_eq_idle_iff (a b c : ℕ) :
    decodePageJob a b c = .idle ↔ a = 0 ∨ 4 ≤ a := by
  unfold decodePageJob
  split_ifs <;> simp_all
  omega

private theorem extractPageUnperm_writeClean {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (ph cvp coff : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 0) ph) (L.hdrBase + 1) cvp) (L.hdrBase + 12) coff
    extractPageUnperm L m' = ⟨extractPagePair L mem, ph, cvp, coff⟩ := by
  let m' := Function.update (Function.update (Function.update mem
    (L.hdrBase + 0) ph) (L.hdrBase + 1) cvp) (L.hdrBase + 12) coff
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout : ∀ {A : Set ℕ}, Disjoint L.hdrSet A → ∀ a ∈ A, m' a = mem a := fun hA a ha => by
    have hno : ∀ k < 14, a ≠ L.hdrBase + k := fun k hk heq =>
      Set.disjoint_right.mp hA ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    have h12 := hno 12 (by decide)
    have h1 := hno 1 (by decide)
    have h0 := hno 0 (by decide)
    dsimp only [m']
    update_simp
  have hst : extractPagePair L m' = extractPagePair L mem := by
    have hne : ∀ k, 2 ≤ k → k ≤ 11 → m' (L.hdrBase + k) = mem (L.hdrBase + k) := fun k hk1 hk2 => by
      have h12 : L.hdrBase + k ≠ L.hdrBase + 12 := by omega
      have h1 : L.hdrBase + k ≠ L.hdrBase + 1 := by omega
      have h0 : L.hdrBase + k ≠ L.hdrBase + 0 := by omega
      dsimp only [m']
      update_simp
    have hdir : ∀ {idx}, idx < 4 * L.maxPages →
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m' idx =
          readPacked (L.metaBase + L.offDir) L.ptrB L.w mem idx :=
      fun h => readPacked_congr hw (hout hvL.hdisjHdrDir) h
    have htail : ∀ {idx}, idx < 16 * L.pgB →
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m' idx =
          readPacked (L.metaBase + L.offTail) L.ptrB L.w mem idx :=
      fun h => readPacked_congr hw (hout hvL.hdisjHdrTail) h
    unfold extractPagePair
    congr 1
    · exact hne 2 (by decide) (by decide)
    all_goals first
      | (ext side
         cases side <;> exact hne _ (by decide) (by decide))
      | (unfold decodePageJob
         rw [hne 9 (by decide) (by decide), hne 10 (by decide) (by decide),
           hne 11 (by decide) (by decide)])
      | (ext _ _
         split_ifs <;> first | exact hdir (by cases ‹Bool› <;> dsimp only <;> omega) | rfl)
      | (ext _
         split_ifs <;> first
           | exact congrArg (fun v => decide (v ≠ 0)) (hdir (by omega)) | rfl)
      | (ext _
         split_ifs <;> first | exact hdir (by omega) | rfl)
      | (ext _ _
         split_ifs <;> first | exact htail (by cases ‹Bool› <;> dsimp only <;> omega) | rfl)
      | (ext _
         split_ifs <;> first
           | exact congrArg (fun v => decide (v % 2 = 1)) (htail (by omega)) | rfl)
      | (ext _
         split_ifs <;> first | exact congrArg (· / 2) (htail (by omega)) | rfl)
  have h1_12 : L.hdrBase + 1 ≠ L.hdrBase + 12 := by omega
  have h0_12 : L.hdrBase + 0 ≠ L.hdrBase + 12 := by omega
  have h0_1 : L.hdrBase + 0 ≠ L.hdrBase + 1 := by omega
  dsimp only [extractPageUnperm]
  rw [hst]
  update_simp

private theorem pageWriteCleanProg_framedTriple {L : PageArenaLayout} {ph cvp coff : ℕ}
    {S : Set ℕ} {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hph : Fits L.w ph) (hcvp : Fits L.w cvp) (hcoff : Fits L.w coff) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteCleanProg L.hdrBase ph cvp coff) 3 S
      fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨extractPagePair L s.mem, ph, cvp, coff⟩ :=
  (pageWriteScalarTripleProg_framedTriple
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    (hfr.mem_owned_lt (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))))
    hph hcvp hcoff (hsub ⟨Nat.le_add_right _ _, by omega⟩)
    (hsub ⟨Nat.le_add_right _ _, by omega⟩) (hsub ⟨Nat.le_add_right _ _, by omega⟩)).mono
    le_rfl fun _ _ ⟨hr, ht⟩ => by
      subst ht
      exact ⟨hr, rfl, extractPageUnperm_writeClean hvL s.mem ph cvp coff⟩

private theorem pageWriteClean_owned_framed {L : PageArenaLayout} {s : Memory.State}
    {ph cvp coff c : ℕ} (hc : 3 ≤ c) (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hph : Fits L.w ph) (hcvp : Fits L.w cvp)
    (hcoff : Fits L.w coff) :
    let st := extractPagePair L s.mem
    Memory.FramedTriple L.w s (pageWriteCleanProg L.hdrBase ph cvp coff) c L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨st, ph, cvp, coff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hwc := (pageWriteCleanProg_framedTriple hvL hfr hph hcvp hcoff
    (S := L.hdrSet) Set.Subset.rfl).wellFormed hwf
  refine (hwc.weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun r t ⟨⟨hr, hft, hut⟩, hwft⟩ hm => ⟨hr, hwft, hft, by rw [hut], fun d hd => by
      rw [arenaPairAt_of_modifies_disjoint hw hfr hvL.disjoint_item_meta.symm
        (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd]⟩).mono hc fun _ _ h => h

/-! ## In-Place Unpermutation (`beginUnperm`, `unpermStep`, `runUnpermBatch`) -/

/-- Begin in-place unpermutation once `cleanPhase = 0` and `virtLen false = 0`, refining
`PageUnpermState.beginUnperm` (`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 10` memory
operations). -/
def pageBeginUnpermBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let fp0 ← Memory.read (L.hdrBase + 3)
    let rc0 ← Memory.read (L.hdrBase + 5)
    let jk ← Memory.read (L.hdrBase + 9)
    if ph = 0 ∧ fp0 = 0 ∧ rc0 = 0 then
      pageWriteCleanProg L.hdrBase (if jk = 0 ∨ 4 ≤ jk then 2 else 1) 0 0
    else
      pure ()

theorem rwConfined_pageBeginUnpermBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hR : L.hdrSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageBeginUnpermBoundedProg L) := by
  have hhR : ∀ k < 14, L.hdrBase + k ∈ R := fun k hk => hR ⟨Nat.le_add_right _ _, by omega⟩
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk => hW ⟨Nat.le_add_right _ _, by omega⟩
  unfold pageBeginUnpermBoundedProg
  refine Memory.RWConfined.read_bind (hhR 0 (by decide)) (Memory.RWConfined.read_bind
    (hhR 3 (by decide)) (Memory.RWConfined.read_bind (hhR 5 (by decide))
      (Memory.RWConfined.read_bind (hhR 9 (by decide)) ?_)))
  exact Memory.RWConfined.ite (fun _ => rwConfined_pageWriteScalarTripleProg
    (hhW 0 (by decide)) (hhW 1 (by decide)) (hhW 12 (by decide)))
    (fun _ => Memory.RWConfined.pure _)

theorem realizesBounded_pageBeginUnperm :
    RealizesBounded .exact pageBeginUnpermBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwc := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with L
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, _⟩ := hv.tailBounds
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    dsimp only [Fits] at *
    omega)

theorem pageBeginUnpermBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hps : (extractPagePair L s.mem).pageSize = L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageBeginUnpermBoundedProg L) 10 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = u.beginUnperm ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have h2_w : Fits L.w 2 := fits_of_lt_tail hvL (by
    have := hvL.pgB_pos
    omega)
  have hvl0 : s.mem (L.hdrBase + 3) = 0 ∧ s.mem (L.hdrBase + 5) = 0 ↔
      u.st.virtLen false = 0 := by
    unfold PagePairState.virtLen
    change _ ↔ s.mem (L.hdrBase + 3) * u.st.pageSize + s.mem (L.hdrBase + 5) = 0
    have hps' : u.st.pageSize = L.pgB := hps
    rw [hps']
    refine ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], fun hsum => ?_⟩
    have h1 := (Nat.mul_eq_zero.mp (by omega : s.mem (L.hdrBase + 3) * L.pgB = 0)).resolve_right
      hvL.pgB_pos.ne'
    exact ⟨h1, by simpa [h1] using hsum⟩
  unfold pageBeginUnpermBoundedProg
  rw [PageUnpermState.beginUnperm_def]
  dsimp only
  by_cases hc : s.mem (L.hdrBase + 0) = 0 ∧ s.mem (L.hdrBase + 3) = 0 ∧
      s.mem (L.hdrBase + 5) = 0
  · have hc' : u.cleanPhase = 0 ∧ u.st.virtLen false = 0 := ⟨hc.1, hvl0.mp hc.2⟩
    have hj_iff : (s.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ s.mem (L.hdrBase + 9)) ↔ u.st.job = .idle :=
      (decodePageJob_eq_idle_iff _ _ _).symm
    have hjk_fit :
        Fits L.w (if s.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ s.mem (L.hdrBase + 9) then 2 else 1) := by
      split_ifs <;> assumption
    have hwc := (pageWriteCleanProg_framedTriple hvL hfr hjk_fit h0_w h0_w
      (S := L.hdrSet) Set.Subset.rfl).wellFormed hwf
    rw [ite_eq_left hc']
    eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
    · framed_triple_step
      framed_triple_step
      framed_triple_step
      framed_triple_step
      conv =>
        arg 3
        simp only [ite_eq_left hc]
      refine hwc.weaken Set.Subset.rfl fun r t ⟨⟨hr, hft, hut⟩, hwft⟩ hm =>
        ⟨hr, hwft, hft, ?_, fun d hd => arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos)
          hfr hvL.hdisjHdrItem hm hd⟩
      rw [hut]
      by_cases hid : u.st.job = .idle
      · rw [ite_eq_left (hj_iff.mpr hid), ite_eq_left hid]
        rfl
      · rw [ite_eq_right (mt hj_iff.mp hid), ite_eq_right hid]
        rfl
    · decide
  · have hc' : ¬(u.cleanPhase = 0 ∧ u.st.virtLen false = 0) := fun ⟨h1, h2⟩ =>
      hc ⟨h1, hvl0.mpr h2⟩
    rw [ite_eq_right hc']
    framed_walk [ite_eq_right hc]
    exact ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermPhase1Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 2 (min cvp q1) 0
    else do
      pageTickBoundedProg L
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 1 (min cvp q1) 0

private theorem rwConfined_pageUnpermPhase1Prog {L : PageArenaLayout} {cvp : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase1Prog (L, cvp)) := by
  have hhR := fun k hk => hdr_mem_of_meta_sub (fun _ ha => hR (Or.inl ha)) (k := k) hk
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  unfold pageUnpermPhase1Prog
  refine Memory.RWConfined.read_bind (hhR 9 (by decide))
    (Memory.RWConfined.ite (fun _ => ?_) (fun _ => ?_))
  · exact Memory.RWConfined.read_bind (hhR 4 (by decide))
      (rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
        (hhW 12 (by decide)))
  · exact Memory.RWConfined.bind_same (rwConfined_pageTickBoundedProg hw hR hW)
      (Memory.RWConfined.read_bind (hhR 4 (by decide))
        (rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
          (hhW 12 (by decide))))

private theorem realizesBounded_pageUnpermPhase1 :
    RealizesBounded .exact pageUnpermPhase1Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have htick := realizesBounded_pageTick
  have hwc := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, cvp⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, hB32⟩ := hv.tailBounds
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try exact hv
    try exact hfr)
  all_goals try (
    have : min cvp (s.mem (L.hdrBase + 4)) ≤ cvp := min_le_left _ _
    omega)
  all_goals (
    have hf1 := (rwConfined_pageTickBoundedProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    have : min cvp (((Memory.spec 0).clientState s (pageTickBoundedProg L)).mem
        (L.hdrBase + 4)) ≤ cvp := min_le_left _ _
    rw [hf1]
    omega)

private theorem pageUnpermPhase1Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp1 : (extractPageUnperm L s.mem).cleanPhase = 1) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase1Prog (L, u.cleanVp)) 85 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have h2_w : Fits L.w 2 := fits_of_lt_tail hvL (by
    have := hvL.pgB_pos
    omega)
  have hcvp_w : Fits L.w u.cleanVp := hwf.mem_fits _
  have hmin_w : ∀ q, Fits L.w (min u.cleanVp q) := fun q => lt_of_le_of_lt (min_le_left _ _) hcvp_w
  unfold pageUnpermPhase1Prog
  rw [PageUnpermState.unpermStep_def, ite_eq_left hp1]
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · framed_triple_step
    by_cases hid : u.st.job = .idle
    · have hjk : s.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ s.mem (L.hdrBase + 9) :=
        (decodePageJob_eq_idle_iff _ _ _).mp hid
      conv =>
        arg 3
        simp only [ite_eq_left hjk]
      rw [ite_eq_left hid]
      framed_triple_step
      exact pageWriteClean_owned_framed (c := 83) (by decide) hwf hvL hfr h2_w
        (hmin_w (s.mem (L.hdrBase + 4))) h0_w
    · have hjk : ¬(s.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ s.mem (L.hdrBase + 9)) :=
        mt (decodePageJob_eq_idle_iff _ _ _).mpr hid
      conv =>
        arg 3
        simp only [ite_eq_right hjk]
      rw [ite_eq_right hid]
      have hwb := hi.wb_boundary (Or.inl (by omega))
      refine (pageTickBoundedProg_framedTriple hwf hvL hfr hwb.valid hwb.jobValid hps hti).call
        (c₂ := 4) Set.Subset.rfl fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_
      have hwc := (pageWriteCleanProg_framedTriple hvL (hfrt1 ▸ hfr) h1_w
        (hmin_w (t₁.mem (L.hdrBase + 4))) h0_w (S := L.hdrSet) Set.Subset.rfl).wellFormed hwft1
      refine Memory.FramedTriple.read_bind (c := 3) (by
          have := hfrt1 ▸ hhdr
          omega)
        (hwc.weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
          fun r t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm =>
            ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩)
      · have hfp1 : t₁.mem (L.hdrBase + 4) = u.st.tick.1.fullPages true :=
          congrArg (fun x => x.st.fullPages true) hut1
        have ht1_st : extractPagePair L t₁.mem = u.st.tick.1 := congrArg PageUnpermState.st hut1
        rw [hut2, ht1_st, hfp1]
      · rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm
          (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd]
  · decide

private def pageUnpermPhase2Prog : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (cvp, coff)) => do
    let q1 ← Memory.read (L.hdrBase + 4)
    if coff = 0 then
      if q1 ≤ cvp then
        pageWriteCleanProg L.hdrBase 3 0 0
      else if cvp < L.maxPages ∧ cvp < L.nCap / L.pgB then do
        let pCur ← pageReadPageOfProg (L, (1, cvp))
        if pCur = cvp then
          pageWriteCleanProg L.hdrBase 2 (cvp + 1) 0
        else if pCur < L.maxPages ∧ pCur < L.nCap / L.pgB then do
          pageSwapPhysProg (L, (pCur * L.pgB, cvp * L.pgB))
          pageWriteCleanProg L.hdrBase 2 cvp 1
        else
          pure ()
      else
        pure ()
    else if coff < L.pgB then
      if cvp < L.maxPages ∧ cvp < L.nCap / L.pgB then do
        let pCur ← pageReadPageOfProg (L, (1, cvp))
        if pCur < L.maxPages ∧ pCur < L.nCap / L.pgB then do
          pageSwapPhysProg (L, (pCur * L.pgB + coff, cvp * L.pgB + coff))
          pageWriteCleanProg L.hdrBase 2 cvp (coff + 1)
        else
          pure ()
      else
        pure ()
    else
      if cvp < L.maxPages ∧ cvp < L.nCap / L.pgB then do
        let pCur ← pageReadPageOfProg (L, (1, cvp))
        if pCur < L.maxPages ∧ pCur < L.nCap / L.pgB then do
          pageSwapPhysPagesDirProg (L, (pCur, cvp))
          pageMaybeStartJobProg L
          let jk' ← Memory.read (L.hdrBase + 9)
          let q1' ← Memory.read (L.hdrBase + 4)
          pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min (cvp + 1) q1') 0
        else
          pure ()
      else
        pure ()

private theorem rwConfined_pageUnpermPhase2Prog {L : PageArenaLayout} {cvp coff : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase2Prog (L, (cvp, coff))) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hdR : L.dirSet ⊆ R := fun a ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun a ha => hW (Or.inl (Or.inl (Or.inr ha)))
  have hiR : L.itemSet ⊆ R := fun a ha => hR (Or.inr ha)
  have hiW : L.itemSet ⊆ W := fun a ha => hW (Or.inr ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  let hcW {v₁ v₂ v₃ : ℕ} {st : Memory.State} :=
    rwConfined_pageWriteScalarTripleProg (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (R := R) (W := W)
      (s := st) (hhW 0 (by decide)) (hhW 1 (by decide)) (hhW 12 (by decide))
  unfold pageUnpermPhase2Prog
  refine Memory.RWConfined.read_bind (hhR 4 (by decide)) ?_
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ => hcW)
    (fun _ => Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same
      ((rwConfined_pageReadPageOfProg hw hdR).mono Set.Subset.rfl (Set.empty_subset _)) ?_)
      (fun _ => Memory.RWConfined.pure _))) (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same
      ((rwConfined_pageReadPageOfProg hw hdR).mono Set.Subset.rfl (Set.empty_subset _)) ?_)
      (fun _ => Memory.RWConfined.pure _)) (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same ((rwConfined_pageReadPageOfProg hw hdR).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_) (fun _ => Memory.RWConfined.pure _)))
  · rw [clientState_pageReadPageOfProg]
    exact Memory.RWConfined.ite (fun _ => hcW) (fun _ => Memory.RWConfined.ite (fun _ =>
      Memory.RWConfined.bind_same (rwConfined_pageSwapPhysProg hw hiR hiW) hcW)
      (fun _ => Memory.RWConfined.pure _))
  · rw [clientState_pageReadPageOfProg]
    exact Memory.RWConfined.ite (fun _ =>
      Memory.RWConfined.bind_same (rwConfined_pageSwapPhysProg hw hiR hiW) hcW)
      (fun _ => Memory.RWConfined.pure _)
  · rw [clientState_pageReadPageOfProg]
    refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same
      (rwConfined_pageSwapPhysPagesDirProg hw hdR hdW) (Memory.RWConfined.bind_same
        (rwConfined_pageMaybeStartJobProg hw (fun _ ha => hmR (Or.inl ha))
          fun _ ha => hW (Or.inl (Or.inl (Or.inl ha))))
        (Memory.RWConfined.read_bind (hhR 9 (by decide))
          (Memory.RWConfined.read_bind (hhR 4 (by decide)) hcW))))
      (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageUnpermPhase2 :
    RealizesBounded .exact pageUnpermPhase2Prog
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrpo := realizesBounded_pageReadPageOf
  have hsp := realizesBounded_pageSwapPhys
  have hspd := realizesBounded_pageSwapPhysPagesDir
  have hms := realizesBounded_pageMaybeStartJob
  have hwc := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, cvp, coff⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, hpg32⟩ := hv.tailBounds
    have ⟨_, hmp_w, _, _⟩ := hv.dirBounds
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h2_w : 2 < 2 ^ w := by omega
    have h3_w : 3 < 2 ^ w := by omega
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try rw [clientState_pageReadPageOfProg] at *
    try repeat rw [(rwConfined_pageMaybeStartJobProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)] at *
    try repeat rw [(rwConfined_pageSwapPhysPagesDirProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)] at *
    try repeat rw [(rwConfined_pageSwapPhysProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)] at *
    try exact hv
    try exact hfr)
  all_goals try (
    have : L.nCap / L.pgB ≤ L.nCap := Nat.div_le_self _ _
    have := hv.hnCapFit
    omega)
  all_goals try (
    have : cvp < L.maxPages := by assumption
    omega)
  all_goals try omega
  all_goals try (
    have hmul : (cvp + 1) * L.pgB ≤ L.nCap := by stride_omega
    rw [Nat.add_one_mul] at hmul
    have := hv.hnCapFit
    omega)
  all_goals (
    have hlt : (Memory.spec 0).clientResult s (pageReadPageOfProg (L, 1, cvp)) < L.nCap / L.pgB :=
      by assumption
    have hmul :
        ((Memory.spec 0).clientResult s (pageReadPageOfProg (L, 1, cvp)) + 1) * L.pgB ≤ L.nCap := by
      stride_omega
    rw [Nat.add_one_mul] at hmul
    have := hv.hnCapFit
    omega)

private theorem pageUnpermPhase2_slotBounds {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hvL : L.Valid L.w) (hv : (extractPagePair L mem).Valid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {cvp off : ℕ} (hcvp : cvp < (extractPagePair L mem).fullPages true) (hoff : off < L.pgB) :
    let st := extractPagePair L mem
    cvp < L.maxPages ∧ st.pageOf true cvp < L.maxPages ∧
    st.pageOf true cvp * L.pgB + off < L.nCap ∧ cvp * L.pgB + off < L.nCap ∧
    cvp < L.nCap / L.pgB ∧ st.pageOf true cvp < L.nCap / L.pgB := by
  set st := extractPagePair L mem
  have hB := hvL.pgB_pos
  have htp2 : st.totalPages + 2 ≤ L.maxPages := totalPages_add_two_le hvL hps hti
  have htp_eq : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hpcur : st.pageOf true cvp < st.totalPages := hv.page_lt true cvp hcvp
  have hti_eq := st.totalItems_eq
  rw [hps] at hti_eq
  have h1 : (st.pageOf true cvp + 1) * L.pgB ≤ st.totalPages * L.pgB := by stride_omega
  have h2 : (cvp + 1) * L.pgB ≤ st.totalPages * L.pgB := by stride_omega
  exact ⟨by omega, by omega, by stride_omega, by stride_omega,
    (Nat.le_div_iff_mul_le hB).mpr (by stride_omega),
    (Nat.le_div_iff_mul_le hB).mpr (by stride_omega)⟩

private theorem pageUnpermPhase2_swap_clean_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p1 p2 coff' : ℕ} (hp1_lt : p1 < L.nCap) (hp2_lt : p2 < L.nCap)
    (hcvp_w : Fits L.w (extractPageUnperm L s.mem).cleanVp) (hcoff_w : Fits L.w coff') :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (do
      pageSwapPhysProg (L, (p1, p2))
      pageWriteCleanProg L.hdrBase 2 u.cleanVp coff') 27 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st, 2, u.cleanVp, coff'⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps [⟨p1, p2⟩] (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have h2_w : Fits L.w 2 := fits_of_lt_tail hvL (by
    have := hvL.hpgB
    omega)
  refine ((pageSwapPhysProg_framedTriple hwf hvL hfr hp1_lt hp2_lt
    Set.subset_union_right).call (c₂ := 3) Set.Subset.rfl
    fun _ t₁ ⟨_, hwft1, ht1⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have hfrt1 : t₁.frontier = s.frontier := by
    rw [ht1]
    exact (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
  have hwc := (pageWriteCleanProg_framedTriple hvL (hfrt1 ▸ hfr) h2_w hcvp_w hcoff_w
    (S := L.hdrSet) Set.Subset.rfl).wellFormed hwft1
  refine hwc.weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun _ t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm2 => ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
  · have hst1 : extractPagePair L t₁.mem = u.st := by
      rw [ht1]
      exact congrArg PageUnpermState.st (extractPageUnperm_of_modifies_disjoint hw hfr
        hvL.disjoint_item_meta
        (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).modifies)
    rw [hut2, hst1]
  · have hmem : arenaPairAt L t₂.mem d = arenaPairAt L t₁.mem d :=
      arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm
        (hm2.mono fun _ ha => Or.inl (Or.inl ha)) hd
    rw [hmem, ht1, arenaPairAt_pageSwapPhysProg hw _ hp1_lt hp2_lt, applySwaps_cons,
      applySwaps_nil]

private theorem pageUnpermPhase2Zero_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2)
    (hco : (extractPageUnperm L s.mem).cleanOff = 0) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, 0))) 54 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have hB := hvL.pgB_pos
  have h2_w : Fits L.w 2 := fits_of_lt_tail hvL (by omega)
  have h3_w : Fits L.w 3 := fits_of_lt_tail hvL (by omega)
  unfold pageUnpermPhase2Prog
  rw [PageUnpermState.unpermStep_def]
  dsimp only
  rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2, ite_eq_left hco]
  refine Memory.FramedTriple.read_bind (c := 53) (by omega) ?_
  have hq1 : s.mem (L.hdrBase + 4) = u.st.fullPages true := rfl
  rw [hq1]
  by_cases hdone : u.st.fullPages true ≤ u.cleanVp
  · rw [ite_eq_left hdone, ite_eq_left hdone]
    exact pageWriteClean_owned_framed (by decide) hwf hvL hfr h3_w h0_w h0_w
  · obtain ⟨hcvp_lt, hpcur_lt, hp1_lt, hp2_lt, hcvp_div, hpcur_div⟩ :=
      pageUnpermPhase2_slotBounds hvL hi.valid hps hti (Nat.lt_of_not_ge hdone) hB
    rw [ite_eq_right hdone, ite_eq_right hdone, ite_eq_left (And.intro hcvp_lt hcvp_div)]
    refine ((pageReadPageOfProg_framedTriple hvL hfr true (vp := u.cleanVp) hcvp_lt).call_eq
      (c₂ := 45) (Set.empty_subset _) ?_).mono (by decide : 2 + 45 ≤ 53) fun _ _ h => h
    by_cases hpeq : u.st.pageOf true u.cleanVp = u.cleanVp
    · have hpeq' : (extractPagePair L s.mem).pageOf true u.cleanVp = u.cleanVp := hpeq
      rw [ite_eq_left hpeq', ite_eq_left hpeq]
      have hcvp1 : Fits L.w (u.cleanVp + 1) := hvL.hwEq ▸ lt_of_le_of_lt
        (by omega : u.cleanVp + 1 ≤ 4 * L.maxPages) hvL.dirBounds.2.1
      exact pageWriteClean_owned_framed (by decide) hwf hvL hfr h2_w hcvp1 h0_w
    · have hpeq' : (extractPagePair L s.mem).pageOf true u.cleanVp ≠ u.cleanVp := hpeq
      have hcvp_w : Fits L.w u.cleanVp := hvL.hwEq ▸ lt_of_lt_of_le
        (hcvp_lt.trans_le (by omega)) hvL.dirBounds.2.1
      rw [ite_eq_right hpeq', ite_eq_right hpeq, ite_eq_left ⟨hpcur_lt, hpcur_div⟩]
      refine (pageUnpermPhase2_swap_clean_framed hwf hvL hfr hp1_lt hp2_lt hcvp_w h1_w).mono
        (by decide : 27 ≤ 45) fun _ _ ⟨hr, hwf', hfr', hu', ha'⟩ =>
        ⟨hr, hwf', hfr', hu', fun d hd => by
          rw [ha' d hd, show u.st.pageSize = L.pgB from hps]
          rfl⟩

private theorem pageUnpermPhase2_nonzero_framed {L : PageArenaLayout} {s : Memory.State}
    {c : ℕ} {Q : Unit → Memory.State → Prop}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hco_pos : (extractPageUnperm L s.mem).cleanOff ≠ 0)
    (hcvp : (extractPageUnperm L s.mem).cleanVp < L.maxPages ∧
      (extractPageUnperm L s.mem).cleanVp < L.nCap / L.pgB)
    (hpcur :
      (extractPagePair L s.mem).pageOf true (extractPageUnperm L s.mem).cleanVp < L.maxPages ∧
      (extractPagePair L s.mem).pageOf true (extractPageUnperm L s.mem).cleanVp < L.nCap / L.pgB)
    (hc : c + 3 ≤ 57)
    (hk : Memory.FramedTriple L.w s
      (let pCur := (extractPagePair L s.mem).pageOf true (extractPageUnperm L s.mem).cleanVp
      if (extractPageUnperm L s.mem).cleanOff < L.pgB then
        (do
          pageSwapPhysProg (L, (pCur * L.pgB + (extractPageUnperm L s.mem).cleanOff,
            (extractPageUnperm L s.mem).cleanVp * L.pgB + (extractPageUnperm L s.mem).cleanOff))
          pageWriteCleanProg L.hdrBase 2 (extractPageUnperm L s.mem).cleanVp
            ((extractPageUnperm L s.mem).cleanOff + 1))
      else
        (do
          pageSwapPhysPagesDirProg (L, (pCur, (extractPageUnperm L s.mem).cleanVp))
          pageMaybeStartJobProg L
          let jk' ← Memory.read (L.hdrBase + 9)
          let q1' ← Memory.read (L.hdrBase + 4)
          pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1)
            (min ((extractPageUnperm L s.mem).cleanVp + 1) q1') 0))
      c L.ownedSet Q) :
    Memory.FramedTriple L.w s
      (pageUnpermPhase2Prog (L, ((extractPageUnperm L s.mem).cleanVp,
        (extractPageUnperm L s.mem).cleanOff)))
      57 L.ownedSet Q := by
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hrpo := pageReadPageOfProg_framedTriple hvL hfr true
    (vp := (extractPageUnperm L s.mem).cleanVp) hcvp.1
  rw [show (if true = true then 1 else 0) = 1 from rfl] at hrpo
  unfold pageUnpermPhase2Prog
  dsimp only
  refine (Memory.FramedTriple.read_bind (c := 2 + c) (by omega) ?_).mono
    (by omega) fun _ _ h => h
  rw [ite_eq_right hco_pos]
  by_cases hlt : (extractPageUnperm L s.mem).cleanOff < L.pgB
  · rw [ite_eq_left hlt, ite_eq_left hcvp]
    refine hrpo.call_eq (c₂ := c) (Set.empty_subset _) ?_
    rw [ite_eq_left hpcur]
    rwa [ite_eq_left hlt] at hk
  · rw [ite_eq_right hlt, ite_eq_left hcvp]
    refine hrpo.call_eq (c₂ := c) (Set.empty_subset _) ?_
    rw [ite_eq_left hpcur]
    rwa [ite_eq_right hlt] at hk

private theorem pageUnpermPhase2Mid_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2)
    (hco_pos : (extractPageUnperm L s.mem).cleanOff ≠ 0)
    (hco_lt : (extractPageUnperm L s.mem).cleanOff < L.pgB) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, u.cleanOff))) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hB := hvL.pgB_pos
  have hvp_lt := (hi.phase2_pos hp2 (Nat.pos_of_ne_zero hco_pos)).1
  obtain ⟨hcvp_lt, hpcur_lt, hp1_lt, hp2_lt, hcvp_div, hpcur_div⟩ :=
    pageUnpermPhase2_slotBounds hvL hi.valid hps hti hvp_lt hco_lt
  have hcvp_w : Fits L.w u.cleanVp := hvL.hwEq ▸ lt_of_lt_of_le
    (hcvp_lt.trans_le (by omega)) hvL.dirBounds.2.1
  have hcoff_w : Fits L.w (u.cleanOff + 1) := fits_of_lt_tail hvL (by omega)
  have hco_lt' : u.cleanOff < u.st.pageSize := hps ▸ hco_lt
  rw [PageUnpermState.unpermStep_def]
  dsimp only
  rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2, ite_eq_right hco_pos,
    ite_eq_left hco_lt']
  refine pageUnpermPhase2_nonzero_framed hvL hfr hco_pos ⟨hcvp_lt, hcvp_div⟩ ⟨hpcur_lt, hpcur_div⟩
    (by decide : 27 + 3 ≤ 57) ?_
  rw [ite_eq_left hco_lt]
  refine (pageUnpermPhase2_swap_clean_framed hwf hvL hfr hp1_lt hp2_lt hcvp_w hcoff_w).mono
    le_rfl fun _ _ ⟨hr, hwf', hfr', hu', ha'⟩ => ⟨hr, hwf', hfr', hu', fun d hd => by
      rw [ha' d hd, show u.st.pageSize = L.pgB from hps]
      rfl⟩

private theorem pageUnpermPhase2End_sync_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (st₀ : PagePairState) (cvp : ℕ) (hcvp_lt : cvp < L.maxPages)
    (htc : ∀ side, st₀.tailCount side < 4 * L.pgB) (hps : st₀.pageSize = L.pgB)
    (hmp : st₀.totalPages < L.maxPages) (hu : extractPagePair L s.mem = st₀) :
    let uFin : PageUnpermState :=
      ⟨st₀.maybeStartJob, if st₀.maybeStartJob.job = .idle then 2 else 1,
        min (cvp + 1) (st₀.maybeStartJob.fullPages true), 0⟩
    Memory.FramedTriple L.w s (do
      pageMaybeStartJobProg L
      let jk' ← Memory.read (L.hdrBase + 9)
      let q1' ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1)
        (min (cvp + 1) q1') 0) 20 L.metaSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = uFin := by
  have h0_w : Fits L.w 0 := Nat.two_pow_pos _
  have h1_w : Fits L.w 1 := Nat.one_lt_two_pow hvL.hw_pos.ne'
  have h2_w : Fits L.w 2 := fits_of_lt_tail hvL (by
    have := hvL.pgB_pos
    omega)
  have htc' : ∀ side, (extractPagePair L s.mem).tailCount side < 4 * L.pgB := fun side =>
    hu ▸ htc side
  have hps' : (extractPagePair L s.mem).pageSize = L.pgB := hu ▸ hps
  have hmp' : (extractPagePair L s.mem).totalPages < L.maxPages := hu ▸ hmp
  refine ((pageMaybeStartJobProg_framedTriple hwf hvL hfr htc' hps' hmp').call (c₂ := 5)
    (fun _ ha => Or.inl (Or.inl ha)) fun _ t₂ ⟨_, hwft2, hfrt2, hut2⟩ _ => ?_).mono (by decide)
    fun _ _ h => h
  have hmin_w : Fits L.w (min (cvp + 1) (t₂.mem (L.hdrBase + 4))) :=
    hvL.hwEq ▸ lt_of_le_of_lt (min_le_left _ _)
      (lt_trans (by omega : cvp + 1 < 4 * L.maxPages) hvL.dirBounds.2.1)
  have hph2_w : Fits L.w
      (if t₂.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ t₂.mem (L.hdrBase + 9) then 2 else 1) :=
    by split_ifs <;> assumption
  have hwc := (pageWriteCleanProg_framedTriple hvL (hfrt2 ▸ hfr) hph2_w hmin_w h0_w
    (S := L.hdrSet) Set.Subset.rfl).wellFormed hwft2
  refine (Memory.FramedTriple.read_bind (c := 4) (by
      have := (hfrt2 ▸ hfr).1
      omega)
    (Memory.FramedTriple.read_bind (c := 3) (by
        have := (hfrt2 ▸ hfr).1
        omega)
      ((hwc.frame_mono (fun _ ha => Or.inl (Or.inl ha))).mono le_rfl
        fun _ t₃ ⟨⟨hr3, hft3, hut3⟩, hwft3⟩ => ⟨hr3, hwft3, hft3.trans hfrt2, ?_⟩))).mono
    (by decide : 1 + (1 + 3) ≤ 5) fun _ _ h => h
  have hst : (extractPageUnperm L s.mem).st = st₀ := hu
  have hst2 : extractPagePair L t₂.mem = st₀.maybeStartJob :=
    (congrArg PageUnpermState.st hut2).trans (congrArg PagePairState.maybeStartJob hu)
  have ht2_q1 : t₂.mem (L.hdrBase + 4) = st₀.maybeStartJob.fullPages true := by
    change (extractPagePair L t₂.mem).fullPages true = _
    rw [hst2]
  have hj_iff : (t₂.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ t₂.mem (L.hdrBase + 9)) ↔
      st₀.maybeStartJob.job = .idle := by
    have h2 : decodePageJob (t₂.mem (L.hdrBase + 9)) (t₂.mem (L.hdrBase + 10))
        (t₂.mem (L.hdrBase + 11)) = st₀.maybeStartJob.job := hst2 ▸ rfl
    exact h2 ▸ (decodePageJob_eq_idle_iff _ _ _).symm
  rw [hut3, hst2, ht2_q1]
  by_cases hid : st₀.maybeStartJob.job = .idle
  · rw [ite_eq_left (hj_iff.mpr hid), ite_eq_left hid]
  · rw [ite_eq_right (mt hj_iff.mp hid), ite_eq_right hid]

private theorem pageUnpermPhase2End_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2)
    (hco_pos : (extractPageUnperm L s.mem).cleanOff ≠ 0)
    (hco_ge : ¬(extractPageUnperm L s.mem).cleanOff < L.pgB) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, u.cleanOff))) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hB := hvL.pgB_pos
  have hvp_lt := (hi.phase2_pos hp2 (Nat.pos_of_ne_zero hco_pos)).1
  obtain ⟨hcvp_lt, hpcur_lt, _, _, hcvp_div, hpcur_div⟩ :=
    pageUnpermPhase2_slotBounds hvL hi.valid hps hti hvp_lt (off := 0) hB
  have htp2 := totalPages_add_two_le hvL hps hti
  have htp_lt : u.st.totalPages < L.maxPages := by
    change (extractPagePair L s.mem).totalPages < L.maxPages
    omega
  have htp_eq : u.st.totalPages = u.st.fullPages false + u.st.fullPages true := rfl
  change u.st.totalPages + 2 ≤ L.maxPages at htp2
  rw [htp_eq] at htp2
  have hov1 : u.st.ownerVp (u.st.pageOf true u.cleanVp) < L.maxPages := by
    have hpo := (hi.valid.pageOf_owner _ (hi.valid.page_lt true u.cleanVp hvp_lt)).1
    cases hs1 : u.st.ownerSide (u.st.pageOf true u.cleanVp) <;> rw [hs1] at hpo <;> omega
  have hov2 : u.st.ownerVp u.cleanVp < L.maxPages := by
    have hpo := (hi.valid.pageOf_owner _ (by
        rw [htp_eq]
        omega : u.cleanVp < u.st.totalPages)).1
    cases hs2 : u.st.ownerSide u.cleanVp <;> rw [hs2] at hpo <;> omega
  have htc : ∀ side, (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).tailCount side <
      4 * L.pgB := fun side => hps ▸ hi.valid.tailCount_lt side
  have hmp : (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).totalPages <
      L.maxPages := by
    have : (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).totalPages =
      u.st.totalPages := rfl
    omega
  have hco_ge' : ¬u.cleanOff < u.st.pageSize := hps ▸ hco_ge
  rw [PageUnpermState.unpermStep_def]
  dsimp only
  rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2, ite_eq_right hco_pos,
    ite_eq_right hco_ge']
  refine pageUnpermPhase2_nonzero_framed hvL hfr hco_pos ⟨hcvp_lt, hcvp_div⟩ ⟨hpcur_lt, hpcur_div⟩
    (by decide : 54 + 3 ≤ 57) ?_
  rw [ite_eq_right hco_ge]
  refine ((pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr hpcur_lt hcvp_lt hov1 hov2).call
    (c₂ := 20) (fun _ ha => Or.inl (Or.inl (Or.inr ha)))
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1⟩ hm1 => ?_).mono (by decide : 32 + 20 ≤ 54) fun _ _ h => h
  refine (pageUnpermPhase2End_sync_framed hwft1 hvL (hfrt1 ▸ hfr) _ u.cleanVp hcvp_lt htc
    hps hmp (congrArg PageUnpermState.st hut1)).weaken (fun _ ha => Or.inl ha)
    fun _ t₃ ⟨hr3, hwft3, hft3, hut3⟩ hm3 => ⟨hr3, hwft3, hft3.trans hfrt1, hut3, fun d hd => by
      rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm hm3 hd,
        arenaPairAt_of_modifies_disjoint hw hfr hvL.disjoint_item_meta.symm
          (hm1.mono fun _ ha => Or.inl (Or.inr ha)) hd]
      rfl⟩

private theorem pageUnpermPhase2Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, u.cleanOff))) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  by_cases hco : (extractPageUnperm L s.mem).cleanOff = 0
  · dsimp only
    rw [hco]
    exact (pageUnpermPhase2Zero_framed hwf hvL hfr hi hps hti hp2 hco).mono (by decide)
      fun _ _ h => h
  · by_cases hlt : (extractPageUnperm L s.mem).cleanOff < L.pgB
    · exact (pageUnpermPhase2Mid_framed hwf hvL hfr hi hps hti hp2 hco hlt).mono (by decide)
        fun _ _ h => h
    · exact pageUnpermPhase2End_framed hwf hvL hfr hi hps hti hp2 hco hlt

private def pageUnpermPhase3Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r1 ← Memory.read (L.hdrBase + 6)
    if r1 ≤ cvp then
      pageWriteCleanProg L.hdrBase 4 cvp 0
    else if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 ∧
        cvp ≤ L.nCap - (fp.1 + fp.2) * L.pgB then do
      let p₁ ← pageTailPhysBoundedProg (L, (1, cvp))
      let p₂ := (fp.1 + fp.2) * L.pgB + cvp
      if p₁ < L.nCap ∧ p₂ < L.nCap then do
        pageSwapTailSlotsProg (L, (p₁, p₂))
        pageWriteCleanProg L.hdrBase 3 (cvp + 1) 0
      else
        pure ()
    else
      pure ()

private theorem rwConfined_pageUnpermPhase3Prog {L : PageArenaLayout} {cvp : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase3Prog (L, cvp)) := by
  have hmR : L.metaSet ⊆ R := fun a ha => hR (Or.inl ha)
  have hhR := fun k hk => hdr_mem_of_meta_sub hmR (k := k) hk
  have hhW : ∀ k < 14, L.hdrBase + k ∈ W := fun k hk =>
    hW (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)))
  have hti : L.tailSet ∪ L.itemSet ⊆ R := fun a ha =>
    ha.elim (fun h => hmR (Or.inr h)) (fun h => hR (Or.inr h))
  have htiW : L.tailSet ∪ L.itemSet ⊆ W := fun a ha =>
    ha.elim (fun h => hW (Or.inl (Or.inr h))) (fun h => hW (Or.inr h))
  unfold pageUnpermPhase3Prog
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hhR 3 (by decide)) (hhR 4 (by decide))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.read_bind (hhR 6 (by decide)) (Memory.RWConfined.ite
    (fun _ => rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
      (hhW 12 (by decide))) fun _ => Memory.RWConfined.ite (fun _ => ?_)
      (fun _ => Memory.RWConfined.pure _))
  have htp : Memory.RWConfined R ∅ s (pageTailPhysBoundedProg (L, (1, cvp))) :=
    rwConfined_pageTailPhysBoundedProg hw hmR
  refine Memory.RWConfined.bind_same (htp.mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [htp.clientState_eq_of_empty]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same
    (rwConfined_pageSwapTailSlotsProg hw hti htiW)
    (rwConfined_pageWriteScalarTripleProg (hhW 0 (by decide)) (hhW 1 (by decide))
      (hhW 12 (by decide)))) (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageUnpermPhase3 :
    RealizesBounded .exact pageUnpermPhase3Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have htp := realizesBounded_pageTailPhys
  have hsw := realizesBounded_pageSwapTailSlots
  have hwc := realizesBounded_pageWriteScalarTriple
  realize
  all_goals (
    rcases d with ⟨L, cvp⟩
    obtain ⟨hv, hfr⟩ := h
    have ⟨hw, hpg_w, _, hpg32⟩ := hv.tailBounds
    have hpg_pos : 0 < L.pgB := hv.pgB_pos
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have h3_w : 3 < 2 ^ w := by omega
    have h4_w : 4 < 2 ^ w := by omega
    have hdiv_w : L.nCap / L.pgB < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hv.hnCapFit
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try repeat rw [clientResult_pageReadScalarPairProg] at *
    try repeat rw [(rwConfined_pageSwapTailSlotsProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)] at *
    try repeat rw [(rwConfined_pageTailPhysBoundedProg (L := L) (hv.hwEq ▸ hw)
      Set.Subset.rfl).frontier_eq (w := 0)] at *
    try dsimp only at *
    try exact hv
    try exact hfr)
  all_goals try (
    have : (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap := by stride_omega
    have := hv.hnCapFit
    omega)
  all_goals (
    have := hv.hnCapFit
    omega)

private theorem hdr_nCap_guards {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hB : 0 < L.pgB) (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB + mem (L.hdrBase + 5) +
      mem (L.hdrBase + 6) = (extractPagePair L mem).totalItems ∧
    (mem (L.hdrBase + 3) ≤ L.nCap / L.pgB ∧
      mem (L.hdrBase + 4) ≤ L.nCap / L.pgB - mem (L.hdrBase + 3)) ∧
    (mem (L.hdrBase + 5) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ∧
      mem (L.hdrBase + 6) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB -
        mem (L.hdrBase + 5)) := by
  have htot := (extractPagePair L mem).totalItems_eq
  change _ = (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * (extractPagePair L mem).pageSize +
    mem (L.hdrBase + 5) + mem (L.hdrBase + 6) at htot
  rw [hps] at htot
  have hle := (Nat.le_div_iff_mul_le hB).mpr
    (by omega : (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap)
  exact ⟨htot.symm, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem pageUnpermPhase3Prog_swap_framed {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (_hp3 : (extractPageUnperm L s.mem).cleanPhase = 3)
    (hdone : ¬(extractPageUnperm L s.mem).st.tailCount true ≤
      (extractPageUnperm L s.mem).cleanVp) :
    let u := extractPageUnperm L s.mem
    let sw := u.st.swapTailSlots (u.st.tailPhys true u.cleanVp)
      (u.st.fullPages true * u.st.pageSize + u.cleanVp)
    Memory.FramedTriple L.w s (do
      let p1 ← pageTailPhysBoundedProg (L, 1, u.cleanVp)
      if p1 < L.nCap ∧
          (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB + u.cleanVp < L.nCap then do
        pageSwapTailSlotsProg
          (L, p1, (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB + u.cleanVp)
        pageWriteCleanProg L.hdrBase 3 (u.cleanVp + 1) 0
      else pure ()) 54 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨sw.1, 3, u.cleanVp + 1, 0⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps sw.2 (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
  have hlt : u.cleanVp < u.st.tailCount true := Nat.lt_of_not_ge hdone
  have hp1_hi : u.st.tailPhys true u.cleanVp < u.st.totalItems :=
    hi.valid.tail_lt true u.cleanVp hlt
  have hp2_hi : u.st.totalPages * L.pgB + u.cleanVp < u.st.totalItems := by
    have hti_eq := u.st.totalItems_eq
    have hps' : u.st.pageSize = L.pgB := hps
    rw [hps', ht0, Nat.add_zero] at hti_eq
    omega
  refine ((pageTailPhysBoundedProg_framedTriple hvL hfr hi.valid hps hti true hlt).call_eq
    (c₂ := 47) (Set.empty_subset _) ?_).mono (by decide : 7 + 47 ≤ 54) fun _ _ h => h
  rw [show s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) = u.st.totalPages from rfl,
    ite_eq_left ⟨hp1_hi.trans_le hti, hp2_hi.trans_le hti⟩]
  have hps' : u.st.pageSize = L.pgB := hps
  refine ((pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps
    (hp1_hi.trans_le hti) (hp2_hi.trans_le hti)
    (hps' ▸ (hi.valid.tail_owner _ (denseOfCirc_ge _ _ _) hp1_hi).1)
    (hps' ▸ (hi.valid.tail_owner _ (by
      rw [hps']
      exact Nat.le_add_right _ _) hp2_hi).1)).call (c₂ := 3)
    (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_).mono (by decide : 44 + 3 ≤ 47)
    fun _ _ h => h
  have hcvp1 : Fits L.w (u.cleanVp + 1) := fits_of_lt_tail hvL (by
    have := hps ▸ hi.valid.tailCount_lt true
    omega)
  have hp2_eq : u.st.totalPages * L.pgB + u.cleanVp =
      u.st.fullPages true * u.st.pageSize + u.cleanVp := by
    change (u.st.fullPages false + u.st.fullPages true) * L.pgB + u.cleanVp = _
    rw [hf0, Nat.zero_add]
    exact congrArg (fun ps => u.st.fullPages true * ps + u.cleanVp) hps'.symm
  have hwc := (pageWriteCleanProg_framedTriple hvL (hfrt1 ▸ hfr)
    (fits_of_lt_tail hvL (k := 3) (by
      have := hvL.pgB_pos
      omega))
    hcvp1 (Nat.two_pow_pos _) (S := L.hdrSet) Set.Subset.rfl).wellFormed hwft1
  refine hwc.weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun r t₂ ⟨⟨hr2, hft2, hut2⟩, hwft2⟩ hm => ⟨hr2, hwft2, hft2.trans hfrt1, by
      have ht1_st : extractPagePair L t₁.mem =
          (u.st.swapTailSlots (u.st.tailPhys true u.cleanVp)
            (u.st.totalPages * L.pgB + u.cleanVp)).1 := congrArg PageUnpermState.st hut1
      rw [hut2, ht1_st, hp2_eq], fun d hd => by
      rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm
        (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd, hp2_eq]⟩

private theorem pageUnpermPhase3Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp3 : (extractPageUnperm L s.mem).cleanPhase = 3) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase3Prog (L, u.cleanVp)) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hw := hvL.hwEq ▸ hvL.hw_pos
  unfold pageUnpermPhase3Prog
  rw [PageUnpermState.unpermStep_def, ite_eq_right (by omega : u.cleanPhase ≠ 1),
    ite_eq_right (by omega : u.cleanPhase ≠ 2), ite_eq_left hp3]
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 55) (Set.empty_subset _) (Memory.FramedTriple.read_bind (c := 54)
      (by omega) (?_ : Memory.FramedTriple L.w s _ 54 L.ownedSet _))).mono
    (by decide : 2 + (1 + 54) ≤ 57) fun _ _ h => h
  dsimp only
  have hr1_eq : s.mem (L.hdrBase + 6) = u.st.tailCount true := rfl
  by_cases hdone : u.st.tailCount true ≤ u.cleanVp
  · rw [hr1_eq, ite_eq_left hdone, ite_eq_left hdone]
    exact pageWriteClean_owned_framed (by decide) hwf hvL hfr
      (fits_of_lt_tail hvL (k := 4) (by
        have := hvL.pgB_pos
        omega))
      (hwf.mem_fits (L.hdrBase + 1)) (Nat.two_pow_pos _)
  · obtain ⟨_, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps hti
    rw [hr1_eq, ite_eq_right hdone, ite_eq_right hdone,
      ite_eq_left ⟨hfp_le.1, hfp_le.2, by omega⟩]
    exact pageUnpermPhase3Prog_swap_framed hwf hvL hfr hi hps hti hp3 hdone

/-- Single elementary in-place unpermutation step refining `PageUnpermState.unpermStep`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100`). -/
def pageUnpermStepBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let cvp ← Memory.read (L.hdrBase + 1)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 1 then
      pageUnpermPhase1Prog (L, cvp)
    else if ph = 2 then
      pageUnpermPhase2Prog (L, (cvp, coff))
    else if ph = 3 then
      pageUnpermPhase3Prog (L, cvp)
    else
      pure ()

theorem rwConfined_pageUnpermStepBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermStepBoundedProg L) := by
  have hhR := fun k hk => hdr_mem_of_meta_sub (fun _ ha => hR (Or.inl ha)) (k := k) hk
  unfold pageUnpermStepBoundedProg
  refine Memory.RWConfined.read_bind (hhR 0 (by decide)) (Memory.RWConfined.read_bind
    (hhR 1 (by decide)) (Memory.RWConfined.read_bind (hhR 12 (by decide)) ?_))
  exact Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase1Prog hw hR hW) fun _ =>
    Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase2Prog hw hR hW) fun _ =>
      Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase3Prog hw hR hW) fun _ =>
        Memory.RWConfined.pure _

theorem realizesBounded_pageUnpermStep :
    RealizesBounded .exact pageUnpermStepBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hp1 := realizesBounded_pageUnpermPhase1
  have hp2 := realizesBounded_pageUnpermPhase2
  have hp3 := realizesBounded_pageUnpermPhase3
  realize
  all_goals (
    rcases d with L
    obtain ⟨hv, hfr⟩ := h
    have hfr_w := hmem.frontier_fits
    have hhdr := hfr.1
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega)

theorem pageUnpermStepBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermStepBoundedProg L) 100 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hph0 : s.mem (L.hdrBase + 0) = u.cleanPhase := rfl
  have hcvp0 : s.mem (L.hdrBase + 1) = u.cleanVp := rfl
  have hco0 : s.mem (L.hdrBase + 12) = u.cleanOff := rfl
  unfold pageUnpermStepBoundedProg
  by_cases hp1 : u.cleanPhase = 1
  · have hp := pageUnpermPhase1Prog_framed hwf hvL hfr hi hps hti hp1
    eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
    · framed_triple_step
      framed_triple_step
      framed_triple_step
      conv =>
        arg 3
        simp only [hph0, hcvp0, ite_eq_left hp1]
      exact hp
    · decide
  · by_cases hp2 : u.cleanPhase = 2
    · have hp := pageUnpermPhase2Prog_framed hwf hvL hfr hi hps hti hp2
      eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
      · framed_triple_step
        framed_triple_step
        framed_triple_step
        conv =>
          arg 3
          simp only [hph0, hcvp0, hco0, ite_eq_right hp1, ite_eq_left hp2]
        exact hp
      · decide
    · by_cases hp3 : u.cleanPhase = 3
      · have hp := pageUnpermPhase3Prog_framed hwf hvL hfr hi hps hti hp3
        eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
        · framed_triple_step
          framed_triple_step
          framed_triple_step
          conv =>
            arg 3
            simp only [hph0, hcvp0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_left hp3]
          exact hp
        · decide
      · rw [PageUnpermState.unpermStep_def, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hp3]
        framed_walk [hph0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hp3]
        exact ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageUnpermStepBoundedProg L
    pure 0

private theorem memoryCost_pageUnpermIterStepProg_pos
    (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageUnpermIterStepProg x) s := by
  rcases x with ⟨L, _⟩
  unfold pageUnpermIterStepProg pageUnpermStepBoundedProg
  dsimp only
  prog_cost

/-- Batched in-place unpermutation refining `iterSwaps PageUnpermState.unpermStep fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100 * fuel` memory operations). -/
def pageRunUnpermBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageUnpermIterStepProg L fuel 0
    pure ()

theorem rwConfined_pageRunUnpermBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunUnpermBatchProg (L, fuel)) := by
  unfold pageRunUnpermBatchProg
  refine Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    (fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same
      (rwConfined_pageUnpermStepBoundedProg hw hR hW) (Memory.RWConfined.pure _), trivial⟩))
    (Memory.RWConfined.pure _)

theorem realizesBounded_pageRunUnpermBatch :
    RealizesBounded .exact pageRunUnpermBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hus := realizesBounded_pageUnpermStep
  have hstep : RealizesBounded .exact pageUnpermIterStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
    realize
    all_goals (
      rcases d with ⟨L, _⟩
      obtain ⟨hv, hfr⟩ := h
      have hw := hv.hw_pos
      dsimp only [Fits] at *
      first
        | exact hv
        | exact hfr)
  have hiter := (RealizesBounded.iterate₀ (WordEncoding.encode (α := PageArenaLayout))
    (WordEncoding.encode (α := ℕ)) hstep memoryCost_pageUnpermIterStepProg_pos).consequence
    (safe' := fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (work' := fun _ _ => 0)
    (fun _ ((L, _), fuel) s _ _ ⟨hv, hfr⟩ =>
      iterationSafe_of_stepInv pageUnpermIterStepProg _ _ L
        (fun _ _ s' => L.Valid _ ∧ L.inFrontier s'.frontier)
        (fun _ _ s' ⟨hv', hfr'⟩ => ⟨⟨hv', hfr'⟩, hv', by
          unfold pageUnpermIterStepProg
          rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
            (rwConfined_pageUnpermStepBoundedProg (hv'.hwEq ▸ hv'.hw_pos)
              Set.Subset.rfl Set.Subset.rfl).frontier_eq]
          exact hfr'⟩)
        ⟨hv, hfr⟩)
    (fun _ _ => le_rfl)
  realize
  all_goals (
    rcases d with ⟨L, fuel⟩
    dsimp only at h
    first
      | exact h.1
      | exact h.2)

theorem pageRunUnpermBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PageUnpermState.unpermStep fuel u
    Memory.FramedTriple L.w s (pageRunUnpermBatchProg (L, fuel)) (100 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  unfold pageRunUnpermBatchProg
  dsimp only
  have h100 : 100 * fuel + 0 ≤ 100 * fuel := by omega
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (Q := fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = (iterSwaps PageUnpermState.unpermStep fuel u).1 ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PageUnpermState.unpermStep fuel u).2 (arenaPairAt L s.mem) d)
    (fun k _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = (iterSwaps PageUnpermState.unpermStep k u).1 ∧
      (∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PageUnpermState.unpermStep k u).2 (arenaPairAt L s.mem) d) ∧
      (extractPageUnperm L t.mem).InvWithSlack slack ∧
      (extractPagePair L t.mem).pageSize = L.pgB ∧
      (extractPagePair L t.mem).totalItems ≤ L.nCap)
    ⟨hwf, rfl, rfl, fun _ _ => rfl, hi, hps, hti⟩
    (fun k hk _ t ⟨hwft, hfrt, hut, hart, hit, hpst, htit⟩ _ => ?_)
    fun _ t ⟨hwft, hfrt, hut, hart, _⟩ _ => ⟨hwft, hfrt, hut, hart⟩).2.call
    Set.Subset.rfl fun _ _ ⟨hwft, hfrt, hut, hart⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hwft, hfrt, hut, hart⟩).mono h100 fun _ _ h => h
  refine ⟨trivial, ?_⟩
  unfold pageUnpermIterStepProg
  dsimp only
  refine ((pageUnpermStepBoundedProg_framedTriple hwft hvL (hfrt ▸ hfr) hit hpst htit).call
    Set.Subset.rfl fun _ t' ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
      Memory.FramedTriple.pure (a := (0 : ℕ)) ?_).mono (by decide : 100 + 0 ≤ 100)
    fun _ _ h => h
  obtain ⟨hit', _, hpst', _, htit', _, hsw', _⟩ := PageUnpermState.unpermStep_spec.{0} hit
  rw [iterSwaps_add (k₁ := k) (k₂ := 1)]
  rcases h_it : iterSwaps PageUnpermState.unpermStep k u with ⟨u₁, sws₁⟩
  simp only [iterSwaps, List.append_nil]
  rw [h_it] at hut hart
  dsimp only at hut hart
  refine ⟨hwft', hfrt'.trans hfrt, by
      rw [hut', hut], fun d hd_lt => ?_, by
      rw [hut']
      exact hit',
    by
      change (extractPageUnperm L t'.mem).st.pageSize = L.pgB
      rw [hut']
      exact hpst'.trans hpst,
    by
      change (extractPageUnperm L t'.mem).st.totalItems ≤ L.nCap
      rw [hut']
      exact htit'.trans_le htit⟩
  rw [hart' d hd_lt, hut, applySwaps_append]
  have hsw'' : ∀ sw ∈ u₁.unpermStep.2, sw.p₁ < u₁.st.totalItems ∧ sw.p₂ < u₁.st.totalItems := by
    rw [← hut]
    exact hsw'
  have hu1_ti : u₁.st.totalItems ≤ L.nCap := by
    rw [← hut]
    exact htit
  exact applySwaps_eqOn hart (fun sw hsw =>
    ⟨(hsw'' sw hsw).1.trans_le hu1_ti, (hsw'' sw hsw).2.trans_le hu1_ti⟩) hd_lt


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
