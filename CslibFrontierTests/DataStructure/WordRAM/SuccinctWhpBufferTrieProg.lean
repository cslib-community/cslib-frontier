/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg
import CslibFrontier.DataStructure.Memory.TripleFrame

/-!
# Client Tests for In-Place `SuccinctWhpBufferTrieProg`

Exercises:
1. Dual-buffer `BufRt` (`rt₀`, `rt₁`) `FramedTriple`, `RWConfined`, `ItemsTailFrame`
   (`dirtyBuckets` preservation), and `BufRt.other_memRep` across all six operations.
2. SOSA `epochMetaWordsWhp` layout witness (header slots `18..21`) discharging `rt₀.Valid w`,
   `rt₁.Valid w`, and `Disjoint rt₀.ownedSet rt₁.ownedSet`.
3. Composing all six `realizesBounded_buf*Rt` certificates via `realize`.
-/

namespace CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBufferTrieProg

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## 1. Dual-buffer `FramedTriple`, `RWConfined`, `ItemsTailFrame`, and `other_memRep` -/

section DualBuffer

private theorem disjoint_meta_owned {rt₀ rt₁ : BufRt}
    (hdisj : Disjoint rt₀.ownedSet rt₁.ownedSet) : Disjoint rt₀.metaSet rt₁.ownedSet :=
  hdisj.mono_left fun _ ha => Or.inl (Or.inr ha)

private theorem disjoint_hcm_owned {rt₀ rt₁ : BufRt}
    (hdisj : Disjoint rt₀.ownedSet rt₁.ownedSet) :
    Disjoint (rt₀.hdrSet ∪ rt₀.childSet ∪ rt₀.metaSet) rt₁.ownedSet :=
  hdisj.mono_left Set.subset_union_left

private theorem disjoint_meta_items {w : ℕ} {rt : BufRt} (hv : rt.Valid w) :
    Disjoint rt.metaSet rt.itemsSet :=
  (disjoint_hcm_items hv).mono_left fun _ ha => Or.inr ha

example {w rKey id b loc k : ℕ} {rt₀ rt₁ : BufRt} {tr₀ tr₁ : BufTrie}
    {map₀ : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hv₀ : rt₀.Valid w) (hfr₀ : rt₀.inFrontier s.frontier) (hw₁ : 0 < rt₁.w)
    (hdisj : Disjoint rt₀.ownedSet rt₁.ownedSet)
    (hrep₀ : rt₀.MemRep tr₀ s.mem) (hrep₁ : rt₁.MemRep tr₁ s.mem)
    (hvb₀ : ValidBufTrie rt₀.cTab rt₀.bChar tr₀ map₀)
    (hna : tr₀.nodeAlloc + rt₀.cTab ≤ rt₀.maxNodes) (hia : tr₀.itemAlloc < rt₀.qEp)
    (hb : b < 2 ^ rt₀.gBits) (hloc : loc < 2 ^ rt₀.gBits) :
    Memory.FramedTriple w s (bufEverPresentRtProg (rt₀, rKey)) (2 * rt₀.cTab + 2) ∅
      (fun r t => t = s ∧ r = (if bufEverPresent rt₀.cTab rt₀.bChar tr₀ rKey then 1 else 0)) ∧
    Memory.FramedTriple w s (bufLookupRtProg (rt₀, rKey)) (2 * rt₀.cTab + 8) ∅
      (fun r t => t = s ∧ r = (match bufLookup rt₀.cTab rt₀.bChar tr₀ rKey with
        | none => (0, (0, 0)) | some (b', loc') => (1, (b', loc')))) ∧
    Memory.FramedTriple w s (bufCheckSlotRtProg (rt₀, id)) 12 ∅
      (fun r t => t = s ∧ r = (match bufCheckSlot tr₀ id with
        | none => (0, (0, 0)) | some (b', loc') => (1, (b', loc')))) ∧
    Memory.FramedTriple w s (bufDeleteRtProg (rt₀, rKey)) (2 * rt₀.cTab + 8) rt₀.metaSet
      (fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        rt₀.MemRep (bufDelete rt₀.cTab rt₀.bChar tr₀ rKey) s'.mem ∧
        rt₁.MemRep tr₁ s'.mem ∧ rt₀.ItemsTailFrame s.mem s'.mem) ∧
    Memory.FramedTriple w s (bufInsertRtProg ((rt₀, rKey), (b, loc))) (20 * rt₀.cTab + 24)
      rt₀.ownedSet
      (fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        rt₀.MemRep (bufInsert rt₀.cTab rt₀.bChar tr₀ rKey b loc) s'.mem ∧
        rt₁.MemRep tr₁ s'.mem ∧ rt₀.ItemsTailFrame s.mem s'.mem) ∧
    Memory.FramedTriple w s (bufClearStepsRtProg (rt₀, k)) (15 * k)
      (rt₀.hdrSet ∪ rt₀.childSet ∪ rt₀.metaSet)
      (fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        rt₀.MemRep (bufClearSteps k tr₀) s'.mem ∧
        rt₁.MemRep tr₁ s'.mem ∧ rt₀.ItemsTailFrame s.mem s'.mem) := by
  refine ⟨bufEverPresentRtProg_framedTriple hv₀ hfr₀ hrep₀ hvb₀,
    bufLookupRtProg_framedTriple hv₀ hfr₀ hrep₀ hvb₀,
    bufCheckSlotRtProg_framedTriple hv₀ hfr₀ hrep₀ hvb₀.bounds.2.1, ?_, ?_, ?_⟩
  · obtain ⟨hfr_eq, hmc, hvp, hrep', hrw⟩ :=
      bufDeleteRtProg_spec hv₀ hrep₀ hvb₀ (rKey := rKey)
    exact framedTriple_iff_realization.mpr
      ⟨hvp ⟨hwf, hfr₀⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr₀⟩),
        hrep', BufRt.other_memRep hw₁ (disjoint_meta_owned hdisj) hrw hrep₁,
        BufRt.ItemsTailFrame.of_disjoint hv₀.hw_pos (disjoint_meta_items hv₀)
          fun _ ha => hrw.mem_eq_of_not_mem ha⟩
  · obtain ⟨hfr_eq, hmc, hvp, hrep', hrw, htail⟩ :=
      bufInsertRtProg_spec hv₀ hrep₀ hvb₀ hna hia hb hloc (rKey := rKey)
    exact framedTriple_iff_realization.mpr
      ⟨hvp ⟨hwf, hfr₀⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr₀⟩),
        hrep', BufRt.other_memRep hw₁ hdisj hrw hrep₁, htail⟩
  · obtain ⟨hfr_eq, hmc, hvp, hrep', hrw⟩ :=
      bufClearStepsRtProg_spec hv₀ hrep₀ hvb₀.toClearable (k := k)
    exact framedTriple_iff_realization.mpr
      ⟨hvp ⟨hwf, hfr₀⟩, hmc, hrw.modifies, hfr_eq, wellFormed_clientState hwf (hvp ⟨hwf, hfr₀⟩),
        hrep', BufRt.other_memRep hw₁ (disjoint_hcm_owned hdisj) hrw hrep₁,
        BufRt.ItemsTailFrame.of_disjoint hv₀.hw_pos (disjoint_hcm_items hv₀)
          fun _ ha => hrw.mem_eq_of_not_mem ha⟩

end DualBuffer

/-! ## 2. SOSA `epochMetaWordsWhp` alignment (`header 18..21`) -/

section SosaParams

private def sosaPreWords (c w N : ℕ) : ℕ :=
  32 +
  BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (bWhp N) +
  BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (fpBitsWhp N) +
  packedWords (16 * numBucketsWhp N) (globalPtrBits N) w +
  packedWords (numBucketsWhp N * maxSlabsPerBktWhp N) (globalPtrBits N) w +
  packedWords (8 * numBucketsWhp N * slabSize N) (globalPtrBits N) w +
  packedWords (4 * (N / slabSize N + 4)) (globalPtrBits N) w +
  packedWords (16 * maxTailWhp N) (globalPtrBits N) w +
  packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w +
  packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w +
  packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w

private def sosaBufRt (c w N metaBase ep : ℕ) : BufRt :=
  let ptrB := globalPtrBits N
  let cLen := packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) ptrB w
  let mLen := packedWords (6 * maxTrieNodesWhp c N) ptrB w
  let iLen := packedWords (6 * qEpochWhp N + 6) ptrB w
  let offC0 := sosaPreWords c w N
  let offC1 := offC0 + cLen
  let offM0 := offC1 + cLen
  let offM1 := offM0 + mLen
  let offI0 := offM1 + mLen
  let offI1 := offI0 + iLen
  { base := metaBase
    w := w
    gBits := ptrB
    bChar := bCharWhp N
    powBChar := 2 ^ bCharWhp N
    maskBChar := 2 ^ bCharWhp N - 1
    cTab := cTabWhp c
    qEp := qEpochWhp N
    maxNodes := maxTrieNodesWhp c N
    offChild := if ep = 0 then offC0 else offC1
    offMeta := if ep = 0 then offM0 else offM1
    offItems := if ep = 0 then offI0 else offI1
    hdrNA := if ep = 0 then 18 else 20
    hdrIA := if ep = 0 then 19 else 21 }

private theorem sosaBufRt_endAddr_le {c w N metaBase ep : ℕ}
    (hth : whpThreshold c ≤ N) (hep : ep = 0 ∨ ep = 1) :
    (sosaBufRt c w N metaBase ep).endAddr ≤ metaBase + epochMetaWordsWhp c w N := by
  have heq : epochMetaWordsWhp c w N =
      sosaPreWords c w N +
        2 * packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) (globalPtrBits N) w +
        2 * packedWords (6 * maxTrieNodesWhp c N) (globalPtrBits N) w +
        2 * packedWords (6 * qEpochWhp N + 6) (globalPtrBits N) w +
        packedWords (4 * (N / pageSizeWhp N + 4)) (globalPtrBits N) w +
        packedWords (16 * pageSizeWhp N) (globalPtrBits N) w := by
    unfold epochMetaWordsWhp sosaPreWords
    rw [ite_eq_right (Nat.not_lt.mpr hth)]
  rcases hep with rfl | rfl <;>
    (dsimp only [BufRt.endAddr, BufRt.itemsEntries, sosaBufRt]
     simp only [↓reduceIte, Nat.one_ne_zero]
     omega)

private theorem sosaBufRt_valid {c U w N metaBase ep : ℕ}
    (hth : whpThreshold c ≤ N) (hNU : N ≤ U) (hU : Fits w U)
    (hfit : Fits w (metaBase + epochMetaWordsWhp c w N)) (hep : ep = 0 ∨ ep = 1) :
    (sosaBufRt c w N metaBase ep).Valid w := by
  have hgk := globalPtrBits_le_w hNU hU
  have hpow_g : N < 2 ^ globalPtrBits N :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_pow_clog Nat.one_lt_two (N + 1))
  obtain ⟨_, _, _, _, _, hmt_lt, hq_lt, hpow_bc⟩ := large_bounds_lt_n_max hth
  have hbc_le : bCharWhp N ≤ globalPtrBits N := by
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow_bc.trans hpow_g)
    omega
  obtain ⟨_, _, _, htc_le, _, _⟩ := sublinear_table_bits_le hth
  have hg_pos := globalPtrBits_pos_of_large hth
  have htc_n : maxTrieNodesWhp c N * 2 ^ bCharWhp N ≤ N :=
    (Nat.le_mul_of_pos_right _ hg_pos).trans htc_le
  have hfit_child : Fits w (maxTrieNodesWhp c N * 2 ^ bCharWhp N) :=
    (htc_n.trans hNU).trans_lt hU
  have hfit_end : Fits w (sosaBufRt c w N metaBase ep).endAddr :=
    hfit.of_le (sosaBufRt_endAddr_le hth hep)
  have hpre32 : 32 ≤ sosaPreWords c w N := by
    dsimp only [sosaPreWords]
    omega
  rcases hep with rfl | rfl
  · refine ⟨rfl, hgk, hbc_le, rfl, rfl, by
        dsimp only [sosaBufRt]
        unfold maxTrieNodesWhp
        omega,
      hmt_lt.trans hpow_g, hq_lt.trans hpow_g, hfit_child, ?_, ?_, ?_, ?_, ?_, hfit_end⟩ <;>
      (dsimp only [sosaBufRt, BufRt.childEntries, BufRt.metaEntries, sosaPreWords]
       simp only [↓reduceIte]
       omega)
  · refine ⟨rfl, hgk, hbc_le, rfl, rfl, by
        dsimp only [sosaBufRt]
        unfold maxTrieNodesWhp
        omega,
      hmt_lt.trans hpow_g, hq_lt.trans hpow_g, hfit_child, ?_, ?_, ?_, ?_, ?_, hfit_end⟩ <;>
      (dsimp only [sosaBufRt, BufRt.childEntries, BufRt.metaEntries, sosaPreWords]
       simp only [Nat.one_ne_zero, ↓reduceIte]
       omega)

theorem sosa_dual_buf_valid_and_disjoint {c U w N metaBase : ℕ}
    (hth : whpThreshold c ≤ N) (hNU : N ≤ U) (hU : Fits w U)
    (hfit : Fits w (metaBase + epochMetaWordsWhp c w N)) :
    (sosaBufRt c w N metaBase 0).Valid w ∧
    (sosaBufRt c w N metaBase 1).Valid w ∧
    Disjoint (sosaBufRt c w N metaBase 0).ownedSet (sosaBufRt c w N metaBase 1).ownedSet := by
  refine ⟨sosaBufRt_valid hth hNU hU hfit (Or.inl rfl),
    sosaBufRt_valid hth hNU hU hfit (Or.inr rfl), ?_⟩
  have hpre32 : 32 ≤ sosaPreWords c w N := by
    unfold sosaPreWords
    omega
  rw [Set.disjoint_left]
  intro a ha0 ha1
  simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
    BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries, sosaBufRt, sosaPreWords,
    ↓reduceIte, Nat.one_ne_zero, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_Ico] at ha0 ha1
  rcases ha0 with (((rfl | rfl) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;>
    rcases ha1 with (((h1 | h1) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega

end SosaParams

/-! ## 3. Composing all six `realizesBounded_buf*Rt` certificates via `realize` -/

section RealizeTest

private def sixRtReadProg (d : (BufRt × ℕ) × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1.1
  let rKey ← pure d.1.2
  let id ← pure d.2
  let ep ← bufEverPresentRtProg (rt, rKey)
  let lk ← bufLookupRtProg (rt, rKey)
  let cs ← bufCheckSlotRtProg (rt, id)
  pure (ep, (lk.1, cs.1))

private theorem realizesBounded_sixRtRead :
    RealizesBounded .exact sixRtReadProg
      (WordEncoding.encode (α := (BufRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((rt, _), _) s =>
        rt.Valid w ∧ ∃ tr mapFn, rt.MemRep tr s.mem ∧ ValidBufTrie rt.cTab rt.bChar tr mapFn)
      (fun _ _ => 0) := by
  unfold sixRtReadProg
  have h1 := realizesBounded_bufEverPresentRt
  have h2 := realizesBounded_bufLookupRt
  have h3 := realizesBounded_bufCheckSlotRt
  realize
  all_goals
    rcases d with ⟨⟨rt, rKey⟩, id⟩
    obtain ⟨hv, tr, mapFn, hrep, hvb⟩ := h
    have hst1 := (bufEverPresentRtProg_spec hv hrep hvb (rKey := rKey)).1
    have hst2 := (bufLookupRtProg_spec hv hrep hvb (rKey := rKey)).1
    first
    | exact ⟨hv, tr, mapFn, hrep, hvb⟩
    | (rw [hst1]
       exact ⟨hv, tr, mapFn, hrep, hvb⟩)
    | (rw [hst1, hst2]
       exact ⟨hv, hrep.2.2.1.symm ▸ hrep.1, hrep.2.2.2.1.symm ▸ hrep.2.1⟩)

private theorem sixRtReadProg_state {w rKey id : ℕ} {rt : BufRt}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    (Memory.spec 0).clientState s (sixRtReadProg ((rt, rKey), id)) = s := by
  have hst1 := (bufEverPresentRtProg_spec hv hrep hvb (rKey := rKey)).1
  have hst2 := (bufLookupRtProg_spec hv hrep hvb (rKey := rKey)).1
  have hst3 := (bufCheckSlotRtProg_spec hv hrep hvb.bounds.2.1 (id := id)).1
  unfold sixRtReadProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, hst1, StateTransitionSpec.clientState_bind, hst2,
    StateTransitionSpec.clientState_bind, hst3]
  rfl

private def sixRtMutProg (d : (BufRt × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1
  let rKey ← pure d.1.2
  let b ← pure d.2.1
  let loc ← pure d.2.2
  bufDeleteRtProg (rt, rKey)
  bufInsertRtProg ((rt, rKey), (b, loc))
  bufClearStepsRtProg (rt, b)

private theorem realizesBounded_sixRtMut :
    RealizesBounded .exact sixRtMutProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((rt, rKey), (b, loc)) s =>
        rt.Valid w ∧ ∃ tr mapFn, rt.MemRep tr s.mem ∧
          ValidBufTrie rt.cTab rt.bChar tr mapFn ∧
          rKey < 2 ^ (rt.cTab * rt.bChar) ∧
          tr.nodeAlloc + rt.cTab ≤ rt.maxNodes ∧ tr.itemAlloc < rt.qEp ∧
          b < 2 ^ rt.gBits ∧ loc < 2 ^ rt.gBits)
      (fun _ _ => 0) := by
  unfold sixRtMutProg
  have h4 := realizesBounded_bufDeleteRt
  have h5 := realizesBounded_bufInsertRt
  have h6 := realizesBounded_bufClearStepsRt
  realize
  all_goals
    rcases d with ⟨⟨rt, rKey⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, tr, mapFn, hrep, hvb, hrk, hna, hia, hb, hloc⟩ := h
    have hdel := bufDeleteRtProg_spec hv hrep hvb (rKey := rKey)
    have hvb_del := hvb.delete_spec hrk
    have hna_del : (bufDelete rt.cTab rt.bChar tr rKey).nodeAlloc + rt.cTab ≤ rt.maxNodes :=
      hvb_del.2.1.symm ▸ hna
    have hia_del : (bufDelete rt.cTab rt.bChar tr rKey).itemAlloc < rt.qEp :=
      hvb_del.2.2.1.symm ▸ hia
    have hins := bufInsertRtProg_spec hv hdel.2.2.2.1 hvb_del.1 hna_del hia_del hb hloc
      (rKey := rKey)
    have hvb_ins := hvb_del.1.insert_spec (b := b) (loc := loc) hrk
    first
    | exact ⟨hv, tr, mapFn, hrep, hvb⟩
    | (dsimp only [BufRtInsertPre]
       exact ⟨hv, _, _, hdel.2.2.2.1, hvb_del.1, hna_del, hia_del⟩)
    | (dsimp only [BufRtClearStepsPre]
       change rt.Valid w ∧ ∃ tr', rt.MemRep tr' ((Memory.spec 0).clientState
         ((Memory.spec 0).clientState s (bufDeleteRtProg (rt, rKey)))
         (bufInsertRtProg ((rt, rKey), (b, loc)))).mem ∧ ClearableBufTrie tr'
       exact ⟨hv, _, hins.2.2.2.1, hvb_ins.1.toClearable⟩)

private def sixRtOpsProg (d : (BufRt × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1.1
  let rKey ← pure d.1.2
  let b ← pure d.2.1
  let res ← sixRtReadProg ((rt, rKey), b)
  sixRtMutProg d
  pure res

private theorem realizesBounded_sixRtOps :
    RealizesBounded .exact sixRtOpsProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((rt, rKey), (b, loc)) s =>
        rt.Valid w ∧ ∃ tr mapFn, rt.MemRep tr s.mem ∧
          ValidBufTrie rt.cTab rt.bChar tr mapFn ∧
          rKey < 2 ^ (rt.cTab * rt.bChar) ∧
          tr.nodeAlloc + rt.cTab ≤ rt.maxNodes ∧ tr.itemAlloc < rt.qEp ∧
          b < 2 ^ rt.gBits ∧ loc < 2 ^ rt.gBits)
      (fun _ _ => 0) := by
  unfold sixRtOpsProg
  have hr := realizesBounded_sixRtRead
  have hm := realizesBounded_sixRtMut
  realize
  all_goals
    rcases d with ⟨⟨rt, rKey⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, tr, mapFn, hrep, hvb, hrk, hna, hia, hb, hloc⟩ := h
    have hst := sixRtReadProg_state hv hrep hvb (rKey := rKey) (id := b)
    first
    | exact hv
    | exact ⟨tr, mapFn, hrep, hvb⟩
    | (rw [hst]
       exact ⟨tr, mapFn, hrep, hvb, hrk, hna, hia, hb, hloc⟩)

end RealizeTest

end CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBufferTrieProg
