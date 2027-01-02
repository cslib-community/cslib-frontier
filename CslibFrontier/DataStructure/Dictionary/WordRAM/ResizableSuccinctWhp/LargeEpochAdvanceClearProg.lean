/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.Tactic.UpdateSimp

/-!
# Large-Epoch Second-Half Clearing and Rollover (`LargeEpochAdvanceClearProg`)

Word-RAM realization ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) of the shared
`BufOld`-plus-clock-scalar frame bridge (`TrieScalarFrame`, `trieScalar_frame`,
`TrieScalarFrame.mk_subStep_inv`) and the second-half sub-epoch clearing and buffer-role rollover
phase `advanceClearHalfProg` (`qEpochWhp N / 2 ≤ subStep`):

* `trieScalar_frame` certifies that any write confined to `trieScalarSet fl (1 - curBufRole)`
  (the full `BufOld` footprint plus scalar header words `3`, `4`, and `5` for `curBufRole`,
  `subStep`, and `drainPos`) preserves the parameter table, pool, hash seeds, dictionary
  refinement, `BufCur` representations, all B+-tree slice representations, `fl.io.ownedSet`,
  allocated words outside `fl.OwnsFastAddr`, `fastKeyAt`, and every other field of
  `extractFastMeta`.
* `TrieScalarFrame.mk_subStep_inv` rebuilds `FastEpochInvGen` across any same-role `subStep`
  update (shared by first-half advancement in `LargeEpochAdvanceProg` and the non-rollover
  second-half step here), deriving `subStep < qEpochWhp fl.N / 2` for active salt search directly
  from the supplied `old_half` invariant.
* `advanceClearHalfProg` runs `fastBufClearStepsProg` (`4 * (cTabWhp c + 2)` clear pops) on
  `BufOld`, then either increments `subStep := subStep + 1` (when `subStep + 1 < qEpochWhp N`) or
  rolls over (`curBufRole := 1 - curBufRole`, `subStep := 0`, `drainPos := 0`) with the freshly
  cleared trie as the new active `BufCur`, restoring `FastEpochInv` from `FastEpochInvGen 1`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.trieScalarSet`: static memory
  footprint covering `(fl.trieL.toBufRt oldRole).ownedSet` and scalar header words `3`, `4`, `5`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.TrieScalarFrame`: named `Prop`
  structure bundling cross-region preservation across `trieScalarSet`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.AdvanceSubEpochHalf2`: named `Prop`
  postcondition structure for the second-half clearing and rollover step.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.AdvanceClearHalfPre`: parameter-free
  Word-RAM safety precondition restricting `FastEpochInvPre` to `¬(subStep < qEpochWhp fl.N / 2)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceClearHalfProg`: non-exposed
  `@[irreducible]` second-half clearing and rollover program
  (`cost ≤ 60 * (cTabWhp c + 2) + 22`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.trieScalar_frame`: cross-region
  frame theorem for `Memory.Modifies (trieScalarSet fl (1 - curBufRole))`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.TrieScalarFrame.mk_subStep_inv`:
  same-role `FastEpochInvGen` reconstruction across a `subStep` update and `BufOld` replacement.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceClearHalfProg_framedTriple`:
  `Memory.FramedTriple` specification for `advanceClearHalfProg` from `FastEpochInvGen 1` when
  `¬(subStep < qEpochWhp fl.N / 2)`, establishing `AdvanceSubEpochHalf2`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_advanceClearHalf`:
  parameter-free `RealizesBounded .exact` certificate (`¬ReadsWidth`, `work = 0`) for
  `advanceClearHalfProg` under `AdvanceClearHalfPre`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: `BufOld` and Clock-Scalar Frame Bridge -/

/-- Static memory footprint covering `(fl.trieL.toBufRt oldRole).ownedSet` together with scalar
header words `3` (`curBufRole`), `4` (`subStep`), and `5` (`drainPos`). -/
@[expose] def trieScalarSet (fl : FastEpochLayout) (oldRole : ℕ) : Set ℕ :=
  (fl.trieL.toBufRt oldRole).ownedSet ∪ {fl.metaBase + 3, fl.metaBase + 4, fl.metaBase + 5}

/-- Cross-region preservation record across a transition modifying only
`trieScalarSet fl (1 - (extractFastMeta fl s.mem).curBufRole)`: records `fl.ParamTable`,
`metaBase = fl.N`, `metaBase + 1 = 0`, both hash-seed representations, `fl.sysL.StateInv`,
`PoolItemsRefines`, every `BufCur` `MemRep`, every in-bounds B+-tree slice `MemRep`,
`fl.io.ownedSet`, allocated words below `s.frontier` outside `fl.OwnsFastAddr`, `fastKeyAt` on
live pool slots, and `extractFastMeta` changing only at `curBufRole`, `subStep`, and
`drainPos`. -/
structure TrieScalarFrame (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s t : Memory.State) : Prop where
  /-- Static 64-word parameter table holds at `t`. -/
  param_table : fl.ParamTable t.mem
  /-- Epoch header word `+0` stores `fl.N`. -/
  hdr_N : t.mem fl.metaBase = fl.N
  /-- Epoch header word `+1` remains `0` (fast mode). -/
  mode_zero : t.mem (fl.metaBase + 1) = 0
  /-- Bucket hash seed representation holds at `t`. -/
  seed_bkt : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem
  /-- Fingerprint hash seed representation holds at `t`. -/
  seed_fp : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem
  /-- Block-pool and backing slot-I/O invariant holds for the same `bp` and `slack`. -/
  bp_inv : fl.sysL.StateInv bp slack t.mem
  /-- Abstract dictionary refinement holds for the same `s_abs`. -/
  refines : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
    bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs
  /-- Every `BufTrie` represented at `s`'s `curBufRole` remains represented at `t`. -/
  cur_memRep :
    ∀ tr : BufTrie,
      (fl.trieL.toBufRt (extractFastMeta fl s.mem).curBufRole).MemRep tr s.mem →
      (fl.trieL.toBufRt (extractFastMeta fl s.mem).curBufRole).MemRep tr t.mem
  /-- Every in-bounds B+-tree slice `(b', r)` retains its `MemRep`. -/
  bt_pres :
    ∀ b' < numBucketsWhp fl.N, ∀ r < 3, ∀ sl,
      (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl s.mem →
      (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl t.mem
  /-- Slot I/O memory (`fl.io.ownedSet`) is unchanged. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s.mem addr
  /-- All allocated words below `s.frontier` outside `fl.OwnsFastAddr` are unchanged. -/
  outside_frame : ∀ addr < s.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s.mem addr
  /-- Reconstructed pool keys match `s` on every live `(b', loc')`. -/
  key_eq :
    ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc'
  /-- Extracted metadata matches `s` except at header words `3`, `4`, and `5`. -/
  meta_eq :
    extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        curBufRole := t.mem (fl.metaBase + 3)
        subStep := t.mem (fl.metaBase + 4)
        drainPos := t.mem (fl.metaBase + 5) }

/-- Any modification confined to `trieScalarSet fl (1 - (extractFastMeta fl s.mem).curBufRole)`
from a valid `FastEpochInvGen` state satisfies `TrieScalarFrame`. -/
theorem trieScalar_frame {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hmod : Memory.Modifies (trieScalarSet fl (1 - (extractFastMeta fl s.mem).curBufRole)) s t) :
    TrieScalarFrame fl bp slack θ_bkt θ_fp s_abs s t := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hmf : fl.metaBase + offEpochEnd fl.c fl.w fl.N ≤ s.frontier :=
    offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  set cr := (extractFastMeta fl s.mem).curBufRole
  have hcur : cr < 2 := hinv.role_lt
  have hord : 36 ≤ offBktMeta fl.c fl.w fl.N ∧
      offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N ∧
      offSlabDir fl.c fl.w fl.N ≤ offBTreeMeta fl.c fl.w fl.N ∧
      offBTreeMeta fl.c fl.w fl.N ≤ offTrieChild fl.c fl.w fl.N 0 ∧
      offTrieChild fl.c fl.w fl.N 0 ≤ offPageDir fl.c fl.w fl.N ∧
      offPageDir fl.c fl.w fl.N ≤ offEpochEnd fl.c fl.w fl.N := by wram_omega
  have hS_bds {a} (ha : a ∈ trieScalarSet fl (1 - cr)) :
      (fl.metaBase + 3 ≤ a ∧ a < fl.metaBase + 6) ∨ (fl.metaBase + 32 ≤ a ∧ a < fl.metaBase + 36) ∨
      (fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ≤ a ∧
        a < fl.metaBase + offPageDir fl.c fl.w fl.N) :=
    ha.elim (fun ht => Or.inr (fl.trie_owned_bounds (1 - cr) a ht)) fun hs => by
      rcases hs with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
  have hkeep (a : ℕ) (h1 : (a < fl.metaBase + 32 ∧ (a < fl.metaBase + 3 ∨ fl.metaBase + 6 ≤ a)) ∨
      (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a ∧
        a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0)) : t.mem a = s.mem a :=
    hmod.2 a (by omega) fun ha => by
      rcases hS_bds ha with _ | _ | _ <;> omega
  have hio : ∀ a ∈ fl.io.ownedSet, t.mem a = s.mem a := fun a ha =>
    hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun hS =>
      hv.disj_fast_io a (by rcases hS_bds hS with _ | _ | _ <;> omega) ha
  have hout : ∀ a < s.frontier, ¬fl.OwnsFastAddr a → t.mem a = s.mem a := fun a hfr hno =>
    hmod.2 a hfr fun hS => hno (hS.elim (fl.trie_owns (1 - cr) a) fun hs => by
      rcases hs with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩)
  obtain ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
  have hbp' := BlockPoolRep.congr_mem hv.mp_valid hbp_bal.core hbp_rep fun a ha =>
    hkeep a (by rcases hv.mp_footprint_bounds ha with _ | _ <;> omega)
  obtain ⟨hN', hsb', hsf', hsys', _, href'⟩ :=
    FastEpochInvGen.fixed_pool_core hv hinv hbp' hio hout
  have hp_lt := hv.pBase_lt_meta
  refine ⟨hinv.param_table.congr fun a h1 h2 => hout a (by omega) (hv.not_ownsFast_pBase h1 h2),
    hN', (hkeep _ (by omega)).trans hinv.mode_zero, hsb', hsf', hsys', href',
    fun _ => BufRt.MemRep.congr hw fun a ha => hmod.2 a
      (((hv.trie_valid_w cr).owned_lt_end a ha).trans_le (trie_inFrontier hv cr)) fun hS =>
      hS.elim (Set.disjoint_left.mp (EpochTrieLayout.toBufRt_disjoint hv.trie_valid hcur
        (by omega) (by omega)) ha) fun hs => by
        rcases hs with rfl | rfl | rfl <;> rcases fl.trie_owned_bounds cr _ ha with _ | _ <;> omega,
    fun b' hb' r hr' sl hsr => fl.btL.memRep_congr_owned hv.bt_valid hb' hr' (fun a ha =>
      hkeep a (by rcases shadow_owned_mem_bounds (b := 0) (shRole := 0) hv (.inl ha) with _ | _ <;>
        omega)) hsr,
    hio, hout, fun _ hb' _ hl' => fastKeyAt_eq_of_fixed_pool hv hinv.bp_inv hio hb' hl', ?_⟩
  have hob : offBktMeta fl.c fl.w fl.N + packedWords (16 * numBucketsWhp fl.N)
      (globalPtrBits fl.N) fl.w = offSlabDir fl.c fl.w fl.N := rfl
  have hlane (l : ℕ) (hl : l < 16) :
      (fun b => if b < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w t.mem (16 * b + l) else 0) =
      fun b => if b < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w s.mem (16 * b + l) else 0 := by
    funext b
    split_ifs with hb
    · exact readPacked_congr (N := 16 * numBucketsWhp fl.N) hw
        (fun a ⟨_, _⟩ => hkeep a (by omega)) (by omega)
    · rfl
  dsimp only [extractFastMeta]
  congr 1 <;> first | exact hkeep _ (by omega) | exact hlane _ (by decide)

private theorem TrieScalarFrame.bkt_tiers {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hf : TrieScalarFrame fl bp slack θ_bkt θ_fp s_abs s t)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree) :
    ∃ hbm : ∀ b < numBucketsWhp fl.N, FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b,
      FastBufTrieTierInv fl bp θ_bkt θ_fp t.mem (extractFastMeta fl s.mem).curBufRole
        curTr mapCur ∧
      (∀ (b : ℕ) (hb : b < numBucketsWhp fl.N),
        FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur mapOld b (hbm b hb).bktSalt_lt
          (mapBTree b)) ∧
      (∀ (b : ℕ) (hb : b < numBucketsWhp fl.N), ∀ loc < bp.bktCount b,
        ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt t.mem b loc = u.val ∧
          (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, loc) ∨
            mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, loc) ∨
            mapBTree b (fpHash fl.c fl.U fl.N θ_fp
              ⟨(extractFastMeta fl t.mem).bktSalt b, (hbm b hb).bktSalt_lt⟩ u) = some loc)) ∧
      (∀ b < numBucketsWhp fl.N, (extractFastMeta fl t.mem).shadowCode b ≠ 0 →
        FastShadowCompInv fl bp t.mem mapBTree b) := by
  have hfm := hf.meta_eq
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  obtain ⟨sl0, hsl0, hv0⟩ := (htiers.bt_tier 0 hb0).slice
  obtain ⟨hbt, hcomp⟩ := shadow_bt_complete_preserves (b := 0) (shRole := 0) (t := t) hinv htiers
    (by rw [hfm]) (fun _ _ => ⟨by rw [hfm], by rw [hfm]⟩)
    (fun b' hb' r' hr' _ sl h => hf.bt_pres b' hb' r' hr' sl h)
    ⟨sl0, hfm.symm ▸ hf.bt_pres 0 hb0 _ (hinv.bkt_meta_bounds 0 hb0).curRole_lt sl0 hsl0,
      hfm.symm ▸ hv0⟩ hf.key_eq
  exact ⟨fun b' hb' =>
      let ⟨h1, h2, h3, h4⟩ := hinv.bkt_meta_bounds b' hb'
      ⟨hfm.symm ▸ h1, hfm.symm ▸ h2, hfm.symm ▸ h3, hfm.symm ▸ h4⟩,
    ⟨hf.cur_memRep curTr htiers.cur_tier.mem_rep, htiers.cur_tier.valid, fun rk b' loc' hm =>
      let ⟨hb', hl', u', hrk', hk'⟩ := htiers.cur_tier.sound rk b' loc' hm
      ⟨hb', hl', u', hrk', (hf.key_eq b' hb' loc' hl').trans hk'⟩⟩,
    hbt, hcomp, fun b' hb' hsc' =>
      let ⟨h1, h2, h3, h4, sm, hm, hrep_s, hv_s, heq_s⟩ :=
        htiers.shadow b' hb' (by simpa only [hfm] using hsc')
      ⟨hfm.symm ▸ h1, hfm.symm ▸ h2, hfm.symm ▸ h3, hfm.symm ▸ h4, sm, hm,
        hfm.symm ▸ hf.bt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 sm hrep_s,
        hfm.symm ▸ hv_s, by simpa only [hfm] using heq_s⟩⟩

/-- Rebuild `FastEpochInvGen slackOut` across a `TrieScalarFrame` transition that updates only
`subStep := ss'` in `extractFastMeta` and replaces `BufOld` with `oldTr'` (keeping `mapCur`,
`mapOld`, and `mapBTree`), given the new `subStep` bound, `BufCur` item bound, `BufOld` `MemRep`,
and `old_half` invariant. -/
theorem TrieScalarFrame.mk_subStep_inv {slackIn slackOut ss' : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State} {curTr oldTr oldTr' : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hf : TrieScalarFrame fl bp slack θ_bkt θ_fp s_abs s t)
    (hinv : FastEpochInvGen slackIn fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackIn fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hfm : extractFastMeta fl t.mem = { extractFastMeta fl s.mem with subStep := ss' })
    (hlt : ss' < qEpochWhp fl.N) (hcur_le : curTr.itemAlloc ≤ ss' + slackOut)
    (hrep_old : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep oldTr' t.mem)
    (hold_half :
      let fm := extractFastMeta fl t.mem
      let Q := qEpochWhp fl.N
      if fm.subStep < Q / 2 then
        ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr' mapOld ∧
        oldTr'.itemAlloc ≤ Q ∧
        oldTr'.nodeAlloc ≤ 1 + cTabWhp fl.c * Q ∧
        fm.drainPos ≤ Q ∧
        (∀ id < min fm.drainPos oldTr'.itemAlloc, bufCheckSlot oldTr' id = none) ∧
        (∀ rk b loc, mapOld rk = some (b, loc) →
          mapCur rk = none ∧
          b < numBucketsWhp fl.N ∧ loc < bp.bktCount b ∧
          ∃ u : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
            fastKeyAt fl bp θ_bkt t.mem b loc = u.val)
      else
        mapOld = (fun _ => none) ∧
        fm.tryAct = 0 ∧
        ClearableBufTrie oldTr' ∧
        oldTr'.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * Q) -
          4 * (cTabWhp fl.c + 2) * (fm.subStep - Q / 2))) :
    FastEpochInvGen slackOut fl bp slack θ_bkt θ_fp t.mem s_abs := by
  obtain ⟨hbm, hcur_t, hbt, hcomp, hsh⟩ := hf.bkt_tiers hinv htiers
  refine ⟨hf.param_table, hf.hdr_N, hf.mode_zero, hf.seed_bkt, hf.seed_fp, hf.bp_inv,
    hinv.bkt_le_capMax, hf.refines, hfm.symm ▸ hinv.role_lt, hfm.symm ▸ hlt, hbm,
    ⟨curTr, oldTr', mapCur, mapOld, mapBTree, hfm.symm ▸ hcur_t, hfm.symm ▸ hcur_le,
      htiers.cur_node_le, hfm.symm ▸ hrep_old, hold_half, hbt, hcomp, hsh,
      hfm.symm ▸ htiers.try_le, fun hta1 => ?_⟩⟩
  have hsub' : (extractFastMeta fl t.mem).subStep < qEpochWhp fl.N / 2 := by_contra fun hn =>
    let ⟨_, hta0, _, _⟩ := (ite_eq_right hn).mp hold_half
    Nat.one_ne_zero (hta1.symm.trans hta0)
  have hs_ta : (extractFastMeta fl s.mem).tryAct = 1 := by simpa only [hfm] using hta1
  obtain ⟨_, hb_t, hs_t, htp_le, hsc_t, hti_le, slT, tryMap, hrepT, hvT, hsT, hcT⟩ :=
    htiers.try_inv hs_ta
  refine ⟨hsub', hfm.symm ▸ hb_t, hfm.symm ▸ hs_t, hfm.symm ▸ htp_le, hfm.symm ▸ hsc_t,
    hfm.symm ▸ hti_le, slT, tryMap,
    hfm.symm ▸ hf.bt_pres _ hb_t _ (tryRoleOf_lt_and_ne _).1 slT hrepT, hfm.symm ▸ hvT,
    fun fp' loc' htm => ?_, fun loc' hl' u' hk' hmb' => ?_⟩
  · obtain ⟨hl', u', hk', hmb', hfp_t⟩ := hsT fp' loc' htm
    refine ⟨hfm.symm ▸ hl', u', ?_, by simpa only [hfm] using hmb',
      by simpa only [hfm] using hfp_t⟩
    simp only [hfm]
    exact (hf.key_eq _ hb_t _ (hl'.trans_le htp_le)).trans hk'
  · simp only [hfm] at hl' hk' hmb' ⊢
    exact hcT loc' hl' u' ((hf.key_eq _ hb_t _ (hl'.trans_le htp_le)).symm.trans hk') hmb'

/-! ## Section 2: Second-Half Clearing and Rollover Program -/

/-- Second-half clearing and rollover outcome: records `FastEpochInv` (with the same `bp` and
`s_abs`), preservation of `fl.io.ownedSet` and every pre-state `BufCur` `MemRep` from `s₀`,
`tryAct = 0`, the `extractFastMeta` update `subStep := subStep + 1` when
`subStep + 1 < qEpochWhp fl.N`, and when `subStep + 1 = qEpochWhp fl.N`, the rollover
`extractFastMeta` update (`curBufRole := 1 - curBufRole`, `subStep := 0`, `drainPos := 0`) plus
`tr.itemAlloc = 0` for every `BufTrie` represented at role `1 - curBufRole` in `t`. -/
structure AdvanceSubEpochHalf2 (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Steady-state `FastEpochInv` (`slackCur = 0`) holds with the same `bp` and `s_abs`. -/
  inv : FastEpochInv fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Slot I/O memory (`fl.io.ownedSet`) matches `s₀`. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- Every `BufTrie` represented at `s₀`'s `curBufRole` remains represented at that role in `t`. -/
  cur_memRep :
    ∀ tr : BufTrie,
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep tr s₀.mem →
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep tr t.mem
  /-- Candidate salt search is inactive (`tryAct = 0`) in `t`. -/
  tryAct_zero : (extractFastMeta fl t.mem).tryAct = 0
  /-- Non-rollover metadata update when `subStep + 1 < qEpochWhp fl.N`. -/
  step_meta :
    (extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N →
      extractFastMeta fl t.mem =
        { extractFastMeta fl s₀.mem with subStep := (extractFastMeta fl s₀.mem).subStep + 1 }
  /-- Rollover metadata update and empty `itemAlloc` of the newly active buffer role when
  `subStep + 1 = qEpochWhp fl.N`. -/
  rollover :
    (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N →
      extractFastMeta fl t.mem =
        { extractFastMeta fl s₀.mem with
          curBufRole := 1 - (extractFastMeta fl s₀.mem).curBufRole
          subStep := 0
          drainPos := 0 } ∧
      ∀ tr : BufTrie,
        (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep tr t.mem →
        tr.itemAlloc = 0

/-- Parameter-free Word-RAM safety precondition for `advanceClearHalfProg`: a valid
`FastEpochLayout` at `pBase` satisfying `FastEpochInvGen` in the clearing half
`¬(subStep < qEpochWhp fl.N / 2)`. -/
@[expose] def AdvanceClearHalfPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    ¬(extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2

private def advanceRolloverProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, oldR) => do
    fastWriteMetaProg ((pBase, 3), oldR)
    fastWriteMetaProg ((pBase, 4), 0)
    fastWriteMetaProg ((pBase, 5), 0)

/-- Execute one second-half sub-epoch step (`cost ≤ 60 * (cTabWhp c + 2) + 22`, `¬ReadsWidth`):
runs `fastBufClearStepsProg` on `BufOld`, then writes `subStep := subStep + 1` when
`subStep + 1 < qEpochWhp N`, or rolls over `curBufRole := 1 - curBufRole`, `subStep := 0`, and
`drainPos := 0`. -/
@[irreducible] def advanceClearHalfProg (pBase : ℕ) : Memory.Prog Unit := do
  let ss ← fastReadMetaProg (pBase, 4)
  let qMax ← Memory.read (pBase + 23)
  let curR ← fastReadMetaProg (pBase, 3)
  fastBufClearStepsProg (pBase, 1 - curR)
  if ss + 1 < qMax then
    fastWriteMetaProg ((pBase, 4), ss + 1)
  else
    advanceRolloverProg (pBase, 1 - curR)

private theorem writeMeta345_ft {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s)
    (hoff : off = 3 ∨ off = 4 ∨ off = 5) (hval : Fits w val) :
    Memory.FramedTriple w s (fastWriteMetaProg ((fl.pBase, off), val)) 2
      {fl.metaBase + 3, fl.metaBase + 4, fl.metaBase + 5} fun _ t =>
        t = ⟨Function.update s.mem (fl.metaBase + off) val, s.frontier⟩ ∧
        FastLayoutReady w fl t ∧ Memory.WellFormed w t :=
  ((fastWriteMetaProg_framedTriple hr (by omega) hval).wellFormed hwf).weaken
    (fun _ h => by
      rw [Set.mem_singleton_iff.mp h]
      rcases hoff with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl))
    fun _ _ ⟨⟨_, ht, hr'⟩, hwf'⟩ _ => ⟨ht, hr', hwf'⟩

private theorem advanceRolloverProg_ft {fl : FastEpochLayout} {w oldR : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s) (hold : oldR < 2) :
    Memory.FramedTriple w s (advanceRolloverProg (fl.pBase, oldR)) 6
      {fl.metaBase + 3, fl.metaBase + 4, fl.metaBase + 5} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        t.mem (fl.metaBase + 3) = oldR ∧ t.mem (fl.metaBase + 4) = 0 ∧
        t.mem (fl.metaBase + 5) = 0 := by
  dsimp only [advanceRolloverProg]
  refine FramedTriple.call (c₂ := 4) (writeMeta345_ft hwf hr (.inl rfl)
    (hr.1.fits_of_lt_2048 (by omega))) subset_rfl fun _ s₁ ⟨hs₁, hr₁, hwf₁⟩ _ => ?_
  refine FramedTriple.call (c₂ := 2) (writeMeta345_ft hwf₁ hr₁ (.inr (.inl rfl))
    (Nat.two_pow_pos w)) subset_rfl fun _ s₂ ⟨hs₂, hr₂, hwf₂⟩ _ => ?_
  refine (writeMeta345_ft hwf₂ hr₂ (.inr (.inr rfl)) (Nat.two_pow_pos w)).mono le_rfl
    fun _ t ⟨ht, _, hwf_t⟩ => ?_
  subst ht hs₂ hs₁
  dsimp only
  exact ⟨hwf_t, rfl, by update_simp, by update_simp, by update_simp⟩

private theorem rollover_clear_le {c Q ss na : ℕ} (heq : ss + 1 = Q)
    (hna : na ≤ max 1 ((1 + c * Q) - 4 * (c + 2) * (ss - Q / 2))) :
    na ≤ 4 * (c + 2) := by
  have h1 : Q ≤ 2 * (ss - Q / 2) + 2 := by omega
  have h2 : 1 + c * Q ≤ 4 * (c + 2) * (ss - Q / 2) + 4 * (c + 2) := by
    nlinarith [Nat.mul_le_mul_left c h1]
  omega

private theorem advance_rollover_inv {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ t : Memory.State}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen 1 fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers 1 fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hf : TrieScalarFrame fl bp slack θ_bkt θ_fp s_abs s₀ t)
    (hmap_none : mapOld = fun _ => none) (hta_t : (extractFastMeta fl t.mem).tryAct = 0)
    (hclr : ClearableBufTrie oldTr)
    (hna_in : oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
      4 * (cTabWhp fl.c + 2) * ((extractFastMeta fl s₀.mem).subStep - qEpochWhp fl.N / 2)))
    (heq : (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N)
    (hrep_t : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep
      (bufClearSteps (4 * (cTabWhp fl.c + 2)) oldTr) t.mem)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with
        curBufRole := 1 - (extractFastMeta fl s₀.mem).curBufRole
        subStep := 0
        drainPos := 0 }) :
    AdvanceSubEpochHalf2 fl bp slack θ_bkt θ_fp s_abs s₀ t := by
  obtain ⟨hbm, hcur_t, hbt, hcomp, hsh⟩ := hf.bkt_tiers hinv htiers
  have hq_half : 0 < qEpochWhp fl.N / 2 := Nat.div_pos ((Nat.mul_le_mul_left 2
    (sMaxWhp_pos fl.c fl.N)).trans (two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le).le) (by decide)
  obtain ⟨hv_new, hna_new, hia_new⟩ := hclr.clearSteps_spec (cTabWhp fl.c) (bCharWhp fl.N)
    (4 * (cTabWhp fl.c + 2)) (rollover_clear_le heq hna_in)
  have hia_cur : curTr.itemAlloc ≤ qEpochWhp fl.N := htiers.cur_item_le.trans_eq heq
  have ⟨_, _, _, h2, _⟩ := hrep_t
  refine ⟨⟨hf.param_table, hf.hdr_N, hf.mode_zero, hf.seed_bkt, hf.seed_fp, hf.bp_inv,
    hinv.bkt_le_capMax, hf.refines,
    hfm.symm ▸ (by omega : 1 - (extractFastMeta fl s₀.mem).curBufRole < 2),
    hfm.symm ▸ (by omega : 0 < qEpochWhp fl.N), hbm,
    ⟨bufClearSteps (4 * (cTabWhp fl.c + 2)) oldTr, curTr, fun _ => none, mapCur, mapBTree,
      ⟨hfm.symm ▸ hrep_t, hv_new, fun _ _ _ h => nomatch h⟩,
      hia_new.le.trans (Nat.zero_le _), hna_new.le.trans (Nat.le_add_right 1 _),
      by simpa only [hfm, Nat.sub_sub_self (Nat.le_of_lt_succ hinv.role_lt)] using hcur_t.mem_rep,
      ?_, fun b' hb' => ⟨(hbt b' hb').slice, fun fp loc hm =>
        let ⟨hl, u, hfp, hk, hd1, _⟩ := (hbt b' hb').sound fp loc hm
        ⟨hl, u, hfp, hk, (fun _ _ h => nomatch h), hd1⟩⟩,
      fun b' hb' loc hloc =>
        let ⟨u, hk, h3⟩ := hcomp b' hb' loc hloc
        ⟨u, hk, h3.elim (fun h => .inr (.inl h)) fun h => h.elim
          (fun ho => nomatch ho.symm.trans (congrFun hmap_none _)) fun hb => .inr (.inr hb)⟩,
      hsh, hfm.symm ▸ htiers.try_le, fun h => (Nat.one_ne_zero (h.symm.trans hta_t)).elim⟩⟩,
    hf.io_frame, hf.cur_memRep, hta_t, fun h => absurd heq h.ne,
    fun _ => ⟨hfm, fun _ ⟨_, _, _, h1, _⟩ => h1.symm.trans (h2.trans hia_new)⟩⟩
  simp only [hfm, hq_half, ↓reduceIte]
  exact ⟨hcur_t.valid, hia_cur,
    htiers.cur_node_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hia_cur) 1),
    Nat.zero_le _, fun _ hid => by omega, fun rk b loc hm => ⟨trivial, hcur_t.sound rk b loc hm⟩⟩

private abbrev Half2ScalarPost (fl : FastEpochLayout) (s₀ t : Memory.State) : Prop :=
  ((extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N ∧
    t.mem (fl.metaBase + 3) = (extractFastMeta fl s₀.mem).curBufRole ∧
    t.mem (fl.metaBase + 4) = (extractFastMeta fl s₀.mem).subStep + 1 ∧
    t.mem (fl.metaBase + 5) = (extractFastMeta fl s₀.mem).drainPos) ∨
  ((extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N ∧
    t.mem (fl.metaBase + 3) = 1 - (extractFastMeta fl s₀.mem).curBufRole ∧
    t.mem (fl.metaBase + 4) = 0 ∧ t.mem (fl.metaBase + 5) = 0)

/-- `Memory.FramedTriple` specification for `advanceClearHalfProg`
(`cost ≤ 60 * (cTabWhp fl.c + 2) + 22`,
`S = trieScalarSet fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): in the clearing half
`¬(subStep < qEpochWhp fl.N / 2)`, preserves `Memory.WellFormed`, `frontier`, and allocated words
below `s₀.frontier` outside `fl.OwnsFastAddr`, and establishes `AdvanceSubEpochHalf2`. -/
theorem advanceClearHalfProg_framedTriple {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen 1 fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hnsub : ¬(extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2) :
    Memory.FramedTriple w s₀ (advanceClearHalfProg fl.pBase) (60 * (cTabWhp fl.c + 2) + 22)
      (trieScalarSet fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        (∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr) ∧
        AdvanceSubEpochHalf2 fl bp slack θ_bkt θ_fp s_abs s₀ t := by
  have hr₀ := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr₀⟩).2
  have h4 := fastReadMetaProg_framedTriple hr₀ (by decide : 4 < 18)
  have h3 := fastReadMetaProg_framedTriple hr₀ (by decide : 3 < 18)
  obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
  obtain ⟨hmap_none, hta0, hclr, hna_in⟩ := (ite_eq_right hnsub).mp htiers.old_half
  have hold : 1 - s₀.mem (fl.metaBase + 3) < 2 := (Nat.sub_le 1 _).trans_lt (by decide)
  unfold advanceClearHalfProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 3 framed_triple_step
    simp only [hinv.param_table 23 (by decide), FastEpochLayout.paramWord]
    refine FramedTriple.call (c₂ := 6)
      (fastBufClearStepsProg_framedTriple hwf hr₀ hold htiers.old_mem_rep hclr)
      (fun _ h => Or.inl (Or.inl h)) fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁⟩ hmod₁ => ?_
    refine FramedTriple.weaken (S₁ := {fl.metaBase + 3, fl.metaBase + 4, fl.metaBase + 5})
      (Q₁ := fun _ t => Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ Half2ScalarPost fl s₀ t)
      ?_ Set.subset_union_right fun _ t ⟨hwf_t, hfr_t, hsc_t⟩ hmod₂ => ?_
    · refine FramedTriple.ite (fun hlt => ?_) fun hnlt => ?_
      · obtain ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
        refine (writeMeta345_ft hwf₁ hr₁ (.inr (.inl rfl))
          ((Nat.succ_le_of_lt (hinv.subStep_lt.trans hq)).trans_lt
            (hv.fits_U.of_le hv.N_le_U))).mono (by decide) fun _ t ⟨ht, _, hwf_t⟩ => ?_
        have hsc (k : ℕ) (hk : k < 32) : s₁.mem (fl.metaBase + k) = s₀.mem (fl.metaBase + k) :=
          hmod₁.2 _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by decide : 32 ≤ 36)).1)
            fun ha => by
              rcases fl.trie_owned_bounds _ _ (.inl ha) with _ | _ <;> first | omega | wram_omega
        subst ht
        dsimp only [Half2ScalarPost, extractFastMeta]
        exact ⟨hwf_t, rfl, .inl ⟨hlt, by update_simp using hsc 3 (by decide), by update_simp,
          by update_simp using hsc 5 (by decide)⟩⟩
      · exact (advanceRolloverProg_ft hwf₁ hr₁ hold).mono le_rfl fun _ _ ⟨hw, hf, a, b, c⟩ =>
          ⟨hw, hf, .inr ⟨Nat.le_antisymm hinv.subStep_lt (Nat.not_lt.mp hnlt), a, b, c⟩⟩
    · have hf := trieScalar_frame hv hinv (Memory.Modifies.trans
        (hmod₁.mono fun _ h => Or.inl (Or.inl h)) (hmod₂.mono Set.subset_union_right))
      have hrep_t := shadow_trie_congr hr₁.1 (fun _ h => by
        rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) hmod₂ _ _ hrep₁
      refine ⟨hwf_t, hfr_t.trans hfr₁, hf.outside_frame, ?_⟩
      rcases hsc_t with ⟨hlt, h3', h4', h5'⟩ | ⟨heq, h3', h4', h5'⟩
      · have hfm : extractFastMeta fl t.mem = { extractFastMeta fl s₀.mem with
          subStep := (extractFastMeta fl s₀.mem).subStep + 1 } := by rw [hf.meta_eq, h3', h4', h5']
        obtain ⟨hclr', hna'⟩ := hclr.clearSteps_step (4 * (cTabWhp fl.c + 2))
        refine ⟨hf.mk_subStep_inv hinv htiers hfm hlt htiers.cur_item_le hrep_t ?_, hf.io_frame,
          hf.cur_memRep, hf.meta_eq.symm ▸ hta0, fun _ => hfm, fun h => absurd h hlt.ne⟩
        simp only [hfm, show ¬(extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2 by omega,
          ↓reduceIte, Nat.sub_add_comm (Nat.not_lt.mp hnsub),
          Nat.mul_add_one (4 * (cTabWhp fl.c + 2))]
        exact ⟨hmap_none, hta0, hclr', by omega⟩
      · exact advance_rollover_inv hv hinv htiers hf hmap_none (hf.meta_eq.symm ▸ hta0) hclr hna_in
          heq hrep_t (by rw [hf.meta_eq, h3', h4', h5'])
  · omega

private theorem realizesBounded_advanceRollover :
    RealizesBounded .exact advanceRolloverProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, oldR) s => FastProgPre w pBase s ∧ oldR < 2) (fun _ _ => 0) := by
  unfold advanceRolloverProg
  realize [realizesBounded_fastWriteMeta]
  all_goals
    rcases d with ⟨pBase, oldR⟩
    obtain ⟨⟨fl, rfl, hr⟩, hold⟩ := h
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (off := 3) (val := oldR)
      ⟨by decide, by decide⟩ (hr.1.fits_of_lt_2048 (by omega))
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (off := 4) (val := 0)
      ⟨by decide, by decide⟩ (hr.1.fits_of_lt_2048 (by decide))
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `advanceClearHalfProg` (`¬ReadsWidth`,
`work = 0`) under `AdvanceClearHalfPre`. -/
theorem realizesBounded_advanceClearHalf :
    RealizesBounded .exact advanceClearHalfProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      AdvanceClearHalfPre (fun _ _ => 0) := by
  unfold advanceClearHalfProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastBufClearSteps,
    realizesBounded_fastWriteMeta, realizesBounded_advanceRollover]
  all_goals
    obtain ⟨_, fl, _, _, _, _, _, rfl, hv, hinv, hnsub⟩ := h
    have hr := hinv.ready hv rfl
    have hcr : s.mem (fl.metaBase + 3) < 2 := hinv.role_lt
    obtain ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
    obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
    obtain ⟨_, _, hclr, _⟩ := (ite_eq_right hnsub).mp htiers.old_half
    have c4 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 4 < 18))
    have c3 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 3 < 18))
    obtain ⟨_, s₁, -, hs₁, -, -, _, _, hr₁, _⟩ :=
      (fastBufClearStepsProg_framedTriple hmem hr
        (role := 1 - s.mem (fl.metaBase + 3)) (by omega) htiers.old_mem_rep hclr).exists_eq
    simp only [StateTransitionSpec.clientResult, c4.1, c4.2, c3.1, c3.2, hs₁] at *
    first
    | exact hv.fits_of_lt_2048 (by omega)
    | exact (Nat.succ_le_of_lt (hinv.subStep_lt.trans hq)).trans_lt (hv.fits_U.of_le hv.N_le_U)
    | omega
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, oldTr, rfl, hr, htiers.old_mem_rep, hclr⟩
    | exact ⟨fl, rfl, hr₁⟩

/-! ## Section 3: Unconditional Rollover Non-Vacuity Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (θ_fp : FpSeed fl.c fl.U fl.N) (s₁ s₂ : Memory.State),
      AdvanceClearHalfPre w fl.pBase s₁ ∧
      s₂ = (Memory.spec 0).clientState s₁ (advanceClearHalfProg fl.pBase) ∧
      AdvanceSubEpochHalf2 fl bp 0 θ_bkt θ_fp (fun _ => none) s₁ s₂ ∧
      (extractFastMeta fl s₂.mem).curBufRole = 1 ∧
      (extractFastMeta fl s₂.mem).subStep = 0 ∧
      (extractFastMeta fl s₂.mem).drainPos = 0 := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, hwf₀, hr₀, hinv₀, -, h34, hm⟩ :=
    FastEpochInv.exists_zero_witness
  have hq_gt := two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le
  have hs_pos := sMaxWhp_pos fl.c fl.N
  obtain ⟨_, _, _, _, _, _, hq_lt, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hz (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≠ 12 ∧ k ≠ 32 ∧ k ≠ 34) :
      s₀.mem (fl.metaBase + k) = 0 := hm _ (by omega) (by omega) (by omega) (by omega)
  have hcr0 : (extractFastMeta fl s₀.mem).curBufRole = 0 := hz 3 (by decide) (by decide)
  have hss0 : (extractFastMeta fl s₀.mem).subStep = 0 := hz 4 (by decide) (by decide)
  have hta0 : (extractFastMeta fl s₀.mem).tryAct = 0 := hz 6 (by decide) (by decide)
  obtain ⟨_, s₁, -, -, -, hmod₁, hs₁, -, hwf₁⟩ :=
    (writeMeta345_ft hwf₀ hr₀ (off := 4) (val := qEpochWhp fl.N - 1) (.inr (.inl rfl))
      (((Nat.sub_le _ _).trans_lt hq_lt).trans (hv.fits_U.of_le hv.N_le_U))).exists_eq
  have hfr₁ : s₁.frontier = s₀.frontier := by rw [hs₁]
  have hf := trieScalar_frame hv hinv₀ (hmod₁.mono Set.subset_union_right)
  have hfm₁ : extractFastMeta fl s₁.mem =
      { extractFastMeta fl s₀.mem with subStep := qEpochWhp fl.N - 1 } := by
    rw [hf.meta_eq, hs₁]
    dsimp only [extractFastMeta]
    congr 1 <;> update_simp
  obtain ⟨_, oldTr, _, mapOld, _, htiers⟩ := hinv₀.tiers
  have hv_old := ((ite_eq_left (by omega :
    (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)).mp htiers.old_half).1
  obtain ⟨_, _, hna_eq, hia_eq, _⟩ := htiers.old_mem_rep
  rw [hcr0] at hna_eq hia_eq
  have hia0 : oldTr.itemAlloc = 0 := hia_eq.symm.trans (hz 35 (by decide) (by decide))
  have hna1 : oldTr.nodeAlloc = 1 := hna_eq.symm.trans h34
  have hrep₁ := shadow_trie_congr hv (fun _ h => by
    rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) hmod₁ _ _
    htiers.old_mem_rep
  have hns₁ : ¬qEpochWhp fl.N - 1 < qEpochWhp fl.N / 2 := by omega
  have hinv₁ : FastEpochInvGen 1 fl _ 0 θ_bkt θ_fp s₁.mem (fun _ => none) :=
    hf.mk_subStep_inv hinv₀ htiers hfm₁ (by omega)
      (htiers.cur_item_le.trans (by omega)) hrep₁ (by
        simp only [hfm₁, hns₁, ↓reduceIte]
        refine ⟨funext fun rk => ?_, hta0, hv_old.toClearable, hna1.le.trans (le_max_left 1 _)⟩
        cases hmk : mapOld rk with
        | none => rfl
        | some _ =>
          obtain ⟨_, hid, _⟩ := hv_old.exists_checkSlot_of_map_some hmk
          omega)
  have hnsub₁ : ¬(extractFastMeta fl s₁.mem).subStep < qEpochWhp fl.N / 2 := hfm₁.symm ▸ hns₁
  obtain ⟨_, s₂, -, hs₂, -, -, _, _, _, h2⟩ :=
    (advanceClearHalfProg_framedTriple hwf₁ (hfr₁.symm ▸ hv) hinv₁ hnsub₁).exists_eq
  obtain ⟨hfm₂, _⟩ := h2.rollover (hfm₁.symm ▸ (by omega : qEpochWhp fl.N - 1 + 1 = qEpochWhp fl.N))
  exact ⟨w, fl, _, θ_bkt, θ_fp, s₁, s₂,
    ⟨1, fl, _, 0, θ_bkt, θ_fp, fun _ => none, rfl, hfr₁.symm ▸ hv, hinv₁, hnsub₁⟩,
    hs₂.symm, h2, by simp only [hfm₂, hfm₁, hcr0], by simp only [hfm₂], by simp only [hfm₂]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
