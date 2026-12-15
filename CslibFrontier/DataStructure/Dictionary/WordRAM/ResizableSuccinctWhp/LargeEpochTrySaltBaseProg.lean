/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Candidate Salt-Search Primitives (`LargeEpochTrySaltBaseProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) built on
`LargeEpochTierProg`, `LargeEpochBTreeOpsProg`, and `LargeEpochShadowCommitProg`: fixed-pool core
bridges (`FastEpochInvGen.fixed_pool_core`, `fastKeyAt_eq_of_fixed_pool`), `fastBufItemAllocProg`,
`bufCheckSlot_bufDelete_self_none`, and the slice-reset candidate salt-search transitions
(`advanceTrySaltProg`, `startTrySaltProg`) certified with `Memory.FramedTriple` specs,
`FastEpochInvGen` preservation theorems on **100%** of hash seeds, and parameter-free
`RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufItemAllocProg`:
  read-only `BufTrie.itemAlloc` accessor for role `< 2` (`cost ≤ 11`, `S = ∅`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceTrySaltProg`,
  `startTrySaltProg`: candidate salt-search reset/advance and initialization programs
  (`Memory.FramedTriple`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufItemAllocProg_framedTriple`,
  `realizesBounded_fastBufItemAlloc`, `bufCheckSlot_bufDelete_self_none`: buffer-trie slot
  helpers and `FastEpochInvGen.fixed_pool_core`, `fastKeyAt_eq_of_fixed_pool`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceTrySaltProg_framedTriple`,
  `realizesBounded_advanceTrySalt`, `advanceTrySaltProg_inv`: `Memory.FramedTriple`,
  `RealizesBounded .exact`, and unconditional `FastEpochInvGen` preservation for
  `advanceTrySaltProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.startTrySaltProg_framedTriple`,
  `realizesBounded_startTrySalt`, `startTrySaltProg_inv`: `Memory.FramedTriple`,
  `RealizesBounded .exact`, and unconditional `FastEpochInvGen` preservation for
  `startTrySaltProg`.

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

/-! ## Section 1: `fastBufItemAllocProg`, `bufDelete` Scan Lemma, and Fixed-Pool Core -/

/-- Read `(extractBufTrie (fl.trieL role) s.mem).itemAlloc` for `role < 2` via `pBase`
(`cost ≤ 11`, `S = ∅`, `¬ReadsWidth`). Returns `0` for `role ≥ 2`. -/
def fastBufItemAllocProg : ℕ × ℕ → Memory.Prog ℕ
  | (pBase, role) =>
    if role < 2 then do
      let rt ← loadTrieRtProg (pBase, role)
      Memory.read (rt.base + rt.hdrIA)
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastBufItemAllocProg` (`cost ≤ 11`, `S = ∅`). -/
theorem fastBufItemAllocProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {tr : BufTrie}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hrole : role < 2)
    (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem) :
    Memory.FramedTriple w s₀ (fastBufItemAllocProg (fl.pBase, role)) 11 ∅ fun r t =>
      r = tr.itemAlloc ∧ t = s₀ := by
  have hl := loadTrieRtProg_framedTriple (role := role) hr
  have hm := (meta_add_le_frontier hr.1 (by omega : 36 ≤ 36)).1
  have ha_lt : (fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA < s₀.frontier := by
    dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
    split_ifs <;> omega
  unfold fastBufItemAllocProg
  dsimp only
  rw [ite_eq_left hrole]
  refine Memory.Triple.mono
    (Memory.FramedTriple.bind_same (c₂ := 1) (hl.mono le_rfl fun _ _ ⟨hrt, ht⟩ => ?_))
    (by omega) fun _ _ h => h
  rw [hrt, ht]
  exact Memory.FramedTriple.read ha_lt ⟨hrep.2.2.2.1, rfl⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufItemAllocProg`. -/
theorem realizesBounded_fastBufItemAlloc :
    RealizesBounded .exact fastBufItemAllocProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have hm := meta_add_le_frontier hr.1 (by omega : 36 ≤ 36)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientResult, hl_res, hl_st] at *
    dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Fits] at hm ⊢
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | (split_ifs at * <;> omega)

/-- Deleting key `rKey` whose walk reaches `tr.itemLeaf id` clears `bufCheckSlot` at `id` to
`none`. -/
theorem bufCheckSlot_bufDelete_self_none {cTab bChar rKey id : ℕ} {tr : BufTrie}
    (hwk : bufWalk bChar tr.trieChild rKey cTab 0 0 = some (tr.itemLeaf id)) :
    bufCheckSlot (bufDelete cTab bChar tr rKey) id = none := by
  unfold bufDelete
  rw [hwk]
  dsimp only
  split_ifs with hcond
  · unfold bufCheckSlot
    split_ifs
    · rcases hcond with h0 | h0
      · simp only [h0, Nat.zero_ne_add_one, false_and, ↓reduceIte]
      · simp only [h0, ne_self_iff_false, and_false, ↓reduceIte]
    · rfl
  · unfold bufCheckSlot
    split_ifs
    · simp only [Function.update_self, ne_self_iff_false, and_false, ↓reduceIte]
    · rfl

/-- Shared non-tier fields for rebuilding `FastEpochInvGen` across transitions that preserve
`BlockPoolRep fl.mp bp`, `fl.io.ownedSet`, and non-owned addresses below `s.frontier`. -/
theorem FastEpochInvGen.fixed_pool_core {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s s' : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hbp_rep : BlockPoolRep fl.mp bp s'.mem)
    (hoi : ∀ addr ∈ fl.io.ownedSet, s'.mem addr = s.mem addr)
    (hof : ∀ addr < s.frontier, ¬fl.OwnsFastAddr addr → s'.mem addr = s.mem addr) :
    s'.mem fl.metaBase = fl.N ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s'.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s'.mem ∧
    fl.sysL.StateInv bp slack s'.mem ∧
    (∀ b < numBucketsWhp fl.N, bp.bktCount b ≤ capMaxWhp fl.N) ∧
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io s'.mem) s_abs := by
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hmf := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le ▸
    hv.meta_frontier
  have hfr_m0 : fl.metaBase < s.frontier := by wram_omega
  obtain ⟨hio', hpair'⟩ := fl.io.congr_of_outside (hv.w_eq_io ▸ hw_pos) hinv.bp_inv.2.2 hoi
  refine ⟨(hof fl.metaBase hfr_m0 hv.not_ownsFast_hdr0).trans hinv.hdr_N,
    hinv.seed_bkt.congr_on hw_pos fun a h1 h2 =>
      hof a (h2.trans_le hv.hash_bounds.2.2.2.2.2.2.2.2.2.1)
        (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega)),
    hinv.seed_fp.congr_on hw_pos fun a h1 h2 =>
      hof a (h2.trans_le hv.hash_bounds.2.2.2.2.2.2.2.2.2.2)
        (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega)),
    ⟨hbp_rep, hinv.bp_inv.2.1, hio'⟩, hinv.bkt_le_capMax,
    hinv.refines.congr (fun _ _ => rfl) fun p hp => hpair' p hp⟩

/-- Reconstructed key at live `(b, loc)` is unchanged when `fl.io.ownedSet` agrees. -/
theorem fastKeyAt_eq_of_fixed_pool {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s s' : Memory.State}
    (hv : fl.Valid w s.frontier) (hbp_inv : fl.sysL.StateInv bp slack s.mem)
    (hoi : ∀ addr ∈ fl.io.ownedSet, s'.mem addr = s.mem addr)
    {b loc : ℕ} (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b) :
    fastKeyAt fl bp θ_bkt s'.mem b loc = fastKeyAt fl bp θ_bkt s.mem b loc := by
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hp_lt := hbp_inv.2.1.core.toPhys_lt (hbp_inv.1.M_eq ▸ hb) hloc
  obtain ⟨-, hpair'⟩ := fl.io.congr_of_outside (hv.w_eq_io ▸ hw_pos) hbp_inv.2.2 hoi
  unfold fastKeyAt BlockPoolSysLayout.bpPairAt
  dsimp only [FastEpochLayout.sysL]
  rw [hpair' _ hp_lt]

private theorem fpHash_congr_salt {c U N s₁ s₂ : ℕ} {θ_fp : FpSeed c U N}
    {h₁ : s₁ < sMaxWhp c N} {h₂ : s₂ < sMaxWhp c N} (hs : s₁ = s₂) (u : Fin U) :
    fpHash c U N θ_fp ⟨s₁, h₁⟩ u = fpHash c U N θ_fp ⟨s₂, h₂⟩ u := by
  subst hs
  rfl

private theorem sMaxWhp_pos (c N : ℕ) : 0 < sMaxWhp c N :=
  Nat.mul_pos (by omega) (Nat.zero_lt_of_lt (two_le_slabScale N))

private def TrySaltMemBound (fl : FastEpochLayout) (a : ℕ) : Prop :=
  (fl.metaBase + 2 ≤ a ∧ a < fl.metaBase + 10) ∨
  (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a ∧ a < fl.metaBase + offSlabDir fl.c fl.w fl.N) ∨
  (fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧ a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0)

private def OldHalfInv (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (oldTr : BufTrie) (mapCur mapOld : ℕ → Option (ℕ × ℕ)) : Prop :=
  let fm := extractFastMeta fl mem
  let Q := qEpochWhp fl.N
  if fm.subStep < Q / 2 then
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
    oldTr.itemAlloc ≤ Q ∧ oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * Q ∧ fm.drainPos ≤ Q ∧
    (∀ id < min fm.drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none) ∧
    (∀ rk b loc, mapOld rk = some (b, loc) → mapCur rk = none ∧
      b < numBucketsWhp fl.N ∧ loc < bp.bktCount b ∧
      ∃ u : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
        fastKeyAt fl bp θ_bkt mem b loc = u.val)
  else mapOld = (fun _ => none) ∧ fm.tryAct = 0 ∧ ClearableBufTrie oldTr ∧
    oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * Q) - 4 * (cTabWhp fl.c + 2) *
      (fm.subStep - Q / 2))

private theorem trySalt_hdr_bound {fl : FastEpochLayout} {w fr b tRole a : ℕ}
    (hv : fl.Valid w fr) (ha : a ∈ (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds) :
    TrySaltMemBound fl a := by
  rcases shadow_owned_mem_bounds hv (Or.inl (Set.subset_union_left ha)) with hbm | hbt
  · exact Or.inr (Or.inl hbm)
  · exact Or.inr (Or.inr hbt)

section TrySaltFrameCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {S : Set ℕ} {s t : Memory.State}

private theorem trySalt_notin_hdr_slab (hS : ∀ a ∈ S, TrySaltMemBound fl a) {a : ℕ}
    (ha : (fl.mp.hdrBase ≤ a ∧ a < fl.mp.hdrBase + 8) ∨
      (fl.metaBase + offSlabDir fl.c fl.w fl.N ≤ a ∧
        a < fl.metaBase + offBTreeMeta fl.c fl.w fl.N)) : a ∉ S := fun haS => by
  dsimp only [FastEpochLayout.mp, epochBpMetaLayout] at ha
  have h1 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have h2 : offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N := by wram_omega
  have h3 : offSlabDir fl.c fl.w fl.N ≤ offBTreeMeta fl.c fl.w fl.N := by wram_omega
  rcases hS a haS with hsc | hbm | hbt <;> rcases ha with hhdr | hsd <;> omega

private theorem trySalt_abs_cell_eq (hv : fl.Valid w s.frontier)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t) (c : BlockPoolCell)
    (h1 : ∀ i, c ≠ .bktMeta i) (h2 : ∀ j, c ≠ .hdr j) :
    (fl.mp.packedLayout hv.mp_valid).abs t.mem c =
      (fl.mp.packedLayout hv.mp_valid).abs s.mem c :=
  fl.mp.abs_eq_of_modifies_disj hv.mp_valid hv.sys_inFrontier.1 hmod <|
    Set.disjoint_left.mpr fun a haS haR => by
      cases c with
      | hdr j => exact absurd rfl (h2 j)
      | bktMeta i => exact absurd rfl (h1 i)
      | slabOf _ | tailRing _ | blk _ | tailOwner _ =>
        simp only [BlockPoolLayout.cellReg, BlockPoolLayout.slabOfReg,
          BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg, BlockPoolLayout.tailOwnerReg,
          BlockPoolLayout.reg, BlockPoolLayout.endOf, FastEpochLayout.mp, epochBpMetaLayout,
          BlockPoolLayout.tailRingCap, Set.mem_Ico] at haR
        have hK := sixtyFour_le_slabSize hv.thresh_le
        have htr := packedWords_mono (w := fl.w)
          (by nlinarith : 6 * numBucketsWhp fl.N * slabSize fl.N + 16 * numBucketsWhp fl.N ≤
            8 * numBucketsWhp fl.N * slabSize fl.N) (le_refl (globalPtrBits fl.N))
        have hto := packedWords_mono (w := fl.w) (show 16 * numBucketsWhp fl.N * slabSize fl.N ≤
            16 * maxTailWhp fl.N from by
          rw [maxTailWhp, Nat.mul_assoc]
          exact Nat.mul_le_mul_left 16 (Nat.le_add_right _ 4)) (le_refl (globalPtrBits fl.N))
        have ha_lb : fl.metaBase + offSlabDir fl.c fl.w fl.N ≤ a := by wram_omega [htr, hto]
        have ha_ub : a < fl.metaBase + offBTreeMeta fl.c fl.w fl.N := by wram_omega [htr, hto]
        exact trySalt_notin_hdr_slab hS (Or.inr ⟨ha_lb, ha_ub⟩) haS

private theorem trySalt_bp_congr (hv : fl.Valid w s.frontier) (hwf_s : Memory.WellFormed w s)
    (hwf_t : Memory.WellFormed w t) (hbp : BlockPoolRep fl.mp bp s.mem) (hcv : bp.CoreValid)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem) : BlockPoolRep fl.mp bp t.mem := by
  have hval := hv.mp_valid
  have habs := hbp.to_absRep hval hwf_s hcv
  have heq_hdr (j : ℕ) (hj : j < 8) : t.mem (fl.mp.hdrBase + j) = s.mem (fl.mp.hdrBase + j) :=
    hmod.2 _ (hv.sys_inFrontier.1 _ (fl.mp.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩))
      (trySalt_notin_hdr_slab hS (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
  have heq := fun c h1 h2 => trySalt_abs_cell_eq hv hS hmod c h1 h2
  refine BlockPoolRep.of_absRep hval hwf_t hcv hbp.M_eq hbp.K_eq hbp.maxSlabs_eq hbp.nSide_lt
    { hdr := fun j hj =>
        (fl.mp.abs_hdr hval hj (hval.hwEq ▸ hwf_t.mem_fits _)).trans
          ((heq_hdr j hj).trans
            ((fl.mp.abs_hdr hval hj (hval.hwEq ▸ hwf_s.mem_fits _)).symm.trans (habs.hdr j hj)))
      bktMeta := fun b hb j hj h4 => by
        have hidx := BlockPoolLayout.bktMeta_idx_lt hval hb hj
        have hidx16 : 16 * b + j < 16 * numBucketsWhp fl.N := hidx
        have hmod16 : (16 * b + j) % 16 < 5 := by omega
        exact (fl.mp.abs_bktMeta hval hidx).trans ((hslots _ hidx16 hmod16).trans
          ((fl.mp.abs_bktMeta hval hidx).symm.trans (habs.bktMeta b hb j hj h4)))
      bkt_slabOf := fun b hb vp hvp =>
        (heq (.slabOf _) (by simp) (by simp)).trans (habs.bkt_slabOf b hb vp hvp)
      bkt_tailRing := fun b hb k hk1 hk2 =>
        (heq (.tailRing _) (by simp) (by simp)).trans (habs.bkt_tailRing b hb k hk1 hk2)
      blkTag := fun P hP => (heq (.blk _) (by simp) (by simp)).trans (habs.blkTag P hP)
      blkMeta1 := fun P hP => (heq (.blk _) (by simp) (by simp)).trans (habs.blkMeta1 P hP)
      blkMeta2 := fun P hP => (heq (.blk _) (by simp) (by simp)).trans (habs.blkMeta2 P hP)
      unresStack := fun i hi =>
        (heq (.blk _) (by simp) (by simp)).trans (habs.unresStack i hi)
      freeTbStack := fun i hi =>
        (heq (.tailRing _) (by simp) (by simp)).trans (habs.freeTbStack i hi)
      tbPhysBlk := fun P hP ht =>
        (heq (.tailRing _) (by simp) (by simp)).trans (habs.tbPhysBlk P hP ht)
      tailOwnerBkt := fun u hu =>
        (heq (.tailOwner _) (by simp) (by simp)).trans (habs.tailOwnerBkt u hu)
      tailOwnerRing := fun u hu =>
        (heq (.tailOwner _) (by simp) (by simp)).trans (habs.tailOwnerRing u hu) }

private theorem trySalt_trie_congr (hv : fl.Valid w s.frontier)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t) :
    ∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem := fun r tr hrep =>
  BufRt.MemRep.congr (by
      dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      exact hv.w_eq ▸ hv.io_valid.hw : 0 < (fl.trieL.toBufRt r).w)
    (fun a ha => by
      have ht_bds : (fl.metaBase + 32 ≤ a ∧ a < fl.metaBase + 36) ∨
          (fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ≤ a ∧
            a < fl.metaBase + offPageDir fl.c fl.w fl.N) := by
        simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
          BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
          EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
        split_ifs at ha
        all_goals
          rcases ha with ((ha | ha) | ha) | ha
          · rcases ha with rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩
          all_goals
            dsimp only [offTrieItem, offTrieNode, offTrieChild] at ha
            have h1 : fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ≤ a := by wram_omega
            have h2 : a < fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
            exact Or.inr ⟨h1, h2⟩
      have hmf := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le ▸
        hv.meta_frontier
      exact hmod.2 a (by rcases ht_bds with h32 | hch <;> wram_omega) fun haS => by
        rcases hS a haS with hsc | hbm | hbt <;> rcases ht_bds with h32 | hch <;>
          first | omega | wram_omega) hrep

private theorem trySalt_frame_preserves (hv : fl.Valid w s.frontier)
    (hwf_s : Memory.WellFormed w s) (hwf_t : Memory.WellFormed w t)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem) :
    fl.ParamTable t.mem ∧ t.mem fl.metaBase = fl.N ∧ t.mem (fl.metaBase + 1) = 0 ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
    fl.sysL.StateInv bp slack t.mem ∧
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bp.nSide
      (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs ∧
    (∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') := by
  have howns : ∀ a ∈ S, fl.OwnsFastAddr a := fun a ha => by
    rcases hS a ha with h1 | h2 | h3
    · exact Or.inl ⟨by omega, by omega⟩
    · have h_lb : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a := by wram_omega
      have h_ub : a < fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
      exact Or.inr (Or.inr (Or.inl ⟨h_lb, h_ub⟩))
    · have h_lb : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a := by wram_omega
      have h_ub : a < fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
      exact Or.inr (Or.inr (Or.inl ⟨h_lb, h_ub⟩))
  have hpt : fl.ParamTable t.mem := hinv.param_table.congr fun a _ ha =>
    hmod.2 a (ha.trans_le (hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _)
      hv.meta_frontier))) fun haS => by
      have hp := hv.pBase_lt_meta
      rcases hS a haS with h1 | h2 | h3 <;> omega
  have hoi : ∀ a ∈ fl.io.ownedSet, t.mem a = s.mem a := fun a ha =>
    hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun haS => by
      have hdisj : (fl.metaBase ≤ a ∧ a < fl.metaBase + 18) ∨
          (fl.metaBase + 32 ≤ a ∧ a < fl.metaBase + offPageDir fl.c fl.w fl.N) := by
        rcases hS a haS with h1 | h2 | h3
        · exact Or.inl ⟨by omega, by omega⟩
        · have h_lb : fl.metaBase + 32 ≤ a := by wram_omega
          have h_ub : a < fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
          exact Or.inr ⟨h_lb, h_ub⟩
        · have h_lb : fl.metaBase + 32 ≤ a := by wram_omega
          have h_ub : a < fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
          exact Or.inr ⟨h_lb, h_ub⟩
      exact hv.disj_fast_io a hdisj ha
  have hm1_lt : fl.metaBase + 1 < s.frontier :=
    lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1
  have hm1 : t.mem (fl.metaBase + 1) = 0 :=
    (hmod.2 _ hm1_lt fun haS => by
      rcases hS _ haS with h1 | h2 | h3 <;> first | omega | wram_omega).trans hinv.mode_zero
  have hbp := trySalt_bp_congr hv hwf_s hwf_t hinv.bp_inv.1 hinv.bp_inv.2.1.core hS hmod hslots
  obtain ⟨hcN, hsb, hsf, hsys, -, href⟩ := FastEpochInvGen.fixed_pool_core hv hinv hbp hoi
    fun a ha_lt hnot => hmod.2 a ha_lt fun haS => hnot (howns a haS)
  exact ⟨hpt, hcN, hm1, hsb, hsf, hsys, href, trySalt_trie_congr hv hS hmod,
    fun b' hb' loc' hloc' => fastKeyAt_eq_of_fixed_pool hv hinv.bp_inv hoi hb' hloc'⟩

private theorem trySalt_cur_old_preserves {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    (hcur : FastBufTrieTierInv fl bp θ_bkt θ_fp s.mem (extractFastMeta fl s.mem).curBufRole
      curTr mapCur)
    (hold_rep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep oldTr s.mem)
    (hold_half : OldHalfInv fl bp θ_bkt θ_fp s.mem oldTr mapCur mapOld)
    (htr : ∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc')
    (hcb : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s.mem).curBufRole)
    (hss : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s.mem).subStep)
    (hdp : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s.mem).drainPos)
    (hta_half : ¬(extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      (extractFastMeta fl t.mem).tryAct = 0) :
    FastBufTrieTierInv fl bp θ_bkt θ_fp t.mem (extractFastMeta fl t.mem).curBufRole curTr mapCur ∧
    (fl.trieL.toBufRt (1 - (extractFastMeta fl t.mem).curBufRole)).MemRep oldTr t.mem ∧
    OldHalfInv fl bp θ_bkt θ_fp t.mem oldTr mapCur mapOld := by
  refine ⟨⟨hcb.symm ▸ htr _ _ hcur.mem_rep, hcur.valid, fun rk b' loc' hm => ?_⟩,
    hcb.symm ▸ htr _ _ hold_rep, ?_⟩
  · obtain ⟨hb', hl', u', hrk', hk'⟩ := hcur.sound rk b' loc' hm
    exact ⟨hb', hl', u', hrk', (hkey b' hb' loc' hl').trans hk'⟩
  · dsimp only [OldHalfInv] at hold_half ⊢
    rw [hss, hdp]
    by_cases hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2
    · rw [ite_eq_left hsub] at hold_half ⊢
      exact ⟨hold_half.1, hold_half.2.1, hold_half.2.2.1, hold_half.2.2.2.1,
        hold_half.2.2.2.2.1, fun rk b' loc' hm =>
          let ⟨hc', hb', hl', u', hrk', hk'⟩ := hold_half.2.2.2.2.2 rk b' loc' hm
          ⟨hc', hb', hl', u', hrk', (hkey b' hb' loc' hl').trans hk'⟩⟩
    · rw [ite_eq_right hsub] at hold_half ⊢
      exact ⟨hold_half.1, hta_half hsub, hold_half.2.2.1, hold_half.2.2.2⟩

private theorem trySalt_try_inv {b ns : ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N,
      (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    {mapBTree : ℕ → ℕ → Option ℕ} (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) (hns_lt : ns < sMaxWhp fl.c fl.N)
    (hcap : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
      fl.btL.nSlice zeroBTreeSlice t.mem)
    (hv_z : ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none))
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 1, tryBkt := b, trySalt := ns, tryPos := 0, tryIns := 0 }) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt mapBTree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Exists.intro zeroBTreeSlice (Exists.intro (fun _ => none)
    (And.intro ?_ (And.intro ?_ (And.intro (fun _ _ h => nomatch h) (fun _ h => ?_)))))⟩
  · rw [hfm]
    exact hsub
  · rw [hfm]
    exact hb
  · rw [hfm]
    exact hns_lt
  · rw [hfm]
    exact Nat.zero_le _
  · rw [hfm]
    exact hsc0
  · rw [hfm]
    dsimp only
    omega
  · rw [hfm]
    exact hrep
  · rw [hfm]
    exact hv_z
  · rw [hfm] at h
    exact absurd h (Nat.not_lt_zero _)

private theorem trySalt_shadow_pres {b ns b' : ℕ} {mapBTree : ℕ → ℕ → Option ℕ}
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0)
    (hother : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hsh : (extractFastMeta fl s.mem).shadowCode b' ≠ 0 →
      FastShadowCompInv fl bp s.mem mapBTree b')
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 1, tryBkt := b, trySalt := ns, tryPos := 0, tryIns := 0 })
    (hb' : b' < numBucketsWhp fl.N) (hsc' : (extractFastMeta fl t.mem).shadowCode b' ≠ 0) :
    FastShadowCompInv fl bp t.mem mapBTree b' := by
  rw [hfm] at hsc'
  obtain ⟨h1, _, h3, h4, sm', hm', hrep_s, hv_s, heq_s⟩ := hsh hsc'
  have hne : b' ≠ b := fun he => hsc' (he ▸ hsc0)
  refine ⟨?_, ?_, ?_, ?_, ⟨sm', hm', ?_, ?_, ?_⟩⟩
  · rw [hfm]
    exact h1
  · rw [hfm]
    simp only [hne.symm, and_false, not_false_eq_true]
  · rw [hfm]
    exact h3
  · rw [hfm]
    exact h4
  · rw [hfm]
    exact hother b' hb' _ (shadowRoleOf_lt_and_ne _).1 (Or.inl hne) sm' hrep_s
  · rw [hfm]
    exact hv_s
  · rw [hfm]
    exact heq_s

private theorem trySalt_inv_of_reset {b ns : ℕ} (hwf : Memory.WellFormed w s)
    (hwt : Memory.WellFormed w t) (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hsl : BktSlotsPres fl 5 s.mem t.mem) (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) (hns_lt : ns < sMaxWhp fl.c fl.N)
    (hrep : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
      fl.btL.nSlice zeroBTreeSlice t.mem)
    (hv_z : ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none))
    (hother : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 1, tryBkt := b, trySalt := ns, tryPos := 0, tryIns := 0 })
    (hbm' : ∀ b' < numBucketsWhp fl.N,
      FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b') :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs := by
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  obtain ⟨hpt, hcN, hm1, hsb, hsf, hsys, href, htr, hkey⟩ :=
    trySalt_frame_preserves hv hwf hwt hinv hS hmod hsl
  obtain ⟨hcur', hold_rep', hold_half'⟩ := trySalt_cur_old_preserves htiers.cur_tier
    htiers.old_mem_rep htiers.old_half htr hkey (by rw [hfm]) (by rw [hfm]) (by rw [hfm])
    fun hnot => absurd hsub hnot
  have hh := htiers.old_half
  rw [ite_eq_left hsub] at hh
  refine
    { param_table := hpt, hdr_N := hcN, mode_zero := hm1, seed_bkt := hsb, seed_fp := hsf,
      bp_inv := hsys, bkt_le_capMax := hinv.bkt_le_capMax, refines := href,
      role_lt := by
        rw [hfm]
        exact hinv.role_lt,
      subStep_lt := by
        rw [hfm]
        exact hinv.subStep_lt,
      bkt_meta_bounds := hbm',
      tiers := ⟨curTr, oldTr, mapCur, mapOld, mapBTree, hcur',
        by
          rw [hfm]
          exact htiers.cur_item_le,
        htiers.cur_node_le, hold_rep', hold_half',
        fun b' hb' => by
          obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
          refine ⟨⟨sl', ?_, ?_⟩, fun fp' loc' hm => ?_⟩
          · rw [hfm]
            exact hother b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt
              (if hbb : b' = b then Or.inr (hbb ▸ (tryRoleOf_lt_and_ne _).2.1.symm)
               else Or.inl hbb) sl' hrep'
          · rw [hfm]
            exact hv'
          · obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp' loc' hm
            refine ⟨hl', u', (fpHash_congr_salt (by rw [hfm]) u').trans hfp',
              (hkey b' hb' loc' hl').trans hk', fun b₁ l₁ hm₁ => ?_, fun b₂ l₂ hm₂ => ?_⟩
            · obtain ⟨hb₁, hl₁, _⟩ := htiers.cur_tier.sound _ _ _ hm₁
              rw [hkey b₁ hb₁ l₁ hl₁]
              exact hd1 b₁ l₁ hm₁
            · obtain ⟨-, hb₂, hl₂, -⟩ := hh.2.2.2.2.2 _ _ _ hm₂
              rw [hkey b₂ hb₂ l₂ hl₂]
              exact hd2 b₂ l₂ hm₂,
        fun b' hb' loc' hloc' => by
          obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
          refine ⟨u', (hkey b' hb' loc' hloc').trans hk', ?_⟩
          simpa only [hfm] using ht',
        fun b' hb' hsc' => trySalt_shadow_pres hsc0 hother (htiers.shadow b' hb') hfm hb' hsc',
        by rw [hfm],
        fun _ => trySalt_try_inv hb hsub hsc0 hns_lt (hinv.bkt_le_capMax _ hb) hrep hv_z hfm⟩ }

end TrySaltFrameCtx

/-! ## Section 2: Candidate Salt Search (`advanceTrySaltProg`, `startTrySaltProg`) -/

private def setScalarMeta (fm : FastEpochMeta) (off val : ℕ) : FastEpochMeta :=
  if off = 2 then { fm with tryIns := val }
  else if off = 6 then { fm with tryAct := val }
  else if off = 7 then { fm with tryBkt := val }
  else if off = 8 then { fm with trySalt := val }
  else if off = 9 then { fm with tryPos := val }
  else fm

private theorem writeMeta_scalar_step {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hoff : off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) (hval : Fits w val) :
    Memory.FramedTriple w s (fastWriteMetaProg ((fl.pBase, off), val)) 2 {fl.metaBase + off}
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = setScalarMeta (extractFastMeta fl s.mem) off val := by
  have hv := hr.1
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hoff_rng : 2 ≤ off ∧ off < 10 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ((fastWriteMetaProg_framedTriple hr hoff_rng hval).wellFormed hwf).mono le_rfl
    fun _ t ⟨⟨_, ht, hrt⟩, hwt⟩ => ?_
  subst ht
  have hsl : BktSlotsPres fl 16 s.mem
      (Function.update s.mem (fl.metaBase + off) val) := fun slot hslot _ =>
    readPacked_congr hw (fun a _ => by
      refine Function.update_of_ne ?_ val s.mem
      have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
      omega) hslot
  have hbt : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂
        (Function.update s.mem (fl.metaBase + off) val) := fun b' hb' role' hrole' sl₂ hrep =>
    let hrv := hv.bt_valid.toSliceRefValid hb' hrole'
    BTreeSliceRef.MemRep.congr hrv.w_pos hrep (fun a ha => by
      refine Function.update_of_ne ?_ val s.mem
      rcases shadow_owned_mem_bounds hv (Or.inl ha) with h1 | h2
      · have : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
        omega
      · have : 32 ≤ offBTreeMeta fl.c fl.w fl.N := by wram_omega
        omega) hrv.hhdrIdx hrv.hnodeRange
  refine ⟨hwt, rfl, hrt, hsl, hbt, ?_⟩
  have hsc (k : ℕ) :
      Function.update s.mem (fl.metaBase + off) val (fl.metaBase + k) =
        if k = off then val else s.mem (fl.metaBase + k) := by
    by_cases hk : k = off
    · subst hk
      simp only [↓reduceIte, Function.update_self]
    · simp only [hk, ↓reduceIte,
        Function.update_of_ne (by omega : fl.metaBase + k ≠ fl.metaBase + off)]
  have hupd (l0 : ℕ) (hl0 : l0 < 16) :
      (fun b => if b < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          (Function.update s.mem (fl.metaBase + off) val) (16 * b + l0) else 0) =
      (fun b => if b < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          s.mem (16 * b + l0) else 0) := by
    funext b
    split_ifs with hb
    · exact hsl _ (by omega) (by omega)
    · rfl
  rcases hoff with rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold extractFastMeta setScalarMeta
    simp only [hsc, hupd 5 (by decide), hupd 12 (by decide), hupd 13 (by decide),
      hupd 14 (by decide), hupd 15 (by decide), ↓reduceIte, Nat.reduceEqDiff]

private theorem fastWriteMeta_client_ok {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hoff : 2 ≤ off ∧ off < 10) (hval : Fits w val) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastWriteMetaProg ((fl.pBase, off), val))) ∧
    FastLayoutReady w fl
      ((Memory.spec 0).clientState s (fastWriteMetaProg ((fl.pBase, off), val))) := by
  obtain ⟨_, s₁, -, hs₁, -, -, ⟨-, -, hr₁⟩, hwf₁⟩ :=
    ((fastWriteMetaProg_framedTriple hr hoff hval).wellFormed hwf).exists_eq
  exact hs₁ ▸ ⟨hwf₁, hr₁⟩

private def writeTryResetMetaProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, nextSalt) => do
    fastWriteMetaProg ((pBase, 8), nextSalt)
    fastWriteMetaProg ((pBase, 9), 0)
    fastWriteMetaProg ((pBase, 2), 0)

private theorem writeTryResetMetaProg_ft {fl : FastEpochLayout} {w nextSalt : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀)
    (hns : Fits w nextSalt) :
    Memory.FramedTriple w s₀ (writeTryResetMetaProg (fl.pBase, nextSalt)) 6
      {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold writeTryResetMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 4)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hns).frame_mono
      (by simp)).mono le_rfl fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 2)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hz).frame_mono
      (by simp)).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
  exact ((writeMeta_scalar_step hr₂ hwf₂ (Or.inl rfl) hz).frame_mono (by simp)).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        fun b' hb' r' hr' sl₂ hp => hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂
          (hbt₁ b' hb' r' hr' sl₂ hp)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_writeTryResetMeta :
    RealizesBounded .exact writeTryResetMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, nextSalt) s => FastProgPre w pBase s ∧ Fits w nextSalt) (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  unfold writeTryResetMetaProg
  realize
  all_goals
    rcases d with ⟨pBase, nextSalt⟩
    obtain ⟨⟨fl, rfl, hr⟩, hns⟩ := h
    have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 8 ∧ 8 < 10) hns
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 9 ∧ 9 < 10) hz
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
    | exact hr.1.fits_of_lt_2048 (by decide)

private def nextSaltProg : ℕ × ℕ → Memory.Prog ℕ
  | (ts, sMax) =>
    if ts < sMax then
      if ts + 1 < sMax then pure (ts + 1) else pure 0
    else pure 0

private theorem nextSaltProg_ft {w ts sMax : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (nextSaltProg (ts, sMax)) 0 ∅ fun res t =>
      res = (if ts + 1 < sMax then ts + 1 else 0) ∧ t = s := by
  unfold nextSaltProg
  by_cases h1 : ts + 1 < sMax
  · have h0 : ts < sMax := by omega
    simp only [h0, h1, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · by_cases h0 : ts < sMax <;> simp only [h0, h1, ↓reduceIte] <;>
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem realizesBounded_nextSalt :
    RealizesBounded .exact nextSaltProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (_, sMax) _ => 6 ≤ w ∧ sMax < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨ts, sMax⟩
    obtain ⟨hw6, hs⟩ := h
    have hpow6 : 64 ≤ 2 ^ w := (by decide : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by decide) hw6
    dsimp only [Fits] at *
    omega

private def tryRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 2 else if r = 1 then pure 0 else pure 1

private theorem tryRoleProg_ft {w r : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (tryRoleProg r) 0 ∅ fun res t => res = tryRoleOf r ∧ t = s := by
  unfold tryRoleProg tryRoleOf
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem realizesBounded_tryRole :
    RealizesBounded .exact tryRoleProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w _ _ => 2 < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals fits

private theorem resetTrySlice_scalar_step {fl : FastEpochLayout} {w b cTail : ℕ}
    {S S' : Set ℕ} {s₀ : Memory.State} {k : Memory.Prog Unit}
    {upd : FastEpochMeta → FastEpochMeta} (hwf : Memory.WellFormed w s₀)
    (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N)
    (hS : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s₀.mem).curRole b))).hdrOwnedSet
      fl.btL.toPoolBounds ⊆ S')
    (hS_k : S ⊆ S')
    (hk : ∀ {s₁ : Memory.State}, Memory.WellFormed w s₁ → FastLayoutReady w fl s₁ →
      Memory.FramedTriple w s₁ k cTail S fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₁.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₁.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = upd (extractFastMeta fl s₁.mem)) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (do fastBTreeResetProg ⟨fl.pBase, b, tRole⟩; k) (23 + cTail) S'
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧ extractFastMeta fl t.mem = upd fm ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem t.mem := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  have htr_lt : tRole < 3 := (tryRoleOf_lt_and_ne _).1
  refine Memory.FramedTriple.bind_same (c₂ := cTail)
    (Memory.Triple.mono
      (fastBTreeResetProg_framedTriple (args := ⟨fl.pBase, b, tRole⟩) hwf hr rfl hb htr_lt)
      le_rfl fun _ s₁ ⟨hmod₁, hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁, hsl₁⟩ =>
        ⟨hmod₁.mono hS, ?_⟩)
  refine ((hk hwf₁ hr₁).frame_mono hS_k).mono le_rfl
    fun _ t ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_
  dsimp only at hsl₁
  have hfm_s1 : extractFastMeta fl s₁.mem = fm := by
    unfold extractFastMeta
    have hhdr (j : ℕ) (hj : j < 10) : s₁.mem (fl.metaBase + j) = s₀.mem (fl.metaBase + j) :=
      hmod₁.2 _
        (lt_of_lt_of_le (by omega) (meta_add_le_frontier hr.1 (by omega : 10 ≤ 36)).1)
        fun ha => by
          rcases shadow_owned_mem_bounds hr.1 (Or.inl (Set.subset_union_left ha)) with hbm | hbt
          · have : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
            omega
          · have : 32 ≤ offBTreeMeta fl.c fl.w fl.N := by wram_omega
            omega
    have hl_eq (l0 : ℕ) (hl0 : l0 = 5 ∨ (12 ≤ l0 ∧ l0 < 16)) :
        (fun x => if x < numBucketsWhp fl.N then
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
            s₁.mem (16 * x + l0) else 0) =
        (fun x => if x < numBucketsWhp fl.N then
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
            s₀.mem (16 * x + l0) else 0) := by
      funext x
      split_ifs with hx
      · exact hsl₁ _ (by omega) (by omega) (by omega)
      · rfl
    simp only [fm, extractFastMeta, hhdr 2 (by decide), hhdr 3 (by decide), hhdr 4 (by decide),
      hhdr 5 (by decide), hhdr 6 (by decide), hhdr 7 (by decide), hhdr 8 (by decide),
      hhdr 9 (by decide), hl_eq 5 (Or.inl rfl), hl_eq 12 (Or.inr ⟨by decide, by decide⟩),
      hl_eq 13 (Or.inr ⟨by decide, by decide⟩), hl_eq 14 (Or.inr ⟨by decide, by decide⟩),
      hl_eq 15 (Or.inr ⟨by decide, by decide⟩)]
  exact ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
    fun slot hs hmod => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega) (by omega)),
    by rw [hfm₂, hfm_s1], hbt₂ b hb tRole htr_lt _ hrep₁, hv₁,
    fun b' hb' r' hr' hor sl₂ hp => hbt₂ b' hb' r' hr' sl₂ (hother₁ b' hb' r' hr' hor sl₂ hp)⟩

/-- Reset `tryRole` on `tryBkt` and advance `trySalt` (`ts + 1` if `ts + 1 < sMax`, else `0` on bad
seeds so `FastEpochInvGen` holds unconditionally until `Q / 2`). -/
def advanceTrySaltProg (pBase : ℕ) : Memory.Prog Unit := do
  let b ← fastReadMetaProg (pBase, 7)
  let mCount ← Memory.read (pBase + 11)
  if b < mCount then do
    let ts ← fastReadMetaProg (pBase, 8)
    let sMax ← Memory.read (pBase + 24)
    let nextSalt ← nextSaltProg (ts, sMax)
    let cRole ← fastReadBktLaneProg (pBase, (b, 12))
    let tRole ← tryRoleProg cRole
    fastBTreeResetProg ⟨pBase, b, tRole⟩
    writeTryResetMetaProg (pBase, nextSalt)
  else
    pure ()

/-- `Memory.FramedTriple` specification for `advanceTrySaltProg` (`cost ≤ 42`,
`S = (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
{fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}`). -/
theorem advanceTrySaltProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : (extractFastMeta fl s₀.mem).tryBkt < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    let nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
    Memory.FramedTriple w s₀ (advanceTrySaltProg fl.pBase) 42
      ((fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem = { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 } ∧
        (fl.btL.toSliceRef fm.tryBkt tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl fm.tryBkt tRole s₀.mem t.mem := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole fm.tryBkt)
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  set S := (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}
  have hp_fr : fl.pBase + 64 ≤ s₀.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have h24 : s₀.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hr.2.1 24 (by decide)
  have hrm7 : s₀.mem (fl.metaBase + 7) = fm.tryBkt := rfl
  have hrm8 : s₀.mem (fl.metaBase + 8) = fm.trySalt := rfl
  have hl12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s₀.mem (16 * fm.tryBkt + 12) = fm.curRole fm.tryBkt :=
    Eq.symm (by change (if fm.tryBkt < _ then _ else 0) = _; rw [ite_eq_left hb])
  have hns_fit : Fits w nextSalt := by
    have hsm := (sMaxWhp_le_pow_bChar hr.1.thresh_le).trans_lt
      (Nat.pow_lt_pow_right (by decide) hr.1.hash_bounds.2.2.1)
    have hsm_pos := sMaxWhp_pos fl.c fl.N
    dsimp only [nextSalt, Fits]
    split_ifs <;> omega
  have hm7 :=
    (fastReadMetaProg_framedTriple hr (by decide : 7 < 18)).frame_mono (Set.empty_subset S)
  have hm11 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 11) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hm8 :=
    (fastReadMetaProg_framedTriple hr (by decide : 8 < 18)).frame_mono (Set.empty_subset S)
  have hm24 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 24) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hns := (nextSaltProg_ft (w := w) (ts := fm.trySalt) (sMax := sMaxWhp fl.c fl.N)
    (s := s₀)).frame_mono (Set.empty_subset S)
  have hl := (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)).frame_mono
    (Set.empty_subset S)
  have htr := (tryRoleProg_ft (w := w) (r := fm.curRole fm.tryBkt) (s := s₀)).frame_mono
    (Set.empty_subset S)
  have htail := resetTrySlice_scalar_step (upd := fun fm =>
    { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 }) hwf hr hb
    (Set.subset_union_left : _ ⊆ S) Set.subset_union_right
    (fun {s₁} hwf₁ hr₁ => writeTryResetMetaProg_ft hr₁ hwf₁ hns_fit)
  unfold advanceTrySaltProg
  refine Memory.FramedTriple.bind_same (c₂ := 40) (hm7.mono le_rfl fun _ _ ⟨hb7, hst⟩ => ?_)
  rw [hb7, hst, hrm7]
  refine Memory.FramedTriple.bind_same (c₂ := 39) (hm11.mono le_rfl fun _ _ ⟨hmc, hst⟩ => ?_)
  rw [hmc, hst, h11, ite_eq_left hb]
  refine Memory.FramedTriple.bind_same (c₂ := 37) (hm8.mono le_rfl fun _ _ ⟨hts, hst⟩ => ?_)
  rw [hts, hst, hrm8]
  refine Memory.FramedTriple.bind_same (c₂ := 36) (hm24.mono le_rfl fun _ _ ⟨hsm, hst⟩ => ?_)
  rw [hsm, hst, h24]
  refine Memory.FramedTriple.bind_same (c₂ := 36) (hns.mono le_rfl fun _ _ ⟨hns', hst⟩ => ?_)
  rw [hns', hst]
  refine Memory.FramedTriple.bind_same (c₂ := 29) (hl.mono le_rfl fun _ _ ⟨hcr, hst⟩ => ?_)
  rw [hcr, hst, hl12]
  refine Memory.FramedTriple.bind_same (c₂ := 29) (htr.mono le_rfl fun _ _ ⟨htr', hst⟩ => ?_)
  rw [htr', hst]
  exact htail

/-- Parameter-free `RealizesBounded .exact` certificate for `advanceTrySaltProg`. -/
theorem realizesBounded_advanceTrySalt :
    RealizesBounded .exact advanceTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) (fun w pBase s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hns := realizesBounded_nextSalt
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hbr := realizesBounded_fastBTreeReset
  have hwt := realizesBounded_writeTryResetMeta
  unfold advanceTrySaltProg
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨hw6, hp⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have hsm_lt : sMaxWhp fl.c fl.N < 2 ^ w := (sMaxWhp_le_pow_bChar hr.1.thresh_le).trans_lt
      (Nat.pow_lt_pow_right (by decide) hr.1.hash_bounds.2.2.1)
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    have h24 : s.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hr.2.1 24 (by decide)
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have hns_c := client_of_load_framedTriple (nextSaltProg_ft (w := w)
      (ts := s.mem (fl.metaBase + 8)) (sMax := sMaxWhp fl.c fl.N) (s := s))
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrm7 hrm8 hns_c
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hrm7.1, hrm7.2, hrm8.1, hrm8.2, h24, hns_c.1, hns_c.2] at *
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | exact hsm_lt
    | omega
    | (have hb_lt : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by rwa [← h11]
       have hrl_c := client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb_lt
         (by decide : 12 < 16))
       have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
         (r := (Memory.spec 0).clientResult s (fastReadBktLaneProg
           (fl.pBase, (s.mem (fl.metaBase + 7), 12)))) (s := s))
       simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrl_c htr_c
       simp only [hrl_c.1] at htr_c
       simp only [hrl_c.1, hrl_c.2, htr_c.1, htr_c.2] at *
       first
       | exact ⟨fl, rfl, hr, hb_lt, (tryRoleOf_lt_and_ne _).1⟩
       | (have hbr_ft := fastBTreeResetProg_framedTriple
            (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), tryRoleOf (readPacked
              (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
              (16 * s.mem (fl.metaBase + 7) + 12))⟩) hmem hr rfl hb_lt (tryRoleOf_lt_and_ne _).1
          obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, -, hr₁, -⟩ := hbr_ft.exists_eq
          simp only [StateTransitionSpec.clientState] at hs₁
          try rw [hs₁]
          first
          | exact ⟨fl, rfl, hr₁⟩
          | (dsimp only [Fits]; have hsm_pos := sMaxWhp_pos fl.c fl.N; split_ifs <;> omega)))

/-- Advancing to the next candidate salt on `tryBkt` (`advanceTrySaltProg fl.pBase`) preserves
`FastEpochInvGen` unconditionally when `tryAct = 1`. -/
theorem advanceTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta : (extractFastMeta fl s₀.mem).tryAct = 1) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    let nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
    Memory.FramedTriple w s₀ (advanceTrySaltProg fl.pBase) 42
      ((fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem = { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole fm.tryBkt)
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta
  have hb := ht_inv.tryBkt_lt
  have hS : ∀ a ∈ (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}, TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact trySalt_hdr_bound hv ha
    all_goals exact Or.inl ⟨by omega, by omega⟩
  have hns_lt : nextSalt < sMaxWhp fl.c fl.N := by
    have hsm_pos := sMaxWhp_pos fl.c fl.N
    dsimp only [nextSalt]
    split_ifs <;> omega
  refine Memory.Triple.mono (advanceTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb) le_rfl
    fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ => ⟨hmod, hwt, hfr, ?_, by exact hfm⟩
  have hfm' : extractFastMeta fl t.mem =
      { fm with
        tryAct := 1, tryBkt := fm.tryBkt, trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
    rw [hfm]
    let g : ℕ → FastEpochMeta := fun a =>
      { fm with tryAct := a, tryBkt := fm.tryBkt, trySalt := nextSalt, tryPos := 0, tryIns := 0 }
    exact congrArg g hta
  exact trySalt_inv_of_reset hwf hwt hv hinv hS hmod hsl hb ht_inv.subStep_lt
    ht_inv.shadowCode_zero hns_lt hrep hv_z hother hfm' fun b' hb' =>
      let hbm := hinv.bkt_meta_bounds b' hb'
      by rw [hfm]; exact ⟨hbm.bktSalt_lt, hbm.curRole_lt, hbm.curIns_le, hbm.idle_curIns_lt⟩

private def writeStartTryMetaProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    fastWriteMetaProg ((pBase, 6), 1)
    fastWriteMetaProg ((pBase, 7), b)
    writeTryResetMetaProg (pBase, 0)

private theorem writeStartTryMetaProg_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀) (hb : Fits w b) :
    Memory.FramedTriple w s₀ (writeStartTryMetaProg (fl.pBase, b)) 10
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with
            tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } := by
  have h1 : Fits w 1 := hr.1.fits_of_lt_2048 (by decide)
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold writeStartTryMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 8)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inl rfl)) h1).frame_mono (by simp)).mono le_rfl
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 6)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inl rfl))) hb).frame_mono
      (by simp)).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
  have hs289 : ({fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9} : Set ℕ) ⊆
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9} := by
    intro a ha
    rcases ha with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  exact ((writeTryResetMetaProg_ft hr₂ hwf₂ hz).frame_mono hs289).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        fun b' hb' r' hr' sl₂ hp => hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂
          (hbt₁ b' hb' r' hr' sl₂ hp)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_writeStartTryMeta :
    RealizesBounded .exact writeStartTryMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, b) s => FastProgPre w pBase s ∧ Fits w b) (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  have hwt := realizesBounded_writeTryResetMeta
  unfold writeStartTryMetaProg
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨⟨fl, rfl, hr⟩, hb⟩ := h
    have h1 : Fits w 1 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 6 ∧ 6 < 10) h1
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 7 ∧ 7 < 10) hb
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
    | exact hr.1.fits_of_lt_2048 (by decide)

/-- Initiate candidate salt search on bucket `b` (`tryAct := 1, tryBkt := b, trySalt := 0,
tryPos := 0, tryIns := 0`, resetting `tryRoleOf (curRole b)`). -/
def startTrySaltProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let mCount ← Memory.read (pBase + 11)
    if b < mCount then do
      let cRole ← fastReadBktLaneProg (pBase, (b, 12))
      let tRole ← tryRoleProg cRole
      fastBTreeResetProg ⟨pBase, b, tRole⟩
      writeStartTryMetaProg (pBase, b)
    else
      pure ()

/-- `Memory.FramedTriple` specification for `startTrySaltProg` (`cost ≤ 41`,
`S = (fl.btL.toSliceRef b (tryRoleOf (fm.curRole b))).hdrOwnedSet fl.btL.toPoolBounds ∪
{fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}`). -/
theorem startTrySaltProg_framedTriple {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (startTrySaltProg (fl.pBase, b)) 41
      ((fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9})
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem t.mem := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  set S := (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}
  have hp_fr : fl.pBase + 64 ≤ s₀.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have hl12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s₀.mem (16 * b + 12) = fm.curRole b :=
    Eq.symm (by change (if b < _ then _ else 0) = _; rw [ite_eq_left hb])
  have hb_fit : Fits w b := by
    have h16 := (largeEpoch_param_bounds hr.1.thresh_le
      (hr.1.fits_U.of_le hr.1.N_le_U)).2.2.2.2.2.2.2.2.2.2.1
    exact Nat.lt_trans (by omega : b < fl.N) (hr.1.fits_U.of_le hr.1.N_le_U)
  have hm11 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 11) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hl := (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)).frame_mono
    (Set.empty_subset S)
  have htr := (tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)).frame_mono
    (Set.empty_subset S)
  have htail := resetTrySlice_scalar_step (upd := fun fm =>
    { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 }) hwf hr hb
    (Set.subset_union_left : _ ⊆ S) Set.subset_union_right
    (fun {s₁} hwf₁ hr₁ => writeStartTryMetaProg_ft hr₁ hwf₁ hb_fit)
  unfold startTrySaltProg
  dsimp only
  refine Memory.FramedTriple.bind_same (c₂ := 40) (hm11.mono le_rfl fun _ _ ⟨hmc, hst⟩ => ?_)
  rw [hmc, hst, h11, ite_eq_left hb]
  refine Memory.FramedTriple.bind_same (c₂ := 33) (hl.mono le_rfl fun _ _ ⟨hcr, hst⟩ => ?_)
  rw [hcr, hst, hl12]
  refine Memory.FramedTriple.bind_same (c₂ := 33) (htr.mono le_rfl fun _ _ ⟨htr', hst⟩ => ?_)
  rw [htr', hst]
  exact htail

/-- Parameter-free `RealizesBounded .exact` certificate for `startTrySaltProg`. -/
theorem realizesBounded_startTrySalt :
    RealizesBounded .exact startTrySaltProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hbr := realizesBounded_fastBTreeReset
  have hws := realizesBounded_writeStartTryMeta
  unfold startTrySaltProg
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨hw6, hp⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | omega
    | (have hb_lt : b < numBucketsWhp fl.N := by rwa [← h11]
       have hrl_c := client_of_load_framedTriple
         (fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 12 < 16))
       have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
         (r := (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 12)))) (s := s))
       simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrl_c htr_c
       simp only [hrl_c.1] at htr_c
       simp only [hrl_c.1, hrl_c.2, htr_c.1, htr_c.2] at *
       first
       | exact ⟨fl, rfl, hr, hb_lt, (tryRoleOf_lt_and_ne _).1⟩
       | (have h16 := (largeEpoch_param_bounds hr.1.thresh_le
            (hr.1.fits_U.of_le hr.1.N_le_U)).2.2.2.2.2.2.2.2.2.2.1
          have hb_fit : Fits w b :=
            Nat.lt_trans (by omega : b < fl.N) (hr.1.fits_U.of_le hr.1.N_le_U)
          have hbr_ft := fastBTreeResetProg_framedTriple
            (args := ⟨fl.pBase, b, tryRoleOf (readPacked
              (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
              (16 * b + 12))⟩) hmem hr rfl hb_lt (tryRoleOf_lt_and_ne _).1
          obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, -, hr₁, -⟩ := hbr_ft.exists_eq
          simp only [StateTransitionSpec.clientState] at hs₁ ⊢
          try rw [hs₁]
          first | exact ⟨fl, rfl, hr₁⟩ | exact hb_fit))

/-- Starting candidate salt search on bucket `b` (`startTrySaltProg (fl.pBase, b)`) preserves
`FastEpochInvGen` unconditionally when `subStep < Q / 2`, `tryAct = 0`, and `shadowCode b = 0`. -/
theorem startTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hb : b < numBucketsWhp fl.N) (hsc0 : (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (startTrySaltProg (fl.pBase, b)) 41
      ((fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9})
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem =
          { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  have hS : ∀ a ∈ (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9},
      TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact trySalt_hdr_bound hv ha
    all_goals exact Or.inl ⟨by omega, by omega⟩
  have hs0_lt := sMaxWhp_pos fl.c fl.N
  refine Memory.Triple.mono (startTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb) le_rfl
    fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ => ⟨hmod, hwt, hfr, ?_, hfm⟩
  exact trySalt_inv_of_reset hwf hwt hv hinv hS hmod hsl hb hsub hsc0 hs0_lt hrep hv_z hother
    hfm fun b' hb' => by
      rw [hfm]
      have ⟨h1, h2, h3, h4⟩ := hinv.bkt_meta_bounds b' hb'
      exact ⟨h1, h2, h3, fun hsc' _ => h4 hsc' fun ⟨h1', _⟩ =>
        absurd (hta0.symm.trans h1') (by decide)⟩

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ : Memory.State),
      FastProgPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (startTrySaltProg (fl.pBase, 0)) ∧
      (extractFastMeta fl s₁.mem).tryAct = 1 := by
  obtain ⟨w, fl, s₀, -, -, -, hwf₀, hr₀, -, -⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  obtain ⟨_, s₁, -, hs₁, -, -, -, -, -, -, hfm₁, -⟩ :=
    (startTrySaltProg_framedTriple hwf₀ hr₀ hb0).exists_eq
  exact ⟨w, fl, s₀, s₁, ⟨fl, rfl, hr₀⟩, hs₁.symm, by rw [hfm₁]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
