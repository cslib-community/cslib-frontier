/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize

/-!
# Certified SWAR B+-Tree In-Place Leaf Value Update (`btreeUpdateLayoutProg`, `btreeUpdateGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeUpdate`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeUpdate`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeUpdate`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateLayoutProg_spec`,
  `framedTriple_btreeUpdateLayout`, `realizesBounded_btreeUpdateLayout`: layout-level exact
  refinement, `memoryCost ≤ 274`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeUpdateGenProg_spec`,
  `realizes_btreeUpdateGen`: backward-compatible static `SuccinctWhp` specification and
  realization certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Layout-parameterized `btreeUpdate` (`d = ((r, q), newVal)`). -/
@[irreducible] def btreeUpdateLayoutProg : (BTreeSliceRef × ℕ) × ℕ → Memory.Prog Unit
  | ((r, q), newVal) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((leafIdx, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure ()
    else do
      let v' ← wordUpdateAtGenProg (((r.wValLane, rank), newVal), nd.valsWord)
      writeBTreeNodeLayoutProg ((r, leafIdx), ⟨nd.metaWord, nd.keysWord, v'⟩)

private theorem btreeUpdateLayout_core {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q newVal : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    let prog := btreeUpdateLayoutProg ((r, q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    (∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a) ∧
    (Memory.WellFormed w s → r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      Memory.WellFormed w s') := by
  obtain ⟨_, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  unfold btreeUpdateLayoutProg
  refine (fun ⟨hfr, hmc', hrw', hrep', hnef, hout, hvhwf⟩ =>
    ⟨hfr, hmc'.trans (Nat.add_le_add_right hmc 12), hrw', hrep', hnef, hout, hvhwf⟩)
    (btreeLocateOptWrite_spec hv hrep hrw ?_)
  rcases hres with ⟨hres0, _, _, hupd0⟩ |
      ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, hm_lt, hk_lt, _, hvw_cnt, _, _, hupd1⟩
  · exact Or.inl ⟨by rw [hres0]; simp only [pure_bind, ↓reduceIte], hupd0 newVal⟩
  · refine Or.inr ⟨leafIdx, ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
      wordUpdateAt r.wValLane rank newVal (sl.nodes leafIdx).valsWord⟩, ?_,
      hleaf_lt, hm_lt, hk_lt, btreeUpdate_nd_vals_lt hv hrc hcnt_le hval hvw_cnt, hupd1 newVal⟩
    rw [hres1]
    simp only [pure_bind, Nat.one_ne_zero, ↓reduceIte, wordUpdateAtGenProg_eq_pure]

theorem btreeUpdateLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q newVal : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    let prog := btreeUpdateLayoutProg ((r, q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hfr, hmc, hrw, hrep', hnef, hout, _⟩ :=
    btreeUpdateLayout_core hv hrep hvalid hq hval (s := s)
  exact ⟨hfr, hmc, hrw, hrep', hnef, hout⟩

theorem framedTriple_btreeUpdateLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q newVal : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    Memory.FramedTriple w s (btreeUpdateLayoutProg ((r, q), newVal)) 274 (r.nodeOwnedSet B)
      fun _ t =>
        r.MemRep B.nSlice (btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal) t.mem ∧
        r.NodeEntryFrame B sl.alloc s.mem t.mem ∧
        Memory.WellFormed w t := by
  obtain ⟨_, hmc, hrw, hrep', hnef, _, hvhwf⟩ :=
    btreeUpdateLayout_core hv hrep hvalid hq hval (s := s)
  obtain ⟨hvh, hwf'⟩ := hvhwf hwf hfr
  exact framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, hrep', hnef, hwf'⟩

theorem realizesBounded_btreeUpdateLayout :
    RealizesBounded .exact btreeUpdateLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := Unit))
      BTreeLayoutUpdatePre (fun _ _ => 0) := by
  unfold btreeUpdateLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_wordUpdateAtGen,
    realizesBounded_writeBTreeNodeLayout]
  all_goals
    rcases d with ⟨⟨r, q⟩, newVal⟩
    dsimp only [BTreeLayoutUpdatePre] at h
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq, hval⟩ := h
    rcases hv.hwEq with rfl
    have hw := hv.w_pos
    try first
      | exact ⟨B, sl, mf, hv, hrep, hvalid, hq⟩
  all_goals
    obtain ⟨hst, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
    rcases hres with ⟨hres0, _⟩ |
        ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, _, hvw_cnt, _⟩
    · simp_all
    simp only [hst, hres1] at *
    have hv_pos : 0 < r.wValLane := by
      have hns : 1 ≤ B.nSlice := by
        have := hrep.1
        omega
      exact hv.wValLane_pos_of_nSlice_pos hns
    have ht := hv.htMin
    first
    | refine ⟨metaCount (sl.nodes leafIdx).metaWord, hv_pos, hrc,
        (Nat.mul_le_mul_right _ (by omega : metaCount _ ≤ 2 * r.tMin)).trans_lt hv.h2val,
        hval, hvw_cnt⟩
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩

/-- Parameter-free `btreeUpdate` (`d = ((((cp, base), sIdx), q), newVal)`). -/
@[irreducible] def btreeUpdateGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), sIdx), q), newVal) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeUpdateLayoutProg ((r, q), newVal)

theorem btreeUpdateGenProg_spec {c U V w n_max base sIdx insCount q newVal : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : newVal < 2 ^ valLaneBitsWhp n_max) :
    let prog := btreeUpdateGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl q newVal
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ a, a < base + offBtMeta c U V w n_max ∨ base + offTrieChild0 c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
  obtain ⟨hr_val, hr_rep, hr_sl, hq', hend⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  have hv' : newVal < 2 ^ r.wValLane := by
    simpa only [r, whpBTreeSliceRef, wp_large_wVal hth] using hval
  obtain ⟨hfr, hmc, _, hrep', hnef, hout, hvhwf⟩ :=
    btreeUpdateLayout_core hr_val hr_rep hr_sl hq' hv' (s := s)
  have hhef := whp_nodeOut_hdrFrame henv hsIdx hout
  unfold btreeUpdateGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hfr, hmc, fun ⟨hwf, hf⟩ => (hvhwf hwf (hend.trans hf)).1, ?_,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne hr_rep.1 hhef hnef hr₂,
    fun _ ha => hout _ (whp_nodeOwned_outside hth ha)⟩
  refine (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) hth).mpr ?_
  simpa only [r, whpBTreeSliceRef, whpBTreePoolBounds, wp_large_fpBits hth, wp_large_wVal hth,
    wp_large_tMin hth, wp_large_nSlice hth] using hrep'

private theorem realizesBounded_btreeUpdateGen :
    RealizesBounded .exact btreeUpdateGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeModGenPre
      (fun _ _ => 0) := by
  unfold btreeUpdateGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeUpdateLayout]
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, newVal⟩
    dsimp only
    obtain ⟨h1, h2, h3⟩ := h.toLayoutUpdate
    try rw [whpBTreeSliceRefProg_eq_pure, StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeUpdateGen :
    Realizes .exact btreeUpdateGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeModGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeUpdateGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
