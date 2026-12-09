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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize

/-!
# Certified SWAR B+-Tree Lazy Leaf Deletion (`btreeDeleteLayoutProg`, `btreeDeleteGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeDelete`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeDelete`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeDelete`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteLayoutProg_spec`,
  `framedTriple_btreeDeleteLayout`, `realizesBounded_btreeDeleteLayout`: layout-level exact
  refinement, `memoryCost ≤ 274`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeDeleteGenProg_spec`,
  `realizes_btreeDeleteGen`: backward-compatible static `SuccinctWhp` specification and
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

/-- Layout-parameterized `btreeDelete` (`d = (r, q)`). -/
@[irreducible] def btreeDeleteLayoutProg : BTreeSliceRef × ℕ → Memory.Prog Unit
  | (r, q) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((leafIdx, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure ()
    else do
      let cnt ← pure (nd.metaWord / 2)
      let m' ← pure (1 + 2 * (cnt - 1))
      let k' ← wordDeleteAtGenProg ((r.fpBits + 2, rank), nd.keysWord)
      let v' ← wordDeleteAtGenProg ((r.wValLane, rank), nd.valsWord)
      writeBTreeNodeLayoutProg ((r, leafIdx), ⟨m', k', v'⟩)

private theorem btreeDelete_hit_nd_lt {r : BTreeSliceRef} {B : BTreePoolBounds} {w rank : ℕ}
    {nd : BTreeNode} (hv : r.Valid B w) (hrc : rank < metaCount nd.metaWord)
    (hcnt_le : metaCount nd.metaWord ≤ 2 * r.tMin - 1)
    (hkw_cnt : nd.keysWord < 2 ^ (metaCount nd.metaWord * (r.fpBits + 2)))
    (hvw_cnt : nd.valsWord < 2 ^ (metaCount nd.metaWord * r.wValLane)) :
    let nd' : BTreeNode := ⟨mkNodeMeta true (metaCount nd.metaWord - 1),
      wordDeleteAt (r.fpBits + 2) rank nd.keysWord,
      wordDeleteAt r.wValLane rank nd.valsWord⟩
    nd'.metaWord < 2 ^ r.wMeta ∧ nd'.keysWord < 2 ^ r.wKeys ∧ nd'.valsWord < 2 ^ r.wVals := by
  set cnt := metaCount nd.metaWord
  have hcnt_pos : 1 ≤ cnt := by omega
  have hm'_lt : mkNodeMeta true (cnt - 1) < 2 ^ r.wMeta := by
    have := hv.hmetaCap
    simp only [mkNodeMeta, ↓reduceIte]
    omega
  have hdel_lt {b w0 : ℕ} (hw0 : w0 < 2 ^ (cnt * b)) :
      wordDeleteAt b rank w0 < 2 ^ (2 * r.tMin * b) :=
    (wordDeleteAt_lt (m := cnt - 1) (Nat.le_sub_one_of_lt hrc)
      (by rwa [Nat.sub_add_cancel hcnt_pos])).trans_le
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right b ((Nat.sub_le cnt 1).trans (hcnt_le.trans (Nat.sub_le _ _)))))
  refine ⟨hm'_lt, ?_, ?_⟩
  · rw [hv.hwKeys]
    exact hdel_lt hkw_cnt
  · rw [hv.hwVals]
    exact hdel_lt hvw_cnt

private theorem btreeDeleteLayout_core {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeDeleteLayoutProg (r, q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete r.fpBits r.wValLane r.tMin sl q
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
  unfold btreeDeleteLayoutProg
  refine (fun ⟨hfr, hmc', hrw', hrep', hnef, hout, hvhwf⟩ =>
    ⟨hfr, hmc'.trans (Nat.add_le_add_right hmc 12), hrw', hrep', hnef, hout, hvhwf⟩)
    (btreeLocateOptWrite_spec hv hrep hrw ?_)
  rcases hres with ⟨hres0, _, hdel0, _⟩ |
      ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, hkw_cnt, hvw_cnt, _, hdel1, _⟩
  · exact Or.inl ⟨by rw [hres0]; simp only [pure_bind, ↓reduceIte], hdel0⟩
  · obtain ⟨hm'_lt, hk'_lt, hv'_lt⟩ := btreeDelete_hit_nd_lt hv hrc hcnt_le hkw_cnt hvw_cnt
    refine Or.inr ⟨leafIdx, ⟨mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord - 1),
      wordDeleteAt (r.fpBits + 2) rank (sl.nodes leafIdx).keysWord,
      wordDeleteAt r.wValLane rank (sl.nodes leafIdx).valsWord⟩, ?_,
      hleaf_lt, hm'_lt, hk'_lt, hv'_lt, hdel1⟩
    rw [hres1]
    simp only [wordDeleteAtGenProg, pure_bind, Nat.one_ne_zero, ↓reduceIte, Nat.one_shiftLeft]
    rfl

theorem btreeDeleteLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeDeleteLayoutProg (r, q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete r.fpBits r.wValLane r.tMin sl q
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 274 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hfr, hmc, hrw, hrep', hnef, hout, _⟩ := btreeDeleteLayout_core hv hrep hvalid hq (s := s)
  exact ⟨hfr, hmc, hrw, hrep', hnef, hout⟩

theorem framedTriple_btreeDeleteLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeDeleteLayoutProg (r, q)) 274 (r.nodeOwnedSet B)
      fun _ t =>
        r.MemRep B.nSlice (btreeDelete r.fpBits r.wValLane r.tMin sl q) t.mem ∧
        r.NodeEntryFrame B sl.alloc s.mem t.mem ∧
        Memory.WellFormed w t := by
  obtain ⟨_, hmc, hrw, hrep', hnef, _, hvhwf⟩ := btreeDeleteLayout_core hv hrep hvalid hq (s := s)
  obtain ⟨hvh, hwf'⟩ := hvhwf hwf hfr
  exact framedTriple_iff_realization.mpr ⟨hvh, hmc, hrw.modifies, hrep', hnef, hwf'⟩

theorem realizesBounded_btreeDeleteLayout :
    RealizesBounded .exact btreeDeleteLayoutProg
      (encode (α := BTreeSliceRef × ℕ)) (encode (α := Unit))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeDeleteLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_wordDeleteAtGen,
    realizesBounded_writeBTreeNodeLayout]
  all_goals
    rcases d with ⟨r, q⟩
    dsimp only [BTreeLayoutQueryPre] at h
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq⟩ := h
    rcases hv.hwEq with rfl
    have hw := hv.w_pos
    try first
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact hv.two_lt_pow_w
      | exact ⟨B, sl, mf, hv, hrep, hvalid, hq⟩
  all_goals
    obtain ⟨hst, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
    rcases hres with ⟨hres0, _⟩ |
        ⟨leafIdx, rank, hres1, hleaf_lt, hrc, hcnt_le, _, _, hkw_cnt, hvw_cnt, _⟩
    · rw [hres0] at hc
      exact False.elim (hc rfl)
    simp only [hst, hres1] at *
    have hcnt_div : (sl.nodes leafIdx).metaWord / 2 = metaCount (sl.nodes leafIdx).metaWord := rfl
    have ht := hv.htMin
    have h4k := hv.h4key
    have h2v := hv.h2val
    have hv_pos : 0 < r.wValLane := by
      have hns : 1 ≤ B.nSlice := by
        have := hrep.1
        omega
      exact hv.wValLane_pos_of_nSlice_pos hns
    have h2t_k : 2 * r.tMin * (r.fpBits + 2) < r.w := hv.hwKeys ▸ hv.wKeys_lt
    have hfp2_w : r.fpBits + 2 < r.w :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * r.tMin)).trans_lt h2t_k
    have h1_w : 1 + 2 * (metaCount (sl.nodes leafIdx).metaWord - 1) < r.w := by
      have : 2 * (2 * r.tMin) ≤ 2 * r.tMin * (r.fpBits + 2) := by
        rw [Nat.mul_comm 2 (2 * r.tMin)]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    first
    | rw [hcnt_div]
      exact h1_w.trans Nat.lt_two_pow_self
    | exact hfp2_w.trans Nat.lt_two_pow_self
    | rw [hcnt_div]
      exact (by omega : 1 ≤ metaCount (sl.nodes leafIdx).metaWord)
    | exact ⟨metaCount (sl.nodes leafIdx).metaWord - 1, by omega, by omega,
        (Nat.mul_le_mul_right _ (by omega : metaCount _ - 1 + 1 ≤ 2 * r.tMin)).trans_lt h2t_k,
        by rwa [Nat.sub_add_cancel (by omega)]⟩
    | exact ⟨metaCount (sl.nodes leafIdx).metaWord - 1, hv_pos, by omega,
        (Nat.mul_le_mul_right _ (by omega : metaCount _ - 1 + 1 ≤ 2 * r.tMin)).trans_lt h2v,
        by rwa [Nat.sub_add_cancel (by omega)]⟩
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩

/-- Parameter-free `btreeDelete` (`d = (((cp, base), sIdx), q)`). -/
@[irreducible] def btreeDeleteGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, base), sIdx), q) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeDeleteLayoutProg (r, q)

theorem btreeDeleteGenProg_spec {c U V w n_max base sIdx insCount q : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let prog := btreeDeleteGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl q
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
  obtain ⟨hfr, hmc, _, hrep', hnef, hout, hvhwf⟩ :=
    btreeDeleteLayout_core hr_val hr_rep hr_sl hq' (s := s)
  have hhef := whp_nodeOut_hdrFrame henv hsIdx hout
  unfold btreeDeleteGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hfr, hmc, fun ⟨hwf, hf⟩ => (hvhwf hwf (hend.trans hf)).1, ?_,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne hr_rep.1 hhef hnef hr₂,
    fun _ ha => hout _ (whp_nodeOwned_outside hth ha)⟩
  refine (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) hth).mpr ?_
  simpa only [r, whpBTreeSliceRef, whpBTreePoolBounds, wp_large_fpBits hth, wp_large_wVal hth,
    wp_large_tMin hth, wp_large_nSlice hth] using hrep'

private theorem realizesBounded_btreeDeleteGen :
    RealizesBounded .exact btreeDeleteGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeQueryGenPre
      (fun _ _ => 0) := by
  unfold btreeDeleteGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeDeleteLayout]
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, sIdx⟩, q⟩
    dsimp only
    obtain ⟨h1, h2, h3⟩ := h.toLayout
    try rw [whpBTreeSliceRefProg_eq_pure, StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    first | exact h1 | exact h2 | exact h3

theorem realizes_btreeDeleteGen :
    Realizes .exact btreeDeleteGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeQueryGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeDeleteGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
