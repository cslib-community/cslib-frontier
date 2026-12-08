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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Descend
import CslibFrontier.Tactic.Realize

/-!
# Layout-Parameterized Leaf-Locate Prefix (`btreeLocateHitLayoutProg`)

Shared leaf-descent and SWAR rank hit-detection subroutine for `btreeLookupLayoutProg`,
`btreeDeleteLayoutProg`, and `btreeUpdateLayoutProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Shared leaf-locate prefix for `btreeLookupLayoutProg`, `btreeDeleteLayoutProg`, and
`btreeUpdateLayoutProg`: descends to the leaf for `q`, ranks `q` in `keysWord`, and returns
`(1, ((leafIdx, r), nd))` on an exact key hit (`k_r = q`) or `(0, ((0, 0), ⟨0, 0, 0⟩))` on
miss. -/
@[irreducible] def btreeLocateHitLayoutProg :
    BTreeSliceRef × ℕ → Memory.Prog (ℕ × ((ℕ × ℕ) × BTreeNode))
  | (r, q) => do
    let hdr ← readSliceHeaderLayoutProg r
    let z0 ← pure 0
    if hdr.1 = z0 then
      pure (z0, ((z0, z0), ⟨z0, z0, z0⟩))
    else do
      let leafIdx ← descendLoopLayoutProg (((r, q), hdr.2), hMaxBTree)
      let nd ← readBTreeNodeLayoutProg (r, leafIdx)
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let wKey ← pure (r.fpBits + 2)
      let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rank, cnt)), q)
      let z1 ← pure 1
      if hit = z1 then
        pure (z1, ((leafIdx, rank), nd))
      else
        pure (z0, ((z0, z0), ⟨z0, z0, z0⟩))

private theorem btreeLocateHitLayout_nonempty_bounds
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree) (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0
      (2 ^ r.fpBits - 1) mf T) :
    let leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    (Memory.spec 0).clientState s (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = s ∧
    (Memory.spec 0).clientResult s (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) =
      leafIdx ∧
    memoryCost (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) s = 6 * hMaxBTree ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) ∧
    DescendLoopLayoutPre w (((r, q), sl.root), hMaxBTree) s ∧
    leafIdx < sl.alloc ∧
    cnt ≤ 2 * r.tMin - 1 ∧
    nd.metaWord < 2 ^ r.wMeta ∧
    nd.keysWord < 2 ^ r.wKeys ∧
    nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
    nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
    (∀ j < cnt, laneGet (r.fpBits + 2) nd.keysWord j < 2 ^ r.fpBits) := by
  have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨hdl_st, hdl_res, hdl_mc, hdl_rw, hdl_pre⟩ :=
    descendLoopLayoutProg_spec hv hrep hrt (Nat.zero_le q) (by omega) hhi hT (fuel := hMaxBTree)
  obtain ⟨cntL, loL, hiL, hhiL, hv_leaf⟩ :=
    descendToLeaf_leaf hv.two_le_tMin hv.hkeyCap hT hhi (Nat.zero_le q)
      (by omega) hht.le
  rw [hrt] at hv_leaf
  obtain ⟨hleaf_lt, hcnt_le, hm_lt, hkw_cnt, hk_lt, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (Nat.le_trans (by decide) hv.two_le_tMin) hv.hmetaCap
      (hhiL.trans_lt hhi) hv_leaf
  set leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
  have hvw_cnt : (sl.nodes leafIdx).valsWord <
      2 ^ (metaCount (sl.nodes leafIdx).metaWord * r.wValLane) := by
    obtain ⟨_, hm0, _, _, hvw0, _⟩ := hv_leaf
    have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hm0, metaCount_mkNodeMeta]
    rwa [hcnt_eq]
  exact ⟨hdl_st, hdl_res, hdl_mc, hdl_rw, hdl_pre, hleaf_lt, hcnt_le, hm_lt,
    hv.hwKeys ▸ hk_lt, hkw_cnt, hvw_cnt, hlanes⟩

private theorem btreeLocateHitLayout_rwConfined_rest {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q leafIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hrw_dl : Memory.RWConfined (r.nodeOwnedSet B) ∅ s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)))
    (hdl_st : (Memory.spec 0).clientState s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = s)
    (hdl_res : (Memory.spec 0).clientResult s
      (descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)) = leafIdx) :
    Memory.RWConfined (r.ownedSet B) ∅ s (do
      let leafIdx' ← descendLoopLayoutProg (((r, q), sl.root), hMaxBTree)
      let nd ← readBTreeNodeLayoutProg (r, leafIdx')
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let wKey ← pure (r.fpBits + 2)
      let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rank, cnt)), q)
      let z1 ← pure 1
      if hit = z1 then pure (1, ((leafIdx', rank), nd))
      else pure (0, ((0, 0), ⟨0, 0, 0⟩))) := by
  refine Memory.RWConfined.bind_same (hrw_dl.mono Set.subset_union_right Set.Subset.rfl) ?_
  rw [hdl_st, hdl_res]
  refine Memory.RWConfined.bind_same ((rwConfined_readBTreeNodeLayout hv.w_pos
    (hleaf_lt.trans_le hrep.1) hv.hnodeRange).mono Set.subset_union_right Set.Subset.rfl) ?_
  rw [clientState_readBTreeNodeLayout]
  simp only [pure_bind]
  refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
  refine Memory.RWConfined.bind_same (rwConfined_checkLeafHitGenProg _ _ _ _) ?_
  rw [checkLeafHitGenProg_eq_pure, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

private theorem btreeLocateHitLayout_empty {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha0 : sl.alloc = 0) (hmf0 : mf = fun _ => none) :
    let prog := btreeLocateHitLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
    (Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
    mf q = none ∧
    btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
    ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl := by
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  have hrw_h : Memory.RWConfined (r.ownedSet B) ∅ s (readSliceHeaderLayoutProg r) :=
    (rwConfined_readSliceHeaderLayout (B := B) hv.w_pos hv.hhdrIdx).mono
      Set.subset_union_left Set.Subset.rfl
  refine ⟨?_, ?_, ?_, ?_, congrFun hmf0 q, by simp [btreeDelete, ha0],
      fun _ => by simp [btreeUpdate, ha0]⟩
  · unfold btreeLocateHitLayoutProg
    rw [clientState_bind, hst_h, hres_h]
    simp [ha0, StateTransitionSpec.clientState_pure (D := Memory.spec 0)]
  · unfold btreeLocateHitLayoutProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst_h, hres_h,
      memoryCost_readSliceHeaderLayout]
    simp [ha0]
  · unfold btreeLocateHitLayoutProg
    refine Memory.RWConfined.bind_same hrw_h ?_
    rw [hst_h, hres_h]
    simp [ha0, Memory.RWConfined.pure]
  · unfold btreeLocateHitLayoutProg
    rw [clientResult_bind, hst_h, hres_h]
    simp [ha0, StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]

private theorem btreeLocateHitLayout_nonempty_cost_res {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q : ℕ} {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_lt : T.height < hMaxBTree)
    (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes
      0 (2 ^ r.fpBits - 1) mf T) :
    let leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
    let cnt := metaCount (sl.nodes leafIdx).metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q (sl.nodes leafIdx).keysWord
    memoryCost (btreeLocateHitLayoutProg (r, q)) s ≤ 262 ∧
    (Memory.spec 0).clientResult s (btreeLocateHitLayoutProg (r, q)) =
      if rk < cnt ∧ laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk = q then
        (1, ((leafIdx, rk), sl.nodes leafIdx))
      else (0, ((0, 0), ⟨0, 0, 0⟩)) := by
  have ha_ne := Nat.ne_of_gt ha_pos
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  obtain ⟨hdl_st, hdl_res, hdl_mc, _, _, hleaf_lt, _, _, _, _, _, _⟩ :=
    btreeLocateHitLayout_nonempty_bounds hv hrep hrt hht_lt hq hT
  have hnd_st := clientState_readBTreeNodeLayout
    (r, descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q) s
  have hnd_res := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hcnt_div : (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes
      hMaxBTree sl.root q)).metaWord / 2 =
      metaCount (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes
        hMaxBTree sl.root q)).metaWord := rfl
  refine ⟨?_, ?_⟩
  · unfold btreeLocateHitLayoutProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst_h, hres_h,
      memoryCost_readSliceHeaderLayout]
    simp only [pure_bind]
    rw [ite_eq_right ha_ne, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hdl_st, hdl_res,
      hdl_mc, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hnd_st, hnd_res,
      memoryCost_readBTreeNodeLayout, hMaxBTree_eq, swarRankScalarProg_eq_pure]
    simp only [memoryCost_bind, memoryCost_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0),
      checkLeafHitGenProg_eq_pure, memoryCost_ite]
    split_ifs <;> omega
  · unfold btreeLocateHitLayoutProg
    rw [clientResult_bind, hst_h, hres_h]
    simp only [pure_bind]
    rw [ite_eq_right ha_ne, clientResult_bind, hdl_st, hdl_res, clientResult_bind, hnd_st,
      hnd_res]
    simp [hcnt_div, swarRankScalarProg_eq_pure, checkLeafHitGenProg_eq_pure, pure_bind,
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]

private def locateHitLayoutPost (r : BTreeSliceRef) (B : BTreePoolBounds) (q : ℕ)
    (sl : BTreeSlice) (mf : ℕ → Option ℕ) (s : Memory.State) : Prop :=
  let prog := btreeLocateHitLayoutProg (r, q)
  (Memory.spec 0).clientState s prog = s ∧
  memoryCost prog s ≤ 262 ∧
  Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
  (((Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
      mf q = none ∧
      btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
      ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl) ∨
    ∃ leafIdx rk,
      let nd := sl.nodes leafIdx
      let cnt := metaCount nd.metaWord
      (Memory.spec 0).clientResult s prog = (1, ((leafIdx, rk), nd)) ∧
      leafIdx < sl.alloc ∧
      rk < cnt ∧
      cnt ≤ 2 * r.tMin - 1 ∧
      nd.metaWord < 2 ^ r.wMeta ∧
      nd.keysWord < 2 ^ r.wKeys ∧
      nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
      nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
      mf q = some (laneGet r.wValLane nd.valsWord rk) ∧
      btreeDelete r.fpBits r.wValLane r.tMin sl q =
        { sl with nodes := (Function.update sl.nodes leafIdx
            ⟨mkNodeMeta true (cnt - 1),
              wordDeleteAt (r.fpBits + 2) rk nd.keysWord,
              wordDeleteAt r.wValLane rk nd.valsWord⟩) } ∧
      ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal =
        { sl with nodes := (Function.update sl.nodes leafIdx
            ⟨nd.metaWord, nd.keysWord,
              wordUpdateAt r.wValLane rk newVal nd.valsWord⟩) })

private theorem btreeLocateHitLayout_nonempty {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 0 < sl.alloc) (hrt : T.rootIdx = sl.root) (hht_lt : T.height < hMaxBTree)
    (hq : q < 2 ^ r.fpBits)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes
      0 (2 ^ r.fpBits - 1) mf T) :
    locateHitLayoutPost r B q sl mf s := by
  have hst_h := clientState_readSliceHeaderLayout r s
  have hres_h := clientResult_readSliceHeaderLayout hrep
  have hrw_h : Memory.RWConfined (r.ownedSet B) ∅ s (readSliceHeaderLayoutProg r) :=
    (rwConfined_readSliceHeaderLayout (B := B) hv.w_pos hv.hhdrIdx).mono
      Set.subset_union_left Set.Subset.rfl
  have ha_ne := Nat.ne_of_gt ha_pos
  have hlk_eq := btreeLookup_eq_of_subtree hv.two_le_tMin hv.hkeyCap ha_pos
    hrt hT hht_lt.le hq
  obtain ⟨hdl_st, hdl_res, _, hdl_rw, _, hleaf_lt, hcnt_le, hm_lt, hk_lt, hkw_cnt,
    hvw_cnt, _⟩ := btreeLocateHitLayout_nonempty_bounds hv hrep hrt hht_lt hq hT
  have hcost_res := btreeLocateHitLayout_nonempty_cost_res hv hrep ha_pos hrt hht_lt hq hT
  set leafIdx := descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q
  set cnt := metaCount (sl.nodes leafIdx).metaWord
  set rk := swarRank r.fpBits (2 * r.tMin) cnt q (sl.nodes leafIdx).keysWord
  have hrw_all : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLocateHitLayoutProg (r, q)) := by
    unfold btreeLocateHitLayoutProg
    refine Memory.RWConfined.bind_same hrw_h ?_
    rw [hst_h, hres_h]
    simp only [pure_bind, ha_ne, ↓reduceIte]
    exact btreeLocateHitLayout_rwConfined_rest hv hrep hleaf_lt hdl_rw hdl_st hdl_res
  refine ⟨hrw_all.clientState_eq_of_empty, hcost_res.1, hrw_all, ?_⟩
  have hres_base := hcost_res.2
  by_cases hhit : rk < cnt ∧ laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk = q
  · obtain ⟨hrc, hkeq⟩ := hhit
    right
    refine ⟨leafIdx, rk, ?_, hleaf_lt, hrc, hcnt_le, hm_lt, hk_lt, hkw_cnt, hvw_cnt, ?_,
      by simp [btreeDelete, ha_ne, leafIdx, cnt, rk, hrc, hkeq],
      fun _ => by simp [btreeUpdate, ha_ne, leafIdx, cnt, rk, hrc, hkeq]⟩
    · simp [hres_base, hrc, hkeq, cnt, rk]
    · simp [← hlk_eq, btreeLookup, ha_ne, leafIdx, cnt, rk, hrc, hkeq]
  · left
    have hne : rk < cnt → laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord rk ≠ q :=
      fun hrc heq => hhit ⟨hrc, heq⟩
    refine ⟨?_, by simp +contextual [← hlk_eq, btreeLookup, ha_ne, leafIdx, cnt, rk, hne],
      by simp +contextual [btreeDelete, ha_ne, leafIdx, cnt, rk, hne],
      fun _ => by simp +contextual [btreeUpdate, ha_ne, leafIdx, cnt, rk, hne]⟩
    rw [hres_base, ite_eq_right hhit]

theorem btreeLocateHitLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeLocateHitLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog ∧
    (((Memory.spec 0).clientResult s prog = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧
        mf q = none ∧
        btreeDelete r.fpBits r.wValLane r.tMin sl q = sl ∧
        ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal = sl) ∨
      ∃ leafIdx rk,
        let nd := sl.nodes leafIdx
        let cnt := metaCount nd.metaWord
        (Memory.spec 0).clientResult s prog = (1, ((leafIdx, rk), nd)) ∧
        leafIdx < sl.alloc ∧
        rk < cnt ∧
        cnt ≤ 2 * r.tMin - 1 ∧
        nd.metaWord < 2 ^ r.wMeta ∧
        nd.keysWord < 2 ^ r.wKeys ∧
        nd.keysWord < 2 ^ (cnt * (r.fpBits + 2)) ∧
        nd.valsWord < 2 ^ (cnt * r.wValLane) ∧
        mf q = some (laneGet r.wValLane nd.valsWord rk) ∧
        btreeDelete r.fpBits r.wValLane r.tMin sl q =
          { sl with nodes := (Function.update sl.nodes leafIdx
              ⟨mkNodeMeta true (cnt - 1),
                wordDeleteAt (r.fpBits + 2) rk nd.keysWord,
                wordDeleteAt r.wValLane rk nd.valsWord⟩) } ∧
        ∀ newVal, btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal =
          { sl with nodes := (Function.update sl.nodes leafIdx
              ⟨nd.metaWord, nd.keysWord,
                wordUpdateAt r.wValLane rk newVal nd.valsWord⟩) }) := by
  rcases hvalid with ⟨ha0, hmf0⟩ | ⟨ha_pos, T, hrt, hht_lt, hT⟩
  · obtain ⟨h1, h2, h3, h4⟩ := btreeLocateHitLayout_empty hv hrep ha0 hmf0
    exact ⟨h1, h2, h3, Or.inl h4⟩
  · exact btreeLocateHitLayout_nonempty hv hrep ha_pos hrt hht_lt hq hT

theorem framedTriple_btreeLocateHitLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeLocateHitLayoutProg (r, q)) 262 ∅
      fun res t => t = s ∧
        ((res = (0, ((0, 0), ⟨0, 0, 0⟩)) ∧ mf q = none) ∨
          ∃ leafIdx rk,
            res = (1, ((leafIdx, rk), sl.nodes leafIdx)) ∧
            leafIdx < sl.alloc ∧ rk < metaCount (sl.nodes leafIdx).metaWord ∧
            mf q = some (laneGet r.wValLane (sl.nodes leafIdx).valsWord rk)) := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq
  refine framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory hrw
    (hv.ownedSet_lt_frontier hfr), hmc, ?_, hst, ?_⟩
  · rw [hst]
    exact Memory.Modifies.refl ∅ s
  rcases hres with ⟨h0, hm0, _⟩ | ⟨leafIdx, rk, h1, hlt, hrc, _, _, _, _, _, hm1, _⟩
  · exact Or.inl ⟨h0, hm0⟩
  · exact Or.inr ⟨leafIdx, rk, h1, hlt, hrc, hm1⟩

private theorem locateHit_swarRank_mul_lt {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q : ℕ} {nd : BTreeNode} (hval : r.Valid B w) (hw : w = r.w)
    (hcnt_le : metaCount nd.metaWord ≤ 2 * r.tMin - 1) (hq : q < 2 ^ r.fpBits)
    (hkw : nd.keysWord < 2 ^ (metaCount nd.metaWord * (r.fpBits + 2)))
    (hlanes : ∀ j < metaCount nd.metaWord, laneGet (r.fpBits + 2) nd.keysWord j < 2 ^ r.fpBits) :
    Fits w (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord *
      (r.fpBits + 2)) := by
  subst hw
  have h2t_lt : metaCount nd.metaWord < 2 * r.tMin := by
    have := hval.htMin
    omega
  have hr_le := swarRank_le_cnt h2t_lt hval.hkeyCap hq hkw hlanes
  have hk_lt : metaCount nd.metaWord ≤ 2 * r.tMin := by omega
  have hprod : swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord *
      (r.fpBits + 2) < r.w :=
    (Nat.mul_le_mul_right (r.fpBits + 2) (hr_le.trans hk_lt)).trans_lt
      (by nlinarith [hval.h4key, hval.htMin] : 2 * r.tMin * (r.fpBits + 2) < r.w)
  exact hprod.trans Nat.lt_two_pow_self

theorem realizesBounded_btreeLocateHitLayout :
    RealizesBounded .exact btreeLocateHitLayoutProg
      (encode (α := BTreeSliceRef × ℕ))
      (encode (α := ℕ × ((ℕ × ℕ) × BTreeNode)))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeLocateHitLayoutProg
  realize [realizesBounded_readSliceHeaderLayout, realizesBounded_descendLoopLayout,
    realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_checkLeafHitGen]
  all_goals
    rcases d with ⟨r, q⟩
    dsimp only [BTreeLayoutQueryPre] at h
    obtain ⟨B, sl, mf, hval, hrep, hvalid, hq⟩ := h
    rcases hval.hwEq with rfl
    have hw := hval.w_pos
    have hst_h := clientState_readSliceHeaderLayout r s
    have hres_h := clientResult_readSliceHeaderLayout hrep
    simp only [hst_h, hres_h] at *
    try first
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact hval.two_lt_pow_w
      | exact Nat.one_lt_two_pow hw.ne'
      | exact ⟨B, hval⟩
      | exact hval.fits_hMaxBTree
      | exact (by nlinarith [hval.h4key, hval.htMin] : r.fpBits + 2 < r.w).trans
          Nat.lt_two_pow_self
  all_goals
    rcases hvalid with ⟨ha0, _⟩ | ⟨_, T, hrt, hht_lt, hT⟩
    · simp_all
    obtain ⟨hdl_st, hdl_res, _, _, hdl_pre, hleaf_lt, hcnt_le, _, _, hkw_cnt, _, hlanes⟩ :=
      btreeLocateHitLayout_nonempty_bounds hval hrep hrt hht_lt hq hT
    have hnd_st := clientState_readBTreeNodeLayout
      (r, descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree sl.root q) s
    have hnd_res := clientResult_readBTreeNodeLayout hleaf_lt hrep
    simp only [hdl_st, hdl_res, hnd_st, hnd_res] at *
    have h2t_sub : 2 * r.tMin - 1 < 2 * r.tMin := by
      have := hval.htMin
      omega
    first
    | exact hdl_pre
    | exact ⟨B, hval, hleaf_lt.trans_le hrep.1⟩
    | exact hval.two_le_tMin
    | exact hval.h4key
    | exact (hcnt_le.trans_lt h2t_sub :
        metaCount (sl.nodes (descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes hMaxBTree
          sl.root q)).metaWord < 2 * r.tMin)
    | exact hq
    | exact hkw_cnt
    | exact hlanes
    | exact (hval.twentyfour_le_w.trans' (by decide) : 1 < r.w)
    | exact (by nlinarith [hval.h4key, hval.htMin] : r.fpBits + 2 < r.w)
    | (rw [swarRankScalarProg_eq_pure,
        StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
       exact locateHit_swarRank_mul_lt hval rfl hcnt_le hq hkw_cnt hlanes)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
