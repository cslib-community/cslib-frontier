/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.Realize

/-!
# Non-Full Leaf Update or Sorted Lane Insertion (`finishLeafInsertLayoutProg`)

Implements and certifies phase 3 of `btreeInsertLayoutProg`: ranking `q` in a guaranteed non-full
leaf and either updating the value lane in place on a key hit or inserting `(q, val)` into the
packed key/value words, framed on `r.nodeOwnedSet B`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

private def finishLeafPrefixProg :
    (BTreeSliceRef × ℕ) × ℕ → Memory.Prog (BTreeNode × ℕ × ℕ)
  | ((r, leafIdx), q) => do
    let nd ← readBTreeNodeLayoutProg (r, leafIdx)
    let cnt ← pure (nd.metaWord / 2)
    let rk ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
    let wKey ← pure (r.fpBits + 2)
    let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rk, cnt)), q)
    pure (nd, rk, hit)

private theorem finishLeafPrefix_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc) :
    let prog := finishLeafPrefixProg ((r, leafIdx), q)
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q nd.keysWord
    let hit := if rk < cnt ∧ laneGet (r.fpBits + 2) nd.keysWord rk = q then 1 else 0
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (nd, rk, hit) ∧
    memoryCost prog s = 6 := by
  have hrwN := rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hleaf_lt.trans_le hrep.1)
    hv.hnodeRange
  have hcsN := clientState_readBTreeNodeLayout (r, leafIdx) s
  have hresN := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hrw : Memory.RWConfined (r.nodeOwnedSet B) ∅ s (finishLeafPrefixProg ((r, leafIdx), q)) := by
    unfold finishLeafPrefixProg
    refine Memory.RWConfined.bind_same hrwN ?_
    rw [hcsN, hresN]
    simp only [pure_bind]
    refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
    exact Memory.RWConfined.bind_same (rwConfined_checkLeafHitGenProg _ _ _ _)
      (Memory.RWConfined.pure _)
  refine ⟨hrw, hrw.clientState_eq_of_empty, ?_, ?_⟩
  · unfold finishLeafPrefixProg
    rw [clientResult_bind, hcsN, hresN]
    simp only [pure_bind, clientResult_bind, clientResult_swarRankScalarProg,
      checkLeafHitGenProg_eq_pure, StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    rfl
  · unfold finishLeafPrefixProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeLayout,
      hcsN, hresN]
    simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
      memoryCost_swarRankScalarProg, clientResult_swarRankScalarProg,
      checkLeafHitGenProg_eq_pure, memoryCost_pure]

private theorem framedTriple_finishLeafPrefix {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc) :
    let nd := sl.nodes leafIdx
    let cnt := metaCount nd.metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q nd.keysWord
    let hit := if rk < cnt ∧ laneGet (r.fpBits + 2) nd.keysWord rk = q then 1 else 0
    Memory.FramedTriple w s (finishLeafPrefixProg ((r, leafIdx), q)) 6 (r.nodeOwnedSet B)
      fun res t => res = (nd, rk, hit) ∧ t = s := by
  obtain ⟨hrw, hst, hres, hmc⟩ := finishLeafPrefix_eval hv hrep hleaf_lt
  refine framedTriple_iff_realization.mpr ⟨Memory.rwConfined_readOnly_validHistory
    (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr),
    le_of_eq hmc, ?_, hres, hst⟩
  rw [hst]
  exact Memory.Modifies.refl _ _

/-- Precondition for `finishLeafInsertLayoutProg` (`d = (((r, leafIdx), q), val)`). -/
@[expose] def FinishLeafLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((r, leafIdx), q), val), s =>
    ∃ B sl isR cntL loL hiL mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      cntL < 2 * r.tMin - 1 ∧
      q ≤ hiL ∧ hiL < 2 ^ r.fpBits ∧
      val < 2 ^ r.wValLane ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf (.leaf leafIdx cntL)

/-- Parameter-free `finishLeafInsert` on `BTreeSliceRef` (`d = (((r, leafIdx), q), val)`). -/
@[irreducible] def finishLeafInsertLayoutProg : ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((r, leafIdx), q), val) => do
    let p ← finishLeafPrefixProg ((r, leafIdx), q)
    let (nd, rk, hit) := p
    let z1 ← pure 1
    if hit = z1 then do
      let v' ← wordUpdateAtGenProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨nd.metaWord, nd.keysWord, v'⟩)
    else do
      let m' ← pure (1 + 2 * (nd.metaWord / 2 + 1))
      let k' ← wordInsertOpProg (((r.fpBits + 2, rk), q), nd.keysWord)
      let v' ← wordInsertOpProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨m', k', v'⟩)

private theorem finishLeaf_rw {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s
      (finishLeafInsertLayoutProg (((r, leafIdx), q), val)) := by
  have hleaf_lt : leafIdx < sl.alloc := hv_leaf.1
  obtain ⟨hrw_pfx, hst_pfx, _, _⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
  unfold finishLeafInsertLayoutProg
  refine Memory.RWConfined.bind_same (hrw_pfx.mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [hst_pfx]
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => ?_)
  · refine Memory.RWConfined.bind_same (rwConfined_wordUpdateAtGenProg _ _ _ _) ?_
    rw [clientState_wordUpdateAtGenProg]
    exact rwConfined_writeNodeLayoutOpProg hv.w_pos (hleaf_lt.trans_le hrep.1) hv.hnodeRange
  · refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
    rw [clientState_wordInsertOpProg]
    refine Memory.RWConfined.bind_same rwConfined_wordInsertOpProg ?_
    rw [clientState_wordInsertOpProg]
    exact rwConfined_writeNodeLayoutOpProg hv.w_pos (hleaf_lt.trans_le hrep.1) hv.hnodeRange

private theorem finishLeaf_hit_spec {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcntL : cntL < 2 * r.tMin - 1) (hhi : hiL < 2 ^ r.fpBits)
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL))
    (hhit : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
        (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
          (sl.nodes leafIdx).keysWord) = q) :
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
      wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    let prog := writeBTreeNodeLayoutProg ((r, leafIdx), nd')
    let sl' := finishLeafInsert r.fpBits r.wValLane r.tMin sl leafIdx q val
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧ r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  have ht3 := hv.htMin
  obtain ⟨hleaf_lt, _, hm_lt, _, hk_lt, _, _⟩ :=
    validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hm_lt hk_lt
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hvw0 : (sl.nodes leafIdx).valsWord < 2 ^ (cntL * r.wValLane) := hv_leaf.2.2.2.2.1
  have hv'_lt : wordUpdateAt r.wValLane
      (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord)
      val (sl.nodes leafIdx).valsWord < 2 ^ r.wVals :=
    btreeUpdate_nd_vals_lt hv (hcnt_eq ▸ hhit.1) (by omega) hval hvw0
  have hm_lt' : (sl.nodes leafIdx).metaWord < 2 ^ r.wMeta := hm_lt
  have hk_lt' : (sl.nodes leafIdx).keysWord < 2 ^ r.wKeys := by simpa [hv.hwKeys] using hk_lt
  have hmeta_eq : mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord) =
      (sl.nodes leafIdx).metaWord := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  let nd' : BTreeNode := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
    wordUpdateAt r.wValLane (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord)
      q (sl.nodes leafIdx).keysWord) val (sl.nodes leafIdx).valsWord⟩
  simpa [finishLeafInsert, hhit.1, hhit.2, hmeta_eq] using
    writeBTreeNodeLayout_inPlace_memRep (nd := nd') hv hrep hleaf_lt hm_lt' hk_lt' hv'_lt

private theorem finishLeaf_miss_bits_lt {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hcntL : cntL < 2 * r.tMin - 1) (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits)
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let nd := sl.nodes leafIdx
    leafIdx < sl.alloc ∧
    mkNodeMeta true (metaCount nd.metaWord + 1) < 2 ^ r.wMeta ∧
    wordInsertAt (r.fpBits + 2)
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        q nd.keysWord < 2 ^ r.wKeys ∧
    wordInsertAt r.wValLane
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        val nd.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  have hm_cap := hv.hmetaCap
  obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (by omega) hm_cap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hrk : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord ≤ cntL :=
    hcnt_eq.symm ▸ swarRank_le_cnt (by omega) hv.hkeyCap (hqhi.trans_lt hhi) (hcnt_eq ▸ hkw_cnt)
      (hcnt_eq ▸ hlanes)
  have hm'_lt : mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord + 1) < 2 ^ r.wMeta := by
    simp only [mkNodeMeta, ↓reduceIte]
    omega
  have hq_kl : q < 2 ^ (r.fpBits + 2) :=
    (hqhi.trans_lt hhi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨hleaf_lt, hm'_lt, ?_, ?_⟩
  · rw [hv.hwKeys]
    exact (wordInsertAt_lt hrk hq_kl (hcnt_eq ▸ hkw_cnt)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  · rw [hv.hwVals]
    exact (wordInsertAt_lt hrk hval hv_leaf.2.2.2.2.1).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

private theorem finishLeaf_miss_spec {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcntL : cntL < 2 * r.tMin - 1) (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits)
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL))
    (hhit : ¬ (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
        (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
          (sl.nodes leafIdx).keysWord) = q)) :
    let cnt := metaCount (sl.nodes leafIdx).metaWord
    let rk := swarRank r.fpBits (2 * r.tMin) cnt q (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨mkNodeMeta true (cnt + 1),
      wordInsertAt (r.fpBits + 2) rk q (sl.nodes leafIdx).keysWord,
      wordInsertAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    let prog := writeBTreeNodeLayoutProg ((r, leafIdx), nd')
    let sl' := finishLeafInsert r.fpBits r.wValLane r.tMin sl leafIdx q val
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧ r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hleaf_lt, hm'_lt, hk'_lt, hv'_lt⟩ :=
    finishLeaf_miss_bits_lt hv hcntL hqhi hhi hval hv_leaf
  simpa [finishLeafInsert, hhit] using
    writeBTreeNodeLayout_inPlace_memRep hv hrep hleaf_lt hm'_lt hk'_lt hv'_lt

private theorem finishLeafInsertLayoutProg_hit_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hhit : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
        (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
          (sl.nodes leafIdx).keysWord) = q) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
      wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    (Memory.spec 0).clientState s prog =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost prog s = 18 := by
  obtain ⟨_, hst_pfx, hres_pfx, hmc_pfx⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_⟩
  · rw [clientState_bind, hst_pfx, hres_pfx]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    rw [clientState_bind, clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg,
      writeNodeLayoutOpProg_eq]
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hmc_pfx, hst_pfx, hres_pfx]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_wordUpdateAtGenProg,
      clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg, writeNodeLayoutOpProg_eq,
      memoryCost_writeBTreeNodeLayout]

private theorem finishLeafInsertLayoutProg_miss_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
    (hhit : ¬ (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
        (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
          (sl.nodes leafIdx).keysWord) = q)) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
      (sl.nodes leafIdx).keysWord
    let nd' : BTreeNode := ⟨mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord + 1),
      wordInsertAt (r.fpBits + 2) rk q (sl.nodes leafIdx).keysWord,
      wordInsertAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩
    (Memory.spec 0).clientState s prog =
      (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) ∧
    memoryCost prog s = 18 := by
  obtain ⟨_, hst_pfx, hres_pfx, hmc_pfx⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_⟩
  · rw [clientState_bind, hst_pfx, hres_pfx, ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte]
    rw [wordInsertOpProg, wordInsertAtGenProg_eq_pure, clientState_bind,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0),
      wordInsertOpProg, wordInsertAtGenProg_eq_pure, clientState_bind,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0), writeNodeLayoutOpProg_eq]
    rfl
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hmc_pfx, hst_pfx, hres_pfx,
      ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte, wordInsertOpProg, wordInsertAtGenProg_eq_pure, pure_bind,
      writeNodeLayoutOpProg_eq, memoryCost_writeBTreeNodeLayout]

theorem finishLeafInsertLayoutProg_spec {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcntL : cntL < 2 * r.tMin - 1) (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits)
    (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    let sl' := finishLeafInsert r.fpBits r.wValLane r.tMin sl leafIdx q val
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 18 ∧
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  have hleaf_lt : leafIdx < sl.alloc := hv_leaf.1
  have hrw := finishLeaf_rw (q := q) (val := val) hv hrep hv_leaf
  by_cases hhit :
      swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
          (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
          (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
            (sl.nodes leafIdx).keysWord) = q
  · obtain ⟨hfr, hrep', hnf, hout⟩ := finishLeaf_hit_spec hv hrep hcntL hhi hval hv_leaf hhit
    obtain ⟨h_cs, h_mc⟩ := finishLeafInsertLayoutProg_hit_eval hv hrep hleaf_lt hhit
    dsimp only
    rw [h_cs]
    exact ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩
  · obtain ⟨hfr, hrep', hnf, hout⟩ := finishLeaf_miss_spec hv hrep hcntL hqhi hhi hval hv_leaf hhit
    obtain ⟨h_cs, h_mc⟩ := finishLeafInsertLayoutProg_miss_eval hv hrep hleaf_lt hhit
    dsimp only
    rw [h_cs]
    exact ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩

private theorem finishLeafInsert_miss_ft {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hcntL : cntL < 2 * r.tMin - 1)
    (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let nd := sl.nodes leafIdx
    let rk := swarRank r.fpBits (2 * r.tMin) (nd.metaWord / 2) q nd.keysWord
    Memory.FramedTriple w s (do
      let m' ← pure (1 + 2 * (nd.metaWord / 2 + 1))
      let k' ← wordInsertOpProg (((r.fpBits + 2, rk), q), nd.keysWord)
      let v' ← wordInsertOpProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨m', k', v'⟩)) 12 (r.nodeOwnedSet B)
      fun _ t => Memory.WellFormed w t := by
  obtain ⟨hleaf_lt, hm'_lt, hk'_lt, hv'_lt⟩ :=
    finishLeaf_miss_bits_lt hv hcntL hqhi hhi hval hv_leaf
  dsimp only
  rw [pure_bind, wordInsertOpProg, wordInsertAtGenProg_eq_pure, pure_bind, wordInsertOpProg,
    wordInsertAtGenProg_eq_pure, pure_bind, writeNodeLayoutOpProg_eq]
  have ftW := framedTriple_writeBTreeNodeLayout hv hwf hfr (hleaf_lt.trans_le hrep.1)
    (nd := ⟨mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord + 1),
      wordInsertAt (r.fpBits + 2) _ q (sl.nodes leafIdx).keysWord,
      wordInsertAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
    hm'_lt hk'_lt hv'_lt
  simpa [mkNodeMeta, metaCount] using ftW.mono le_rfl fun _ _ h => h.2.2

theorem finishLeafInsertLayout_validHistory {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hcntL : cntL < 2 * r.tMin - 1)
    (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let prog := finishLeafInsertLayoutProg (((r, leafIdx), q), val)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  have ht3 := hv.htMin
  obtain ⟨hleaf_lt, _, hm_lt, hkw_cnt, hk_lt, _, _⟩ :=
    validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hm_lt hkw_cnt hk_lt
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have ftAll : Memory.FramedTriple w s (finishLeafInsertLayoutProg (((r, leafIdx), q), val))
      18 (r.nodeOwnedSet B) fun _ t => Memory.WellFormed w t := by
    unfold finishLeafInsertLayoutProg
    dsimp only
    rw [show (18 : ℕ) = 6 + 12 from rfl]
    refine Memory.FramedTriple.call_eq (framedTriple_finishLeafPrefix hv hfr hrep hleaf_lt)
      le_rfl ?_
    dsimp only
    rw [pure_bind]
    by_cases hhit :
        swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
            (sl.nodes leafIdx).keysWord < metaCount (sl.nodes leafIdx).metaWord ∧
        laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
            (swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
              (sl.nodes leafIdx).keysWord) = q
    · simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
      set rk := swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes leafIdx).metaWord) q
        (sl.nodes leafIdx).keysWord
      have hrc : rk < cntL := hcnt_eq ▸ hhit.1
      have hv'_lt : wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord < 2 ^ r.wVals :=
        btreeUpdate_nd_vals_lt hv hrc (by omega) hval hv_leaf.2.2.2.2.1
      rw [wordUpdateAtGenProg_eq_pure, pure_bind, writeNodeLayoutOpProg_eq]
      exact (framedTriple_writeBTreeNodeLayout hv hwf hfr (hleaf_lt.trans_le hrep.1)
        (nd := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
          wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩)
        hm_lt (by simpa [hv.hwKeys] using hk_lt) hv'_lt).mono le_rfl fun _ _ h => h.2.2
    · simp only [hhit, ↓reduceIte, zero_ne_one]
      exact finishLeafInsert_miss_ft hv hwf hfr hrep hcntL hqhi hhi hval hv_leaf
  obtain ⟨hvh, _, _, hwf'⟩ := framedTriple_iff_realization.mp ftAll
  exact ⟨hvh, hwf'⟩

private theorem finishLeaf_realize_pre {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    (hv : r.Valid B w) (hns : 1 ≤ B.nSlice) (hcntL : cntL < 2 * r.tMin - 1)
    (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let nd := sl.nodes leafIdx
    let rk := swarRank r.fpBits (2 * r.tMin) cntL q nd.keysWord
    rk * (r.fpBits + 2) < 2 ^ r.w ∧
    (rk < cntL → ∃ cnt, 0 < r.wValLane ∧ rk < cnt ∧ cnt * r.wValLane < r.w ∧
      val < 2 ^ r.wValLane ∧ nd.valsWord < 2 ^ (cnt * r.wValLane)) ∧
    (∃ cnt, rk ≤ cnt ∧ (cnt + 1) * (r.fpBits + 2) < r.w ∧ q < 2 ^ (r.fpBits + 2) ∧
      nd.keysWord < 2 ^ (cnt * (r.fpBits + 2))) ∧
    (∃ cnt, rk ≤ cnt ∧ (cnt + 1) * r.wValLane < r.w ∧ val < 2 ^ r.wValLane ∧
      nd.valsWord < 2 ^ (cnt * r.wValLane)) := by
  rcases hv.hwEq with rfl
  have ht := hv.htMin
  obtain ⟨_, _, _, hkw_cnt, _, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hkw_cnt hlanes
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hr_le := swarRank_le_cnt (by omega) hv.hkeyCap (hqhi.trans_lt hhi) (hcnt_eq ▸ hkw_cnt)
    (hcnt_eq ▸ hlanes)
  have hkw_lt : 2 * r.tMin * (r.fpBits + 2) < r.w := hv.hwKeys ▸ hv.wKeys_lt
  have hcnt_le : cntL ≤ 2 * r.tMin := by omega
  have hcnt1_le : cntL + 1 ≤ 2 * r.tMin := by omega
  refine ⟨((Nat.mul_le_mul_right _ (hr_le.trans hcnt_le)).trans_lt hkw_lt).trans
      Nat.lt_two_pow_self,
    fun hrc => ⟨cntL, hv.wValLane_pos_of_nSlice_pos hns, hrc,
      (Nat.mul_le_mul_right _ hcnt_le).trans_lt hv.h2val, hval, hv_leaf.2.2.2.2.1⟩,
    ⟨cntL, hr_le, (Nat.mul_le_mul_right _ hcnt1_le).trans_lt hkw_lt,
      (hqhi.trans_lt hhi).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_of_pos_right two_pos)),
      hcnt_eq ▸ hkw_cnt⟩,
    ⟨cntL, hr_le, (Nat.mul_le_mul_right _ hcnt1_le).trans_lt hv.h2val, hval,
      hv_leaf.2.2.2.2.1⟩⟩

private theorem realizesBounded_finishLeafPrefix :
    RealizesBounded .exact finishLeafPrefixProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := BTreeNode × ℕ × ℕ))
      (fun w ((r, leafIdx), q) s =>
        ∃ B sl isR cntL loL hiL mf,
          r.Valid B w ∧ r.MemRep B.nSlice sl s.mem ∧
          cntL < 2 * r.tMin - 1 ∧ q ≤ hiL ∧ hiL < 2 ^ r.fpBits ∧
          ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
            (.leaf leafIdx cntL))
      (fun _ _ => 0) := by
  unfold finishLeafPrefixProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_checkLeafHitGen]
  all_goals
    rcases d with ⟨⟨r, leafIdx⟩, q⟩
    obtain ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hqhi, hhi, hv_leaf⟩ := h
    rcases hv.hwEq with rfl
    have ht := hv.htMin
    obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hv_leaf
    dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
    have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    have hdiv_L : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq_L
    have hkw_lt : 2 * r.tMin * (r.fpBits + 2) < r.w := hv.hwKeys ▸ hv.wKeys_lt
    simp only [clientState_readBTreeNodeLayout (r, leafIdx) s,
      clientResult_readBTreeNodeLayout hleaf_lt hrep, hdiv_L] at *
    first
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩
    | exact (by decide : (2 : ℕ) ≠ 0)
    | exact (hv.twentyfour_le_w.trans' (by decide) : 1 < r.w)
    | exact hv.two_lt_pow_w
    | exact (by omega : 2 ≤ r.tMin)
    | exact hv.h4key
    | exact (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hkw_lt
    | exact ((Nat.le_mul_of_pos_left _ (by omega)).trans_lt hkw_lt).trans Nat.lt_two_pow_self
    | exact (by omega : cntL < 2 * r.tMin)
    | exact hqhi.trans_lt hhi
    | exact hcnt_eq_L ▸ hkw_cnt
    | exact hcnt_eq_L ▸ hlanes
    | (have hr_le := swarRank_le_cnt (by omega) hv.hkeyCap (hqhi.trans_lt hhi)
          (hcnt_eq_L ▸ hkw_cnt) (hcnt_eq_L ▸ hlanes)
       have hprod : Fits r.w (swarRank r.fpBits (2 * r.tMin) cntL q
           (sl.nodes leafIdx).keysWord * (r.fpBits + 2)) :=
         ((Nat.mul_le_mul_right _ (hr_le.trans (by omega : cntL ≤ 2 * r.tMin))).trans_lt
           hkw_lt).trans Nat.lt_two_pow_self
       rw [swarRankScalarProg_eq_pure,
         StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
       exact hprod)

theorem realizesBounded_finishLeafInsertLayout :
    RealizesBounded .exact finishLeafInsertLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × ℕ) × ℕ)) (encode (α := Unit))
      FinishLeafLayoutPre (fun _ _ => 0) := by
  unfold finishLeafInsertLayoutProg
  realize [realizesBounded_finishLeafPrefix, realizesBounded_wordUpdateAtGen,
    realizesBounded_wordInsertOp, realizesBounded_writeNodeLayoutOp]
  all_goals
    rcases d with ⟨⟨⟨r, leafIdx⟩, q⟩, val⟩
    obtain ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hqhi, hhi, hval, hv_leaf⟩ := h
    rcases hv.hwEq with rfl
    have ht := hv.htMin
    have hleaf_lt : leafIdx < sl.alloc := hv_leaf.1
    have hkw_lt : 2 * r.tMin * (r.fpBits + 2) < r.w := hv.hwKeys ▸ hv.wKeys_lt
    try first
      | exact ⟨B, sl, isR, cntL, loL, hiL, mf, hv, hrep, hcntL, hqhi, hhi, hv_leaf⟩
      | exact hv.one_lt_pow_w
      | exact hv.two_lt_pow_w
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * r.tMin)).trans_lt hkw_lt).trans
          Nat.lt_two_pow_self
  all_goals
    obtain ⟨_, hst_pfx, hres_pfx, _⟩ := finishLeafPrefix_eval (q := q) hv hrep hleaf_lt
    dsimp only at *
    try rw [hres_pfx]
    try dsimp only
    have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    have hdiv_L : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq_L
    try rw [hdiv_L]
    try rw [hcnt_eq_L]
    have hns : 1 ≤ B.nSlice := Nat.le_of_lt_succ (by
      have := hrep.1
      omega)
    obtain ⟨_, g2, g3, g4⟩ := finishLeaf_realize_pre hv hns hcntL hqhi hhi hval hv_leaf
    first
    | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩
    | exact (Nat.lt_trans (by omega : cntL + 1 < 4 * r.tMin) hv.four_tMin_lt).trans
        Nat.lt_two_pow_self
    | exact ((Nat.lt_trans (by omega : 1 + 2 * (cntL + 1) < 4 * r.tMin) hv.four_tMin_lt).trans
        Nat.lt_two_pow_self)
    | exact g3
    | exact g4
    | (erw [hres_pfx] at hc
       dsimp only at hc
       rw [hcnt_eq_L] at hc
       apply g2
       split at hc
       · exact ‹_ ∧ _›.1
       · contradiction)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
