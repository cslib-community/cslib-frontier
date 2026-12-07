/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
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

private def checkLeafHitBody : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((wKey, kw), (rk, cnt)), q) => do
    let z0 ← pure 0
    let z1 ← pure 1
    if rk < cnt then do
      let k_r ← laneGetGenProg ((wKey, kw), rk)
      if k_r = q then pure z1 else pure z0
    else pure z0

private theorem realizesBounded_checkLeafHitBody :
    RealizesBounded .exact checkLeafHitBody
      (encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ))
      (fun w (((wKey, _), (rk, _)), _) _ => 1 < w ∧ wKey < w ∧ Fits w (rk * wKey))
      (fun _ _ => 0) := by
  have hlg := realizesBounded_laneGetGen
  realize
  all_goals
    rcases d with ⟨⟨⟨wKey, kw⟩, rk, cnt⟩, q⟩
    first
    | exact Nat.one_lt_two_pow (by omega)
    | exact h.2.1
    | exact h.2.2

/-- Opaque helper checking `r < cnt ∧ laneGet wKey keysWord r = q`, returning `1` on hit and
`0` on miss without putting an `if` on the LHS of `>>=`. -/
@[irreducible] private def checkLeafHitGenProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  checkLeafHitBody d

private theorem checkLeafHitGenProg_eq_pure (W kw r cnt q : ℕ) :
    checkLeafHitGenProg (((W, kw), (r, cnt)), q) =
      pure (if r < cnt ∧ laneGet W kw r = q then 1 else 0) := by
  by_cases hrc : r < cnt <;> by_cases hk : laneGet W kw r = q <;>
    simp [checkLeafHitGenProg, checkLeafHitBody, hrc, hk, laneGetGenProg_eq_pure]

private theorem checkLeafHit_eq_one_imp_lt
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State)
    (h : (Memory.spec 0).clientResult s (checkLeafHitGenProg d) = 1) :
    d.1.2.1 < d.1.2.2 := by
  rcases d with ⟨⟨⟨W, kw⟩, r, cnt⟩, q⟩
  rw [checkLeafHitGenProg_eq_pure, StateTransitionSpec.clientResult_pure] at h
  split at h
  · exact ‹_ ∧ _›.1
  · contradiction

private theorem rwConfined_checkLeafHitGenProg (R W : Set ℕ) (s : Memory.State)
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    Memory.RWConfined R W s (checkLeafHitGenProg d) := by
  rcases d with ⟨⟨⟨W', kw⟩, r, cnt⟩, q⟩
  rw [checkLeafHitGenProg_eq_pure]
  exact Memory.RWConfined.pure _

private theorem realizesBounded_checkLeafHitGen :
    RealizesBounded .exact checkLeafHitGenProg
      (encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ))
      (fun w (((wKey, _), (rk, _)), _) _ => 1 < w ∧ wKey < w ∧ Fits w (rk * wKey))
      (fun _ _ => 0) := by
  unfold checkLeafHitGenProg
  exact realizesBounded_checkLeafHitBody

/-- Precondition for `finishLeafInsertLayoutProg` (`d = (((r, leafIdx), q), val)`). -/
@[expose] def FinishLeafLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((r, leafIdx), q), val), s =>
    ∃ B sl isR cntL loL hiL mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      cntL < 2 * r.tMin - 1 ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ r.fpBits ∧
      val < 2 ^ r.wValLane ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf (.leaf leafIdx cntL)

/-- Parameter-free `finishLeafInsert` on `BTreeSliceRef` (`d = (((r, leafIdx), q), val)`). -/
def finishLeafInsertLayoutProg : ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((r, leafIdx), q), val) => do
    let nd ← readBTreeNodeLayoutProg (r, leafIdx)
    let cnt ← pure (nd.metaWord / 2)
    let rk ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
    let wKey ← pure (r.fpBits + 2)
    let hit ← checkLeafHitGenProg (((wKey, nd.keysWord), (rk, cnt)), q)
    let z1 ← pure 1
    if hit = z1 then do
      let v' ← wordUpdateAtGenProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨nd.metaWord, nd.keysWord, v'⟩)
    else do
      let m' ← pure (1 + 2 * (cnt + 1))
      let k' ← wordInsertOpProg (((wKey, rk), q), nd.keysWord)
      let v' ← wordInsertOpProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx), ⟨m', k', v'⟩)

private theorem swarRank_le_cntL {r : BTreeSliceRef} {B : BTreePoolBounds} {w cntL q kw : ℕ}
    (hv : r.Valid B w) (hcntL : cntL < 2 * r.tMin - 1) (hq : q < 2 ^ r.fpBits)
    (hkw : kw < 2 ^ (cntL * (r.fpBits + 2)))
    (hlanes : ∀ j < cntL, laneGet (r.fpBits + 2) kw j < 2 ^ r.fpBits) :
    swarRank r.fpBits (2 * r.tMin) cntL q kw ≤ cntL := by
  have ht3 := hv.htMin
  rw [swarRank_eq_count_lt (by omega) hv.hkeyCap hq hkw hlanes]
  exact (card_filter_le _ _).trans_eq (card_range _)

private theorem finishLeaf_rw {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s
      (finishLeafInsertLayoutProg (((r, leafIdx), q), val)) := by
  have hleaf_lt : leafIdx < sl.alloc := hv_leaf.1
  have hrwN := (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hleaf_lt.trans_le hrep.1)
    hv.hnodeRange).mono Set.Subset.rfl (Set.empty_subset (r.nodeOwnedSet B))
  unfold finishLeafInsertLayoutProg
  refine Memory.RWConfined.bind_same hrwN ?_
  rw [clientState_readBTreeNodeLayout, clientResult_readBTreeNodeLayout hleaf_lt hrep]
  simp only [pure_bind]
  refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
  rw [clientState_swarRankScalarProg, clientResult_swarRankScalarProg]
  refine Memory.RWConfined.bind_same (rwConfined_checkLeafHitGenProg _ _ _ _) ?_
  rw [checkLeafHitGenProg_eq_pure, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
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
      val (sl.nodes leafIdx).valsWord < 2 ^ r.wVals := by
    rw [hv.hwVals]
    exact (wordUpdateAt_lt (hcnt_eq ▸ hhit.1) hval hvw0).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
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

private theorem finishLeaf_miss_bits_lt {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w cntL q val : ℕ} {nd : BTreeNode} (hv : r.Valid B w)
    (hcntL : cntL < 2 * r.tMin - 1) (hmeta : metaCount nd.metaWord = cntL)
    (hq : q < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane)
    (hkw : nd.keysWord < 2 ^ (cntL * (r.fpBits + 2)))
    (hvw : nd.valsWord < 2 ^ (cntL * r.wValLane))
    (hrk : swarRank r.fpBits (2 * r.tMin) cntL q nd.keysWord ≤ cntL) :
    mkNodeMeta true (metaCount nd.metaWord + 1) < 2 ^ r.wMeta ∧
    wordInsertAt (r.fpBits + 2)
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        q nd.keysWord < 2 ^ r.wKeys ∧
    wordInsertAt r.wValLane
        (swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord)
        val nd.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  have hm_cap := hv.hmetaCap
  have hrk' : swarRank r.fpBits (2 * r.tMin) (metaCount nd.metaWord) q nd.keysWord ≤ cntL :=
    hmeta.symm ▸ hrk
  have hm'_lt : mkNodeMeta true (metaCount nd.metaWord + 1) < 2 ^ r.wMeta := by
    simp only [mkNodeMeta, ↓reduceIte]
    omega
  have hq_kl : q < 2 ^ (r.fpBits + 2) :=
    hq.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨hm'_lt, ?_, ?_⟩
  · rw [hv.hwKeys]
    exact (wordInsertAt_lt hrk' hq_kl hkw).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  · rw [hv.hwVals]
    exact (wordInsertAt_lt hrk' hval hvw).trans_le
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
  have ht3 := hv.htMin
  have hm_cap := hv.hmetaCap
  obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (by omega) hm_cap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hr_le := swarRank_le_cntL hv hcntL (hqhi.trans_lt hhi) (hcnt_eq ▸ hkw_cnt)
    (hcnt_eq ▸ hlanes)
  obtain ⟨hm'_lt, hk'_lt, hv'_lt⟩ := finishLeaf_miss_bits_lt hv hcntL hcnt_eq
    (hqhi.trans_lt hhi) hval (hcnt_eq ▸ hkw_cnt) hv_leaf.2.2.2.2.1 (hcnt_eq ▸ hr_le)
  simpa [finishLeafInsert, hhit] using
    writeBTreeNodeLayout_inPlace_memRep hv hrep hleaf_lt hm'_lt hk'_lt hv'_lt

private theorem finishLeafInsertLayoutProg_hit_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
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
  have hcsN := clientState_readBTreeNodeLayout (r, leafIdx) s
  have hresN := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hcount : (sl.nodes leafIdx).metaWord / 2 = metaCount (sl.nodes leafIdx).metaWord := rfl
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_⟩
  · rw [clientState_bind, hcsN, hresN, hcount, clientState_bind, clientState_swarRankScalarProg,
      clientResult_swarRankScalarProg, clientState_bind, checkLeafHitGenProg_eq_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    rw [clientState_bind, clientState_wordUpdateAtGenProg, clientResult_wordUpdateAtGenProg,
      writeNodeLayoutOpProg_eq]
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [memoryCost_readBTreeNodeLayout, hcsN, hresN, hcount, memoryCost_swarRankScalarProg,
      clientState_swarRankScalarProg, clientResult_swarRankScalarProg,
      checkLeafHitGenProg_eq_pure, memoryCost_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    simp only [hhit.1, hhit.2, and_self, ↓reduceIte, memoryCost_bind]
    rw [memoryCost_wordUpdateAtGenProg, clientState_wordUpdateAtGenProg,
      clientResult_wordUpdateAtGenProg, writeNodeLayoutOpProg_eq,
      memoryCost_writeBTreeNodeLayout]

private theorem finishLeafInsertLayoutProg_miss_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {leafIdx q val : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hrep : r.MemRep B.nSlice sl s.mem) (hleaf_lt : leafIdx < sl.alloc)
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
  have hcsN := clientState_readBTreeNodeLayout (r, leafIdx) s
  have hresN := clientResult_readBTreeNodeLayout hleaf_lt hrep
  have hcount : (sl.nodes leafIdx).metaWord / 2 = metaCount (sl.nodes leafIdx).metaWord := rfl
  unfold finishLeafInsertLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_⟩
  · rw [clientState_bind, hcsN, hresN, hcount, clientState_bind, clientState_swarRankScalarProg,
      clientResult_swarRankScalarProg, clientState_bind, checkLeafHitGenProg_eq_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0), ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte]
    rw [wordInsertOpProg, wordInsertAtGenProg_eq_pure, clientState_bind,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0),
      wordInsertOpProg, wordInsertAtGenProg_eq_pure, clientState_bind,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0), writeNodeLayoutOpProg_eq]
    rfl
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [memoryCost_readBTreeNodeLayout, hcsN, hresN, hcount, memoryCost_swarRankScalarProg,
      clientState_swarRankScalarProg, clientResult_swarRankScalarProg,
      checkLeafHitGenProg_eq_pure, memoryCost_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0), ite_eq_right hhit]
    simp only [zero_ne_one, ↓reduceIte, wordInsertOpProg, wordInsertAtGenProg_eq_pure,
      memoryCost_bind, memoryCost_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0),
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
    obtain ⟨h_cs, h_mc⟩ := finishLeafInsertLayoutProg_hit_eval hrep hleaf_lt hhit
    dsimp only
    rw [h_cs]
    exact ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩
  · obtain ⟨hfr, hrep', hnf, hout⟩ := finishLeaf_miss_spec hv hrep hcntL hqhi hhi hval hv_leaf hhit
    obtain ⟨h_cs, h_mc⟩ := finishLeafInsertLayoutProg_miss_eval hrep hleaf_lt hhit
    dsimp only
    rw [h_cs]
    exact ⟨hfr, h_mc, hrw, hrep', hnf, hout⟩

private theorem finishLeafInsert_miss_validHistory {isR : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (hcntL : cntL < 2 * r.tMin - 1)
    (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ r.fpBits) (hval : val < 2 ^ r.wValLane)
    (hv_leaf : ValidSubtree isR r.fpBits r.wValLane r.tMin sl.alloc sl.nodes loL hiL mf
      (.leaf leafIdx cntL)) :
    let nd := sl.nodes leafIdx
    let rk := swarRank r.fpBits (2 * r.tMin) (nd.metaWord / 2) q nd.keysWord
    let prog := do
      let keys' ← wordInsertOpProg (((r.fpBits + 2, rk), q), nd.keysWord)
      let vals' ← wordInsertOpProg (((r.wValLane, rk), val), nd.valsWord)
      writeNodeLayoutOpProg ((r, leafIdx),
        ⟨1 + 2 * (nd.metaWord / 2 + 1), keys', vals'⟩)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  have ht3 := hv.htMin
  obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ :=
    validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  have hr_le := swarRank_le_cntL hv hcntL (hqhi.trans_lt hhi) (hcnt_eq ▸ hkw_cnt)
    (hcnt_eq ▸ hlanes)
  obtain ⟨hm'_lt, hk'_lt, hv'_lt⟩ := finishLeaf_miss_bits_lt hv hcntL hcnt_eq (hqhi.trans_lt hhi)
    hval (hcnt_eq ▸ hkw_cnt) hv_leaf.2.2.2.2.1 (hcnt_eq ▸ hr_le)
  dsimp only
  rw [wordInsertOpProg, wordInsertAtGenProg_eq_pure, pure_bind, wordInsertOpProg,
    wordInsertAtGenProg_eq_pure, pure_bind, writeNodeLayoutOpProg_eq]
  have ftW := framedTriple_writeBTreeNodeLayout hv hwf hfr (hleaf_lt.trans_le hrep.1)
    (nd := ⟨mkNodeMeta true (metaCount (sl.nodes leafIdx).metaWord + 1),
      wordInsertAt (r.fpBits + 2) _ q (sl.nodes leafIdx).keysWord,
      wordInsertAt r.wValLane _ val (sl.nodes leafIdx).valsWord⟩)
    hm'_lt hk'_lt hv'_lt
  obtain ⟨hvhW, _, _, _, _, hwf'⟩ := framedTriple_iff_realization.mp ftW
  simpa [mkNodeMeta, metaCount] using And.intro hvhW hwf'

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
  have ftN := framedTriple_readBTreeNodeLayout hv hfr hleaf_lt hrep
  obtain ⟨hvhN, _, _, hresN, hcsN⟩ := framedTriple_iff_realization.mp ftN
  unfold finishLeafInsertLayoutProg
  dsimp only
  rw [validHistory_bind', hcsN, hresN, clientState_bind, hcsN, hresN]
  simp only [pure_bind, swarRankScalarProg_eq_pure, checkLeafHitGenProg_eq_pure]
  by_cases hhit :
      swarRank r.fpBits (2 * r.tMin) ((sl.nodes leafIdx).metaWord / 2) q
          (sl.nodes leafIdx).keysWord < (sl.nodes leafIdx).metaWord / 2 ∧
      laneGet (r.fpBits + 2) (sl.nodes leafIdx).keysWord
          (swarRank r.fpBits (2 * r.tMin) ((sl.nodes leafIdx).metaWord / 2) q
            (sl.nodes leafIdx).keysWord) = q
  · simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
    set rk := swarRank r.fpBits (2 * r.tMin) ((sl.nodes leafIdx).metaWord / 2) q
      (sl.nodes leafIdx).keysWord
    have hdiv : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq
    have hrc : rk < cntL := by simpa [rk, hdiv] using hhit.1
    have hv'_lt : wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord < 2 ^ r.wVals := by
      rw [hv.hwVals]
      exact (wordUpdateAt_lt hrc hval hv_leaf.2.2.2.2.1).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    rw [wordUpdateAtGenProg_eq_pure, pure_bind, writeNodeLayoutOpProg_eq]
    have ftW := framedTriple_writeBTreeNodeLayout hv hwf hfr (hleaf_lt.trans_le hrep.1)
      (nd := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
        wordUpdateAt r.wValLane rk val (sl.nodes leafIdx).valsWord⟩)
      hm_lt (by simpa [hv.hwKeys] using hk_lt) hv'_lt
    obtain ⟨hvhW, _, _, _, _, hwf'⟩ := framedTriple_iff_realization.mp ftW
    exact ⟨⟨hvhN, hvhW⟩, hwf'⟩
  · simp only [hhit, ↓reduceIte, zero_ne_one]
    obtain ⟨hvhW, hwf'⟩ := finishLeafInsert_miss_validHistory hv hwf hfr hrep hcntL hqhi hhi hval
      hv_leaf
    exact ⟨⟨hvhN, hvhW⟩, hwf'⟩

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
  have hr_le := swarRank_le_cntL hv hcntL (hqhi.trans_lt hhi) (hcnt_eq ▸ hkw_cnt)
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

theorem realizesBounded_finishLeafInsertLayout :
    RealizesBounded .exact finishLeafInsertLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × ℕ) × ℕ)) (encode (α := Unit))
      FinishLeafLayoutPre (fun _ _ => 0) := by
  unfold finishLeafInsertLayoutProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_checkLeafHitGen, realizesBounded_wordUpdateAtGen,
    realizesBounded_wordInsertOp, realizesBounded_writeNodeLayoutOp]
  all_goals
    rcases d with ⟨⟨⟨r, leafIdx⟩, q⟩, val⟩
    obtain ⟨B, sl, isR, cntL, loL, hiL, mf,
      hv, hrep, hcntL, hqlo, hqhi, hhi, hval, hv_leaf⟩ := h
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
    try first
      | exact ⟨B, hv, hleaf_lt.trans_le hrep.1⟩
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact (hv.twentyfour_le_w.trans' (by decide) : 1 < r.w)
      | exact hv.one_lt_pow_w
      | exact hv.two_lt_pow_w
      | exact (by omega : 2 ≤ r.tMin)
      | exact hv.h4key
      | exact (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hkw_lt
      | exact ((Nat.le_mul_of_pos_left _ (by omega)).trans_lt hkw_lt).trans Nat.lt_two_pow_self
      | exact (by omega : cntL < 2 * r.tMin)
      | exact hqhi.trans_lt hhi
      | exact hcnt_eq_L ▸ hkw_cnt
      | exact hcnt_eq_L ▸ hlanes
      | exact (Nat.lt_trans (by omega : cntL + 1 < 4 * r.tMin) hv.four_tMin_lt).trans
          Nat.lt_two_pow_self
      | exact ((Nat.lt_trans (by omega : 1 + 2 * (cntL + 1) < 4 * r.tMin) hv.four_tMin_lt).trans
          Nat.lt_two_pow_self)
  all_goals
    have hns : 1 ≤ B.nSlice := Nat.le_of_lt_succ (by
      have := hrep.1
      omega)
    obtain ⟨g1, g2, g3, g4⟩ := finishLeaf_realize_pre hv hns hcntL hqhi hhi hval hv_leaf
    simp only [swarRankScalarProg_eq_pure,
      StateTransitionSpec.clientState_pure (D := Memory.spec 0),
      StateTransitionSpec.clientResult_pure (D := Memory.spec 0)] at *
    first | exact g1 | exact g2 (checkLeafHit_eq_one_imp_lt _ _ hc) | exact g3 | exact g4

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
