/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.Realize

/-!
# Non-Full Leaf Update or Sorted Lane Insertion (`finishLeafInsertGenProg`)

Implements and certifies phase 3 of `btreeInsertGenProg`: ranking `q` in a guaranteed non-full leaf
and either updating the value lane in place on a key hit or inserting `(q, val)` into the packed
key/value words.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private def checkLeafHitBody
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let z0 ← pure 0
  let z1 ← pure 1
  if d.1.2.1 < d.1.2.2 then do
    let k_r ← laneGetGenProg ((d.1.1.1, d.1.1.2), d.1.2.1)
    if k_r = d.2 then pure z1 else pure z0
  else pure z0

private theorem realizes_checkLeafHitBody :
    Realizes .exact checkLeafHitBody
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => 1 < w ∧ d.1.1.1 < w ∧ Fits w (d.1.2.1 * d.1.1.1))
      (fun _ _ => 0) := by
  have hlg := realizes_laneGetGen
  realize
  exacts [Nat.one_lt_two_pow (by linarith [h.1]), h.2.1, h.2.2]

/-- Opaque helper checking `r < cnt ∧ laneGet wKey keysWord r = q` (`d = (((wKey, keysWord), (r,
  cnt)), q)`),
returning `1` on a hit and `0` on a miss without putting an `if` on the LHS of `>>=`. -/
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

private theorem realizes_checkLeafHitGen :
    Realizes .exact checkLeafHitGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => 1 < w ∧ d.1.1.1 < w ∧ Fits w (d.1.2.1 * d.1.1.1))
      (fun _ _ => 0) := by
  unfold checkLeafHitGenProg; exact realizes_checkLeafHitBody


/-- Precondition for `finishLeafInsertGenProg`
(`d = (((((cp, base), sIdx), leafIdx), q), val)`). -/
@[expose] def FinishLeafGenPre (w : ℕ) :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((((cp, base), sIdx), leafIdx), q), val), s =>
    ∃ c U V w₀ n_max sl isR cntL loL hiL mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      sIdx < 3 * numBucketsWhp n_max ∧
      BTreeSliceMemRep base c U V w₀ n_max sIdx sl s.mem ∧
      cntL < 2 * tMinWhp n_max - 1 ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ fpBitsWhp n_max ∧
      val < 2 ^ valLaneBitsWhp n_max ∧
      ValidSubtree isR (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        sl.alloc sl.nodes loL hiL mapFn (.leaf leafIdx cntL)

/-- Parameter-free `finishLeafInsert` (`d = (((((cp, base), sIdx), leafIdx), q), val)`). -/
def finishLeafInsertGenProg :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((((cp, base), sIdx), leafIdx), q), val) => do
    let nd ← readBTreeNodeGenProg (((cp, base), sIdx), leafIdx)
    let (mW, kv) := nd
    let (kW, vW) := kv
    let cnt ← pure (mW / 2)
    let r ← swarRankGenProg (cp, ((cnt, q), kW))
    let wKey ← pure (wpWKey cp)
    let hit ← checkLeafHitGenProg (((wKey, kW), (r, cnt)), q)
    let z1 ← pure 1
    if hit = z1 then do
      let v' ← wordUpdateAtGenProg (((wpWVal cp, r), val), vW)
      writeNodeOpProg ((((cp, base), sIdx), leafIdx), (mW, (kW, v')))
    else do
      let m' ← pure (1 + 2 * (cnt + 1))
      let k' ← wordInsertOpProg (((wKey, r), q), kW)
      let v' ← wordInsertOpProg (((wpWVal cp, r), val), vW)
      writeNodeOpProg ((((cp, base), sIdx), leafIdx), (m', (k', v')))

private theorem swarRank_le_cntL {c n_max cntL q kw : ℕ}
    (hth : whpThreshold c ≤ n_max)
    (hcntL : cntL < 2 * tMinWhp n_max - 1)
    (hq : q < 2 ^ fpBitsWhp n_max)
    (hkw : kw < 2 ^ (cntL * keyLaneBitsWhp n_max))
    (hlanes : ∀ j < cntL, laneGet (keyLaneBitsWhp n_max) kw j < 2 ^ fpBitsWhp n_max) :
    swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) cntL q kw ≤ cntL := by
  have ht8 := eight_le_tMinWhp hth
  have hkey_lt := (btree_slice_param_bounds hth).1.2.2.1
  rw [swarRank_eq_count_lt (by omega) hkey_lt hq hkw hlanes]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem finishLeafInsertGenProg_spec {isR : Bool}
    {c U V w n_max base sIdx leafIdx cntL loL hiL q val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hcntL : cntL < 2 * tMinWhp n_max - 1)
    (_hqlo : loL ≤ q) (hqhi : q ≤ hiL) (hhi : hiL < 2 ^ fpBitsWhp n_max)
    (hval : val < 2 ^ valLaneBitsWhp n_max)
    (hv_leaf : ValidSubtree isR (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes loL hiL mapFn (.leaf leafIdx cntL)) :
    let prog := finishLeafInsertGenProg
      (((((mkWhpCoreParams c U V w n_max, base), sIdx), leafIdx), q), val)
    let sl' := finishLeafInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl leafIdx q val
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 18 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ a, a < base + offBtMeta c U V w n_max ∨ base + offTrieChild0 c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  obtain ⟨ht3, hmeta_cap, hkey_lt, _⟩ := (btree_slice_param_bounds hth).1
  obtain ⟨hleaf_lt, _, hm_lt, hkw_cnt, hk_lt, _, hlanes⟩ := validSubtree_root_bounds hth hhi hv_leaf
  dsimp only [BTreeTree.rootIdx] at hleaf_lt hm_lt hkw_cnt hk_lt hlanes
  obtain ⟨hnd_st, hnd_res, hnd_mc, hnd_vp⟩ :=
    readBTreeNodeGenProg_spec hth hw hsIdx hleaf_lt hrep (s := s)
  dsimp only at hnd_st hnd_res hnd_mc hnd_vp
  have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
    rw [hv_leaf.2.1, metaCount_mkNodeMeta]
  set cnt := metaCount (sl.nodes leafIdx).metaWord
  set r := swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) cnt q (sl.nodes leafIdx).keysWord
    with ← hrank
  have hcnt_lt : cnt < 2 * tMinWhp n_max - 1 := by dsimp only [cnt]; omega
  have hr_le : r ≤ cnt :=
    swarRank_le_cntL hth hcnt_lt (hqhi.trans_lt hhi) (hcnt_eq_L ▸ hkw_cnt) (hcnt_eq_L ▸ hlanes)
  have hcount : (sl.nodes leafIdx).metaWord / 2 = cnt := rfl
  have hread := bind_of_readOnly hnd_st hnd_res hnd_vp Unit
  simp only [finishLeafInsertGenProg, (hread _).1, (hread _).2.2.1,
    (hread _).2.2.2, hnd_mc, swarRankGenProg_eq_pure hth, checkLeafHitGenProg_eq_pure,
    wordInsertOpProg, writeNodeOpProg, wordUpdateAtGenProg_eq_pure, wordInsertAtGenProg_eq_pure,
    wp_large_wKey hth, wp_large_wVal hth, pure_bind, hcount, hrank]
  have hvw0 : (sl.nodes leafIdx).valsWord < 2 ^ (cnt * valLaneBitsWhp n_max) :=
    hcnt_eq_L ▸ hv_leaf.2.2.2.2.1
  by_cases hhit : r < cnt ∧ laneGet (fpBitsWhp n_max + 2) (sl.nodes leafIdx).keysWord r = q
  · obtain ⟨hrc, hkeq⟩ := hhit
    let nd' : BTreeNode :=
      ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
        wordUpdateAt (valLaneBitsWhp n_max) r val (sl.nodes leafIdx).valsWord⟩
    have hv'_lt : nd'.valsWord < 2 ^ valsWordBitsWhp n_max := by
      unfold valsWordBitsWhp
      exact (wordUpdateAt_lt hrc hval hvw0).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    simpa [finishLeafInsert, metaCount, hcount, hrank, hrc, hkeq, keyLaneBitsWhp, nd',
      memoryCost_writeBTreeNodeGenProg] using
      writeBTreeNodeGenProg_inPlace_sliceRep (nd' := nd') henv hsIdx hrep hleaf_lt
        hm_lt hk_lt hv'_lt (s := s)
  · let nd' : BTreeNode :=
      ⟨mkNodeMeta true (cnt + 1),
        wordInsertAt (fpBitsWhp n_max + 2) r q (sl.nodes leafIdx).keysWord,
        wordInsertAt (valLaneBitsWhp n_max) r val (sl.nodes leafIdx).valsWord⟩
    have hm'_lt : nd'.metaWord < 2 ^ nodeMetaBitsWhp n_max := by
      simp only [nd', mkNodeMeta, ↓reduceIte]; omega
    have hq_kl : q < 2 ^ (fpBitsWhp n_max + 2) :=
      (hqhi.trans_lt hhi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have hk'_lt : nd'.keysWord < 2 ^ keysWordBitsWhp n_max := by
      dsimp only [nd', keysWordBitsWhp, keyLaneBitsWhp]
      exact (wordInsertAt_lt hr_le hq_kl hkw_cnt).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    have hv'_lt : nd'.valsWord < 2 ^ valsWordBitsWhp n_max := by
      dsimp only [nd', valsWordBitsWhp]
      exact (wordInsertAt_lt hr_le hval hvw0).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    simpa [finishLeafInsert, metaCount, hcount, hrank, keyLaneBitsWhp, hhit, nd', mkNodeMeta,
      memoryCost_writeBTreeNodeGenProg] using
      writeBTreeNodeGenProg_inPlace_sliceRep (nd' := nd') henv hsIdx hrep hleaf_lt
        hm'_lt hk'_lt hv'_lt (s := s)

theorem realizes_finishLeafInsertGen :
    Realizes .exact finishLeafInsertGenProg
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      FinishLeafGenPre
      (fun _ _ => 0) := by
  unfold finishLeafInsertGenProg
  realize [realizes_readBTreeNodeGen, realizes_swarRankGen, realizes_checkLeafHitGen,
    realizes_wordUpdateAtGen, realizes_wordInsertOp, realizes_writeNodeOp]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨cp, base⟩, sIdx⟩, leafIdx⟩, q⟩, val⟩
    dsimp only [FinishLeafGenPre] at h
    obtain ⟨c, U, V, w₀, n_max, sl, isR, cntL, loL, hiL, mapFn,
      henv, rfl, hsIdx, hrep, hcntL, hqlo, hqhi, hhi, hval, hv_leaf⟩ := h
    have hth := henv.2.2.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    simp only [wp_large_M hth, wp_large_nSlice hth, wp_large_wKey hth, wp_large_wVal hth] at *
    try first
      | decide
      | exact henv.fits_const (by decide)
      | exact ⟨c, U, V, w, n_max, henv, rfl⟩
      | exact hsIdx
  all_goals
    have ht8 := eight_le_tMinWhp hth
    obtain ⟨hleaf_lt, _, _, hkw_cnt, _, _, hlanes⟩ := validSubtree_root_bounds hth hhi hv_leaf
    dsimp only [BTreeTree.rootIdx] at hleaf_lt hkw_cnt hlanes
    obtain ⟨hnd_st, hnd_res, _, _⟩ := readBTreeNodeGenProg_spec hth henv.2.1 hsIdx hleaf_lt hrep
      (s := s)
    dsimp only at hnd_st hnd_res
    have hcnt_eq_L : metaCount (sl.nodes leafIdx).metaWord = cntL := by
      rw [hv_leaf.2.1, metaCount_mkNodeMeta]
    have hcnt_div : (sl.nodes leafIdx).metaWord / 2 = cntL := hcnt_eq_L
    have hr_le := swarRank_le_cntL hth hcntL (hqhi.trans_lt hhi)
      (hcnt_eq_L ▸ hkw_cnt) (hcnt_eq_L ▸ hlanes)
    have hmul_kl : 2 * tMinWhp n_max * 2 ≤ 2 * tMinWhp n_max * keyLaneBitsWhp n_max :=
      Nat.mul_le_mul_left _ (Nat.le_add_left 2 _)
    have hkw_lt : 2 * tMinWhp n_max * keyLaneBitsWhp n_max < w := henv.keysWordBits_lt_w
    have hvw_lt : 2 * tMinWhp n_max * valLaneBitsWhp n_max < w := henv.valsWordBits_lt_w
    simp only [hnd_st, hnd_res, hcnt_div, clientResult_swarRankGenProg hth] at *
    try exact hleaf_lt.trans_le hrep.1
  · refine ⟨⟨base, c, U, V, w, n_max, henv, rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp only [wp_large_capLanes hth]; omega
    · simp only [wp_large_powFp hth]; exact hqhi.trans_lt hhi
    · simp only [wp_large_wKey hth, ← hcnt_eq_L]; exact hkw_cnt
    · simp only [wp_large_wKey hth, wp_large_powFp hth, ← hcnt_eq_L]; exact hlanes
  · omega
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hkw_lt
  · exact ((Nat.mul_le_mul_right _ (hr_le.trans (by omega))).trans_lt hkw_lt).trans
      Nat.lt_two_pow_self
  · have hrc := checkLeafHit_eq_one_imp_lt _ _ hc
    refine ⟨cntL, by unfold valLaneBitsWhp; positivity, hrc,
      (Nat.mul_le_mul_right _ (by omega)).trans_lt hvw_lt, hval, hv_leaf.2.2.2.2.1⟩
  · exact (by omega : 1 + 2 * (cntL + 1) < w).trans Nat.lt_two_pow_self
  · exact (by omega : cntL + 1 < w).trans Nat.lt_two_pow_self
  · exact ⟨cntL, hr_le, (Nat.mul_le_mul_right _ (by omega)).trans_lt hkw_lt,
      (hqhi.trans_lt hhi).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_of_pos_right two_pos)),
      hcnt_eq_L ▸ hkw_cnt⟩
  · exact ⟨cntL, hr_le, (Nat.mul_le_mul_right _ (by omega)).trans_lt hvw_lt, hval,
      hv_leaf.2.2.2.2.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
