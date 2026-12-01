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
# Top-Down Proactive-Splitting Descent (`descendSplitLoopGenProg`)

Implements and certifies phase 2 of `btreeInsertGenProg`: descending from a non-full internal node
to a guaranteed non-full leaf via `Realizes.iterate₀`, proactively splitting any full child along
the search path.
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

private def SplitFullChildPre (w : ℕ)
    (x : ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))))) (_s : Memory.State) : Prop :=
  ∃ c U V w₀ n_max,
    WhpLargeEnv c U V w₀ n_max w x.1.1.1.1.2 ∧
    x.1.1.1.1.1 = mkWhpCoreParams c U V w₀ n_max ∧
    x.1.1.1.2 < 3 * numBucketsWhp n_max ∧
    x.1.2.1 + 1 ≤ nSliceWhp n_max ∧
    x.1.2.2 < x.1.2.1 ∧
    x.2.2.1 < x.1.2.1 ∧
    x.2.1.1.1 < 2 * tMinWhp n_max - 1 ∧
    x.2.1.1.2 ≤ x.2.1.1.1 ∧
    x.2.1.2.1 < 2 ^ (x.2.1.1.1 * keyLaneBitsWhp n_max) ∧
    x.2.1.2.2 < 2 ^ ((x.2.1.1.1 + 1) * valLaneBitsWhp n_max)

private def splitFullChildBody
    (x : ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))))) : Memory.Prog (ℕ × ℕ) := do
  let sp ← splitNodeOpProg (x.1.1.1.1.1, x.2.2.2)
  let rightIdx ← pure x.1.2.1
  let newAlloc ← pure (x.1.2.1 + 1)
  let pMeta ← pure (2 * (x.2.1.1.1 + 1))
  let pKeys ← wordInsertOpProg (((wpWKey x.1.1.1.1.1, x.2.1.1.2), sp.2.1), x.2.1.2.1)
  let r1 ← pure (x.2.1.1.2 + 1)
  let pVals ← wordInsertOpProg (((wpWVal x.1.1.1.1.1, r1), rightIdx), x.2.1.2.2)
  writeSplitFourOpProg (x.1.1.1, (((x.2.2.1, sp.1), (rightIdx, sp.2.2)),
    ((x.1.2.2, (pMeta, (pKeys, pVals))), newAlloc)))
  if sp.2.1 < x.1.1.2 then
    pure (newAlloc, rightIdx)
  else
    pure (newAlloc, x.2.2.1)

private theorem realizes_splitFullChildBody :
    Realizes .exact splitFullChildBody
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × ℕ))
      SplitFullChildPre
      (fun _ _ => 0) := by
  have hsp := realizes_splitNodeOp
  have hwi := realizes_wordInsertOp
  have hsf := realizes_writeSplitFourOp
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, ⟨alloc, cur⟩⟩, ⟨⟨⟨c0, r0⟩, ⟨pKW, pVW⟩⟩,
      ⟨childIdx, ⟨cmW, ⟨ckW, cvW⟩⟩⟩⟩⟩
    dsimp only [SplitFullChildPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl, hsIdx, halloc1, hcur, hchild, hc0, hr_le,
      hkw_cnt, hvw_cnt⟩ := h
    have hth := henv.2.2.2.1
    obtain rfl := henv.2.2.1
    have ht8 := eight_le_tMinWhp hth
    have hns_lt_n := (large_bounds_lt_n_max hth).2.1
    obtain ⟨_, _, _, hns_lt_v⟩ := (btree_slice_param_bounds hth).1
    have hkw_lt : 2 * tMinWhp n_max * keyLaneBitsWhp n_max < w := henv.keysWordBits_lt_w
    have hvw_lt : 2 * tMinWhp n_max * valLaneBitsWhp n_max < w := henv.valsWordBits_lt_w
    have hkl2 : 2 ≤ keyLaneBitsWhp n_max := by unfold keyLaneBitsWhp fpBitsWhp; omega
    simp only [wp_large_M hth] at *
    try simp only [wp_large_nSlice hth] at *
    try simp only [wp_large_wKey hth] at *
    try simp only [wp_large_wVal hth] at *
    have h2t_k : 2 * tMinWhp n_max ≤ 2 * tMinWhp n_max * keyLaneBitsWhp n_max :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4t_k : 2 * (2 * tMinWhp n_max) ≤ 2 * tMinWhp n_max * keyLaneBitsWhp n_max := by
      rw [Nat.mul_comm 2 (2 * tMinWhp n_max)]; exact Nat.mul_le_mul_left _ hkl2
    first
    | omega
    | exact ⟨base, c, U, V, w, n_max, henv, rfl⟩
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact henv.fits_of_le_n_max (by omega)
    | exact (by omega : 2 * (c0 + 1) < w).trans Nat.lt_two_pow_self
    | exact (by omega : c0 + 1 < w).trans Nat.lt_two_pow_self
    | exact (by omega : r0 + 1 < w).trans Nat.lt_two_pow_self
    | (refine ⟨c0, hr_le, (Nat.mul_le_mul_right _ (by omega)).trans_lt hkw_lt, ?_, hkw_cnt⟩
       rw [clientResult_splitNodeOpProg (U := U) (V := V) (w := w) hth ⟨cmW, ckW, cvW⟩ s]
       unfold splitFullNode keyLaneBitsWhp
       cases metaIsLeaf cmW <;> simp [laneGet_eq_div_mod, Nat.mod_lt _ (Nat.two_pow_pos _)])
    | refine ⟨c0 + 1, Nat.succ_le_succ hr_le,
        (Nat.mul_le_mul_right _ (by omega)).trans_lt hvw_lt,
        (by omega : alloc < nSliceWhp n_max).trans hns_lt_v, hvw_cnt⟩

/-- Opaque full-child split-and-link subroutine for `descendSplitStepGenProg`. -/
@[irreducible] private def splitFullChildOpProg
    (x : ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))))) : Memory.Prog (ℕ × ℕ) :=
  splitFullChildBody x

private theorem realizes_splitFullChildOp :
    Realizes .exact splitFullChildOpProg
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × ℕ))
      SplitFullChildPre
      (fun _ _ => 0) := by
  unfold splitFullChildOpProg; exact realizes_splitFullChildBody

/-- Precondition for one proactive-splitting descent step
`d = ((((cp, base), sIdx), q), (alloc, cur))`. -/
private def DescendSplitStepGenPre (w : ℕ)
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ∃ c U V w₀ n_max sl isRoot lo hi mapFn T,
    WhpLargeEnv c U V w₀ n_max w d.1.1.1.2 ∧
    d.1.1.1.1 = mkWhpCoreParams c U V w₀ n_max ∧
    d.1.1.2 < 3 * numBucketsWhp n_max ∧
    BTreeSliceMemRep d.1.1.1.2 c U V w₀ n_max d.1.1.2 sl s.mem ∧
    sl.alloc = d.2.1 ∧
    sl.alloc + 1 ≤ nSliceWhp n_max ∧
    T.rootIdx = d.2.2 ∧
    metaCount (sl.nodes d.2.2).metaWord < 2 * tMinWhp n_max - 1 ∧
    lo ≤ d.1.2 ∧ d.1.2 ≤ hi ∧ hi < 2 ^ fpBitsWhp n_max ∧
    ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes lo hi mapFn T

/-- Single step of `descendSplitToLeaf` (`d = ((((cp, base), sIdx), q), (alloc, cur))`). -/
private def descendSplitStepGenProg
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let nd ← readBTreeNodeGenProg (d.1.1, d.2.2)
  let isLf ← pure (nd.1 % 2)
  let z1 ← pure 1
  if isLf = z1 then
    pure d.2
  else do
    let cnt ← pure (nd.1 / 2)
    let r ← swarRankGenProg (d.1.1.1.1, ((cnt, d.1.2), nd.2.1))
    let childIdx ← laneGetGenProg ((wpWVal d.1.1.1.1, nd.2.2), r)
    let childNd ← readBTreeNodeGenProg (d.1.1, childIdx)
    let childCnt ← pure (childNd.1 / 2)
    let fullCnt ← pure (2 * wpTMin d.1.1.1.1 - 1)
    if childCnt = fullCnt then
      splitFullChildOpProg (d, (((cnt, r), (nd.2.1, nd.2.2)), (childIdx, childNd)))
    else
      pure (d.2.1, childIdx)

private theorem memoryCost_descendSplitStepGenProg_pos
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (descendSplitStepGenProg d) s := by
  unfold descendSplitStepGenProg
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeGenProg]
  omega

private theorem realizes_descendSplitStepGen :
    Realizes .exact descendSplitStepGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      DescendSplitStepGenPre
      (fun _ _ => 0) := by
  unfold descendSplitStepGenProg
  have hrn := realizes_readBTreeNodeGen
  have hsr := realizes_swarRankGen
  have hlg := realizes_laneGetGen
  have hsfc := realizes_splitFullChildOp
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, ⟨alloc, cur⟩⟩
    dsimp only [DescendSplitStepGenPre] at h
    obtain ⟨c, U, V, w₀, n_max, sl, isRoot, lo, hi, mapFn, T,
      henv, rfl, hsIdx, hrep, rfl, halloc1, hrt, hnf, hqlo, hqhi, hhi, hv⟩ := h
    have hth := henv.2.2.2.1
    obtain rfl := henv.2.2.1
    have ht8 := eight_le_tMinWhp hth
    have hns_lt_n := (large_bounds_lt_n_max hth).2.1
    obtain ⟨ht3, _, hkey_lt, hns_lt_v⟩ := (btree_slice_param_bounds hth).1
    obtain ⟨hcur_lt, hcnt_le, _, hkw_cnt, _, _, hlanes⟩ := validSubtree_root_bounds hth hhi hv
    rw [hrt] at hcur_lt hcnt_le hkw_cnt hlanes
    obtain ⟨hcs_n, hres_n, _, _⟩ := readBTreeNodeGenProg_spec hth henv.2.1 hsIdx hcur_lt hrep
      (s := s)
    dsimp only at hcs_n hres_n
    have hkw_lt : 2 * tMinWhp n_max * keyLaneBitsWhp n_max < w := henv.keysWordBits_lt_w
    have hvw_lt : 2 * tMinWhp n_max * valLaneBitsWhp n_max < w := henv.valsWordBits_lt_w
    have hcnt_div : (sl.nodes cur).metaWord / 2 = metaCount (sl.nodes cur).metaWord := rfl
    simp only [hcs_n, hres_n] at *
    try simp only [wp_large_M hth] at *
    try simp only [wp_large_nSlice hth] at *
    try simp only [wp_large_tMin hth] at *
    try simp only [wp_large_wVal hth] at *
    try simp only [clientResult_swarRankGenProg hth] at *
    try simp only [clientResult_laneGetGenProg] at *
    try first
      | decide
      | omega
      | exact henv.fits_const (by decide)
      | exact ⟨c, U, V, w, n_max, henv, rfl⟩
  · refine ⟨⟨base, c, U, V, w, n_max, henv, rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp only [wp_large_capLanes hth]; change metaCount _ < _; omega
    · simp only [wp_large_powFp hth]; exact hqhi.trans_lt hhi
    · simp only [wp_large_wKey hth]; exact hkw_cnt
    · simp only [wp_large_wKey hth, wp_large_powFp hth]; exact hlanes
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hvw_lt
  · rw [hcnt_div]
    have hr_le : swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max)
        (metaCount (sl.nodes cur).metaWord) q (sl.nodes cur).keysWord ≤
        metaCount (sl.nodes cur).metaWord := by
      rw [swarRank_eq_count_lt (by omega) hkey_lt (hqhi.trans_lt hhi) hkw_cnt hlanes]
      exact (card_filter_le _ _).trans_eq (card_range _)
    exact ((Nat.mul_le_mul_right _ (hr_le.trans (by omega))).trans_lt hvw_lt).trans
      Nat.lt_two_pow_self
  all_goals
    cases T with
    | leaf idx c0 =>
      rcases hrt.symm with rfl
      have hm1 : (sl.nodes cur).metaWord % 2 = 1 := by
        simp [hv.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
      simp_all
    | branch idx c0 childTrees =>
      rcases hrt.symm with rfl
      obtain ⟨hr_le, _, _, _⟩ := branch_child_routing (by omega) hkey_lt hv hhi hqlo hqhi
      obtain ⟨_, hmeta, _, _, _, hvw_cnt, _, _, _, _, _, _, hcs_sub⟩ := hv
      have hc0_eq : metaCount (sl.nodes cur).metaWord = c0 := by rw [hmeta, metaCount_mkNodeMeta]
      let r_fin : Fin (c0 + 1) := ⟨swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) c0 q
        (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
      have hval_r : laneGet (valLaneBitsWhp n_max) (sl.nodes cur).valsWord
          (swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) c0 q (sl.nodes cur).keysWord) =
          (childTrees r_fin).rootIdx := (hcs_sub r_fin).1
      have hchild_lt : (childTrees r_fin).rootIdx < sl.alloc :=
        (((hcs_sub r_fin).2).leafCount_le_card_nodeSet).1 _ (childTrees r_fin).rootIdx_mem_nodeSet
      obtain ⟨hndc_st, hndc_res, _, _⟩ :=
        readBTreeNodeGenProg_spec hth henv.2.1 hsIdx hchild_lt hrep (s := s)
      dsimp only at hndc_st hndc_res
      rw [hc0_eq] at hnf hkw_cnt
      simp only [hcnt_div, hc0_eq, hval_r, hndc_st, hndc_res] at *
      try dsimp only [SplitFullChildPre]
      have h2t_lt : 2 * tMinWhp n_max < w :=
        (Nat.le_mul_of_pos_right _ (by unfold keyLaneBitsWhp; positivity)).trans_lt hkw_lt
      first
      | omega
      | exact h2t_lt.trans Nat.lt_two_pow_self
      | exact ⟨c, U, V, w, n_max, henv, rfl, hsIdx, halloc1, hcur_lt, hchild_lt, hnf, hr_le,
          hkw_cnt, hvw_cnt⟩


/-- Bounded `iterate` loop refining `descendSplitToLeaf`
(`d = (((((cp, base), sIdx), q), (alloc, cur)), fuel)`). -/
def descendSplitLoopGenProg :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d0, ac), fuel) => iterate descendSplitStepGenProg d0 fuel ac

/-- Precondition for `descendSplitLoopGenProg`
(`d = (((((cp, base), sIdx), q), (alloc, cur)), fuel)`). -/
def DescendSplitLoopGenPre (w : ℕ) :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((d0, ac), fuel), s =>
    iterationSafe descendSplitStepGenProg DescendSplitStepGenPre w d0 fuel ac s

theorem realizes_descendSplitLoopGen :
    Realizes .exact descendSplitLoopGenProg
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      DescendSplitLoopGenPre
      (fun _ _ => 0) :=
  Realizes.iterate₀
    (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizes_descendSplitStepGen memoryCost_descendSplitStepGenProg_pos

/-! ### Runs of the descent step -/

/-- `p` runs from `s` to the state `t` with result `r` at memory cost at most `c`, and its history
is valid whenever `ValidMem w F s` holds. -/
private def Runs {α : Type} (w F : ℕ) (s : Memory.State) (p : Memory.Prog α) (t : Memory.State)
    (r : α) (c : ℕ) : Prop :=
  (Memory.spec 0).clientState s p = t ∧ (Memory.spec 0).clientResult s p = r ∧
    memoryCost p s ≤ c ∧ ValidProg w F s p

private theorem Runs.pure {α : Type} {w F c : ℕ} {s : Memory.State} (a : α) :
    Runs w F s (Pure.pure a) s a c :=
  ⟨rfl, rfl, Nat.zero_le c, validProg_pure a⟩

/-- Run `p` and then `k` on its result; the continuation gets what remains of the budget. -/
private theorem Runs.bind {α β : Type} {w F c₁ c : ℕ} {s t u : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog β} {r : α} {r' : β}
    (hp : Runs w F s p t r c₁) (hk : Runs w F t (k r) u r' (c - c₁)) (hc : c₁ ≤ c := by omega) :
    Runs w F s (p >>= k) u r' c := by
  obtain ⟨hs, hr, hcost, hv⟩ := hp
  obtain ⟨hs', hr', hcost', hv'⟩ := hk
  refine ⟨by rw [clientState_bind, hs, hr, hs'], by rw [clientResult_bind, hs, hr, hr'], ?_,
    validProg_bind hv (by rwa [hs, hr])⟩
  rw [memoryCost_bind', hs, hr]
  omega

private theorem runs_readBTreeNode {c U V w n_max base sIdx u : ℕ} {sl : BTreeSlice}
    {s : Memory.State} (hth : whpThreshold c ≤ n_max) (hw : 0 < w)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max) (hu : u < sl.alloc)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem) :
    Runs w (base + largeSpaceWhp c U V w n_max) s
      (readBTreeNodeGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), u)) s
      ((sl.nodes u).metaWord, ((sl.nodes u).keysWord, (sl.nodes u).valsWord)) 6 :=
  have ⟨hs, hr, hc, hv⟩ := readBTreeNodeGenProg_spec hth hw hsIdx hu hrep (s := s)
  ⟨hs, hr, hc.le, hv⟩

private theorem runs_swarRank {c U V w n_max F m q kw : ℕ} {s : Memory.State}
    (hth : whpThreshold c ≤ n_max) :
    Runs w F s (swarRankGenProg (mkWhpCoreParams c U V w n_max, ((m, q), kw))) s
      (swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) m q kw) 0 :=
  ⟨rfl, clientResult_swarRankGenProg hth m q kw s, le_rfl, validWhpProg_swarRankGenProg _⟩

private theorem runs_laneGet {w F W word j : ℕ} {s : Memory.State} :
    Runs w F s (laneGetGenProg ((W, word), j)) s (laneGet W word j) 0 :=
  ⟨rfl, clientResult_laneGetGenProg W word j s, le_rfl, validWhpProg_laneGetGenProg _⟩

private theorem runs_splitFullNode {c U V w n_max F : ℕ} {nd : BTreeNode} {s : Memory.State}
    (hth : whpThreshold c ≤ n_max) :
    let out := splitFullNode (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) nd
    Runs w F s
      (splitFullNodeGenProg
        (mkWhpCoreParams c U V w n_max, (nd.metaWord, (nd.keysWord, nd.valsWord)))) s
      ((out.left.metaWord, (out.left.keysWord, out.left.valsWord)),
        (out.sep, (out.right.metaWord, (out.right.keysWord, out.right.valsWord)))) 0 :=
  ⟨clientState_splitFullNodeGenProg _ s, clientResult_splitFullNodeGenProg hth nd s,
    (memoryCost_splitFullNodeGenProg _ s).le, validWhpProg_splitFullNodeGenProg _⟩

private theorem runs_wordInsertAt {w F W j v word : ℕ} {s : Memory.State} :
    Runs w F s (wordInsertAtGenProg (((W, j), v), word)) s (wordInsertAt W j v word) 0 :=
  ⟨rfl, clientResult_wordInsertAtGenProg W j v word s, le_rfl, validWhpProg_wordInsertAtGenProg _⟩

/-- The frame of a descent run from `s` to `t`: the frontier, the other slices, the other
`bktMeta` fields and the memory outside the B-tree segments are unchanged. -/
private def SliceFrame (base c U V w n_max sIdx : ℕ) (s t : Memory.State) : Prop :=
  t.frontier = s.frontier ∧
  (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
    BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
    BTreeSliceMemRep base c U V w n_max sIdx' sl₂ t.mem) ∧
  (∀ idx < 16 * numBucketsWhp n_max, idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
    readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem idx =
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
  (∀ a, (a < base + offBktMeta c U V w n_max ∨
      (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
      base + offTrieChild0 c U V w n_max ≤ a) → t.mem a = s.mem a)

private theorem SliceFrame.refl {base c U V w n_max sIdx : ℕ} (s : Memory.State) :
    SliceFrame base c U V w n_max sIdx s s :=
  ⟨rfl, fun _ _ _ _ h => h, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The conclusion of `descendSplitLoopGenProg_spec` for `fuel` steps from node `cur` of `sl`. -/
private def DescendSplitPost (c U V w n_max base sIdx q : ℕ) (mapFn : ℕ → Option ℕ)
    (fuel : ℕ) (sl : BTreeSlice) (cur : ℕ) (s : Memory.State) : Prop :=
  let d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
  let prog := descendSplitLoopGenProg ((d0, (sl.alloc, cur)), fuel)
  let p := descendSplitToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
    fuel sl cur q
  let s' := (Memory.spec 0).clientState s prog
  s'.frontier = s.frontier ∧
  (Memory.spec 0).clientResult s prog = (p.1.alloc, p.2) ∧
  memoryCost prog s ≤ 52 * fuel ∧
  ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
  DescendSplitLoopGenPre w ((d0, (sl.alloc, cur)), fuel) s ∧
  BTreeSliceMemRep base c U V w n_max sIdx p.1 s'.mem ∧
  (∃ isR cntL loL hiL,
    cntL < 2 * tMinWhp n_max - 1 ∧
    loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ fpBitsWhp n_max ∧
    ValidSubtree isR (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      p.1.alloc p.1.nodes loL hiL mapFn (.leaf p.2 cntL)) ∧
  (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
    BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
    BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
  (∀ idx < 16 * numBucketsWhp n_max,
    idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
    readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
  (∀ a, (a < base + offBktMeta c U V w n_max ∨
      (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
      base + offTrieChild0 c U V w n_max ≤ a) →
    s'.mem a = s.mem a)

/-- One iteration of the loop: a safe step running from `s` to `s₁` within the slice frame, from
`(sl, cur)` to the `descendSplitToLeaf` successor `(sl', cur')`, extends the remaining loop's
conclusion by one step. -/
private theorem DescendSplitPost.succ {c U V w n_max base sIdx q f cur cur' : ℕ}
    {mapFn : ℕ → Option ℕ} {sl sl' : BTreeSlice} {s s₁ : Memory.State}
    (hpre : DescendSplitStepGenPre w ((((mkWhpCoreParams c U V w n_max, base), sIdx), q),
      (sl.alloc, cur)) s)
    (hstep : Runs w (base + largeSpaceWhp c U V w n_max) s
      (descendSplitStepGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q),
        (sl.alloc, cur))) s₁ (sl'.alloc, cur') 52)
    (hframe : SliceFrame base c U V w n_max sIdx s s₁)
    (hdesc : descendSplitToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (f + 1) sl cur q =
      descendSplitToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) f sl' cur' q)
    (ih : DescendSplitPost c U V w n_max base sIdx q mapFn f sl' cur' s₁) :
    DescendSplitPost c U V w n_max base sIdx q mapFn (f + 1) sl cur s := by
  set d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
  obtain ⟨ih_fr, ih_res, ih_mc, ih_vp, ih_safe, ih_rep, ih_lf, ih_oth, ih_bm, ih_out⟩ := ih
  obtain ⟨hS, hR, hM, hV⟩ := Runs.bind (c := 52 * (f + 1))
    (k := fun a => descendSplitLoopGenProg ((d0, a), f)) hstep
    ⟨rfl, rfl, ih_mc.trans (by omega), ih_vp⟩
  obtain ⟨hfr, hoth, hbm, hout⟩ := hframe
  have hit : descendSplitLoopGenProg ((d0, (sl.alloc, cur)), f + 1) =
      descendSplitStepGenProg (d0, (sl.alloc, cur)) >>= fun a =>
        descendSplitLoopGenProg ((d0, a), f) := rfl
  dsimp only [DescendSplitPost] at ih_res ih_rep ih_lf ⊢
  rw [hit, hS, hR, hdesc]
  exact ⟨ih_fr.trans hfr, ih_res, hM, hV,
    (⟨hpre, by rw [hstep.1, hstep.2.1]; exact ih_safe⟩ : iterationSafe _ _ _ _ (f + 1) _ _),
    ih_rep, ih_lf, fun i hi hne sl₂ h => ih_oth i hi hne sl₂ (hoth i hi hne sl₂ h),
    fun i hi hne => (ih_bm i hi hne).trans (hbm i hi hne),
    fun a ha => (ih_out a ha).trans (hout a ha)⟩

theorem descendSplitLoopGenProg_spec {isRoot : Bool}
    {c U V w n_max base sIdx q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (halloc_fuel : sl.alloc + fuel ≤ nSliceWhp n_max)
    (hrt : T.rootIdx = cur)
    (hnf : metaCount (sl.nodes cur).metaWord < 2 * tMinWhp n_max - 1)
    (hht_le : T.height ≤ fuel)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fpBitsWhp n_max)
    (hv : ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes lo hi mapFn T) :
    let d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let prog := descendSplitLoopGenProg ((d0, (sl.alloc, cur)), fuel)
    let p := descendSplitToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      fuel sl cur q
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (p.1.alloc, p.2) ∧
    memoryCost prog s ≤ 52 * fuel ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    DescendSplitLoopGenPre w ((d0, (sl.alloc, cur)), fuel) s ∧
    BTreeSliceMemRep base c U V w n_max sIdx p.1 s'.mem ∧
    (∃ isR cntL loL hiL,
      cntL < 2 * tMinWhp n_max - 1 ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ fpBitsWhp n_max ∧
      ValidSubtree isR (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        p.1.alloc p.1.nodes loL hiL mapFn (.leaf p.2 cntL)) ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  change DescendSplitPost c U V w n_max base sIdx q mapFn fuel sl cur s
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have ht8 := eight_le_tMinWhp hth
  obtain ⟨ht3, hmeta_cap, hkey_lt, hns_lt⟩ := (btree_slice_param_bounds hth).1
  set d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
  induction fuel generalizing isRoot cur lo hi sl T s with
  | zero =>
    cases T with
    | branch idx c0 cs => simp [BTreeTree.height] at hht_le
    | leaf idx c0 =>
      dsimp only [BTreeTree.rootIdx] at hrt
      subst idx
      have hc0 : c0 < 2 * tMinWhp n_max - 1 := by rwa [hv.2.1, metaCount_mkNodeMeta] at hnf
      exact ⟨rfl, rfl, le_rfl, validProg_pure _, trivial, hrep,
        ⟨isRoot, c0, lo, hi, hc0, hqlo, hqhi, hhi, hv⟩, (SliceFrame.refl s).2⟩
  | succ f ih =>
    have hsafe1 : DescendSplitStepGenPre w (d0, (sl.alloc, cur)) s :=
      ⟨c, U, V, w, n_max, sl, isRoot, lo, hi, mapFn, T,
        henv, rfl, hsIdx, hrep, rfl, by omega, hrt, hnf, hqlo, hqhi, hhi, hv⟩
    obtain ⟨hcur_lt, _, _, _, _, _, _⟩ := validSubtree_root_bounds hth hhi hv
    rw [hrt] at hcur_lt
    have hrd_cur := runs_readBTreeNode hth hw hsIdx hcur_lt hrep (s := s)
    cases T with
    | leaf idx c0 =>
      rcases hrt.symm with rfl
      have hmeta : (sl.nodes cur).metaWord = mkNodeMeta true c0 := hv.2.1
      have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
        simp [hmeta, mkNodeMeta, Nat.add_mul_mod_self_left]
      refine DescendSplitPost.succ hsafe1 ?_ (SliceFrame.refl s)
        (by cases f <;> simp [descendSplitToLeaf, hmeta])
        (ih (cur := cur) (T := .leaf cur c0) hrep (by omega) rfl hnf
          (by simp [BTreeTree.height]) hqlo hqhi hhi hv (s := s))
      unfold descendSplitStepGenProg
      simp only [pure_bind]
      refine hrd_cur.bind ?_
      simp only [hmod1, ↓reduceIte]
      exact Runs.pure _
    | branch idx c0 cs =>
      rcases hrt.symm with rfl
      obtain ⟨hr_le, hclo_q, hq_chi, _⟩ := branch_child_routing (by omega) hkey_lt hv hhi hqlo hqhi
      obtain ⟨_, hmeta, _, _, hkw_cur, hvw_cur, _, hhi_last, hmono, hnot_cur, _, _, hcs_sub⟩ := hv
      have hc0_lt : c0 < 2 * tMinWhp n_max - 1 := by rwa [hmeta, metaCount_mkNodeMeta] at hnf
      have hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1 := by simp [hmeta, mkNodeMeta]
      have hcnt_div : (sl.nodes cur).metaWord / 2 = c0 := hmeta ▸ metaCount_mkNodeMeta false c0
      set r := swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) c0 q (sl.nodes cur).keysWord with hr
      let r_fin : Fin (c0 + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
      set childIdx := (cs r_fin).rootIdx
      have hval_r : laneGet (valLaneBitsWhp n_max) (sl.nodes cur).valsWord r = childIdx :=
        (hcs_sub r_fin).1
      have hchi_le : childHi (fpBitsWhp n_max + 2) hi c0 (sl.nodes cur).keysWord r ≤ hi :=
        childHi_le hhi_last.le hmono
      have hchild_ht : (cs r_fin).height ≤ f := by
        have := Finset.le_sup (f := fun i => (cs i).height) (mem_univ r_fin)
        simp only [BTreeTree.height] at hht_le; omega
      obtain ⟨hchild_lt, hcnt_c_le, _, _, hk_c, hv_c, _⟩ :=
        validSubtree_root_bounds hth (hchi_le.trans_lt hhi) (hcs_sub r_fin).2
      have hrd_child := runs_readBTreeNode (u := childIdx) hth hw hsIdx hchild_lt hrep (s := s)
      by_cases hfull_c : metaCount (sl.nodes childIdx).metaWord = 2 * tMinWhp n_max - 1
      -- The step program tests the child's count in the unfolded form `metaWord / 2`.
      all_goals have hfull' := hfull_c; unfold metaCount at hfull'
      · -- The child is full: split it into `childIdx` and the fresh node `sl.alloc`.
        set spPure := splitFullNode (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (sl.nodes childIdx)
        obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ := splitFullNode_bits_lt hth hk_c hv_c
        let parentNd' : BTreeNode :=
          ⟨mkNodeMeta false (c0 + 1),
            wordInsertAt (fpBitsWhp n_max + 2) r spPure.sep (sl.nodes cur).keysWord,
            wordInsertAt (valLaneBitsWhp n_max) (r + 1) sl.alloc (sl.nodes cur).valsWord⟩
        have hmP_eq : parentNd'.metaWord = 2 * (c0 + 1) := by simp [parentNd', mkNodeMeta]
        have hmP : parentNd'.metaWord < 2 ^ nodeMetaBitsWhp n_max := by rw [hmP_eq]; omega
        have hkP : parentNd'.keysWord < 2 ^ keysWordBitsWhp n_max :=
          (wordInsertAt_lt hr_le hsep_lt hkw_cur).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
        have hvP : parentNd'.valsWord < 2 ^ valsWordBitsWhp n_max :=
          (wordInsertAt_lt (Nat.succ_le_succ hr_le) ((by omega : sl.alloc < nSliceWhp n_max).trans
            hns_lt) hvw_cur).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
        obtain ⟨hfr4, hmc4, hvp4, hrep4, hoth4, hbm4, hout4⟩ :=
          threeNodeWrites_and_alloc_sliceRep (newA := sl.alloc + 1)
            (idx1 := childIdx) (idx2 := sl.alloc) (idx3 := cur)
            (nd1 := spPure.left) (nd2 := spPure.right) (nd3 := parentNd')
            henv hsIdx hrep (by omega) (by omega) (by omega) (by omega)
            (fun v hv_lt => by omega) hlM hlK hlV hrM hrK hrV hmP hkP hvP (s := s)
        set nodes3 := Function.update
          (Function.update (Function.update sl.nodes childIdx spPure.left) sl.alloc spPure.right)
          cur parentNd'
        set sl_mid : BTreeSlice := ⟨sl.alloc + 1, sl.root, nodes3⟩
        set nextCur := if spPure.sep < q then sl.alloc else childIdx
        -- The child's halves are valid subtrees of the updated slice.
        have hchild_ne_cur : childIdx ≠ cur := fun heq =>
          hnot_cur r_fin (heq ▸ (cs r_fin).rootIdx_mem_nodeSet)
        have hchild_ne_r : childIdx ≠ sl.alloc := hchild_lt.ne
        have hlt : ∀ v ∈ (cs r_fin).nodeSet, v < sl.alloc :=
          ((hcs_sub r_fin).2).leafCount_le_card_nodeSet.1
        obtain ⟨leftT, rightT, hrtL, hrtR, hcntL_le, hcntR_eq, hhtL, hhtR, _, _,
          _, hclo_sep, hsep_chi, _, hvL, hvR⟩ :=
          splitFullNode_spec (alloc' := sl.alloc + 1) (nodes' := nodes3)
            (leftIdx := childIdx) (rightIdx := sl.alloc) (by omega) (hcs_sub r_fin).2 hfull_c
            (by omega) (by omega) (by omega) (by omega)
            (by simp only [nodes3, Function.update_of_ne hchild_ne_cur,
              Function.update_of_ne hchild_ne_r, Function.update_self]; rfl)
            (by simp only [nodes3, Function.update_of_ne hcur_lt.ne', Function.update_self]; rfl)
            fun v hv => by
              obtain ⟨hne, hm⟩ := mem_erase.mp hv
              have hne' : v ≠ childIdx := hne
              have hv_lt := hlt v hm
              refine ⟨?_, hne, hv_lt.ne⟩
              simp only [nodes3, Function.update_of_ne hv_lt.ne, Function.update_of_ne hne',
                Function.update_of_ne fun h : v = cur => hnot_cur r_fin (h ▸ hm)]
        obtain ⟨isR, Tn, lon, hin, hrtn, hnfn, hhtn, hlon, hhin, hhin_lt, hvn⟩ :
            ∃ isR Tn lon hin, Tn.rootIdx = nextCur ∧
              metaCount (sl_mid.nodes nextCur).metaWord < 2 * tMinWhp n_max - 1 ∧ Tn.height ≤ f ∧
              lon ≤ q ∧ q ≤ hin ∧ hin < 2 ^ fpBitsWhp n_max ∧
              ValidSubtree isR (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
                sl_mid.alloc sl_mid.nodes lon hin mapFn Tn := by
          dsimp only [nextCur]
          split_ifs with hsq <;> dsimp only [spPure, childIdx] at hsq
          · exact ⟨_, rightT, _, _, hrtR, hcntR_eq.trans_lt (by omega), hhtR.trans_le hchild_ht,
              by omega, hq_chi, hchi_le.trans_lt hhi, hvR⟩
          · exact ⟨_, leftT, _, _, hrtL, hcntL_le.trans_lt (by omega), hhtL.trans_le hchild_ht,
              hclo_q, by omega, hsep_chi.trans_le (hchi_le.trans hhi.le), hvL⟩
        refine DescendSplitPost.succ (sl' := sl_mid) hsafe1 ?_ ⟨hfr4, hoth4, hbm4, hout4⟩ ?_
          (ih hrep4 (by dsimp [sl_mid]; omega) hrtn hnfn hhtn hlon hhin hhin_lt hvn)
        · unfold descendSplitStepGenProg splitFullChildOpProg splitFullChildBody
            splitNodeOpProg wordInsertOpProg
          simp only [pure_bind, wp_large_wVal hth, wp_large_wKey hth, wp_large_tMin hth]
          refine hrd_cur.bind ?_
          simp only [hmod0, hcnt_div, ↓reduceIte]
          refine (runs_swarRank hth).bind ?_
          refine runs_laneGet.bind ?_
          rw [hval_r]
          refine hrd_child.bind ?_
          simp only [hfull', ↓reduceIte]
          refine (runs_splitFullNode hth).bind ?_
          refine runs_wordInsertAt.bind ?_
          refine runs_wordInsertAt.bind ?_
          rw [writeSplitFourOpProg_eq, ← hmP_eq]
          refine Runs.bind ⟨rfl, rfl, hmc4.le, hvp4⟩ ?_
          simp only [nextCur, spPure]
          split_ifs <;> exact Runs.pure _
        · simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
            Bool.false_eq_true, ↓reduceIte, ← hr, hval_r, beq_iff_eq]
          rw [ite_eq_left hfull_c]
      · -- The child is not full: descend into it.
        refine DescendSplitPost.succ hsafe1 ?_ (SliceFrame.refl s) ?_
          (ih (cur := childIdx) hrep (by omega) rfl (lt_of_le_of_ne hcnt_c_le hfull_c)
            hchild_ht hclo_q hq_chi (hchi_le.trans_lt hhi) (hcs_sub r_fin).2 (s := s))
        · unfold descendSplitStepGenProg
          simp only [pure_bind, wp_large_wVal hth, wp_large_tMin hth]
          refine hrd_cur.bind ?_
          simp only [hmod0, hcnt_div, ↓reduceIte]
          refine (runs_swarRank hth).bind ?_
          refine runs_laneGet.bind ?_
          rw [hval_r]
          refine hrd_child.bind ?_
          simp only [hfull', ↓reduceIte]
          exact Runs.pure _
        · simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
            Bool.false_eq_true, ↓reduceIte, ← hr, hval_r, beq_iff_eq]
          rw [ite_eq_right hfull_c]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
