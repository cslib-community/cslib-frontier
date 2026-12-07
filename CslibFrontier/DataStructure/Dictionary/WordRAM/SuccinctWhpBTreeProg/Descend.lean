/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.Tactic.Realize

/-!
# Layout-Parameterized Read-Only Root-to-Leaf B+-Tree Descent (`descendLoopLayoutProg`)

Implements and certifies the bounded `iterate` read-only root-to-leaf descent subroutine
`descendLoopLayoutProg` over `Basis.exact` with `RealizesBounded`, `Memory.RWConfined`, and
`Memory.FramedTriple`.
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
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Precondition for one read-only layout descent step `d = ((r, q), cur)`. -/
private def DescendStepLayoutPre (w : ℕ)
    (d : (BTreeSliceRef × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((r, q), cur) := d
  ∃ B sl isRoot lo hi mf T,
    r.Valid B w ∧
    r.MemRep B.nSlice sl s.mem ∧
    T.rootIdx = cur ∧
    lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ r.fpBits ∧
    ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T

/-- Single step of `descendToLeaf` (`d = ((r, q), cur)`). -/
private def descendStepLayoutProg : (BTreeSliceRef × ℕ) × ℕ → Memory.Prog ℕ
  | ((r, q), cur) => do
    let nd ← readBTreeNodeLayoutProg (r, cur)
    let isLf ← pure (nd.metaWord % 2)
    let z1 ← pure 1
    if isLf = z1 then
      pure cur
    else do
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      laneGetGenProg ((r.wValLane, nd.valsWord), rank)

private theorem rwConfined_descendStepLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {q cur : ℕ} {s : Memory.State} (hw : 0 < r.w) (hcur : cur < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  unfold descendStepLayoutProg
  refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout hw hcur hnr) ?_
  rw [Memory.RWConfined.clientState_eq_of_empty (rwConfined_readBTreeNodeLayout hw hcur hnr)]
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun _ => ?_)
  refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
  exact rwConfined_laneGetGenProg _ _ _ _

private theorem memoryCost_descendStepLayout_pos (d : (BTreeSliceRef × ℕ) × ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (descendStepLayoutProg d) s := by
  rcases d with ⟨⟨r, q⟩, cur⟩
  unfold descendStepLayoutProg
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeLayout]
  omega

private theorem realizesBounded_descendStepLayout :
    RealizesBounded .exact descendStepLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := ℕ))
      DescendStepLayoutPre (fun _ _ => 0) := by
  unfold descendStepLayoutProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_laneGetGen]
  all_goals
    rcases d with ⟨⟨r, q⟩, cur⟩
    dsimp only [DescendStepLayoutPre] at h
    obtain ⟨B, sl, isRoot, lo, hi, mf, T, hval, hrep, hrt, hqlo, hqhi, hhi, hv⟩ := h
    rcases hval.hwEq with rfl
    have hw := hval.w_pos
    have ht := hval.htMin
    have h4k := hval.h4key
    have h2v := hval.h2val
    have hk_cap := hval.hkeyCap
    obtain ⟨hcur_lt, hcnt_le, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (Nat.le_trans (by decide) hval.two_le_tMin)
        hval.hmetaCap hhi hv
    rw [hrt] at hcur_lt hcnt_le hkw_cnt hlanes
    have hst := clientState_readBTreeNodeLayout (r, cur) s
    have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
    simp only [hst, hres] at *
    first
    | exact (by decide : (2 : ℕ) ≠ 0)
    | exact (by omega : 2 ≤ r.tMin)
    | exact (by decide : (2 : ℕ) < 2 ^ 24).trans_le
        (Nat.pow_le_pow_right (by decide) hval.twentyfour_le_w)
    | exact ⟨B, hval, hcur_lt.trans_le hrep.1⟩
    | exact Nat.one_lt_two_pow hw.ne'
    | exact h4k
    | exact (hcnt_le.trans_lt (by omega) : metaCount (sl.nodes cur).metaWord < 2 * r.tMin)
    | exact hqhi.trans_lt hhi
    | exact hkw_cnt
    | exact hlanes
    | exact (by nlinarith : r.wValLane < r.w)
    | (rw [swarRankScalarProg_eq_pure, StateTransitionSpec.clientResult_pure]
       have hrank_le : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes cur).metaWord) q
           (sl.nodes cur).keysWord ≤ metaCount (sl.nodes cur).metaWord := by
         rw [swarRank_eq_count_lt (by omega) hk_cap (hqhi.trans_lt hhi) hkw_cnt hlanes]
         exact (card_filter_le _ _).trans_eq (card_range _)
       have hprod : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes cur).metaWord) q
           (sl.nodes cur).keysWord * r.wValLane < r.w := by
         have hle : swarRank r.fpBits (2 * r.tMin) (metaCount (sl.nodes cur).metaWord) q
             (sl.nodes cur).keysWord ≤ 2 * r.tMin := hrank_le.trans (by omega)
         exact (Nat.mul_le_mul_right _ hle).trans_lt h2v
       exact hprod.trans Nat.lt_two_pow_self)

/-- Bounded `iterate` loop refining `descendToLeaf` (`d = (((r, q), cur), fuel)`). -/
def descendLoopLayoutProg : ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d0, cur), fuel) => iterate descendStepLayoutProg d0 fuel cur

/-- Precondition for `descendLoopLayoutProg` (`d = (((r, q), cur), fuel)`). -/
def DescendLoopLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((d0, cur), fuel), s =>
    iterationSafe descendStepLayoutProg DescendStepLayoutPre w d0 fuel cur s

theorem realizesBounded_descendLoopLayout :
    RealizesBounded .exact descendLoopLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      DescendLoopLayoutPre (fun _ _ => 0) := by
  unfold descendLoopLayoutProg DescendLoopLayoutPre
  exact RealizesBounded.iterate₀ (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ))
    realizesBounded_descendStepLayout memoryCost_descendStepLayout_pos

private theorem descendStepLayout_leaf {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.leaf cur c0)) :
    (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
    (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = cur ∧
    memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  have hcur_lt : cur < sl.alloc := hT.1
  have hmeta : (sl.nodes cur).metaWord = mkNodeMeta true c0 := hT.2.1
  have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
    simp [hmeta, mkNodeMeta, Nat.add_mul_mod_self_left]
  have hst := clientState_readBTreeNodeLayout (r, cur) s
  have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
  refine ⟨?_, ?_, ?_, rwConfined_descendStepLayout hv.w_pos (hcur_lt.trans_le hrep.1) hv.hnodeRange⟩
  · unfold descendStepLayoutProg
    rw [clientState_bind, hst, hres]
    simp only [pure_bind, hmod1, ↓reduceIte]
    rfl
  · unfold descendStepLayoutProg
    rw [clientResult_bind, hst, hres]
    simp [pure_bind, hmod1, StateTransitionSpec.clientResult_pure]
  · unfold descendStepLayoutProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres, memoryCost_readBTreeNodeLayout]
    simp [hmod1]

private theorem descendStepLayout_branch {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.branch cur c0 cs))
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits) :
    let rk := swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    ∃ hr_le : rk ≤ c0,
      let r_fin : Fin (c0 + 1) := ⟨rk, Nat.lt_succ_of_le hr_le⟩
      (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
      (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = (cs r_fin).rootIdx ∧
      memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
      Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  have ht := hv.htMin
  obtain ⟨hr_le, _, _, _⟩ := branch_child_routing (by omega) hv.hkeyCap hT hhi hqlo hqhi
  refine ⟨hr_le, ?_⟩
  let r_fin : Fin (c0 + 1) := ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord,
    Nat.lt_succ_of_le hr_le⟩
  obtain ⟨hcur_lt, hmeta, _, _, _, _, _, _, _, _, _, _, hcs⟩ := hT
  have hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1 := by simp [hmeta, mkNodeMeta]
  have hcnt : (sl.nodes cur).metaWord / 2 = c0 := hmeta ▸ metaCount_mkNodeMeta false c0
  have hst := clientState_readBTreeNodeLayout (r, cur) s
  have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
  refine ⟨?_, ?_, ?_, rwConfined_descendStepLayout hv.w_pos (hcur_lt.trans_le hrep.1) hv.hnodeRange⟩
  · unfold descendStepLayoutProg
    rw [clientState_bind, hst, hres]
    simp only [pure_bind, hmod0, ↓reduceIte, hcnt,
      swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure]
    rfl
  · unfold descendStepLayoutProg
    rw [clientResult_bind, hst, hres]
    simp only [pure_bind, hmod0, ↓reduceIte, hcnt, clientResult_bind,
      clientResult_swarRankScalarProg, clientResult_laneGetGenProg]
    exact (hcs r_fin).1
  · unfold descendStepLayoutProg
    rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres, memoryCost_readBTreeNodeLayout]
    simp [hmod0, hcnt, swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure]

private theorem descendStepLayout_exists {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur f lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    ∃ (isRoot' : Bool) (cur' lo' hi' : ℕ) (T' : BTreeTree),
      (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
      (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = cur' ∧
      memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
      Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) ∧
      descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes (f + 1) cur q =
        descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes f cur' q ∧
      T'.rootIdx = cur' ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ r.fpBits ∧
      ValidSubtree isRoot' r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo' hi' mf T' := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hst, hres, hmc, hrw⟩ := descendStepLayout_leaf (q := q) hv hrep hT
    exact ⟨isRoot, cur, lo, hi, .leaf cur c0, hst, hres, hmc, hrw,
      by cases f <;> simp [descendToLeaf, hT.2.1], rfl, hqlo, hqhi, hhi, hT⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
      branch_child_routing hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi
    obtain ⟨hr_le', hst, hres, hmc, hrw⟩ :=
      descendStepLayout_branch (q := q) hv hrep hT hqlo hqhi hhi
    let r_fin : Fin (c0 + 1) := ⟨_, Nat.lt_succ_of_le hr_le'⟩
    have hchi_le : childHi (r.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_fin.val ≤ hi :=
      childHi_le hT.2.2.2.2.2.2.2.1.le hT.2.2.2.2.2.2.2.2.1
    refine ⟨false, (cs r_fin).rootIdx, _, _, cs r_fin, hst, hres, hmc, hrw, ?_,
      rfl, hclo_q, hq_chi, hchi_le.trans_lt hhi, (hT.2.2.2.2.2.2.2.2.2.2.2.2 r_fin).2⟩
    simp [descendToLeaf, hT.2.1, (hT.2.2.2.2.2.2.2.2.2.2.2.2 r_fin).1, r_fin]

theorem descendLoopLayoutProg_spec {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendLoopLayoutProg (((r, q), cur), fuel)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes fuel cur q ∧
    memoryCost prog s = 6 * fuel ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog ∧
    DescendLoopLayoutPre w (((r, q), cur), fuel) s := by
  unfold DescendLoopLayoutPre
  induction fuel generalizing isRoot cur lo hi T with
  | zero => exact ⟨rfl, rfl, rfl, Memory.RWConfined.pure _, trivial⟩
  | succ f ih =>
    have hsafe1 : DescendStepLayoutPre w ((r, q), cur) s :=
      ⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, hrt, hqlo, hqhi, hhi, hT⟩
    obtain ⟨isRoot', cur', lo', hi', T', hst, hres, hmc, hrw, hdesc, hrt', hlo', hhi',
      hhi_lt', hT'⟩ := descendStepLayout_exists (f := f) hv hrep hrt hqlo hqhi hhi hT
    obtain ⟨ih_st, ih_res, ih_mc, ih_rw, ih_safe⟩ := ih hrt' hlo' hhi' hhi_lt' hT'
    dsimp only [descendLoopLayoutProg, iterate] at ih_st ih_res ih_mc ih_rw ⊢
    refine ⟨?_, ?_, ?_, Memory.RWConfined.bind_same hrw ?_, hsafe1, ?_⟩
    · rwa [clientState_bind, hst, hres]
    · rwa [clientResult_bind, hst, hres, hdesc]
    · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres, hmc, ih_mc]
      omega
    · simpa only [hst, hres] using ih_rw
    · simpa only [hst, hres] using ih_safe

/-- Precondition for one read-only descent step `d = ((((cp, base), sIdx), q), cur)`. -/
private def DescendStepGenPre (w : ℕ)
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ∃ c U V w₀ n_max sl isRoot lo hi mapFn T,
    WhpLargeEnv c U V w₀ n_max w d.1.1.1.2 ∧
    d.1.1.1.1 = mkWhpCoreParams c U V w₀ n_max ∧
    d.1.1.2 < 3 * numBucketsWhp n_max ∧
    BTreeSliceMemRep d.1.1.1.2 c U V w₀ n_max d.1.1.2 sl s.mem ∧
    T.rootIdx = d.2 ∧
    lo ≤ d.1.2 ∧ d.1.2 ≤ hi ∧ hi < 2 ^ fpBitsWhp n_max ∧
    ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes lo hi mapFn T

/-- Single step of `descendToLeaf` (`d = ((((cp, base), sIdx), q), cur)`). -/
private def descendStepGenProg
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let nd ← readBTreeNodeGenProg (d.1.1, d.2)
  let isLf ← pure (nd.1 % 2)
  let z1 ← pure 1
  if isLf = z1 then
    pure d.2
  else do
    let cnt ← pure (nd.1 / 2)
    let r ← swarRankGenProg (d.1.1.1.1, ((cnt, d.1.2), nd.2.1))
    laneGetGenProg ((wpWVal d.1.1.1.1, nd.2.2), r)

private theorem realizes_descendStepGen :
    Realizes .exact descendStepGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      DescendStepGenPre
      (fun _ _ => 0) := by
  unfold descendStepGenProg
  realize [realizes_readBTreeNodeGen, realizes_swarRankGen, realizes_laneGetGen]
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, cur⟩
    dsimp only [DescendStepGenPre] at h
    obtain ⟨c, U, V, w₀, n_max, sl, isRoot, lo, hi, mapFn, T,
      henv, rfl, hsIdx, hrep, hrt, hqlo, hqhi, hhi, hv⟩ := h
    have hth := henv.2.2.2.1
    obtain rfl := henv.2.2.1
    obtain ⟨hcur_lt, hcnt_le, _, hkw_cnt, _, _, hlanes⟩ := validSubtree_root_bounds hth hhi hv
    rw [hrt] at hcur_lt hcnt_le hkw_cnt hlanes
    obtain ⟨hcs_n, hres_n, _, _⟩ := readBTreeNodeGenProg_spec hth henv.2.1 hsIdx hcur_lt hrep
      (s := s)
    dsimp only at hcs_n hres_n
    have ht8 := eight_le_tMinWhp hth
    have hvw_lt := henv.valsWordBits_lt_w
    try simp only [hcs_n, hres_n, wp_large_M hth, wp_large_nSlice hth, wp_large_wVal hth]
  all_goals try first | decide | exact henv.fits_const (by decide)
  · exact ⟨c, U, V, w, n_max, henv, rfl⟩
  · exact hsIdx
  · exact hcur_lt.trans_le hrep.1
  · refine ⟨⟨base, c, U, V, w, n_max, henv, rfl⟩, ?_,
      (wp_large_powFp hth).symm ▸ hqhi.trans_lt hhi, (wp_large_wKey hth).symm ▸ hkw_cnt, ?_⟩
    · rw [wp_large_capLanes hth]
      exact Nat.lt_of_le_of_lt hcnt_le (by omega)
    · rwa [wp_large_wKey hth, wp_large_powFp hth]
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hvw_lt
  · rw [clientResult_swarRankGenProg hth]
    obtain ⟨ht3, _, hkey_lt, _⟩ := (btree_slice_param_bounds hth).1
    change swarRank _ _ (metaCount (sl.nodes cur).metaWord) _ _ * _ + _ < _
    have hrank_le : swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max)
        (metaCount (sl.nodes cur).metaWord) q (sl.nodes cur).keysWord ≤
        metaCount (sl.nodes cur).metaWord := by
      rw [swarRank_eq_count_lt (by omega) hkey_lt (hqhi.trans_lt hhi) hkw_cnt hlanes]
      exact (card_filter_le _ _).trans_eq (card_range _)
    exact ((Nat.mul_le_mul_right _ (hrank_le.trans (by omega : _ ≤ 2 * tMinWhp n_max))).trans_lt
      hvw_lt).trans Nat.lt_two_pow_self

/-- Bounded `iterate` loop refining `descendToLeaf`
(`d = (((((cp, base), sIdx), q), cur), fuel)`). -/
def descendLoopGenProg :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d0, cur), fuel) => iterate descendStepGenProg d0 fuel cur

/-- Precondition for `descendLoopGenProg` (`d = (((((cp, base), sIdx), q), cur), fuel)`). -/
def DescendLoopGenPre (w : ℕ) :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((d0, cur), fuel), s =>
    iterationSafe descendStepGenProg DescendStepGenPre w d0 fuel cur s

theorem realizes_descendLoopGen :
    Realizes .exact descendLoopGenProg
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      DescendLoopGenPre
      (fun _ _ => 0) := by
  realize [realizes_descendStepGen]
  exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

theorem descendLoopGenProg_spec {isRoot : Bool}
    {c U V w n_max base sIdx q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fpBitsWhp n_max)
    (hv : ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes lo hi mapFn T) :
    let d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let prog := descendLoopGenProg ((d0, cur), fuel)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      descendToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        sl.nodes fuel cur q ∧
    memoryCost prog s = 6 * fuel ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    DescendLoopGenPre w ((d0, cur), fuel) s := by
  unfold DescendLoopGenPre
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  obtain ⟨ht3, _, hkey_lt, _⟩ := (btree_slice_param_bounds hth).1
  set d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
  induction fuel generalizing isRoot cur lo hi T with
  | zero =>
    exact ⟨rfl, rfl, rfl, validProg_pure cur, trivial⟩
  | succ f ih =>
    have hsafe1 : DescendStepGenPre w (d0, cur) s :=
      ⟨c, U, V, w, n_max, sl, isRoot, lo, hi, mapFn, T,
        henv, rfl, hsIdx, hrep, hrt, hqlo, hqhi, hhi, hv⟩
    obtain ⟨hcur_lt, _, _, _, _, _, _⟩ := validSubtree_root_bounds hth hhi hv
    rw [hrt] at hcur_lt
    obtain ⟨hcs_n, hres_n, hmc_n, hvp_n⟩ := readBTreeNodeGenProg_spec hth hw hsIdx hcur_lt hrep
      (s := s)
    dsimp only at hcs_n hres_n hmc_n hvp_n
    obtain ⟨hstep_st, hstep_mc, hstep_vp⟩ :
        (Memory.spec 0).clientState s (descendStepGenProg (d0, cur)) = s ∧
        memoryCost (descendStepGenProg (d0, cur)) s = 6 ∧
        ValidProg w (base + largeSpaceWhp c U V w n_max) s (descendStepGenProg (d0, cur)) := by
      have hread := bind_of_readOnly hcs_n hres_n hvp_n ℕ
      simp only [descendStepGenProg, d0, pure_bind, (hread _).1, (hread _).2.2.1,
        (hread _).2.2.2, hmc_n, swarRankGenProg_eq_pure hth, laneGetGenProg_eq_pure]
      split_ifs <;> exact ⟨rfl, rfl, validProg_pure _⟩
    have hnext : ∃ (isRoot' : Bool) (cur' lo' hi' : ℕ) (T' : BTreeTree),
        (Memory.spec 0).clientResult s (descendStepGenProg (d0, cur)) = cur' ∧
        descendToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          sl.nodes (f + 1) cur q =
          descendToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
            sl.nodes f cur' q ∧
        T'.rootIdx = cur' ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ fpBitsWhp n_max ∧
        ValidSubtree isRoot' (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          sl.alloc sl.nodes lo' hi' mapFn T' := by
      cases T with
      | leaf idx c0 =>
        obtain rfl : cur = idx := hrt.symm
        have hmeta : (sl.nodes cur).metaWord = mkNodeMeta true c0 := hv.2.1
        have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
          simp [hmeta, mkNodeMeta, Nat.add_mul_mod_self_left]
        refine ⟨isRoot, cur, lo, hi, .leaf cur c0, ?_, ?_, rfl, hqlo, hqhi, hhi, hv⟩
        · unfold descendStepGenProg
          simp only [d0, pure_bind, client_simps, hcs_n, hres_n, hmod1, ↓reduceIte]
        · cases f <;> simp [descendToLeaf, hmeta]
      | branch idx c0 cs =>
        obtain rfl : cur = idx := hrt.symm
        obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
          branch_child_routing (by omega) hkey_lt hv hhi hqlo hqhi
        obtain ⟨_, hmeta, _, _, _, _, _, hhi_last, hmono, _, _, _, hcs_sub⟩ := hv
        have hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1 := by simp [hmeta, mkNodeMeta]
        have hcnt_div : (sl.nodes cur).metaWord / 2 = c0 := hmeta ▸ metaCount_mkNodeMeta false c0
        let r_fin : Fin (c0 + 1) := ⟨swarRank (fpBitsWhp n_max) (2 * tMinWhp n_max) c0 q
          (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
        have hval_r : laneGet (valLaneBitsWhp n_max) (sl.nodes cur).valsWord r_fin.val =
            (cs r_fin).rootIdx := (hcs_sub r_fin).1
        have hchi_le : childHi (fpBitsWhp n_max + 2) hi c0 (sl.nodes cur).keysWord r_fin.val ≤
            hi := childHi_le hhi_last.le hmono
        refine ⟨false, (cs r_fin).rootIdx, _, _, cs r_fin, ?_, ?_, rfl,
          hclo_q, hq_chi, hchi_le.trans_lt hhi, (hcs_sub r_fin).2⟩
        · unfold descendStepGenProg
          simpa only [d0, pure_bind, clientResult_bind, hcs_n, hres_n, hmod0, ↓reduceIte,
            hcnt_div, wp_large_wVal hth, clientResult_swarRankGenProg hth,
            clientResult_laneGetGenProg] using hval_r
        · dsimp only [r_fin] at hval_r ⊢
          simp [descendToLeaf, hmeta, hval_r]
    obtain ⟨isRoot', cur', lo', hi', T', hstep_res, hdesc_eq, hrt', hlo', hhi', hhi_lt', hv'⟩ :=
      hnext
    obtain ⟨ih_st, ih_res, ih_mc, ih_vp, ih_safe⟩ := ih hrt' hlo' hhi' hhi_lt' hv'
    dsimp only [descendLoopGenProg, iterate] at ih_st ih_res ih_mc ih_vp ⊢
    refine ⟨?_, ?_, ?_, validProg_bind hstep_vp ?_, hsafe1, ?_⟩
    · rwa [clientState_bind, hstep_st, hstep_res]
    · rwa [clientResult_bind, hstep_st, hstep_res, hdesc_eq]
    · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hstep_st, hstep_res, hstep_mc, ih_mc]
      omega
    · simpa only [hstep_st, hstep_res] using ih_vp
    · simpa only [hstep_st, hstep_res] using ih_safe

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
