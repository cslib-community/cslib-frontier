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
open Cslib.DataStructure.Dictionary.SuccinctWhp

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
    have hstep : ∃ (isRoot' : Bool) (cur' lo' hi' : ℕ) (T' : BTreeTree),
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
    obtain ⟨isRoot', cur', lo', hi', T', hst, hres, hmc, hrw, hdesc, hrt', hlo', hhi',
      hhi_lt', hT'⟩ := hstep
    obtain ⟨ih_st, ih_res, ih_mc, ih_rw, ih_safe⟩ := ih hrt' hlo' hhi' hhi_lt' hT'
    dsimp only [descendLoopLayoutProg, iterate] at ih_st ih_res ih_mc ih_rw ⊢
    refine ⟨?_, ?_, ?_, Memory.RWConfined.bind_same hrw ?_, hsafe1, ?_⟩
    · rwa [clientState_bind, hst, hres]
    · rwa [clientResult_bind, hst, hres, hdesc]
    · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres, hmc, ih_mc]
      omega
    · simpa only [hst, hres] using ih_rw
    · simpa only [hst, hres] using ih_safe

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
