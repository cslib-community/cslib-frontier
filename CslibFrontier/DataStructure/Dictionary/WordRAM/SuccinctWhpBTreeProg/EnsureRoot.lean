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
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.Realize

/-!
# Root Initialization and Proactive Root Split (`ensureAndSplitRootLayoutProg`)

Implements and certifies phase 1 of `btreeInsertLayoutProg`: initializing an empty slice
(`alloc = 0`) to a single empty leaf or proactively splitting a full `(2t - 1)`-key root before
descent, framed on a `BTreeSliceRef` slice.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private def initEmptyRootLayoutBody (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let z0 ← pure 0
  let z1 ← pure 1
  writeNodeLayoutOpProg ((r, z0), ⟨z1, z0, z0⟩)
  writeSliceHeaderLayoutProg (r, (z1, z0))
  pure (z1, z0)

private theorem realizesBounded_initEmptyRootLayoutBody :
    RealizesBounded .exact initEmptyRootLayoutBody
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      (fun w r _ => ∃ B, r.Valid B w ∧ 1 ≤ B.nSlice)
      (fun _ _ => 0) := by
  have hwn := realizesBounded_writeNodeLayoutOp
  have hwh := realizesBounded_writeSliceHeaderLayout
  realize
  all_goals
    obtain ⟨B, hv, hn⟩ := h
    rcases hv.hwEq with rfl
    first
    | exact (by decide : (1 : ℕ) < 2 ^ 24).trans_le
        (Nat.pow_le_pow_right (by decide) hv.twentyfour_le_w)
    | exact ⟨B, hv, hn⟩
    | exact ⟨B, hv⟩

/-- Opaque empty-root initialization subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def initEmptyRootLayoutOpProg (r : BTreeSliceRef) :
    Memory.Prog (ℕ × ℕ) :=
  initEmptyRootLayoutBody r

private theorem realizesBounded_initEmptyRootLayoutOp :
    RealizesBounded .exact initEmptyRootLayoutOpProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      (fun w r _ => ∃ B, r.Valid B w ∧ 1 ≤ B.nSlice)
      (fun _ _ => 0) := by
  unfold initEmptyRootLayoutOpProg
  exact realizesBounded_initEmptyRootLayoutBody

private theorem initEmptyRootLayoutOpProg_eq (r : BTreeSliceRef) :
    initEmptyRootLayoutOpProg r =
      (writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩) >>= fun _ =>
       writeSliceHeaderLayoutProg (r, (1, 0)) >>= fun _ =>
       pure (1, 0)) := by
  unfold initEmptyRootLayoutOpProg initEmptyRootLayoutBody
  simp only [pure_bind, writeNodeLayoutOpProg_eq]

private theorem rwConfined_initEmptyRootLayoutOp {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w : ℕ} {s : Memory.State} (hv : r.Valid B w) (hn : 1 ≤ B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (initEmptyRootLayoutOpProg r) := by
  rw [initEmptyRootLayoutOpProg_eq]
  have hw := hv.w_pos
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hw hn hv.hnodeRange).mono subN subN) ?_
  exact Memory.RWConfined.bind_same
    ((rwConfined_writeSliceHeaderLayout hw hv.hhdrIdx).mono subH subH)
    (Memory.RWConfined.pure _)

private def SplitFullRootLayoutPre (w : ℕ) :
    BTreeSliceRef × ((ℕ × ℕ) × BTreeNode) → Memory.State → Prop
  | (r, ((al, root), _)), _ =>
    ∃ B, r.Valid B w ∧ al + 2 ≤ B.nSlice ∧ root < al

private def splitFullRootLayoutBody :
    BTreeSliceRef × ((ℕ × ℕ) × BTreeNode) → Memory.Prog (ℕ × ℕ)
  | (r, ((al, root), rootNd)) => do
    let wK ← pure (r.fpBits + 2)
    let sp ← splitNodeLayoutOpProg (((wK, r.wValLane), r.tMin), rootNd)
    let leftIdx ← pure al
    let rightIdx ← pure (al + 1)
    let newAlloc ← pure (al + 2)
    let rShift ← pure (rightIdx <<< r.wValLane)
    let newVals ← pure (leftIdx + rShift)
    let mRoot ← pure 2
    let sepRight ← pure sp.2
    writeSplitFourLayoutProg (r, (((leftIdx, sp.1), (rightIdx, sepRight.2)),
      ((root, ⟨mRoot, sepRight.1, newVals⟩), newAlloc)))
    pure (newAlloc, root)

private theorem rootValsWord_lt {wV alloc : ℕ} (h : alloc + 2 ≤ 2 ^ wV) :
    alloc + ((alloc + 1) <<< wV) < 2 ^ (2 * wV) := by
  rw [Nat.shiftLeft_eq, two_mul, Nat.pow_add]
  calc alloc + (alloc + 1) * 2 ^ wV
      < 2 ^ wV + (alloc + 1) * 2 ^ wV := by omega
    _ = (alloc + 2) * 2 ^ wV := by ring
    _ ≤ 2 ^ wV * 2 ^ wV := Nat.mul_le_mul_right _ h

private theorem root_lt_alloc_of_valid {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hrt : T.rootIdx = sl.root)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes
      0 (2 ^ r.fpBits - 1) mf T) :
    sl.root < sl.alloc :=
  hrt ▸ (validSubtree_root_bounds_gen (Nat.le_trans (by decide) hv.two_le_tMin) hv.hmetaCap
    (Nat.sub_lt (Nat.two_pow_pos _) one_pos) hT).1

private theorem realizesBounded_splitFullRootLayoutBody :
    RealizesBounded .exact splitFullRootLayoutBody
      (encode (α := BTreeSliceRef × ((ℕ × ℕ) × BTreeNode))) (encode (α := ℕ × ℕ))
      SplitFullRootLayoutPre (fun _ _ => 0) := by
  have hsp := realizesBounded_splitNodeLayoutOp
  have hsf := realizesBounded_writeSplitFourLayout
  realize
  all_goals
    rcases d with ⟨r, ⟨⟨alloc, root⟩, rootNd⟩⟩
    obtain ⟨B, hv, halloc2, hrt_lt⟩ := h
    rcases hv.hwEq with rfl
    have ht3 := hv.htMin
    have h4key := hv.h4key
    have h2val := hv.h2val
    have hns_lt : B.nSlice < 2 ^ r.wValLane := hv.hnSliceVal
    have h1fp := hv.one_le_fpBits
    have hkw_lt : 2 * r.tMin * (r.fpBits + 2) < r.w := by nlinarith
    have hvw_lt : 2 * r.tMin * r.wValLane < r.w := h2val
    have h2v : alloc + ((alloc + 1) <<< r.wValLane) < 2 ^ (2 * r.wValLane) :=
      rootValsWord_lt ((by omega : alloc + 1 < B.nSlice).trans hns_lt)
    have h2v_w : 2 * r.wValLane < r.w :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * r.tMin)).trans_lt hvw_lt
    have hfit2 : alloc + ((alloc + 1) <<< r.wValLane) < 2 ^ r.w :=
      h2v.trans (Nat.pow_lt_pow_right (by decide) h2v_w)
    dsimp only at *
    first
    | omega
    | exact hv.two_lt_pow_w
    | exact ((Nat.le_mul_of_pos_left _ (by omega)).trans_lt
        (hv.hwKeys ▸ hv.wKeys_lt)).trans Nat.lt_two_pow_self
    | exact ((by omega : alloc + 1 < 2 ^ r.wValLane).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : r.wValLane ≤ r.w)))
    | exact ((Nat.lt_of_le_of_lt halloc2 hv.hnSliceVal).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : r.wValLane ≤ r.w)))
    | exact (Nat.le_add_left _ _).trans_lt hfit2
    | exact hfit2
    | exact ⟨B, hv, by omega, by omega, by omega⟩

/-- Opaque full-root split subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def splitFullRootLayoutOpProg
    (x : BTreeSliceRef × ((ℕ × ℕ) × BTreeNode)) : Memory.Prog (ℕ × ℕ) :=
  splitFullRootLayoutBody x

private theorem realizesBounded_splitFullRootLayoutOp :
    RealizesBounded .exact splitFullRootLayoutOpProg
      (encode (α := BTreeSliceRef × ((ℕ × ℕ) × BTreeNode))) (encode (α := ℕ × ℕ))
      SplitFullRootLayoutPre (fun _ _ => 0) := by
  unfold splitFullRootLayoutOpProg
  exact realizesBounded_splitFullRootLayoutBody

private theorem splitFullRootLayoutOpProg_eq (r : BTreeSliceRef)
    (alloc root : ℕ) (rootNd : BTreeNode) :
    splitFullRootLayoutOpProg (r, ((alloc, root), rootNd)) =
      (splitNodeLayoutOpProg (((r.fpBits + 2, r.wValLane), r.tMin), rootNd) >>= fun sp =>
       writeSplitFourLayoutProg (r, (((alloc, sp.1), (alloc + 1, sp.2.2)),
         ((root, ⟨2, sp.2.1, alloc + ((alloc + 1) <<< r.wValLane)⟩), alloc + 2))) >>= fun _ =>
       pure (alloc + 2, root)) := by
  unfold splitFullRootLayoutOpProg splitFullRootLayoutBody
  simp only [pure_bind]

private theorem rwConfined_splitFullRootLayoutOp {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w alloc root : ℕ} {rootNd : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (halloc2 : alloc + 2 ≤ B.nSlice) (hrt : root < alloc) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (splitFullRootLayoutOpProg (r, ((alloc, root), rootNd))) := by
  rw [splitFullRootLayoutOpProg_eq]
  refine Memory.RWConfined.bind_same rwConfined_splitNodeLayoutOpProg ?_
  refine Memory.RWConfined.bind_same ?_ (Memory.RWConfined.pure _)
  exact rwConfined_writeSplitFourLayoutProg hv (by omega) (by omega) (by omega)

/-- Precondition for `ensureAndSplitRootLayoutProg` (`d = r`). -/
@[expose] def EnsureRootLayoutPre (w : ℕ) (r : BTreeSliceRef) (s : Memory.State) : Prop :=
  ∃ B sl mf,
    r.Valid B w ∧
    r.MemRep B.nSlice sl s.mem ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
    sl.alloc + hMaxBTree + 2 ≤ B.nSlice

/-- Parameter-free `splitRootIfFull ∘ ensureRootSlice` on `BTreeSliceRef`, returning
`(alloc1, root1)`. -/
def ensureAndSplitRootLayoutProg (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let hdr ← readSliceHeaderLayoutProg r
  let z0 ← pure 0
  if hdr.1 = z0 then
    initEmptyRootLayoutOpProg r
  else do
    let rootNd ← readBTreeNodeLayoutProg (r, hdr.2)
    let cnt ← pure (rootNd.metaWord / 2)
    let fullCnt ← pure (2 * r.tMin - 1)
    if cnt = fullCnt then
      splitFullRootLayoutOpProg (r, (hdr, rootNd))
    else
      pure hdr

private theorem ensureRoot_empty_tree {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    (sl : BTreeSlice) (hv : r.Valid B w) :
    let sl1 : BTreeSlice := ⟨1, 0, Function.update sl.nodes 0 ⟨1, 0, 0⟩⟩
    ∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) (fun _ => none) T1 := by
  have ht3 := hv.htMin
  refine ⟨.leaf 0 0, rfl, by simp [BTreeTree.height], ?_, ?_⟩
  · simp [metaCount]
    omega
  · dsimp only [ValidSubtree]
    rw [Function.update_self]
    exact ⟨by omega, rfl, by omega, by positivity, by positivity,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), rfl⟩⟩

private theorem ensureRoot_empty_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    (sl : BTreeSlice) {s : Memory.State} (hv : r.Valid B w) (hns : 1 ≤ B.nSlice) :
    let prog := initEmptyRootLayoutOpProg r
    let sl1 : BTreeSlice := ⟨1, 0, Function.update sl.nodes 0 ⟨1, 0, 0⟩⟩
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 46 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) (fun _ => none) T1) ∧
    r.NodeEntryFrame B 1 s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  have ht3 := hv.htMin
  have hm_cap := hv.hmetaCap
  have h1_meta : (1 : ℕ) < 2 ^ r.wMeta := by omega
  set wN := writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩)
  set wH := writeSliceHeaderLayoutProg (r, (1, 0))
  set s1 := (Memory.spec 0).clientState s wN
  obtain ⟨_, hselfN, hothN, houtN⟩ := writeBTreeNodeLayout_memRep (u := 0) (nd := ⟨1, 0, 0⟩) hv hns
    h1_meta (Nat.two_pow_pos _) (Nat.two_pow_pos _) (s := s)
  have hnodes_s1 : ∀ u < 1,
      r.rdNode s1.mem (r.nodeBase + u) = Function.update sl.nodes 0 ⟨1, 0, 0⟩ u := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    simpa [Function.update_self] using hselfN
  obtain ⟨_, hrepH, hhefH, houtH⟩ :=
    writeSliceHeaderLayout_memRep (newA := 1) (newR := 0) hv hns (by omega) hnodes_s1 (s := s1)
  have hrw := rwConfined_initEmptyRootLayoutOp hv hns (s := s)
  rw [initEmptyRootLayoutOpProg_eq] at hrw
  dsimp only
  rw [initEmptyRootLayoutOpProg_eq, clientState_bind, clientState_bind,
    StateTransitionSpec.clientState_pure, clientResult_bind, clientResult_bind,
    StateTransitionSpec.clientResult_pure]
  have hmc : memoryCost (writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩) >>= fun _ =>
      writeSliceHeaderLayoutProg (r, (1, 0)) >>= fun _ => pure (1, 0)) s ≤ 46 := by
    simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change memoryCost wN s + (memoryCost wH s1 + memoryCost (pure (1, 0)) _) ≤ 46
    rw [memoryCost_writeBTreeNodeLayout, memoryCost_writeSliceHeaderLayout, memoryCost_pure]
    omega
  exact ⟨hrw.frontier_eq (w := 0), rfl, hmc, hrw, hrepH, ensureRoot_empty_tree sl hv,
    BTreeSliceRef.NodeEntryFrame.of_hdrOut hv (fun i hi hor => hothN i hi (by omega)) houtH,
    fun i hi h1 h2 => (hhefH i hi h1 h2).trans (hv.rdHdr_congr_of_nodeOut hi houtN),
    fun _ ha => hrw.mem_eq_of_not_mem (w := 0) ha⟩

private theorem splitFullRoot_newRootNd_lt {r : BTreeSliceRef} {B : BTreePoolBounds} {w alloc : ℕ}
    (hv : r.Valid B w) (halloc_val : alloc + 1 < 2 ^ r.wValLane) {sep : ℕ}
    (hsep_lt : sep < 2 ^ (r.fpBits + 2)) :
    let newRootNd : BTreeNode := ⟨2, sep, alloc + ((alloc + 1) <<< r.wValLane)⟩
    newRootNd.metaWord < 2 ^ r.wMeta ∧
    newRootNd.keysWord < 2 ^ r.wKeys ∧
    newRootNd.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  have hm_cap := hv.hmetaCap
  have hwK := hv.hwKeys
  have hwV := hv.hwVals
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · refine hsep_lt.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    rw [hwK]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [hwV]
    exact (rootValsWord_lt halloc_val).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

private theorem splitFullRoot_setup {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hrt : T.rootIdx = sl.root)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
    let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
    sl.root < sl.alloc ∧
    sl.alloc + 1 < 2 ^ r.wValLane ∧
    sp.left.metaWord < 2 ^ r.wMeta ∧ sp.left.keysWord < 2 ^ r.wKeys ∧
    sp.left.valsWord < 2 ^ r.wVals ∧ sp.sep < 2 ^ (r.fpBits + 2) ∧
    sp.right.metaWord < 2 ^ r.wMeta ∧ sp.right.keysWord < 2 ^ r.wKeys ∧
    sp.right.valsWord < 2 ^ r.wVals ∧
    newRootNd.metaWord < 2 ^ r.wMeta ∧ newRootNd.keysWord < 2 ^ r.wKeys ∧
    newRootNd.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  obtain ⟨hrt_lt, _, _, _, hk_rt, hv_rt, _⟩ :=
    validSubtree_root_bounds_gen (by omega) hv.hmetaCap hhi hT
  rw [hrt] at hrt_lt hk_rt hv_rt
  have halloc_val : sl.alloc + 1 < 2 ^ r.wValLane := by
    have : sl.alloc + 1 < B.nSlice := by
      simp only [hMaxBTree_eq] at halloc
      omega
    exact this.trans hv.hnSliceVal
  obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ := splitFullNode_bits_lt_gen hv
    (by simpa only [hv.hwKeys] using hk_rt) (by simpa only [hv.hwVals] using hv_rt)
  obtain ⟨hm3, hk3, hv3⟩ := splitFullRoot_newRootNd_lt hv halloc_val hsep_lt
  exact ⟨hrt_lt, halloc_val, hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV, hm3, hk3, hv3⟩

private theorem ensureRoot_split_eval (r : BTreeSliceRef) (alloc root : ℕ) (nd : BTreeNode)
    (s : Memory.State) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin nd
    let newRootNd : BTreeNode := ⟨2, sp.sep, alloc + ((alloc + 1) <<< r.wValLane)⟩
    let w4 := writeSplitFourLayoutProg (r,
      (((alloc, sp.left), (alloc + 1, sp.right)), ((root, newRootNd), alloc + 2)))
    let prog := splitFullRootLayoutOpProg (r, ((alloc, root), nd))
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s w4 ∧
    (Memory.spec 0).clientResult s prog = (alloc + 2, root) ∧
    memoryCost prog s = memoryCost w4 s := by
  have hsp_cs := clientState_splitNodeLayoutOpProg
    (((r.fpBits + 2, r.wValLane), r.tMin), nd) s
  have hsp_res := clientResult_splitNodeLayoutOpProg r.fpBits r.wValLane r.tMin nd s
  refine ⟨?_, ?_, ?_⟩
  · rw [splitFullRootLayoutOpProg_eq, clientState_bind, hsp_cs, hsp_res, clientState_bind,
      StateTransitionSpec.clientState_pure]
  · rw [splitFullRootLayoutOpProg_eq, clientResult_bind, hsp_cs, hsp_res, clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  · rw [splitFullRootLayoutOpProg_eq]
    simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [memoryCost_splitNodeLayoutOpProg, hsp_cs, hsp_res, memoryCost_pure, add_zero, zero_add]

private theorem ensureRoot_split_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1) :
    let prog := splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root))
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin sl
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 40 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    sl1.alloc + hMaxBTree ≤ B.nSlice ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
    r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  obtain ⟨hrt_lt, halloc_val, hlM, hlK, hlV, _, hrM, hrK, hrV, hm3, hk3, hv3⟩ :=
    splitFullRoot_setup hv hrt hT halloc
  obtain ⟨_, ha1_le, hrt1, T1, hT1_rt, hT1_nf, hT1_ht, _, hv1⟩ :=
    splitRootIfFull_spec hv.htMin ha_pos halloc_val hrt hT
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
  let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
  obtain ⟨hfr4, hmc4, _, hrep4, hnf4, hhef4, hout4⟩ := threeNodeWrites_and_alloc_layout
    (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
    (nd1 := sp.left) (nd2 := sp.right) (nd3 := newRootNd) hv hrep (by omega) (by omega)
    (by omega) (by omega) (fun v hv => by omega) hlM hlK hlV hrM hrK hrV hm3 hk3 hv3 (s := s)
  set sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin sl
  have hsl1_def : sl1 = ⟨sl.alloc + 2, sl.root,
      Function.update (Function.update (Function.update sl.nodes sl.alloc sp.left)
        (sl.alloc + 1) sp.right) sl.root newRootNd⟩ := by
    simp only [sl1, splitRootIfFull, hfull, beq_self_eq_true, ↓reduceIte, mkNodeMeta,
      Bool.false_eq_true, zero_add, mul_one]
    rfl
  have hrw_op := rwConfined_splitFullRootLayoutOp (root := sl.root)
    (rootNd := sl.nodes sl.root) (s := s) hv (by omega) hrt_lt
  obtain ⟨h_cs, h_res, h_mc⟩ := ensureRoot_split_eval r sl.alloc sl.root (sl.nodes sl.root) s
  rw [writeSplitFourLayoutProg_eq] at h_cs h_mc
  rw [hmc4] at h_mc
  dsimp only
  rw [h_cs, h_res]
  rw [hsl1_def] at ha1_le hrt1 hT1_rt hT1_nf hv1 ⊢
  exact ⟨hfr4, rfl, by omega, hrw_op, hrep4, by omega, ⟨T1, hT1_rt, by omega, hT1_nf, hv1⟩, hnf4,
    fun i hi h1 _ => hhef4 i hi h1 (by simp), hout4⟩

private theorem ensureAndSplitRoot_rw {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s (ensureAndSplitRootLayoutProg r) := by
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have hrwH := (rwConfined_readSliceHeaderLayout (s := s) hv.w_pos hv.hhdrIdx).mono subH
    (Set.empty_subset (r.ownedSet B))
  unfold ensureAndSplitRootLayoutProg
  refine Memory.RWConfined.bind_same hrwH ?_
  rw [clientState_readSliceHeaderLayout, clientResult_readSliceHeaderLayout hrep]
  rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
  · simpa only [pure_bind, ha0, ↓reduceIte] using rwConfined_initEmptyRootLayoutOp hv (by omega)
  · have ha_ne : sl.alloc ≠ 0 := by omega
    have hrt_lt := root_lt_alloc_of_valid hv hrt hT
    have hrwN := (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hrt_lt.trans_le hrep.1)
      hv.hnodeRange).mono subN (Set.empty_subset (r.ownedSet B))
    simp only [pure_bind, ha_ne, ↓reduceIte]
    refine Memory.RWConfined.bind_same hrwN ?_
    rw [clientState_readBTreeNodeLayout, clientResult_readBTreeNodeLayout hrt_lt hrep]
    exact Memory.RWConfined.ite
      (fun _ => rwConfined_splitFullRootLayoutOp hv (by omega) hrt_lt)
      (fun _ => Memory.RWConfined.pure _)

private theorem ensureRoot_nonfull_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_T : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord ≠ 2 * r.tMin - 1) :
    let prog := readSliceHeaderLayoutProg r >>= fun hdr =>
      if hdr.1 = 0 then initEmptyRootLayoutOpProg r
      else readBTreeNodeLayoutProg (r, hdr.2) >>= fun rootNd =>
        if rootNd.metaWord / 2 = 2 * r.tMin - 1 then splitFullRootLayoutOpProg (r, (hdr, rootNd))
        else pure hdr
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    r.MemRep B.nSlice sl1 s.mem ∧
    sl1.alloc + hMaxBTree ≤ B.nSlice ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) := by
  have ha_ne : sl.alloc ≠ 0 := by omega
  have hens : ensureRootSlice sl = sl := by
    unfold ensureRootSlice
    simp [ha_ne]
  have hrt_lt := root_lt_alloc_of_valid hv hrt hT
  have hlt : metaCount (sl.nodes sl.root).metaWord < 2 * r.tMin - 1 := by
    have hhi : 2 ^ r.fpBits - 1 < 2 ^ r.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    have hrb :=
      (validSubtree_root_bounds_gen (Nat.le_trans (by decide) hv.two_le_tMin)
        hv.hmetaCap hhi hT).2.1
    rw [hrt] at hrb
    omega
  have hsl1_eq : splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) = sl := by
    simp [hens, splitRootIfFull, hfull]
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
  have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
  have hmc_if : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
  rw [hsl1_eq]
  refine ⟨?_, ?_, ?_, hrep, by omega, ⟨T, hrt, hht_T.le, hlt, hT⟩⟩
  · rw [clientState_bind, hcsH, hresH, ite_eq_right ha_ne, clientState_bind, hcsN, hresN,
      hmc_if, ite_eq_right hfull]
    rfl
  · rw [clientResult_bind, hcsH, hresH, ite_eq_right ha_ne, clientResult_bind, hcsN, hresN,
      hmc_if, ite_eq_right hfull]
    rfl
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readSliceHeaderLayout,
      hcsH, hresH, ite_eq_right ha_ne, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
      memoryCost_readBTreeNodeLayout, hcsN, hresN, hmc_if, ite_eq_right hfull, memoryCost_pure]
    omega

private theorem ensureAndSplitRoot_empty_eval {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha0 : sl.alloc = 0) (hns : 1 ≤ B.nSlice) :
    (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r) =
      (Memory.spec 0).clientState s (initEmptyRootLayoutOpProg r) ∧
    (Memory.spec 0).clientResult s (ensureAndSplitRootLayoutProg r) = (1, 0) ∧
    memoryCost (ensureAndSplitRootLayoutProg r) s ≤ 50 := by
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hmcH := memoryCost_readSliceHeaderLayout r s
  obtain ⟨_, hresE, hmcE, _⟩ := ensureRoot_empty_spec sl hv hns (s := s)
  unfold ensureAndSplitRootLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · rw [clientState_bind, hcsH, hresH, ite_eq_left ha0]
  · rw [clientResult_bind, hcsH, hresH, ite_eq_left ha0]
    exact hresE
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hmcH, hcsH, hresH, ite_eq_left ha0]
    omega

private theorem ensureAndSplitRoot_full_eval {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_T : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1) :
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin sl
    (Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r) =
      (Memory.spec 0).clientState s
        (splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root))) ∧
    (Memory.spec 0).clientResult s (ensureAndSplitRootLayoutProg r) = (sl1.alloc, sl1.root) ∧
    memoryCost (ensureAndSplitRootLayoutProg r) s ≤ 50 := by
  have ha_ne : sl.alloc ≠ 0 := by omega
  have hrt_lt := root_lt_alloc_of_valid hv hrt hT
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hmcH := memoryCost_readSliceHeaderLayout r s
  have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
  have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
  obtain ⟨_, hresS, hmcS, _⟩ := ensureRoot_split_spec hv hrep ha_pos hrt hht_T hT halloc hfull
    (s := s)
  have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
  unfold ensureAndSplitRootLayoutProg
  dsimp only
  simp only [pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · rw [clientState_bind, hcsH, hresH, ite_eq_right ha_ne, clientState_bind, hcsN, hresN,
      hm_div, ite_eq_left hfull]
  · rw [clientResult_bind, hcsH, hresH, ite_eq_right ha_ne, clientResult_bind, hcsN, hresN,
      hm_div, ite_eq_left hfull]
    exact hresS
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hmcH, hcsH, hresH, ite_eq_right ha_ne,
      ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeLayout,
      hcsN, hresN, hm_div, ite_eq_left hfull]
    omega

/-- Full specification of `ensureAndSplitRootLayoutProg` (frontier-free for `realize`). -/
theorem ensureAndSplitRootLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    sl1.alloc + hMaxBTree ≤ B.nSlice ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
    r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  have hrw_all := ensureAndSplitRoot_rw hv hrep hsl halloc (s := s)
  rcases hsl with ⟨ha0, rfl⟩ | ⟨ha_pos, T, hrt, hht_T, hT⟩
  · have hns : 1 ≤ B.nSlice := by omega
    have hne0 : 0 ≠ 2 * r.tMin - 1 := by
      have := hv.htMin
      omega
    have hsl1_eq : splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) =
        { alloc := 1, root := 0, nodes := Function.update sl.nodes 0 ⟨1, 0, 0⟩ } := by
      simp [ensureRootSlice, splitRootIfFull, ha0, mkNodeMeta, metaCount, hne0]
    obtain ⟨hfrE, _, _, _, hrepE, hTE, hnfE, hhefE, houtE⟩ :=
      ensureRoot_empty_spec sl hv hns (s := s)
    obtain ⟨h_cs, h_res, hmc_all⟩ := ensureAndSplitRoot_empty_eval hv hrep ha0 hns (s := s)
    rw [hsl1_eq]
    dsimp only
    rw [h_cs]
    exact ⟨hfrE, h_res, hmc_all, hrw_all, hrepE, by omega, hTE, hnfE, hhefE, houtE⟩
  · by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · have ha_ne : sl.alloc ≠ 0 := by omega
      have hens : ensureRootSlice sl = sl := by
        unfold ensureRootSlice
        simp [ha_ne]
      obtain ⟨hfrS, _, _, _, hrepS, ha1_le, hTS, hnfS, hhefS, houtS⟩ :=
        ensureRoot_split_spec hv hrep ha_pos hrt hht_T hT halloc hfull (s := s)
      obtain ⟨h_cs, h_res, hmc_all⟩ :=
        ensureAndSplitRoot_full_eval hv hrep ha_pos hrt hht_T hT halloc hfull (s := s)
      rw [hens]
      dsimp only
      rw [h_cs]
      exact ⟨hfrS, h_res, hmc_all, hrw_all, hrepS, ha1_le, hTS, hnfS, hhefS, houtS⟩
    · obtain ⟨hst, hres, hmc, hrep', ha1_le, hT1⟩ :=
        ensureRoot_nonfull_spec hv hrep ha_pos hrt hht_T hT halloc hfull (s := s)
      unfold ensureAndSplitRootLayoutProg
      simp only [pure_bind]
      refine ⟨by rw [hst], hres, hmc, hrw_all, by rwa [hst], ha1_le, hT1,
        fun _ _ _ => by rw [hst], fun _ _ _ _ => by rw [hst], fun _ _ => by rw [hst]⟩

private theorem initEmptyRoot_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) (hns : 1 ≤ B.nSlice) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initEmptyRootLayoutOpProg r)) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s (initEmptyRootLayoutOpProg r)) := by
  have hm_cap := hv.hmetaCap
  have := hv.htMin
  have h1 : (1 : ℕ) < 2 ^ r.wMeta := by omega
  have ftN := framedTriple_writeBTreeNodeLayout (u := 0) (nd := ⟨1, 0, 0⟩) hv hwf hfr hns h1
    (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  have ftAll : Memory.FramedTriple w s (initEmptyRootLayoutOpProg r) (12 + (8 + 0))
      (r.ownedSet B) fun _ t => Memory.WellFormed w t := by
    rw [initEmptyRootLayoutOpProg_eq]
    refine Memory.FramedTriple.call ftN subN fun _ t1 ⟨ht1_nd, _, hwf1⟩ hm1 => ?_
    have ftH := framedTriple_writeSliceHeaderLayout (newR := 0) hv hwf1 (hfr.trans hm1.1) hns
      (Nat.zero_le _) (nodes := fun _ => ⟨1, 0, 0⟩) fun u hu => by
        obtain rfl : u = 0 := by omega
        exact ht1_nd
    exact Memory.FramedTriple.call ftH subH fun _ _ h _ => Memory.FramedTriple.pure h.2.2
  obtain ⟨hvh, _, _, hwf'⟩ := framedTriple_iff_realization.mp ftAll
  exact ⟨hvh, hwf'⟩

private theorem splitFullRoot_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    (sl : BTreeSlice) {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrt : T.rootIdx = sl.root)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice) :
    let prog := splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  obtain ⟨_, _, hlM, hlK, hlV, _, hrM, hrK, hrV, hm3, hk3, hv3⟩ :=
    splitFullRoot_setup hv hrt hT halloc
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
  dsimp only
  rw [splitFullRootLayoutOpProg_eq, splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure,
    pure_bind, writeSplitFourLayoutProg_eq]
  obtain ⟨hvh4, hwf4⟩ := threeNodeWrites_and_alloc_layout_validHistory hv hwf hfr
    (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
    (nd1 := sp.left) (nd2 := sp.right)
    (nd3 := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩)
    (by omega) (by omega) (by omega) (by omega) hlM hlK hlV hrM hrK hrV hm3 hk3 hv3
  refine ⟨(validHistory_bind' w _ _ _).mpr ⟨hvh4, trivial⟩, ?_⟩
  rw [clientState_bind, StateTransitionSpec.clientState_pure]
  exact hwf4

theorem ensureAndSplitRootLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + hMaxBTree + 2 ≤ B.nSlice) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (ensureAndSplitRootLayoutProg r)) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)) := by
  have ftH := framedTriple_readSliceHeaderLayout hv hfr hrep
  obtain ⟨hvhH, _, _, hresH, hcsH⟩ := framedTriple_iff_realization.mp ftH
  unfold ensureAndSplitRootLayoutProg
  rw [validHistory_bind', hcsH, hresH]
  rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
  · have h_init := initEmptyRoot_validHistory hv hwf hfr (by omega)
    simp only [pure_bind]
    rw [clientState_bind, hcsH, hresH, ite_eq_left ha0]
    exact ⟨⟨hvhH, h_init.1⟩, h_init.2⟩
  · have hrt_lt := root_lt_alloc_of_valid hv hrt hT
    have ha_ne : sl.alloc ≠ 0 := by omega
    have ftN := framedTriple_readBTreeNodeLayout hv hfr hrt_lt hrep
    obtain ⟨hvhN, _, _, hresN, hcsN⟩ := framedTriple_iff_realization.mp ftN
    simp only [pure_bind]
    rw [ite_eq_right ha_ne, validHistory_bind', hcsN, hresN, clientState_bind, hcsH, hresH,
      ite_eq_right ha_ne, clientState_bind, hcsN, hresN]
    have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
    by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · have hsp := splitFullRoot_validHistory sl hv hwf hfr hrt hT halloc
      rw [hm_div, ite_eq_left hfull]
      exact ⟨⟨hvhH, hvhN, hsp.1⟩, hsp.2⟩
    · rw [hm_div, ite_eq_right hfull]
      exact ⟨⟨hvhH, hvhN, trivial⟩, hwf⟩

theorem realizesBounded_ensureAndSplitRootLayout :
    RealizesBounded .exact ensureAndSplitRootLayoutProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      EnsureRootLayoutPre (fun _ _ => 0) := by
  unfold ensureAndSplitRootLayoutProg
  have hrh := realizesBounded_readSliceHeaderLayout
  have hie := realizesBounded_initEmptyRootLayoutOp
  have hrn := realizesBounded_readBTreeNodeLayout
  have hsr := realizesBounded_splitFullRootLayoutOp
  realize
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hsl, halloc⟩ := h
    rcases hv.hwEq with rfl
    have hcsH := clientState_readSliceHeaderLayout d s
    have hresH := clientResult_readSliceHeaderLayout hrep
    simp only [hcsH, hresH] at *
    rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
    · first
      | exact ⟨B, hv⟩
      | exact ⟨B, hv, by omega⟩
      | omega
    · have hhi : 2 ^ d.fpBits - 1 < 2 ^ d.fpBits := Nat.sub_lt (Nat.two_pow_pos _) one_pos
      obtain ⟨hrt_lt, hcnt_le, _, _, _, _, _⟩ :=
        validSubtree_root_bounds_gen (Nat.le_trans (by decide) hv.two_le_tMin)
          hv.hmetaCap hhi hT
      rw [hrt] at hrt_lt hcnt_le
      have hcsN := clientState_readBTreeNodeLayout (d, sl.root) s
      have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
      simp only [hcsN, hresN] at *
      try dsimp only [SplitFullRootLayoutPre]
      have h2t_pos : 1 ≤ 2 * d.tMin := by
        have := hv.htMin
        omega
      first
      | exact (by decide : (2 : ℕ) ≠ 0)
      | exact h2t_pos
      | exact hv.two_lt_pow_w
      | exact hv.fits_two_tMin
      | exact ⟨B, hv⟩
      | exact ⟨B, hv, by omega⟩

/-- Precondition for `ensureAndSplitRootGenProg` (`d = ((cp, base), sIdx)`). -/
@[expose] def EnsureRootGenPre (w : ℕ) :
    (WhpCoreParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, base), sIdx), s =>
    ∃ c U V w₀ n_max insCount sl mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      sIdx < 3 * numBucketsWhp n_max ∧
      insCount ≤ 8 * (slabScale n_max) ^ 12 ∧
      BTreeSliceMemRep base c U V w₀ n_max sIdx sl s.mem ∧
      ValidWhpSlice n_max insCount sl mapFn

/-- Parameter-free `splitRootIfFull ∘ ensureRootSlice` (`d = ((cp, base), sIdx)`), delegating to
`whpBTreeSliceRefProg` and `ensureAndSplitRootLayoutProg`. -/
@[irreducible] def ensureAndSplitRootGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cp, base), sIdx) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    ensureAndSplitRootLayoutProg r

private theorem ensureAndSplitRootGen_bkt_and_out {c U V w n_max base sIdx : ℕ}
    {m₁ m₂ : ℕ → ℕ} (hth : whpThreshold c ≤ n_max)
    (hhef : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).HdrEntryFrame
      (whpBTreePoolBounds n_max) true m₁ m₂)
    (hout : ∀ a, a ∉ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).ownedSet
      (whpBTreePoolBounds n_max) → m₂ a = m₁ a) :
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m₂ idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m₁ idx) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) →
      m₂ a = m₁ a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hFb, hBp, hBa, hPfs, hPo, hBtM, hBtK, hBtV, hTc0, _⟩ :=
    largeOffsetChain c U V w n_max
  refine ⟨fun idx hidx h1 h2 => ?_, fun a ha => ?_⟩
  · have := hhef idx (by dsimp [whpBTreePoolBounds]; exact hidx)
      (by dsimp [whpBTreeSliceRef]; exact h1) (fun _ => by dsimp [whpBTreeSliceRef]; omega)
    dsimp only [BTreeSliceRef.rdHdr, whpBTreeSliceRef] at this
    rwa [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth] at this
  · refine hout a fun hmem => ?_
    simp only [BTreeSliceRef.ownedSet, Set.mem_union] at hmem
    rcases hmem with hhdr | hnode
    · dsimp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, whpBTreeSliceRef,
        whpBTreePoolBounds] at hhdr
      rw [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth] at hhdr
      simp only [Set.mem_Ico] at hhdr
      omega
    · refine whp_nodeOwned_outside hth ?_ hnode
      rcases ha with h | ⟨_, _⟩ | h <;> [exact Or.inl (by omega); exact Or.inl (by omega);
        exact Or.inr (by omega)]

private theorem ensureRoot_split_alloc_le {c n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (sl : BTreeSlice) :
    (splitRootIfFull (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (ensureRootSlice sl)).alloc ≤ sl.alloc + 2 := by
  have ht8 := eight_le_tMinWhp hth
  by_cases h0 : sl.alloc = 0
  · simp only [splitRootIfFull, ensureRootSlice, h0, ↓reduceIte, Function.update_self,
      metaCount_mkNodeMeta, beq_iff_eq]
    split_ifs
    · omega
    · dsimp only; omega
  · simp only [splitRootIfFull, ensureRootSlice, beq_iff_eq, h0, ↓reduceIte]
    split_ifs
    · dsimp only; omega
    · omega

private theorem whpBTreeSliceRef_params {c n_max : ℕ} (U V w base sIdx : ℕ)
    (hth : whpThreshold c ≤ n_max) :
    let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
    r.fpBits = fpBitsWhp n_max ∧ r.wValLane = valLaneBitsWhp n_max ∧ r.tMin = tMinWhp n_max :=
  ⟨by simp only [whpBTreeSliceRef, wp_large_fpBits hth],
   by simp only [whpBTreeSliceRef, wp_large_wVal hth],
   by simp only [whpBTreeSliceRef, wp_large_tMin hth]⟩

theorem ensureAndSplitRootGenProg_spec {c U V w n_max base sIdx insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn) :
    let prog := ensureAndSplitRootGenProg ((mkWhpCoreParams c U V w n_max, base), sIdx)
    let sl1 := splitRootIfFull (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx sl1 s'.mem ∧
    sl1.alloc + hMaxBTree < nSliceWhp n_max ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * tMinWhp n_max - 1 ∧
      ValidSubtree true (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        sl1.alloc sl1.nodes 0 (2 ^ fpBitsWhp n_max - 1) mapFn T1) ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  obtain ⟨hr_val, hr_rep, hr_sl, _, hend⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep
    (Nat.two_pow_pos _ : 0 < 2 ^ fpBitsWhp n_max)
  have halloc_old := (hv.alloc_and_height_lt hth hins).1
  have halloc : sl.alloc + hMaxBTree + 2 ≤ (whpBTreePoolBounds n_max).nSlice := by
    dsimp [whpBTreePoolBounds]; omega
  obtain ⟨hfr, hres, hmc, _, hrep', _, hT1, hnf, hhef, hout⟩ :=
    ensureAndSplitRootLayoutProg_spec hr_val hr_rep hr_sl halloc (s := s)
  obtain ⟨hbm, hout'⟩ := ensureAndSplitRootGen_bkt_and_out hth hhef hout
  unfold ensureAndSplitRootGenProg; dsimp only; rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  have hsl1_le := ensureRoot_split_alloc_le hth sl
  obtain ⟨hfp_r, hwv_r, htm_r⟩ := whpBTreeSliceRef_params U V w base sIdx hth
  rw [hfp_r, hwv_r, htm_r] at hres hT1
  refine ⟨hfr, hres, hmc, fun ⟨hwf, hf⟩ => (ensureAndSplitRootLayout_validHistory hr_val hwf
    (hend.trans hf) hr_rep hr_sl halloc).1, ?_, by omega, hT1,
    fun _ hsIdx' hne _ hr₂ => whp_other_slice_memRep henv hsIdx' hne ?_ hhef hnf hr₂,
    hbm, hout'⟩
  · refine (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
      (sIdx := sIdx) hth).mpr ?_
    simpa only [hfp_r, hwv_r, htm_r, whpBTreePoolBounds, wp_large_nSlice hth] using hrep'
  · simpa only [whpBTreePoolBounds] using hrep'.1

private theorem EnsureRootGenPre.toLayout {w base sIdx : ℕ} {cp : WhpCoreParams}
    {s : Memory.State} (h : EnsureRootGenPre w ((cp, base), sIdx) s) :
    (WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp) ∧
    EnsureRootLayoutPre w ((Memory.spec 0).clientResult s (whpBTreeSliceRefProg ((cp, base), sIdx)))
      ((Memory.spec 0).clientState s (whpBTreeSliceRefProg ((cp, base), sIdx))) := by
  obtain ⟨c, U, V, _, n_max, insCount, sl, mapFn, henv, rfl, hsIdx, hins, hrep, hv⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  obtain ⟨hr_val, hr_rep, hr_sl, _, _⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep
    (Nat.two_pow_pos _ : 0 < 2 ^ fpBitsWhp n_max)
  have halloc_old := (hv.alloc_and_height_lt hth hins).1
  rw [whpBTreeSliceRefProg_eq_pure, StateTransitionSpec.clientState_pure (D := Memory.spec 0),
    StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
  exact ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, by simpa [wp_large_M hth] using hsIdx⟩,
    ⟨whpBTreePoolBounds n_max, sl, mapFn, hr_val, hr_rep, hr_sl,
      by dsimp [whpBTreePoolBounds]; omega⟩⟩

theorem realizes_ensureAndSplitRootGen :
    Realizes .exact ensureAndSplitRootGenProg
      (encode (α := (WhpCoreParams × ℕ) × ℕ)) (encode (α := ℕ × ℕ))
      EnsureRootGenPre (fun _ _ => 0) := by
  have hb : RealizesBounded .exact ensureAndSplitRootGenProg
      (encode (α := (WhpCoreParams × ℕ) × ℕ)) (encode (α := ℕ × ℕ))
      EnsureRootGenPre (fun _ _ => 0) := by
    unfold ensureAndSplitRootGenProg
    realize [realizesBounded_whpBTreeSliceRef, realizesBounded_ensureAndSplitRootLayout]
    all_goals
      rcases d with ⟨⟨cp, base⟩, sIdx⟩
      have hu := EnsureRootGenPre.toLayout h
      first | exact hu.1.1 | exact hu.1.2 | exact hu.2
  exact hb.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
