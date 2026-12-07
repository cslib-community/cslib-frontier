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
import CslibFrontier.Tactic.Realize

/-!
# Shared Node-Split Primitives and Opaque Layout Call Wrappers

Provides layout-generalized bit-width bounds on `splitFullNode`, the 3-node + `alloc` frame
theorems (`threeNodeWrites_and_alloc_layout`, `threeNodeWrites_and_alloc_layout_validHistory`),
and `@[irreducible]` call wrappers (`writeNodeLayoutOpProg`, `splitNodeLayoutOpProg`,
`wordInsertOpProg`, `writeSplitFourLayoutProg`) shared across root-split, proactive-split
descent, and leaf insertion.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

theorem splitFullNode_bits_lt_gen {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {nd : BTreeNode} (hv : r.Valid B w)
    (hk : nd.keysWord < 2 ^ r.wKeys) (hvW : nd.valsWord < 2 ^ r.wVals) :
    let res := splitFullNode r.fpBits r.wValLane r.tMin nd
    res.left.metaWord < 2 ^ r.wMeta ∧
    res.left.keysWord < 2 ^ r.wKeys ∧
    res.left.valsWord < 2 ^ r.wVals ∧
    res.sep < 2 ^ (r.fpBits + 2) ∧
    res.right.metaWord < 2 ^ r.wMeta ∧
    res.right.keysWord < 2 ^ r.wKeys ∧
    res.right.valsWord < 2 ^ r.wVals := by
  have ht3 := hv.htMin
  have hmeta_cap := hv.hmetaCap
  have hwK := hv.hwKeys
  have hwV := hv.hwVals
  have hsep_lt : laneGet (r.fpBits + 2) nd.keysWord (r.tMin - 1) < 2 ^ (r.fpBits + 2) := by
    rw [laneGet_eq_div_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have htake {wL m x : ℕ} (hm : m ≤ 2 * r.tMin) :
      wordTakeLow wL m x < 2 ^ (2 * r.tMin * wL) :=
    (wordTakeLow_lt wL m x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right wL hm))
  have hdk_lt : wordDropLow (r.fpBits + 2) r.tMin nd.keysWord < 2 ^ r.wKeys := by
    rw [wordDropLow_eq_div]
    exact (Nat.div_le_self _ _).trans_lt hk
  have hdv_lt : wordDropLow r.wValLane r.tMin nd.valsWord < 2 ^ r.wVals := by
    rw [wordDropLow_eq_div]
    exact (Nat.div_le_self _ _).trans_lt hvW
  unfold splitFullNode mkNodeMeta
  rw [hwK, hwV]
  split_ifs
  all_goals
    dsimp only
    exact ⟨by omega, htake (by omega), htake (by omega), hsep_lt, by omega,
      by simpa only [← hwK] using hdk_lt, by simpa only [← hwV] using hdv_lt⟩

private theorem writeSliceAllocLayout_memRep {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w) (hnewA : newA ≤ B.nSlice)
    (hroot : r.rdHdr s.mem (r.hdrIdx + 1) = sl.root)
    (hnodes : ∀ u < newA, r.rdNode s.mem (r.nodeBase + u) = sl.nodes u) :
    let prog := writeSliceAllocLayoutProg (r, newA)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    r.MemRep B.nSlice ⟨newA, sl.root, sl.nodes⟩ s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.hdrOwnedSet B → s'.mem a = s.mem a := by
  have hw := hv.w_pos
  have hA_lt : newA < 2 ^ r.hdrBits := hnewA.trans_lt hv.hnSliceHdr
  have hrw := rwConfined_writeSliceAllocLayout (newA := newA) (s := s) hw hv.hhdrIdx
  have hout : ∀ a, a ∉ r.hdrOwnedSet B →
      ((Memory.spec 0).clientState s (writeSliceAllocLayoutProg (r, newA))).mem a = s.mem a :=
    fun _ ha => hrw.mem_eq_of_not_mem ha
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hnr := hv.hnodeRange
  refine ⟨hrw.frontier_eq, ⟨hnewA, ?_, ?_, fun u hu => ?_⟩, ?_, hout⟩
  · exact readPacked_writePacked_self _ _ _ s.mem r.hdrIdx hA_lt
  · exact (readPacked_writePacked_of_ne hw s.mem (by omega) newA).trans hroot
  · dsimp only at hu
    rw [hv.rdNode_congr_of_hdrOut (by omega) hout]
    exact hnodes u hu
  · exact fun i _ hne _ => readPacked_writePacked_of_ne hw s.mem hne newA

private theorem threeNodeWrites_rwConfined {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA idx1 idx2 idx3 : ℕ} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w)
    (hu1 : idx1 < B.nSlice) (hu2 : idx2 < B.nSlice) (hu3 : idx3 < B.nSlice) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog := by
  have hw := hv.w_pos
  have hnr := hv.hnodeRange
  have hhdr := hv.hhdrIdx
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hw hu1 hnr).mono subN subN) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hw hu2 hnr).mono subN subN) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_writeBTreeNodeLayout hw hu3 hnr).mono subN subN) ?_
  exact (rwConfined_writeSliceAllocLayout hw hhdr).mono subH subH

private theorem threeNodeWrites_aux_step {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA u : ℕ} {nd : BTreeNode} {st : Memory.State} {f : ℕ → BTreeNode}
    (hv : r.Valid B w) (hnewA_hi : newA ≤ B.nSlice)
    (hu : u < newA) (hm : nd.metaWord < 2 ^ r.wMeta) (hk : nd.keysWord < 2 ^ r.wKeys)
    (hvl : nd.valsWord < 2 ^ r.wVals)
    (hf : ∀ v < newA, r.rdNode st.mem (r.nodeBase + v) = f v) :
    let st' := (Memory.spec 0).clientState st (writeBTreeNodeLayoutProg ((r, u), nd))
    (∀ v < newA, r.rdNode st'.mem (r.nodeBase + v) = Function.update f u nd v) ∧
    (∀ i < B.totalNodes, (i < r.nodeBase ∨ r.nodeBase + newA ≤ i) →
      r.rdNode st'.mem i = r.rdNode st.mem i) ∧
    (∀ a, a ∉ r.nodeOwnedSet B → st'.mem a = st.mem a) := by
  have hnr := hv.hnodeRange
  obtain ⟨_, hself, hoth, hout⟩ :=
    writeBTreeNodeLayout_memRep hv (hu.trans_le hnewA_hi) hm hk hvl (s := st)
  refine ⟨fun v hv_lt => ?_, fun i hi hor => hoth i hi (by omega), hout⟩
  by_cases hvu : v = u
  · subst hvu
    simpa [Function.update_self] using hself
  · rw [Function.update_of_ne hvu]
    exact (hoth _ (by omega) (by omega)).trans (hf v hv_lt)

private theorem threeNodeWrites_aux_seq {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA idx1 idx2 idx3 : ℕ} {sl : BTreeSlice} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hcov : ∀ v < newA, v < sl.alloc ∨ v = idx1 ∨ v = idx2 ∨ v = idx3)
    (hm1 : nd1.metaWord < 2 ^ r.wMeta) (hk1 : nd1.keysWord < 2 ^ r.wKeys)
    (hv1 : nd1.valsWord < 2 ^ r.wVals)
    (hm2 : nd2.metaWord < 2 ^ r.wMeta) (hk2 : nd2.keysWord < 2 ^ r.wKeys)
    (hv2 : nd2.valsWord < 2 ^ r.wVals)
    (hm3 : nd3.metaWord < 2 ^ r.wMeta) (hk3 : nd3.keysWord < 2 ^ r.wKeys)
    (hv3 : nd3.valsWord < 2 ^ r.wVals) :
    let w1 := writeBTreeNodeLayoutProg ((r, idx1), nd1)
    let w2 := writeBTreeNodeLayoutProg ((r, idx2), nd2)
    let w3 := writeBTreeNodeLayoutProg ((r, idx3), nd3)
    let s1 := (Memory.spec 0).clientState s w1
    let s2 := (Memory.spec 0).clientState s1 w2
    let s3 := (Memory.spec 0).clientState s2 w3
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
    (∀ u < newA, r.rdNode s3.mem (r.nodeBase + u) = nodes3 u) ∧
    (∀ i < B.totalNodes, (i < r.nodeBase ∨ r.nodeBase + newA ≤ i) →
      r.rdNode s3.mem i = r.rdNode s.mem i) ∧
    (∀ a, a ∉ r.nodeOwnedSet B → s3.mem a = s.mem a) := by
  let aux0 : ℕ → BTreeNode := fun v =>
    if v < sl.alloc then sl.nodes v else r.rdNode s.mem (r.nodeBase + v)
  have haux0 : ∀ v < newA, r.rdNode s.mem (r.nodeBase + v) = aux0 v := fun v _ => by
    dsimp only [aux0]
    split_ifs with hlt
    · exact hrep.2.2.2 v hlt
    · rfl
  obtain ⟨hnd1, hnf1, hout1⟩ := threeNodeWrites_aux_step hv hnewA_hi hu1 hm1 hk1 hv1 haux0
  obtain ⟨hnd2, hnf2, hout2⟩ := threeNodeWrites_aux_step hv hnewA_hi hu2 hm2 hk2 hv2 hnd1
  obtain ⟨hnd3, hnf3, hout3⟩ := threeNodeWrites_aux_step hv hnewA_hi hu3 hm3 hk3 hv3 hnd2
  refine ⟨fun u hu => ?_, fun i hi hor => (hnf3 i hi hor).trans ((hnf2 i hi hor).trans
    (hnf1 i hi hor)), fun a ha => (hout3 a ha).trans ((hout2 a ha).trans (hout1 a ha))⟩
  have heq : Function.update (Function.update (Function.update aux0 idx1 nd1) idx2 nd2)
      idx3 nd3 u =
      Function.update (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2)
        idx3 nd3 u := by
    rcases hcov u hu with hlt | rfl | rfl | rfl <;> simp [aux0, Function.update_apply, *]
  exact (hnd3 u hu).trans heq

private theorem threeNodeWrites_and_alloc_state_cost
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA idx1 idx2 idx3 : ℕ}
    {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA) :
    let w1 := writeBTreeNodeLayoutProg ((r, idx1), nd1)
    let w2 := writeBTreeNodeLayoutProg ((r, idx2), nd2)
    let w3 := writeBTreeNodeLayoutProg ((r, idx3), nd3)
    let w4 := writeSliceAllocLayoutProg (r, newA)
    let prog := w1 >>= fun _ => w2 >>= fun _ => w3 >>= fun _ => w4
    let s3 := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState s w1) w2) w3
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s3 w4 ∧
    memoryCost prog s = 40 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog := by
  refine ⟨?_, ?_, threeNodeWrites_rwConfined (nd1 := nd1) (nd2 := nd2) (nd3 := nd3)
    hv (hu1.trans_le hnewA_hi) (hu2.trans_le hnewA_hi) (hu3.trans_le hnewA_hi)⟩
  · rw [clientState_bind, clientState_bind, clientState_bind]
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [memoryCost_writeBTreeNodeLayout, memoryCost_writeBTreeNodeLayout,
      memoryCost_writeBTreeNodeLayout, memoryCost_writeSliceAllocLayout]

/-- Shared 4-write frame lemma for proactive root/child splits: writing 3 nodes `(idx1, nd1)`,
`(idx2, nd2)`, `(idx3, nd3)` below `newA` followed by `writeSliceAllocLayoutProg` establishes
`MemRep` for the updated slice and frames all other slices, header slots, and outside segments. -/
theorem threeNodeWrites_and_alloc_layout
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA idx1 idx2 idx3 : ℕ}
    {sl : BTreeSlice} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hcov : ∀ v < newA, v < sl.alloc ∨ v = idx1 ∨ v = idx2 ∨ v = idx3)
    (hm1 : nd1.metaWord < 2 ^ r.wMeta) (hk1 : nd1.keysWord < 2 ^ r.wKeys)
    (hv1 : nd1.valsWord < 2 ^ r.wVals)
    (hm2 : nd2.metaWord < 2 ^ r.wMeta) (hk2 : nd2.keysWord < 2 ^ r.wKeys)
    (hv2 : nd2.valsWord < 2 ^ r.wVals)
    (hm3 : nd3.metaWord < 2 ^ r.wMeta) (hk3 : nd3.keysWord < 2 ^ r.wKeys)
    (hv3 : nd3.valsWord < 2 ^ r.wVals) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 40 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice ⟨newA, sl.root, nodes3⟩ s'.mem ∧
    r.NodeEntryFrame B newA s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  set w1 := writeBTreeNodeLayoutProg ((r, idx1), nd1)
  set w2 := writeBTreeNodeLayoutProg ((r, idx2), nd2)
  set w3 := writeBTreeNodeLayoutProg ((r, idx3), nd3)
  set w4 := writeSliceAllocLayoutProg (r, newA)
  set s3 := (Memory.spec 0).clientState
    ((Memory.spec 0).clientState ((Memory.spec 0).clientState s w1) w2) w3
  obtain ⟨hnodes3, hnf3, hout123⟩ := threeNodeWrites_aux_seq hv hrep hnewA_hi hu1 hu2 hu3 hcov
    hm1 hk1 hv1 hm2 hk2 hv2 hm3 hk3 hv3
  have hhdr_s3 : ∀ i < B.hdrCap, r.rdHdr s3.mem i = r.rdHdr s.mem i := fun i hi =>
    hv.rdHdr_congr_of_nodeOut hi hout123
  have hroot_s3 : r.rdHdr s3.mem (r.hdrIdx + 1) = sl.root :=
    (hhdr_s3 _ hv.hhdrIdx).trans hrep.2.2.1
  obtain ⟨_, hrep4, hhef4, hout4⟩ :=
    writeSliceAllocLayout_memRep hv hnewA_hi hroot_s3 hnodes3 (sl := ⟨newA, sl.root,
      Function.update (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3⟩)
      (s := s3)
  obtain ⟨hs'_eq, hmc_eq, hrw⟩ := threeNodeWrites_and_alloc_state_cost (nd1 := nd1) (nd2 := nd2)
    (nd3 := nd3) (s := s) hv hnewA_hi hu1 hu2 hu3
  dsimp only
  rw [hs'_eq]
  refine ⟨?_, hmc_eq, hrw, hrep4,
    BTreeSliceRef.NodeEntryFrame.of_hdrOut hv hnf3 hout4,
    fun i hi hne _ => (hhef4 i hi hne (fun h => by cases h)).trans (hhdr_s3 i hi),
    ?_⟩
  · rw [← hs'_eq]
    exact hrw.frontier_eq
  · intro _ ha
    rw [← hs'_eq]
    exact hrw.mem_eq_of_not_mem ha

theorem threeNodeWrites_and_alloc_layout_validHistory
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA idx1 idx2 idx3 : ℕ}
    {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hnewA_hi : newA ≤ B.nSlice)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hm1 : nd1.metaWord < 2 ^ r.wMeta) (hk1 : nd1.keysWord < 2 ^ r.wKeys)
    (hv1 : nd1.valsWord < 2 ^ r.wVals)
    (hm2 : nd2.metaWord < 2 ^ r.wMeta) (hk2 : nd2.keysWord < 2 ^ r.wKeys)
    (hv2 : nd2.valsWord < 2 ^ r.wVals)
    (hm3 : nd3.metaWord < 2 ^ r.wMeta) (hk3 : nd3.keysWord < 2 ^ r.wKeys)
    (hv3 : nd3.valsWord < 2 ^ r.wVals) :
    let prog :=
      writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
      writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
      writeSliceAllocLayoutProg (r, newA)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  have ft1 := framedTriple_writeBTreeNodeLayout hv hwf hfr (hu1.trans_le hnewA_hi) hm1 hk1 hv1
  have subN : r.nodeOwnedSet B ⊆ r.ownedSet B := Set.subset_union_right
  have subH : r.hdrOwnedSet B ⊆ r.ownedSet B := Set.subset_union_left
  have ft1234 : Memory.FramedTriple w s
      (writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
        writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
        writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
        writeSliceAllocLayoutProg (r, newA))
      40 (r.ownedSet B) fun _ t => Memory.WellFormed w t := by
    rw [show (40 : ℕ) = 12 + (12 + (12 + 4)) from rfl]
    refine Memory.FramedTriple.call ft1 subN fun _ t1 ⟨_, _, hwf1⟩ hm1 => ?_
    have hfr1 := hfr.trans hm1.1
    have ft2 := framedTriple_writeBTreeNodeLayout hv hwf1 hfr1
      (hu2.trans_le hnewA_hi) hm2 hk2 hv2
    refine Memory.FramedTriple.call ft2 subN fun _ t2 ⟨_, _, hwf2⟩ hm2 => ?_
    have hfr2 := hfr1.trans hm2.1
    have ft3 := framedTriple_writeBTreeNodeLayout hv hwf2 hfr2
      (hu3.trans_le hnewA_hi) hm3 hk3 hv3
    refine Memory.FramedTriple.call ft3 subN fun _ t3 ⟨_, _, hwf3⟩ hm3 => ?_
    have hfr3 := hfr2.trans hm3.1
    have ft4 := framedTriple_writeSliceAllocLayout hv hwf3 hfr3 hnewA_hi rfl
      (fun _ _ => rfl) (nodes := r.rdNode t3.mem ∘ (r.nodeBase + ·))
    exact (ft4.frame_mono subH).mono le_rfl fun _ _ h => h.2.2
  obtain ⟨hvh, _, _, hwf'⟩ := framedTriple_iff_realization.mp ft1234
  exact ⟨hvh, hwf'⟩

/-- Opaque call wrapper for `writeBTreeNodeLayoutProg` so multi-write subroutines do not cause
exponential state unfolding inside `realize`. -/
@[expose, irreducible] def writeNodeLayoutOpProg
    (d : (BTreeSliceRef × ℕ) × BTreeNode) : Memory.Prog Unit :=
  writeBTreeNodeLayoutProg d

theorem rwConfined_writeNodeLayoutOpProg {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {u : ℕ} {nd : BTreeNode} (hw : 0 < r.w) (hu : u < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s
      (writeNodeLayoutOpProg ((r, u), nd)) := by
  unfold writeNodeLayoutOpProg
  exact rwConfined_writeBTreeNodeLayout hw hu hnr

theorem realizesBounded_writeNodeLayoutOp :
    RealizesBounded .exact writeNodeLayoutOpProg
      (encode (α := (BTreeSliceRef × ℕ) × BTreeNode)) (encode (α := Unit))
      (fun w ((r, u), _) _ => ∃ B, r.Valid B w ∧ u < B.nSlice) (fun _ _ => 0) := by
  unfold writeNodeLayoutOpProg
  exact realizesBounded_writeBTreeNodeLayout

theorem writeNodeLayoutOpProg_eq (d : (BTreeSliceRef × ℕ) × BTreeNode) :
    writeNodeLayoutOpProg d = writeBTreeNodeLayoutProg d := by
  unfold writeNodeLayoutOpProg
  rfl

/-- Opaque call wrapper for `splitFullNodeScalarProg`. -/
@[expose, irreducible] def splitNodeLayoutOpProg
    (d : ((ℕ × ℕ) × ℕ) × BTreeNode) : Memory.Prog (BTreeNode × (ℕ × BTreeNode)) :=
  splitFullNodeScalarProg d

theorem rwConfined_splitNodeLayoutOpProg {R W : Set ℕ} {s : Memory.State}
    {d : ((ℕ × ℕ) × ℕ) × BTreeNode} :
    Memory.RWConfined R W s (splitNodeLayoutOpProg d) := by
  unfold splitNodeLayoutOpProg
  exact rwConfined_splitFullNodeScalarProg R W s d

theorem realizesBounded_splitNodeLayoutOp :
    RealizesBounded .exact splitNodeLayoutOpProg
      (encode (α := ((ℕ × ℕ) × ℕ) × BTreeNode)) (encode (α := BTreeNode × (ℕ × BTreeNode)))
      (fun w (((wK, wV), t), _) _ => 2 ≤ t ∧ 2 ≤ wK ∧ 2 * t * wK < w ∧ 2 * t * wV < w)
      (fun _ _ => 0) := by
  unfold splitNodeLayoutOpProg
  exact realizesBounded_splitFullNodeScalar

theorem clientState_splitNodeLayoutOpProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    (Memory.spec 0).clientState s (splitNodeLayoutOpProg d) = s := by
  unfold splitNodeLayoutOpProg
  exact clientState_splitFullNodeScalarProg d s

theorem clientResult_splitNodeLayoutOpProg (fp wV t : ℕ) (nd : BTreeNode) (s : Memory.State) :
    let out := splitFullNode fp wV t nd
    (Memory.spec 0).clientResult s (splitNodeLayoutOpProg (((fp + 2, wV), t), nd)) =
      (out.left, (out.sep, out.right)) := by
  unfold splitNodeLayoutOpProg
  exact clientResult_splitFullNodeScalarProg fp wV t nd s

theorem memoryCost_splitNodeLayoutOpProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    memoryCost (splitNodeLayoutOpProg d) s = 0 := by
  unfold splitNodeLayoutOpProg
  exact memoryCost_splitFullNodeScalarProg d s

/-- Opaque call wrapper for `wordInsertAtGenProg`. -/
@[expose, irreducible] def wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  wordInsertAtGenProg d

theorem rwConfined_wordInsertOpProg {R W : Set ℕ} {s : Memory.State}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} :
    Memory.RWConfined R W s (wordInsertOpProg d) := by
  unfold wordInsertOpProg
  exact rwConfined_wordInsertAtGenProg R W s d

theorem realizesBounded_wordInsertOp :
    RealizesBounded .exact wordInsertOpProg
      (encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      (fun w (((wL, r), v), wW) _ =>
        ∃ m, r ≤ m ∧ (m + 1) * wL < w ∧ v < 2 ^ wL ∧ wW < 2 ^ (m * wL))
      (fun _ _ => 0) := by
  unfold wordInsertOpProg
  exact realizesBounded_wordInsertAtGen

theorem realizes_wordInsertOp :
    Realizes .exact wordInsertOpProg
      (encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      (fun w (((wL, r), v), wW) _ =>
        ∃ m, r ≤ m ∧ (m + 1) * wL < w ∧ v < 2 ^ wL ∧ wW < 2 ^ (m * wL))
      (fun _ _ => 0) :=
  realizesBounded_wordInsertOp.toRealizes

theorem clientState_wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wordInsertOpProg d) = s := by
  unfold wordInsertOpProg
  exact clientState_wordInsertAtGenProg d s

theorem clientResult_wordInsertOpProg (wL r v wW : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordInsertOpProg (((wL, r), v), wW)) =
      wordInsertAt wL r v wW := by
  unfold wordInsertOpProg
  exact clientResult_wordInsertAtGenProg wL r v wW s

theorem memoryCost_wordInsertOpProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (wordInsertOpProg d) s = 0 := by
  unfold wordInsertOpProg
  exact memoryCost_wordInsertAtGenProg d s

/-- Opaque 4-write split helper (`3` node writes + `writeSliceAlloc`) on `BTreeSliceRef`. -/
@[expose, irreducible] def writeSplitFourLayoutProg :
    (BTreeSliceRef × (((ℕ × BTreeNode) × (ℕ × BTreeNode)) × ((ℕ × BTreeNode) × ℕ))) →
    Memory.Prog Unit
  | (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA))) => do
    let b1 ← pure (r.nodeBase + idx1)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b1), nd1.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b1), nd1.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b1), nd1.valsWord)
    let b2 ← pure (r.nodeBase + idx2)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b2), nd2.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b2), nd2.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b2), nd2.valsWord)
    let b3 ← pure (r.nodeBase + idx3)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), b3), nd3.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), b3), nd3.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), b3), nd3.valsWord)
    writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), newA)

theorem realizesBounded_writeSplitFourLayout :
    RealizesBounded .exact writeSplitFourLayoutProg
      (encode (α := BTreeSliceRef ×
        (((ℕ × BTreeNode) × (ℕ × BTreeNode)) × ((ℕ × BTreeNode) × ℕ))))
      (encode (α := Unit))
      (fun w (r, (((idx1, _), (idx2, _)), ((idx3, _), _))) _ =>
        ∃ B, r.Valid B w ∧ idx1 < B.nSlice ∧ idx2 < B.nSlice ∧ idx3 < B.nSlice)
      (fun _ _ => 0) := by
  unfold writeSplitFourLayoutProg
  realize [realizesBounded_writePackedGen]
  all_goals
    rcases d with ⟨r, ⟨⟨⟨idx1, nd1⟩, ⟨idx2, nd2⟩⟩, ⟨⟨idx3, nd3⟩, newA⟩⟩⟩
    obtain ⟨B, hv, hu1, hu2, hu3⟩ := h
    rcases hv.hwEq with rfl
    dsimp only
    have hnr := hv.hnodeRange
    have hhdr := hv.hhdrIdx
    have hi1 : r.nodeBase + idx1 < B.totalNodes := by omega
    have hi2 : r.nodeBase + idx2 < B.totalNodes := by omega
    have hi3 : r.nodeBase + idx3 < B.totalNodes := by omega
    first
    | exact hv.htot.of_le hi1.le
    | exact hv.htot.of_le hi2.le
    | exact hv.htot.of_le hi3.le
    | exact hv.meta_safe hi1
    | exact hv.keys_safe hi1
    | exact hv.vals_safe hi1
    | exact hv.meta_safe hi2
    | exact hv.keys_safe hi2
    | exact hv.vals_safe hi2
    | exact hv.meta_safe hi3
    | exact hv.keys_safe hi3
    | exact hv.vals_safe hi3
    | exact hv.hdr_safe (by omega)

theorem writeSplitFourLayoutProg_eq
    (r : BTreeSliceRef) (idx1 : ℕ) (nd1 : BTreeNode)
    (idx2 : ℕ) (nd2 : BTreeNode) (idx3 : ℕ) (nd3 : BTreeNode) (newA : ℕ) :
    writeSplitFourLayoutProg (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA))) =
      (writeBTreeNodeLayoutProg ((r, idx1), nd1) >>= fun _ =>
       writeBTreeNodeLayoutProg ((r, idx2), nd2) >>= fun _ =>
       writeBTreeNodeLayoutProg ((r, idx3), nd3) >>= fun _ =>
       writeSliceAllocLayoutProg (r, newA)) := by
  unfold writeSplitFourLayoutProg writeBTreeNodeLayoutProg writeSliceAllocLayoutProg
  simp only [pure_bind, bind_assoc]

theorem rwConfined_writeSplitFourLayoutProg {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w idx1 idx2 idx3 newA : ℕ} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hu1 : idx1 < B.nSlice) (hu2 : idx2 < B.nSlice) (hu3 : idx3 < B.nSlice) :
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (writeSplitFourLayoutProg (r, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA)))) := by
  rw [writeSplitFourLayoutProg_eq]
  exact threeNodeWrites_rwConfined hv hu1 hu2 hu3

theorem splitFullNode_bits_lt {c n_max : ℕ} {nd : BTreeNode}
    (hth : whpThreshold c ≤ n_max)
    (hk : nd.keysWord < 2 ^ keysWordBitsWhp n_max)
    (hv : nd.valsWord < 2 ^ valsWordBitsWhp n_max) :
    let res := splitFullNode (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) nd
    res.left.metaWord < 2 ^ nodeMetaBitsWhp n_max ∧
    res.left.keysWord < 2 ^ keysWordBitsWhp n_max ∧
    res.left.valsWord < 2 ^ valsWordBitsWhp n_max ∧
    res.sep < 2 ^ keyLaneBitsWhp n_max ∧
    res.right.metaWord < 2 ^ nodeMetaBitsWhp n_max ∧
    res.right.keysWord < 2 ^ keysWordBitsWhp n_max ∧
    res.right.valsWord < 2 ^ valsWordBitsWhp n_max := by
  obtain ⟨ht3, hmeta_cap, _, _⟩ := (btree_slice_param_bounds hth).1
  have hsep_lt : laneGet (fpBitsWhp n_max + 2) nd.keysWord (tMinWhp n_max - 1) <
      2 ^ keyLaneBitsWhp n_max := by
    rw [laneGet_eq_div_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have htake {wL m x : ℕ} (hm : m ≤ 2 * tMinWhp n_max) :
      wordTakeLow wL m x < 2 ^ (2 * tMinWhp n_max * wL) :=
    (wordTakeLow_lt wL m x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right wL hm))
  have hdk_lt : wordDropLow (fpBitsWhp n_max + 2) (tMinWhp n_max) nd.keysWord <
      2 ^ keysWordBitsWhp n_max := by
    rw [wordDropLow_eq_div]
    exact (Nat.div_le_self _ _).trans_lt hk
  have hdv_lt : wordDropLow (valLaneBitsWhp n_max) (tMinWhp n_max) nd.valsWord <
      2 ^ valsWordBitsWhp n_max := by
    rw [wordDropLow_eq_div]
    exact (Nat.div_le_self _ _).trans_lt hv
  unfold splitFullNode mkNodeMeta keysWordBitsWhp keyLaneBitsWhp valsWordBitsWhp
  split_ifs <;> dsimp only <;> refine ⟨by omega, htake (by omega), htake (by omega), hsep_lt,
    by omega, hdk_lt, hdv_lt⟩

/-- Shared 4-write frame lemma for proactive root/child splits: writing 3 nodes `(idx1, nd1)`,
`(idx2, nd2)`, `(idx3, nd3)` below `newA` followed by `writeSliceAllocGenProg` establishes
`BTreeSliceMemRep` for the updated slice and frames all other slices, other `bktMeta` fields, and
outside segments. -/
theorem threeNodeWrites_and_alloc_sliceRep
    {c U V w n_max base sIdx newA idx1 idx2 idx3 : ℕ}
    {sl : BTreeSlice} {nd1 nd2 nd3 : BTreeNode} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hnewA_hi : newA ≤ nSliceWhp n_max)
    (hu1 : idx1 < newA) (hu2 : idx2 < newA) (hu3 : idx3 < newA)
    (hcov : ∀ v < newA, v < sl.alloc ∨ v = idx1 ∨ v = idx2 ∨ v = idx3)
    (hm1 : nd1.metaWord < 2 ^ nodeMetaBitsWhp n_max)
    (hk1 : nd1.keysWord < 2 ^ keysWordBitsWhp n_max)
    (hv1 : nd1.valsWord < 2 ^ valsWordBitsWhp n_max)
    (hm2 : nd2.metaWord < 2 ^ nodeMetaBitsWhp n_max)
    (hk2 : nd2.keysWord < 2 ^ keysWordBitsWhp n_max)
    (hv2 : nd2.valsWord < 2 ^ valsWordBitsWhp n_max)
    (hm3 : nd3.metaWord < 2 ^ nodeMetaBitsWhp n_max)
    (hk3 : nd3.keysWord < 2 ^ keysWordBitsWhp n_max)
    (hv3 : nd3.valsWord < 2 ^ valsWordBitsWhp n_max) :
    let p0 := (mkWhpCoreParams c U V w n_max, base)
    let prog :=
      writeBTreeNodeGenProg (((p0, sIdx), idx1), (nd1.metaWord, (nd1.keysWord, nd1.valsWord))) >>=
      fun _ =>
      writeBTreeNodeGenProg (((p0, sIdx), idx2), (nd2.metaWord, (nd2.keysWord, nd2.valsWord))) >>=
      fun _ =>
      writeBTreeNodeGenProg (((p0, sIdx), idx3), (nd3.metaWord, (nd3.keysWord, nd3.valsWord))) >>=
      fun _ =>
      writeSliceAllocGenProg ((p0, sIdx), newA)
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 40 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx ⟨newA, sl.root, nodes3⟩ s'.mem ∧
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
  have hw := henv.2.1
  set p0 := (mkWhpCoreParams c U V w n_max, base)
  set w1 := writeBTreeNodeGenProg (((p0, sIdx), idx1), (nd1.metaWord, (nd1.keysWord, nd1.valsWord)))
  set w2 := writeBTreeNodeGenProg (((p0, sIdx), idx2), (nd2.metaWord, (nd2.keysWord, nd2.valsWord)))
  set w3 := writeBTreeNodeGenProg (((p0, sIdx), idx3), (nd3.metaWord, (nd3.keysWord, nd3.valsWord)))
  set w4 := writeSliceAllocGenProg ((p0, sIdx), newA)
  set s1 := (Memory.spec 0).clientState s w1
  set s2 := (Memory.spec 0).clientState s1 w2
  set s3 := (Memory.spec 0).clientState s2 w3
  obtain ⟨hfr1, hmc1, hvp1, hup1, hoth1, hout1⟩ :=
    writeBTreeNodeGenProg_spec (nd := nd1) henv hsIdx (hu1.trans_le hnewA_hi) hm1 hk1 hv1 (s := s)
  obtain ⟨hfr2, hmc2, hvp2, hup2, hoth2, hout2⟩ :=
    writeBTreeNodeGenProg_spec (nd := nd2) henv hsIdx (hu2.trans_le hnewA_hi) hm2 hk2 hv2 (s := s1)
  obtain ⟨hfr3, hmc3, hvp3, hup3, hoth3, hout3⟩ :=
    writeBTreeNodeGenProg_spec (nd := nd3) henv hsIdx (hu3.trans_le hnewA_hi) hm3 hk3 hv3 (s := s2)
  dsimp only at hfr1 hmc1 hvp1 hup1 hoth1 hout1 hfr2 hmc2 hvp2 hup2 hoth2 hout2
  dsimp only at hfr3 hmc3 hvp3 hup3 hoth3 hout3
  have hout123 : ∀ a, a < base + offBtMeta c U V w n_max ∨ base + offTrieChild0 c U V w n_max ≤ a →
      s3.mem a = s.mem a := fun a ha =>
    (hout3 a ha).trans ((hout2 a ha).trans (hout1 a ha))
  have hoff := largeOffsetChain c U V w n_max
  have hbm_s3 : ∀ i < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s3.mem i =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem i :=
    fun i hi => readPacked_congr hw (hidx := hi) fun a ⟨_, ha2⟩ => hout123 a (Or.inl (by omega))
  let aux0 : ℕ → BTreeNode := fun v =>
    if v < sl.alloc then sl.nodes v
    else ⟨readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w s.mem
            (sIdx * nSliceWhp n_max + v),
          readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w s.mem
            (sIdx * nSliceWhp n_max + v),
          readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w s.mem
            (sIdx * nSliceWhp n_max + v)⟩
  have haux0 : ∀ v < newA,
      let idx_v := sIdx * nSliceWhp n_max + v
      readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w s.mem idx_v =
        (aux0 v).metaWord ∧
      readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w s.mem idx_v =
        (aux0 v).keysWord ∧
      readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w s.mem idx_v =
        (aux0 v).valsWord := fun v _ => by
    dsimp only [aux0]
    split_ifs with hv_lt
    · exact hrep.2.2.2 v hv_lt
    · exact ⟨rfl, rfl, rfl⟩
  have hs1_nd := hup1 ⟨newA, sl.root, aux0⟩ hnewA_hi (fun v hv _ => haux0 v hv)
  have hs2_nd := hup2 ⟨newA, sl.root, Function.update aux0 idx1 nd1⟩ hnewA_hi
    (fun v hv _ => hs1_nd v hv)
  have hs3_nd := hup3
    ⟨newA, sl.root, Function.update (Function.update aux0 idx1 nd1) idx2 nd2⟩ hnewA_hi
    (fun v hv _ => hs2_nd v hv)
  set nodes3 := Function.update
    (Function.update (Function.update sl.nodes idx1 nd1) idx2 nd2) idx3 nd3
  have hnodes_s3 : ∀ u < newA,
      let idx_u := sIdx * nSliceWhp n_max + u
      readPacked (base + offBtMeta c U V w n_max) (nodeMetaBitsWhp n_max) w s3.mem idx_u =
        (nodes3 u).metaWord ∧
      readPacked (base + offBtKeys c U V w n_max) (keysWordBitsWhp n_max) w s3.mem idx_u =
        (nodes3 u).keysWord ∧
      readPacked (base + offBtVals c U V w n_max) (valsWordBitsWhp n_max) w s3.mem idx_u =
        (nodes3 u).valsWord := fun u hu => by
    have heq_u : Function.update (Function.update (Function.update aux0 idx1 nd1) idx2 nd2)
        idx3 nd3 u = nodes3 u := by
      rcases hcov u hu with hlt | rfl | rfl | rfl <;>
        simp [nodes3, aux0, Function.update_apply, *]
    simpa only [heq_u] using hs3_nd u hu
  have hroot_s3 : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s3.mem
      (16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)) = sl.root :=
    (hbm_s3 _ (by omega)).trans hrep.2.2.1
  obtain ⟨hfr4, hmc4, hvp4, hrep4, hoth4, hbm4, hout4⟩ :=
    writeSliceAllocGenProg_sliceRep (nodes := nodes3) henv hsIdx hnewA_hi hroot_s3 hnodes_s3
      (s := s3)
  dsimp only at hfr4 hmc4 hvp4 hrep4 hoth4 hbm4 hout4 ⊢
  have hs'_eq : (Memory.spec 0).clientState s (w1 >>= fun _ => w2 >>= fun _ => w3 >>= fun _ => w4) =
      (Memory.spec 0).clientState s3 w4 := by
    rw [clientState_bind, clientState_bind, clientState_bind]
  dsimp only [w1, w2, w3, w4] at hs'_eq ⊢
  rw [hs'_eq]
  refine ⟨hfr4.trans (hfr3.trans (hfr2.trans hfr1)), ?_,
    validProg_bind hvp1 (validProg_bind hvp2 (validProg_bind hvp3 hvp4)), hrep4,
    fun sIdx' hsIdx' hne sl₂ hr₂ => hoth4 sIdx' hsIdx' hne sl₂
      (hoth3 sIdx' hsIdx' hne sl₂ (hoth2 sIdx' hsIdx' hne sl₂ (hoth1 sIdx' hsIdx' hne sl₂ hr₂))),
    fun idx hidx hneA => (hbm4 idx hidx hneA).trans (hbm_s3 idx hidx), fun a ha => ?_⟩
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change memoryCost w1 s + (memoryCost w2 s1 + (memoryCost w3 s2 + memoryCost w4 s3)) = 40
    rw [hmc1, hmc2, hmc3, hmc4]
  · rcases ha with ha1 | ⟨ha2, ha3⟩ | ha4
    · exact (hout4 a (Or.inl ha1)).trans (hout123 a (Or.inl (by omega)))
    · exact (hout4 a (Or.inr ha2)).trans (hout123 a (Or.inl ha3))
    · exact (hout4 a (Or.inr (by omega))).trans (hout123 a (Or.inr ha4))

/-- Opaque call wrapper for `writeBTreeNodeGenProg` so multi-write subroutines do not cause
exponential state unfolding inside `realize`. -/
@[expose, irreducible] def writeNodeOpProg
    (d : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog Unit :=
  writeBTreeNodeGenProg d

theorem realizes_writeNodeOp :
    Realizes .exact writeNodeOpProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), sIdx), u), _) _ =>
        WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧ u < wpNSlice cp)
      (fun _ _ => 0) := by
  unfold writeNodeOpProg; exact realizes_writeBTreeNodeGen

/-- Opaque call wrapper for `splitFullNodeGenProg`. -/
@[expose, irreducible] def splitNodeOpProg
    (d : WhpCoreParams × (ℕ × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) :=
  splitFullNodeGenProg d

theorem realizes_splitNodeOp :
    Realizes .exact splitNodeOpProg
      (WordEncoding.encode (α := WhpCoreParams × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w (cp, _) _ => ∃ base, WhpLargeEnvGen w cp base)
      (fun _ _ => 0) := by
  unfold splitNodeOpProg; exact realizes_splitFullNodeGen

theorem clientResult_splitNodeOpProg {c U V w n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (nd : BTreeNode) (s : Memory.State) :
    let out := splitFullNode (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) nd
    (Memory.spec 0).clientResult s
      (splitNodeOpProg
        (mkWhpCoreParams c U V w n_max, (nd.metaWord, (nd.keysWord, nd.valsWord)))) =
      ((out.left.metaWord, (out.left.keysWord, out.left.valsWord)),
       (out.sep, (out.right.metaWord, (out.right.keysWord, out.right.valsWord)))) := by
  unfold splitNodeOpProg; exact clientResult_splitFullNodeGenProg hth nd s

private def writeSplitFourBody
    (d : (((WhpCoreParams × ℕ) × ℕ) ×
      (((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × (ℕ × ℕ)))) × ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)))) :
    Memory.Prog Unit := do
  let nSlice ← pure (wpNSlice d.1.1.1)
  let w ← pure (wpW d.1.1.1)
  let gBits ← pure (wpGlobalPtrBits d.1.1.1)
  let offBm ← pure (wpOffBktMeta d.1.1.1)
  let offM ← pure (wpOffBtMeta d.1.1.1)
  let bM ← pure (wpNodeMetaBits d.1.1.1)
  let offK ← pure (wpOffBtKeys d.1.1.1)
  let bK ← pure (wpKeysWordBits d.1.1.1)
  let offV ← pure (wpOffBtVals d.1.1.1)
  let bV ← pure (wpValsWordBits d.1.1.1)
  let g1 ← pure (d.1.2 * nSlice + d.2.1.1.1)
  writePackedGenProg ((((d.1.1.2, offM), (bM, w)), g1), d.2.1.1.2.1)
  writePackedGenProg ((((d.1.1.2, offK), (bK, w)), g1), d.2.1.1.2.2.1)
  writePackedGenProg ((((d.1.1.2, offV), (bV, w)), g1), d.2.1.1.2.2.2)
  let g2 ← pure (d.1.2 * nSlice + d.2.1.2.1)
  writePackedGenProg ((((d.1.1.2, offM), (bM, w)), g2), d.2.1.2.2.1)
  writePackedGenProg ((((d.1.1.2, offK), (bK, w)), g2), d.2.1.2.2.2.1)
  writePackedGenProg ((((d.1.1.2, offV), (bV, w)), g2), d.2.1.2.2.2.2)
  let g3 ← pure (d.1.2 * nSlice + d.2.2.1.1)
  writePackedGenProg ((((d.1.1.2, offM), (bM, w)), g3), d.2.2.1.2.1)
  writePackedGenProg ((((d.1.1.2, offK), (bK, w)), g3), d.2.2.1.2.2.1)
  writePackedGenProg ((((d.1.1.2, offV), (bV, w)), g3), d.2.2.1.2.2.2)
  let b ← pure (d.1.2 / 3)
  let role ← pure (d.1.2 % 3)
  let idxA ← pure (16 * b + 10 + 2 * role)
  writePackedGenProg ((((d.1.1.2, offBm), (gBits, w)), idxA), d.2.2.2)

private theorem realizes_writeSplitFourBody :
    Realizes .exact writeSplitFourBody
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) ×
        (((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × (ℕ × ℕ)))) × ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WhpLargeEnvGen w d.1.1.1 d.1.1.2 ∧
        d.1.2 < 3 * wpM d.1.1.1 ∧
        d.2.1.1.1 < wpNSlice d.1.1.1 ∧
        d.2.1.2.1 < wpNSlice d.1.1.1 ∧
        d.2.2.1.1 < wpNSlice d.1.1.1)
      (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, sIdx⟩, ⟨⟨⟨u1, nd1⟩, ⟨u2, nd2⟩⟩, ⟨⟨u3, nd3⟩, newA⟩⟩⟩
    obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hsIdx, hu1, hu2, hu3⟩ := h
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have htot_le := totalBTreeNodesWhp_le_n_max hth
    simp only [wp_large_M hth, wp_large_nSlice hth, wp_large_w hth,
      wp_large_globalPtrBits hth, wp_large_offBktMeta hth,
      wp_large_offBtMeta hth, wp_large_nodeMetaBits hth,
      wp_large_offBtKeys hth, wp_large_keysWordBits hth,
      wp_large_offBtVals hth, wp_large_valsWordBits hth] at hsIdx hu1 hu2 hu3 ⊢
    have hidx1 : sIdx * nSliceWhp n_max + u1 < totalBTreeNodesWhp n_max :=
      mul_add_lt_mul_bound hsIdx hu1
    have hidx2 : sIdx * nSliceWhp n_max + u2 < totalBTreeNodesWhp n_max :=
      mul_add_lt_mul_bound hsIdx hu2
    have hidx3 : sIdx * nSliceWhp n_max + u3 < totalBTreeNodesWhp n_max :=
      mul_add_lt_mul_bound hsIdx hu3
    first
    | decide
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.btMeta_safe ‹_›
    | exact henv.btKeys_safe ‹_›
    | exact henv.btVals_safe ‹_›
    | exact henv.bktMeta_safe (by omega)

/-- Opaque 4-write split helper (`3` node writes + `writeSliceAlloc`) so `ensureAndSplitRootGenProg`
and `descendSplitStepGenProg` perform only a single subroutine reindexing instead of four. -/
@[irreducible] def writeSplitFourOpProg
    (d : (((WhpCoreParams × ℕ) × ℕ) ×
      (((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × (ℕ × ℕ)))) × ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)))) :
    Memory.Prog Unit :=
  writeSplitFourBody d

theorem realizes_writeSplitFourOp :
    Realizes .exact writeSplitFourOpProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) ×
        (((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × (ℕ × ℕ)))) × ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (((cp, base), sIdx), (((u1, _), (u2, _)), ((u3, _), _))) _ =>
        WhpLargeEnvGen w cp base ∧
        sIdx < 3 * wpM cp ∧
        u1 < wpNSlice cp ∧
        u2 < wpNSlice cp ∧
        u3 < wpNSlice cp)
      (fun _ _ => 0) := by
  unfold writeSplitFourOpProg; exact realizes_writeSplitFourBody

theorem writeSplitFourOpProg_eq
    (p : (WhpCoreParams × ℕ) × ℕ)
    (idx1 : ℕ) (nd1 : ℕ × (ℕ × ℕ))
    (idx2 : ℕ) (nd2 : ℕ × (ℕ × ℕ))
    (idx3 : ℕ) (nd3 : ℕ × (ℕ × ℕ))
    (newA : ℕ) :
    writeSplitFourOpProg (p, (((idx1, nd1), (idx2, nd2)), ((idx3, nd3), newA))) =
      (writeBTreeNodeGenProg ((p, idx1), nd1) >>= fun _ =>
       writeBTreeNodeGenProg ((p, idx2), nd2) >>= fun _ =>
       writeBTreeNodeGenProg ((p, idx3), nd3) >>= fun _ =>
       writeSliceAllocGenProg (p, newA)) := by
  unfold writeSplitFourOpProg writeSplitFourBody writeBTreeNodeGenProg writeSliceAllocGenProg
  simp only [pure_bind, bind_assoc]

theorem clientState_bind_pure {α : Type} (m : Memory.Prog Unit)
    (a : α) (s : Memory.State) :
    (Memory.spec 0).clientState s (m >>= fun _ => pure a) =
      (Memory.spec 0).clientState s m := by
  rw [clientState_bind]; rfl

theorem clientResult_bind_pure {α : Type} (m : Memory.Prog Unit)
    (a : α) (s : Memory.State) :
    (Memory.spec 0).clientResult s (m >>= fun _ => pure a) = a := by
  rw [clientResult_bind, StateTransitionSpec.clientResult_pure]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
