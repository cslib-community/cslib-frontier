/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Descend
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Client Tests for `SuccinctWhpBTreeProg.Layout`

Exercises Layer (a) layout primitives and slice framing:
0. Unconditional concrete ground-term `BTreeSliceRef.Valid` witness at tight `w = 36`
   (`groundRef_valid_and_fits`, `groundRef_empty_memRep`).
1. Two-slice `Memory.FramedTriple` composition over node write, header write, and node read
   (`two_slice_node_header_rw_framedTriple`) preserving a sibling slice via `other_slice_memRep`.
2. Two-slice `resetBTreeSliceLayoutProg` (`Memory.RWConfined` + `Memory.FramedTriple`) resetting
   slice `0` to `zeroBTreeSlice` while preserving sibling slice `1` via `other_slice_memRep`.
3. Two-slice `btreeUpdateLayoutProg`, `btreeDeleteLayoutProg`, and `btreeInsertLayoutProg`
   (`two_slice_update_framedTriple`, `two_slice_delete_framedTriple`,
   `two_slice_insert_framedTriple`, plus concrete witness `two_slice_insert_concrete`)
   preserving a sibling slice via `other_slice_memRep`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBTreeProg

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## 0. Unconditional concrete `BTreeSliceRef.Valid` ground-term witness -/

section GroundWitness

@[expose] def groundRef : BTreeSliceRef :=
  { base := 0, offHdr := 0, offMeta := 3, offKeys := 6, offVals := 9,
    hdrBits := 1, w := 36, wMeta := 4, wKeys := 18, wVals := 6,
    fpBits := 1, wValLane := 1, tMin := 3, hdrIdx := 0, nodeBase := 0 }

@[expose] def groundBounds : BTreePoolBounds :=
  { hdrCap := 2, totalNodes := 1, nSlice := 1 }

@[expose] def emptyBTreeSlice : BTreeSlice :=
  { alloc := 0, root := 0, nodes := fun _ => ⟨0, 0, 0⟩ }

theorem groundRef_valid_and_fits :
    groundRef.Valid groundBounds 36 ∧ ∀ i, Fits 36 (encode groundRef i) := by
  have hpacked :
      packedWords 2 1 36 = 3 ∧ packedWords 1 4 36 = 3 ∧
      packedWords 1 18 36 = 3 ∧ packedWords 1 6 36 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hv : groundRef.Valid groundBounds 36 := by
    refine ⟨rfl, by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change 0 + packedWords 2 1 36 ≤ 3
      rw [hpacked.1]
    · change 3 + packedWords 1 4 36 ≤ 6
      rw [hpacked.2.1]
    · change 6 + packedWords 1 18 36 ≤ 9
      rw [hpacked.2.2.1]
    · change groundRef.endAddr groundBounds < 2 ^ 36
      dsimp only [BTreeSliceRef.endAddr, groundRef, groundBounds]
      rw [hpacked.2.2.2]
      decide
  exact ⟨hv, hv.fits_encode⟩

theorem groundRef_empty_memRep :
    groundRef.MemRep groundBounds.nSlice emptyBTreeSlice (fun _ => 0) ∧
    BTreeSliceValid groundRef.fpBits groundRef.wValLane groundRef.tMin
      emptyBTreeSlice (fun _ => none) := by
  refine ⟨⟨by decide, ?_, ?_, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, Or.inl ⟨rfl, rfl⟩⟩
  · dsimp only [BTreeSliceRef.rdHdr, readPacked, groundRef, emptyBTreeSlice]
    decide
  · dsimp only [BTreeSliceRef.rdHdr, readPacked, groundRef, emptyBTreeSlice]
    decide

end GroundWitness

/-! ## 1. Two-slice `FramedTriple` and `other_slice_memRep` layout clients -/

private theorem hdrFrame_of_nodeMod {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s t : Memory.State} (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hmod : Memory.Modifies (r.nodeOwnedSet B) s t) :
    r.HdrEntryFrame B true s.mem t.mem := by
  intro i hi _ _
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hhdr_end := hv.hdr_end_le.trans hfr
  refine readPacked_congr hv.w_pos (hidx := hi) fun a ⟨ha1, ha2⟩ =>
    hmod.2 a (lt_of_lt_of_le ha2 hhdr_end) (by
      simp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, Set.mem_union, Set.mem_Ico]
      omega)

private theorem nodeFrame_of_hdrMod {r : BTreeSliceRef} {B : BTreePoolBounds} {w bd : ℕ}
    {s t : Memory.State} (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hmod : Memory.Modifies (r.hdrOwnedSet B) s t) :
    r.NodeEntryFrame B bd s.mem t.mem := by
  intro i hi _
  have hw := hv.w_pos
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hfr_m : r.base + r.offMeta + packedWords B.totalNodes r.wMeta r.w ≤ s.frontier := by
    unfold BTreeSliceRef.inFrontier BTreeSliceRef.endAddr at hfr
    omega
  have hfr_k : r.base + r.offKeys + packedWords B.totalNodes r.wKeys r.w ≤ s.frontier := by
    unfold BTreeSliceRef.inFrontier BTreeSliceRef.endAddr at hfr
    omega
  dsimp only [BTreeSliceRef.rdNode]
  have hm : r.rdMeta t.mem i = r.rdMeta s.mem i := readPacked_congr hw (hidx := hi)
    fun a ⟨ha1, ha2⟩ => hmod.2 a (lt_of_lt_of_le ha2 hfr_m) (by
      simp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, Set.mem_Ico]
      omega)
  have hk : r.rdKeys t.mem i = r.rdKeys s.mem i := readPacked_congr hw (hidx := hi)
    fun a ⟨ha1, ha2⟩ => hmod.2 a (lt_of_lt_of_le ha2 hfr_k) (by
      simp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, Set.mem_Ico]
      omega)
  have hv_eq : r.rdVals t.mem i = r.rdVals s.mem i := readPacked_congr hw (hidx := hi)
    fun a ⟨ha1, ha2⟩ => hmod.2 a (lt_of_lt_of_le ha2 hfr) (by
      simp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, Set.mem_Ico]
      omega)
  rw [hm, hk, hv_eq]

/-- Write `nd` to node `0`, set header `(1, 0)`, and read node `0` back. -/
@[expose] def nodeHeaderReadWriteProg (r : BTreeSliceRef) (nd : BTreeNode) :
    Memory.Prog BTreeNode := do
  writeBTreeNodeLayoutProg ((r, 0), nd)
  writeSliceHeaderLayoutProg (r, (1, 0))
  readBTreeNodeLayoutProg (r, 0)

theorem two_slice_node_header_rw_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 : ℕ}
    {sl1 : BTreeSlice} {nd : BTreeNode} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hns : 1 ≤ B.nSlice) (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r0.inFrontier B s.frontier) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hm : nd.metaWord < 2 ^ r0.wMeta) (hk : nd.keysWord < 2 ^ r0.wKeys)
    (hv_nd : nd.valsWord < 2 ^ r0.wVals) :
    Memory.FramedTriple w s (nodeHeaderReadWriteProg r0 nd) 26 (r0.ownedSet B)
      fun res t =>
        res = nd ∧
        r0.MemRep B.nSlice ⟨1, 0, fun _ => nd⟩ t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  have ft1 := framedTriple_writeBTreeNodeLayout (u := 0) hv0 hwf hfr hns hm hk hv_nd
  unfold nodeHeaderReadWriteProg
  rw [show (26 : ℕ) = 12 + (8 + 6) from rfl]
  refine Memory.FramedTriple.call ft1 Set.subset_union_right ?_
  rintro _ t1 ⟨hself1, hoth1, hwf1⟩ hmod1
  have hfr1 : r0.inFrontier B t1.frontier := hfr.trans hmod1.1
  have hhef1 := hdrFrame_of_nodeMod hv0 hfr hmod1
  have hnef1 : r0.NodeEntryFrame B 1 s.mem t1.mem := fun i hi _ => hoth1 i hi (by omega)
  have hrep1_1 := other_slice_memRep (r := r0) (r' := r1) (B := B) (tR := true) (bd := 1)
    hoff hwid (by omega) (by omega) (fun _ => by omega) (by nlinarith)
    (Or.inr (by omega)) hhef1 hnef1 hrep1
  have ft2 := framedTriple_writeSliceHeaderLayout hv0 hwf1 hfr1 hns (Nat.zero_le _)
    (nodes := fun _ => nd) fun u hu => by
      have hu0 : u = 0 := by omega
      subst hu0
      exact hself1
  refine Memory.FramedTriple.call ft2 Set.subset_union_left ?_
  rintro _ t2 ⟨hrep0_2, hhef2, hwf2⟩ hmod2
  have hfr2 : r0.inFrontier B t2.frontier := hfr1.trans hmod2.1
  have hrep1_2 := other_slice_memRep (r := r0) (r' := r1) (B := B) (tR := true) (bd := 1)
    hoff hwid (by omega) (by omega) (fun _ => by omega) (by nlinarith)
    (Or.inr (by omega)) hhef2 (nodeFrame_of_hdrMod hv0 hfr1 hmod2) hrep1_1
  have ft3 := framedTriple_readBTreeNodeLayout hv0 hfr2 (by decide : 0 < 1) hrep0_2
  exact Memory.FramedTriple.call_eq_tail ft3 (Set.empty_subset _) ⟨rfl, hrep0_2, hrep1_2, hwf2⟩

theorem two_slice_reset_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 : ℕ}
    {sl1 : BTreeSlice} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep1 : r1.MemRep B.nSlice sl1 s.mem) :
    Memory.RWConfined (r0.hdrOwnedSet B) (r0.hdrOwnedSet B) s
      (resetBTreeSliceLayoutProg r0) ∧
    Memory.FramedTriple w s (resetBTreeSliceLayoutProg r0) 8 (r0.hdrOwnedSet B)
      fun _ t =>
        r0.MemRep B.nSlice zeroBTreeSlice t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  refine ⟨rwConfined_resetBTreeSliceLayout hv0.w_pos hv0.hhdrIdx,
    Triple.mono (framedTriple_resetBTreeSliceLayout hv0 hwf hfr) le_rfl ?_⟩
  rintro _ t ⟨hmod, hrep0, hhef, hwf'⟩
  refine ⟨hmod, hrep0, ?_, hwf'⟩
  exact other_slice_memRep (r := r0) (r' := r1) (B := B) (tR := true) (bd := 0)
    hoff hwid (by omega) (by omega) (fun _ => by omega) (by nlinarith)
    (Or.inr (by omega)) hhef (nodeFrame_of_hdrMod hv0 hfr hmod) hrep1

/-! ## 2. Two-slice `FramedTriple` lookup clients -/

theorem two_slice_lookup_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl0 sl1 : BTreeSlice} {mf0 : ℕ → Option ℕ} {s : Memory.State}
    (hv0 : r0.Valid B w) (hfr : r0.inFrontier B s.frontier)
    (hrep0 : r0.MemRep B.nSlice sl0 s.mem) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf0) (hq : q < 2 ^ r0.fpBits) :
    Memory.RWConfined (r0.ownedSet B) ∅ s (btreeLookupLayoutProg (r0, q)) ∧
    Memory.FramedTriple w s (btreeLookupLayoutProg (r0, q)) 262 ∅
      fun res t =>
        res = (match mf0 q with | some v => (1, v) | none => (0, 0)) ∧
        r0.MemRep B.nSlice sl0 t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem := by
  obtain ⟨_, _, _, hrw⟩ := btreeLookupLayoutProg_spec hv0 hrep0 hval0 hq (s := s)
  refine ⟨hrw, Triple.mono (framedTriple_btreeLookupLayout hv0 hfr hrep0 hval0 hq) le_rfl ?_⟩
  rintro _ t ⟨hmod, hres, rfl⟩
  exact ⟨hmod, hres, hrep0, hrep1⟩

theorem two_slice_reset_then_lookup_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 q : ℕ}
    {sl1 : BTreeSlice} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep1 : r1.MemRep B.nSlice sl1 s.mem) (hq : q < 2 ^ r0.fpBits) :
    Memory.FramedTriple w s
      (do
        resetBTreeSliceLayoutProg r0
        btreeLookupLayoutProg (r0, q))
      270 (r0.hdrOwnedSet B)
      fun res t =>
        res = (0, 0) ∧
        r0.MemRep B.nSlice zeroBTreeSlice t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem := by
  have ⟨_, ft1⟩ := two_slice_reset_framedTriple hoff hwid hhdr0 hhdr1 hnb0 hnb1 hcap htot hN1
    hv0 hwf hfr hrep1
  rw [show (270 : ℕ) = 8 + 262 from rfl]
  refine Memory.FramedTriple.call ft1 le_rfl ?_
  rintro _ t1 ⟨hrep0_1, hrep1_1, _⟩ hmod1
  have hfr1 : r0.inFrontier B t1.frontier := hfr.trans hmod1.1
  have hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin zeroBTreeSlice (fun _ => none) :=
    Or.inl ⟨rfl, rfl⟩
  have ft2 := framedTriple_btreeLookupLayout hv0 hfr1 hrep0_1 hval0 hq
  exact Triple.mono (ft2.frame_mono (Set.empty_subset _)) le_rfl
    fun res t ⟨hmod2, hres, ht_eq⟩ => ⟨hmod2, hres, ht_eq ▸ hrep0_1, ht_eq ▸ hrep1_1⟩

/-! ## 3. Two-slice `FramedTriple` mutating clients (`Update`, `Delete`, `Insert`) -/

private theorem two_slice_preserve {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds}
    {N1 bd : ℕ} {sl1 : BTreeSlice} {s t : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hbd : bd ≤ B.nSlice)
    (hhef : r0.HdrEntryFrame B true s.mem t.mem)
    (hnef : r0.NodeEntryFrame B bd s.mem t.mem)
    (hrep1 : r1.MemRep B.nSlice sl1 s.mem) :
    r1.MemRep B.nSlice sl1 t.mem :=
  other_slice_memRep (r := r0) (r' := r1) (B := B) (tR := true) (bd := bd)
    hoff hwid (by omega) (by omega) (fun _ => by omega) (by nlinarith)
    (Or.inr (by omega)) hhef hnef hrep1

theorem two_slice_update_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 q newVal : ℕ}
    {sl0 sl1 : BTreeSlice} {mf0 : ℕ → Option ℕ} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep0 : r0.MemRep B.nSlice sl0 s.mem) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf0)
    (hq : q < 2 ^ r0.fpBits) (hval : newVal < 2 ^ r0.wValLane) :
    Memory.FramedTriple w s (btreeUpdateLayoutProg ((r0, q), newVal)) 274 (r0.nodeOwnedSet B)
      fun _ t =>
        r0.MemRep B.nSlice (btreeUpdate r0.fpBits r0.wValLane r0.tMin sl0 q newVal) t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  refine Triple.mono (framedTriple_btreeUpdateLayout hv0 hwf hfr hrep0 hval0 hq hval) le_rfl ?_
  rintro _ t ⟨hmod, hrep0', hnef, hwf'⟩
  exact ⟨hmod, hrep0', two_slice_preserve hoff hwid hhdr0 hhdr1 hnb0 hnb1 hcap htot hN1 hrep0.1
    (hdrFrame_of_nodeMod hv0 hfr hmod) hnef hrep1, hwf'⟩

theorem two_slice_delete_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 q : ℕ}
    {sl0 sl1 : BTreeSlice} {mf0 : ℕ → Option ℕ} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep0 : r0.MemRep B.nSlice sl0 s.mem) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf0) (hq : q < 2 ^ r0.fpBits) :
    Memory.FramedTriple w s (btreeDeleteLayoutProg (r0, q)) 274 (r0.nodeOwnedSet B)
      fun _ t =>
        r0.MemRep B.nSlice (btreeDelete r0.fpBits r0.wValLane r0.tMin sl0 q) t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  refine Triple.mono (framedTriple_btreeDeleteLayout hv0 hwf hfr hrep0 hval0 hq) le_rfl ?_
  rintro _ t ⟨hmod, hrep0', hnef, hwf'⟩
  exact ⟨hmod, hrep0', two_slice_preserve hoff hwid hhdr0 hhdr1 hnb0 hnb1 hcap htot hN1 hrep0.1
    (hdrFrame_of_nodeMod hv0 hfr hmod) hnef hrep1, hwf'⟩

theorem two_slice_insert_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 q val : ℕ}
    {sl0 sl1 : BTreeSlice} {mf0 : ℕ → Option ℕ} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep0 : r0.MemRep B.nSlice sl0 s.mem) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf0)
    (halloc : sl0.alloc + hMaxBTree + 2 ≤ B.nSlice)
    (hq : q < 2 ^ r0.fpBits) (hval : val < 2 ^ r0.wValLane) :
    Memory.FramedTriple w s (btreeInsertLayoutProg ((r0, q), val)) 2426 (r0.ownedSet B)
      fun _ t =>
        r0.MemRep B.nSlice (btreeInsert r0.fpBits r0.wValLane r0.tMin sl0 q val) t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  refine Triple.mono (framedTriple_btreeInsertLayout hv0 hwf hfr hrep0 hval0 halloc hq hval)
    le_rfl ?_
  rintro _ t ⟨hmod, hrep0', hnef, hhef, hwf'⟩
  exact ⟨hmod, hrep0', two_slice_preserve hoff hwid hhdr0 hhdr1 hnb0 hnb1 hcap htot hN1 hrep0'.1
    hhef hnef hrep1, hwf'⟩

section ConcreteTwoSliceInsert

@[expose] def insertBounds : BTreePoolBounds :=
  { hdrCap := 4, totalNodes := 88, nSlice := 44 }

@[expose] def insertRef0 : BTreeSliceRef :=
  { base := 0, offHdr := 0, offMeta := 3, offKeys := 13, offVals := 48,
    hdrBits := 6, w := 48, wMeta := 4, wKeys := 18, wVals := 36,
    fpBits := 1, wValLane := 6, tMin := 3, hdrIdx := 0, nodeBase := 0 }

@[expose] def insertRef1 : BTreeSliceRef :=
  { insertRef0 with hdrIdx := 2, nodeBase := 44 }

@[expose] def sibNode : BTreeNode := ⟨3, 0, 7⟩

@[expose] def sibSlice : BTreeSlice :=
  { alloc := 1, root := 0, nodes := fun _ => sibNode }

@[expose] def insertZeroState : Memory.State :=
  { mem := fun _ => 0, frontier := 116 }

@[expose] def initSibProg : Memory.Prog Unit := do
  writeBTreeNodeLayoutProg ((insertRef1, 0), sibNode)
  writeSliceHeaderLayoutProg (insertRef1, (1, 0))

@[expose] def concreteTwoSliceInsertProg : Memory.Prog Unit := do
  initSibProg
  btreeInsertLayoutProg ((insertRef0, 0), 5)

private theorem insertRef0_valid : insertRef0.Valid insertBounds 48 := by
  have hpacked :
      packedWords 4 6 48 = 3 ∧ packedWords 88 4 48 = 10 ∧
      packedWords 88 18 48 = 35 ∧ packedWords 88 36 48 = 68 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  refine ⟨rfl, by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · change 0 + packedWords 4 6 48 ≤ 3
    rw [hpacked.1]
  · change 3 + packedWords 88 4 48 ≤ 13
    rw [hpacked.2.1]
  · change 13 + packedWords 88 18 48 ≤ 48
    rw [hpacked.2.2.1]
  · change insertRef0.endAddr insertBounds < 2 ^ 48
    dsimp only [BTreeSliceRef.endAddr, insertRef0, insertBounds]
    rw [hpacked.2.2.2]
    decide

private theorem init_sib_framedTriple :
    Memory.FramedTriple 48 insertZeroState initSibProg 20 (insertRef0.ownedSet insertBounds)
      fun _ t =>
        insertRef0.MemRep 44 emptyBTreeSlice t.mem ∧
        insertRef1.MemRep 44 sibSlice t.mem ∧
        Memory.WellFormed 48 t := by
  have hv1 : insertRef1.Valid insertBounds 48 :=
    { insertRef0_valid with hhdrIdx := by decide, hnodeRange := by decide }
  have hwf0 : Memory.WellFormed 48 insertZeroState :=
    ⟨by
      dsimp only [insertZeroState]
      decide,
     fun _ => by
      dsimp only [insertZeroState]
      decide⟩
  have hfr1 : insertRef1.inFrontier insertBounds insertZeroState.frontier := by
    dsimp only [BTreeSliceRef.inFrontier, BTreeSliceRef.endAddr, insertRef1, insertRef0,
      insertBounds, insertZeroState]
    decide
  have hrep0_0 : insertRef0.MemRep 44 emptyBTreeSlice insertZeroState.mem :=
    ⟨by decide, readPacked_zero rfl rfl, readPacked_zero rfl rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  have ft1 := framedTriple_writeBTreeNodeLayout (u := 0) hv1 hwf0 hfr1 (by decide : 0 < 44)
    (by decide) (by decide) (by decide) (nd := sibNode)
  unfold initSibProg
  rw [show (20 : ℕ) = 12 + 8 from rfl]
  refine Memory.FramedTriple.call ft1 Set.subset_union_right ?_
  rintro _ t1 ⟨hself1, _, hwf1⟩ hmod1
  have hhef1 := hdrFrame_of_nodeMod hv1 hfr1 hmod1
  have hrep0_1 : insertRef0.MemRep 44 emptyBTreeSlice t1.mem :=
    ⟨by decide,
     (hhef1 0 (by decide) (by decide) (by decide)).trans hrep0_0.2.1,
     (hhef1 1 (by decide) (by decide) (by decide)).trans hrep0_0.2.2.1,
     fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  have ft2 := framedTriple_writeSliceHeaderLayout (newA := 1) (newR := 0) hv1 hwf1
    (hfr1.trans hmod1.1) (by decide) (Nat.zero_le _) (nodes := fun _ => sibNode)
    fun u hu => by
      have hu0 : u = 0 := by omega
      subst hu0
      exact hself1
  exact Triple.mono (ft2.frame_mono (S' := insertRef0.ownedSet insertBounds)
    Set.subset_union_left) le_rfl
    fun _ t2 ⟨hmod2, hrep1_2, hhef2, hwf2⟩ =>
      ⟨hmod2,
        ⟨by decide,
          (hhef2 0 (by decide) (by decide) (by decide)).trans hrep0_1.2.1,
          (hhef2 1 (by decide) (by decide) (by decide)).trans hrep0_1.2.2.1,
          fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
        hrep1_2, hwf2⟩

theorem two_slice_insert_concrete :
    Memory.FramedTriple 48 insertZeroState concreteTwoSliceInsertProg 2446
      (insertRef0.ownedSet insertBounds)
      fun _ t =>
        insertRef0.MemRep 44 (btreeInsert 1 6 3 emptyBTreeSlice 0 5) t.mem ∧
        insertRef1.MemRep 44 sibSlice t.mem ∧
        Memory.WellFormed 48 t := by
  have hfr0 : insertRef0.inFrontier insertBounds insertZeroState.frontier := by
    dsimp only [BTreeSliceRef.inFrontier, BTreeSliceRef.endAddr, insertRef0, insertBounds,
      insertZeroState]
    decide
  unfold concreteTwoSliceInsertProg
  rw [show (2446 : ℕ) = 20 + 2426 from rfl]
  refine Memory.FramedTriple.call init_sib_framedTriple le_rfl ?_
  rintro _ t ⟨hrep0, hrep1, hwf⟩ hmod
  have hmax : emptyBTreeSlice.alloc + hMaxBTree + 2 ≤ insertBounds.nSlice := by
    rw [hMaxBTree_eq]
    decide
  exact two_slice_insert_framedTriple (N1 := 2) (q := 0) (val := 5)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) insertRef0_valid hwf (hfr0.trans hmod.1) hrep0
    hrep1 (Or.inl ⟨rfl, rfl⟩) hmax (by decide) (by decide)

end ConcreteTwoSliceInsert

/-! ## 4. Ordinary-import checks for `DescendLoopLayoutPre` and `DescendLoopGenPre` -/

private example (w q cur fuel : ℕ) (r : BTreeSliceRef) (s : Memory.State)
    (h : DescendLoopLayoutPre w (((r, q), cur), fuel + 1) s) :
    DescendLoopLayoutPre w (((r, q), cur), 0) s ∧
      ∃ B sl isRoot lo hi mf T,
        r.Valid B w ∧ r.MemRep B.nSlice sl s.mem ∧ T.rootIdx = cur ∧
        lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ r.fpBits ∧
        ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T :=
  ⟨descendLoopLayoutPre_zero w (r, q) cur s, descendLoopLayoutPre_succ_exists h⟩

private example {w q cur fuel : ℕ} {cp : WhpCoreParams} {base sIdx : ℕ} {s : Memory.State}
    (h1 : WhpLargeEnvGen w cp base) (h2 : sIdx < 3 * wpM cp)
    (h3 : DescendLoopLayoutPre w (((whpBTreeSliceRef cp base sIdx, q), cur), fuel) s) :
    DescendLoopGenPre w (((((cp, base), sIdx), q), cur), fuel) s ∧
      (WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp) :=
  let hgen : DescendLoopGenPre w (((((cp, base), sIdx), q), cur), fuel) s := ⟨h1, h2, h3⟩
  ⟨hgen, hgen.1, hgen.2.1⟩

section Regression14497

example :
    RealizesBounded .exact btreeUpdateGenProg
      (encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (encode (α := Unit))
      BTreeModGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeUpdateGen

example (cp : WhpCoreParams) (base sIdx q newVal : ℕ) :
    btreeUpdateGenProg ((((cp, base), sIdx), q), newVal) =
      (do
        let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
        btreeUpdateLayoutProg ((r, q), newVal)) :=
  btreeUpdateGenProg_eq cp base sIdx q newVal

example (cp : WhpCoreParams) (base sIdx q newVal : ℕ) :
    btreeUpdateGenProg ((((cp, base), sIdx), q), newVal) =
      (do
        let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
        btreeUpdateLayoutProg ((r, q), newVal)) := by
  unfold btreeUpdateGenProg
  rfl

end Regression14497

end CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBTreeProg
