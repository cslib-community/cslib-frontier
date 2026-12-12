/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctTailOps
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Epoch SWAR B+-Tree Layout Adapter (`BTreeEpochLayout`, `LargeBTreeProg`)

Adapts the layout-parameterized SWAR B+-tree layer `SuccinctWhp` (`BTreeSliceRef`,
`BTreePoolBounds`, `resetBTreeSliceLayoutProg`, `btreeLookupLayoutProg`, `btreeDeleteLayoutProg`,
`btreeUpdateLayoutProg`, `btreeInsertLayoutProg`) to the large-epoch bucket-pool addressing used
by the resizable succinct high-probability dictionary targets (`#3167` and `#5356`, motivated by
[BenderFarachColtonKuszmaulKuszmaul2024]).

Each bucket `b < numBuckets` and slice role `role < 3` occupies packed header pair
`(hdrIdx, hdrIdx + 1) = (16 * b + 6 + 2 * role, 16 * b + 7 + 2 * role)` (slots `6..11`) inside the
`16 * numBuckets`-entry bucket scalar region `offBkt` and contiguous node interval
`[(3 * b + role) * nSlice, (3 * b + role + 1) * nSlice)` inside `offMeta`, `offKeys`, `offVals`.
Because `(alloc, root)` reside in packed `offBkt` rather than the `32`-word epoch header, this
adapter requires zero extra unpacked header words and zero edits to `SuccinctWhpBTreeProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BTreeEpochLayout`,
  `epochBTreeLayout`, `BTreeEpochLayout.totalNodes`, `BTreeEpochLayout.endAddr`,
  `BTreeEpochLayout.inFrontier`, `BTreeEpochLayout.toPoolBounds`, `BTreeEpochLayout.toSliceRef`,
  `BTreeEpochLayout.OwnsAddr`, `BTreeEpochLayout.MatchesWhp`, `BTreeEpochLayout.Valid`:
  offset-parameterized 15-field epoch layout, `BTreeSliceRef` projection, and validity invariant.

## Main results

* `BTreeEpochLayout.toSliceRef_ownedSet`, `BTreeEpochLayout.toSliceRef_inFrontier`,
  `BTreeEpochLayout.Valid.toSliceRefValid`, `valid_epochBTreeLayout`:
  `BTreeSliceRef` bridge and epoch parameter validation.
* `BTreeEpochLayout.other_slice_memRep`, `BTreeEpochLayout.other_bkt_slot_eq_of_hdrFrame`,
  `BTreeEpochLayout.nodeOut_other_bkt_slot_eq`, `BTreeEpochLayout.memRep_congr_owned`:
  cross-slice and per-bucket caller-slot frame laws.
* `resetBTreeSliceLayoutProg_validWhpSlice`, `framedTriple_btreeLookup`,
  `framedTriple_btreeDelete`, `framedTriple_btreeUpdate`, `framedTriple_btreeInsert`:
  `Memory.FramedTriple` specifications pairing `BTreeSliceRef.MemRep`, `ValidWhpSlice`,
  cross-slice non-interference, and bucket-slot preservation.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: `BTreeEpochLayout`, `BTreeSliceRef` Bridge, and Static Validity -/

/-- Named memory layout descriptor for the `3 * numBuckets` SWAR B+-tree slices of an epoch,
parameterized by base address `metaBase` and segment offsets `offBkt`, `offMeta`, `offKeys`, and
`offVals`. -/
structure BTreeEpochLayout where
  /-- Base word address of the enclosing epoch metadata region. -/
  metaBase : ℕ
  /-- Word offset of the `16 * numBuckets`-entry bucket scalar table (`ptrB` bits). -/
  offBkt : ℕ
  /-- Word offset of the `3 * numBuckets * nSlice`-entry `metaWord` array (`wMeta` bits). -/
  offMeta : ℕ
  /-- Word offset of the `3 * numBuckets * nSlice`-entry `keysWord` array (`wKeys` bits). -/
  offKeys : ℕ
  /-- Word offset of the `3 * numBuckets * nSlice`-entry `valsWord` array (`wVals` bits). -/
  offVals : ℕ
  /-- Scalar pointer width `globalPtrBits N`. -/
  ptrB : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Node metadata width `nodeMetaBitsWhp N`. -/
  wMeta : ℕ
  /-- Packed keys-word width `keysWordBitsWhp N = 2 * tMin * (fpBits + 2)`. -/
  wKeys : ℕ
  /-- Packed vals-word width `valsWordBitsWhp N = 2 * tMin * wValLane`. -/
  wVals : ℕ
  /-- Fingerprint bit-width `fpBitsWhp N`. -/
  fpBits : ℕ
  /-- Value/child lane bit-width `valLaneBitsWhp N`. -/
  wValLane : ℕ
  /-- Minimum internal branching parameter `tMinWhp N`. -/
  tMin : ℕ
  /-- Node capacity per slice `nSliceWhp N`. -/
  nSlice : ℕ
  /-- Number of buckets `numBucketsWhp N`. -/
  numBuckets : ℕ
  deriving DecidableEq

/-- Concrete `BTreeEpochLayout` tying widths and slice capacities at capacity `N` and word width
`w` to `SuccinctWhpParams`, parameterized by segment offsets `(metaBase, offBkt, offMeta, offKeys,
offVals)`. -/
@[expose] def epochBTreeLayout (N w metaBase offBkt offMeta offKeys offVals : ℕ) :
    BTreeEpochLayout where
  metaBase := metaBase
  offBkt := offBkt
  offMeta := offMeta
  offKeys := offKeys
  offVals := offVals
  ptrB := globalPtrBits N
  w := w
  wMeta := nodeMetaBitsWhp N
  wKeys := keysWordBitsWhp N
  wVals := valsWordBitsWhp N
  fpBits := fpBitsWhp N
  wValLane := valLaneBitsWhp N
  tMin := tMinWhp N
  nSlice := nSliceWhp N
  numBuckets := numBucketsWhp N

namespace BTreeEpochLayout

/-- Total nodes `3 * numBuckets * nSlice` across all slices. -/
@[expose] def totalNodes (L : BTreeEpochLayout) : ℕ :=
  3 * L.numBuckets * L.nSlice

/-- Exclusive upper word bound of the packed B+-tree arrays. -/
@[expose] def endAddr (L : BTreeEpochLayout) : ℕ :=
  L.metaBase + L.offVals + packedWords L.totalNodes L.wVals L.w

/-- Frontier guard ensuring all four packed B+-tree arrays lie strictly below `fr`. -/
@[expose] def inFrontier (L : BTreeEpochLayout) (fr : ℕ) : Prop :=
  L.endAddr ≤ fr

/-- Ghost pool capacities `(16 * numBuckets, totalNodes, nSlice)` for `SuccinctWhpBTreeProg`. -/
@[expose] def toPoolBounds (L : BTreeEpochLayout) : BTreePoolBounds where
  hdrCap := 16 * L.numBuckets
  totalNodes := L.totalNodes
  nSlice := L.nSlice

/-- `BTreeSliceRef` for `(b, role)` using SOSA header slots `16 * b + 6 + 2 * role` and
`16 * b + 7 + 2 * role`. -/
@[expose] def toSliceRef (L : BTreeEpochLayout) (b role : ℕ) : BTreeSliceRef where
  base := L.metaBase
  offHdr := L.offBkt
  offMeta := L.offMeta
  offKeys := L.offKeys
  offVals := L.offVals
  hdrBits := L.ptrB
  w := L.w
  wMeta := L.wMeta
  wKeys := L.wKeys
  wVals := L.wVals
  fpBits := L.fpBits
  wValLane := L.wValLane
  tMin := L.tMin
  hdrIdx := 16 * b + 6 + 2 * role
  nodeBase := (3 * b + role) * L.nSlice

/-- Word-address footprint owned by `L` across `offBkt`, `offMeta`, `offKeys`, and `offVals`. -/
@[expose] def OwnsAddr (L : BTreeEpochLayout) : Set ℕ :=
  (L.toSliceRef 0 0).ownedSet L.toPoolBounds

/-- Witness that `L`'s slice parameters match the `SuccinctWhp` schedule at capacity `N`. -/
structure MatchesWhp (L : BTreeEpochLayout) (N : ℕ) : Prop where
  /-- Fingerprint bit-width matches `fpBitsWhp N`. -/
  hfp : L.fpBits = fpBitsWhp N
  /-- Value lane bit-width matches `valLaneBitsWhp N`. -/
  hwv : L.wValLane = valLaneBitsWhp N
  /-- Minimum degree matches `tMinWhp N`. -/
  htm : L.tMin = tMinWhp N
  /-- Slice node capacity matches `nSliceWhp N`. -/
  hns : L.nSlice = nSliceWhp N

/-- Every slice reference `(b, role)` shares the full-epoch `OwnsAddr` footprint. -/
theorem toSliceRef_ownedSet (L : BTreeEpochLayout) (b role : ℕ) :
    (L.toSliceRef b role).ownedSet L.toPoolBounds = L.OwnsAddr :=
  rfl

/-- Slice frontier predicate agrees definitionally with `L.inFrontier fr`. -/
theorem toSliceRef_inFrontier (L : BTreeEpochLayout) (b role fr : ℕ) :
    (L.toSliceRef b role).inFrontier L.toPoolBounds fr ↔ L.inFrontier fr :=
  Iff.rfl

/-- Static parameter, disjointness, and word-fit invariant for `BTreeEpochLayout` at machine word
width `wM`. -/
structure Valid (L : BTreeEpochLayout) (wM : ℕ) : Prop where
  /-- Machine word width matches `L.w`. -/
  hwEq : wM = L.w
  /-- Bucket scalar width fits in a machine word. -/
  hptrBits : L.ptrB ≤ wM
  /-- Minimum internal branching degree is at least `8`. -/
  htMin : 8 ≤ L.tMin
  /-- Fingerprint bit-width is positive. -/
  hfpPos : 1 ≤ L.fpBits
  /-- Value lane width is positive. -/
  hwValPos : 1 ≤ L.wValLane
  /-- Node metadata width fits strictly inside a machine word. -/
  hwMeta : L.wMeta < wM
  /-- Keys-word width equals `2 * tMin * (fpBits + 2)`. -/
  hwKeys : L.wKeys = 2 * L.tMin * (L.fpBits + 2)
  /-- Values-word width equals `2 * tMin * wValLane`. -/
  hwVals : L.wVals = 2 * L.tMin * L.wValLane
  /-- SWAR rank convolution fits strictly below `wM` bits. -/
  h4key : 4 * L.tMin * (L.fpBits + 2) < wM
  /-- Fourfold value lanes fit strictly below `wM` bits. -/
  h4val : 4 * L.tMin * L.wValLane < wM
  /-- Node metadata bits represent counts up to `2 * tMin - 1`. -/
  hmetaCap : 4 * L.tMin ≤ 2 ^ L.wMeta
  /-- Key lanes represent `2 * tMin`. -/
  hkeyCap : 2 * L.tMin < 2 ^ (L.fpBits + 2)
  /-- Value lanes represent slice node indices up to `nSlice`. -/
  hnSliceVal : L.nSlice < 2 ^ L.wValLane
  /-- Each slice holds at least `64` nodes. -/
  hnSliceGe : 64 ≤ L.nSlice
  /-- Bucket scalar pointers represent slice node indices up to `nSlice`. -/
  hnSlicePtr : L.nSlice < 2 ^ L.ptrB
  /-- Bucket scalar table capacity fits in a machine word. -/
  hfitHdrCap : Fits wM (16 * L.numBuckets)
  /-- Total node count fits in a machine word. -/
  hfitTot : Fits wM L.totalNodes
  /-- Bucket scalar region precedes `offMeta`. -/
  hdisj0 : L.offBkt + packedWords (16 * L.numBuckets) L.ptrB L.w ≤ L.offMeta
  /-- Node metadata region precedes `offKeys`. -/
  hdisj1 : L.offMeta + packedWords L.totalNodes L.wMeta L.w ≤ L.offKeys
  /-- Node keys region precedes `offVals`. -/
  hdisj2 : L.offKeys + packedWords L.totalNodes L.wKeys L.w ≤ L.offVals
  /-- End address of `offVals` fits in a machine word. -/
  hfitEnd : Fits wM L.endAddr

/-- Lift `L.Valid wM` to `(L.toSliceRef b role).Valid L.toPoolBounds wM` for `b < numBuckets` and
`role < 3`. -/
theorem Valid.toSliceRefValid {L : BTreeEpochLayout} {wM b role : ℕ}
    (hv : L.Valid wM) (hb : b < L.numBuckets) (hrole : role < 3) :
    (L.toSliceRef b role).Valid L.toPoolBounds wM where
  hwEq := hv.hwEq
  hhdrBits := hv.hptrBits
  htMin := by
    have := hv.htMin
    dsimp only [toSliceRef]
    omega
  hwMeta := hv.hwMeta.le
  hwKeys := hv.hwKeys
  hwVals := hv.hwVals
  h4key := hv.h4key.le
  h2val := by
    have := hv.htMin
    have := hv.hwValPos
    have := hv.h4val
    dsimp only [toSliceRef]
    nlinarith
  hmetaCap := hv.hmetaCap
  hkeyCap := hv.hkeyCap
  hnSliceVal := hv.hnSliceVal
  hnSliceHdr := hv.hnSlicePtr
  hhdrIdx := by
    change 16 * b + 6 + 2 * role + 1 < 16 * L.numBuckets
    have hmul : 16 * (b + 1) ≤ 16 * L.numBuckets := Nat.mul_le_mul_left 16 hb
    omega
  hhdrCap := hv.hfitHdrCap
  hnodeRange := by
    change (3 * b + role) * L.nSlice + L.nSlice ≤ 3 * L.numBuckets * L.nSlice
    have hidx : 3 * b + role + 1 ≤ 3 * L.numBuckets := by omega
    calc (3 * b + role) * L.nSlice + L.nSlice
        = (3 * b + role + 1) * L.nSlice := (Nat.succ_mul _ _).symm
      _ ≤ 3 * L.numBuckets * L.nSlice := Nat.mul_le_mul_right _ hidx
  htot := hv.hfitTot
  hdisj0 := hv.hdisj0
  hdisj1 := hv.hdisj1
  hdisj2 := hv.hdisj2
  hfitEnd := hv.hfitEnd

end BTreeEpochLayout

/-- `epochBTreeLayout` satisfies `BTreeEpochLayout.Valid w` whenever `whpThreshold c ≤ N`,
`N ≤ U < 2^w`, the four regions are disjoint, and the packed end address fits in `w` bits. -/
theorem valid_epochBTreeLayout {c U w N metaBase offBkt offMeta offKeys offVals : ℕ}
    (hth : whpThreshold c ≤ N) (hNU : N ≤ U) (hU : Fits w U)
    (hdisj0 : offBkt + packedWords (16 * numBucketsWhp N) (globalPtrBits N) w ≤ offMeta)
    (hdisj1 : offMeta + packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w ≤ offKeys)
    (hdisj2 : offKeys + packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w ≤ offVals)
    (hfitEnd : Fits w
      (metaBase + offVals + packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w)) :
    (epochBTreeLayout N w metaBase offBkt offMeta offKeys offVals).Valid w := by
  have hlog_w := log_n_max_lt_w hth hNU hU
  have hptr_w := globalPtrBits_le_w hNU hU
  have hconv := (swarConvBits_lt_log hth).trans hlog_w
  have hvl_log := (valsWordBitsWhp_lt_log hth).trans hlog_w
  obtain ⟨_, hns_lt, _⟩ := large_bounds_lt_n_max hth
  obtain ⟨⟨_, hmeta_cap, hkey_cap, hns_val⟩, ht8⟩ := btree_slice_param_bounds hth
  have htot_eq :
      (epochBTreeLayout N w metaBase offBkt offMeta offKeys offVals).totalNodes =
        totalBTreeNodesWhp N := by
    dsimp only [BTreeEpochLayout.totalNodes, epochBTreeLayout, totalBTreeNodesWhp]
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have htot_le := totalBTreeNodesWhp_le_n_max hth
  have hN_w : Fits w N := hU.of_le hNU
  have hell := Dynamic.one_le_logLogFactor N
  have h4val : 4 * tMinWhp N * valLaneBitsWhp N < w := by
    have hlt : valLaneBitsWhp N < keyLaneBitsWhp N := by
      unfold valLaneBitsWhp keyLaneBitsWhp fpBitsWhp
      omega
    exact (Nat.mul_lt_mul_of_pos_left hlt (by omega)).trans hconv
  have hnm_w : nodeMetaBitsWhp N < w := by
    unfold nodeMetaBitsWhp
    unfold valLaneBitsWhp at h4val
    nlinarith
  have hfp_pos : 1 ≤ fpBitsWhp N := by
    unfold fpBitsWhp
    omega
  have hwv_pos : 1 ≤ valLaneBitsWhp N := by
    unfold valLaneBitsWhp
    omega
  refine ⟨rfl, ?_, ht8, hfp_pos, hwv_pos,
    hnm_w, rfl, rfl, hconv, h4val, hmeta_cap, hkey_cap, hns_val, sixty_four_le_nSliceWhp N,
    lt_two_pow_globalPtrBits_of_le_n_max hns_lt.le, hN_w.of_le h16M,
    htot_eq ▸ hN_w.of_le htot_le, hdisj0, htot_eq ▸ hdisj1, htot_eq ▸ hdisj2, ?_⟩
  · simpa only [epochBTreeLayout] using hptr_w
  · rw [BTreeEpochLayout.endAddr]
    simp only [epochBTreeLayout] at htot_eq ⊢
    rw [htot_eq]
    exact hfitEnd

/-! ## Section 2: Cross-Slice and Bucket-Slot Framing -/

namespace BTreeEpochLayout

/-- Preservation of `(b', role') ≠ (b, role)` slice `MemRep` across `HdrEntryFrame` and
`NodeEntryFrame`. -/
theorem other_slice_memRep {L : BTreeEpochLayout} {wM b role b' role' bd : ℕ}
    {tR : Bool} {sl₂ : BTreeSlice} {m₁ m₂ : ℕ → ℕ}
    (hv : L.Valid wM) (hb : b < L.numBuckets) (hrole : role < 3)
    (hb' : b' < L.numBuckets) (hrole' : role' < 3) (hne : b' ≠ b ∨ role' ≠ role)
    (hbd : bd ≤ L.nSlice)
    (hhef : (L.toSliceRef b role).HdrEntryFrame L.toPoolBounds tR m₁ m₂)
    (hnef : (L.toSliceRef b role).NodeEntryFrame L.toPoolBounds bd m₁ m₂)
    (hrep₂ : (L.toSliceRef b' role').MemRep L.nSlice sl₂ m₁) :
    (L.toSliceRef b' role').MemRep L.nSlice sl₂ m₂ := by
  have hr := hv.toSliceRefValid hb hrole
  have hr' := hv.toSliceRefValid hb' hrole'
  have hidx_ne : 3 * b' + role' ≠ 3 * b + role := by omega
  have hdisj :
      (L.toSliceRef b' role').nodeBase + L.toPoolBounds.nSlice ≤ (L.toSliceRef b role).nodeBase ∨
        (L.toSliceRef b role).nodeBase + bd ≤ (L.toSliceRef b' role').nodeBase := by
    dsimp only [toSliceRef, toPoolBounds]
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · left
      calc (3 * b' + role') * L.nSlice + L.nSlice
          = (3 * b' + role' + 1) * L.nSlice := (Nat.succ_mul _ _).symm
        _ ≤ (3 * b + role) * L.nSlice := Nat.mul_le_mul_right _ hlt
    · right
      have hbd' : (3 * b + role) * L.nSlice + bd ≤ (3 * b + role + 1) * L.nSlice := by
        calc (3 * b + role) * L.nSlice + bd
            ≤ (3 * b + role) * L.nSlice + L.nSlice := Nat.add_le_add_left hbd _
          _ = (3 * b + role + 1) * L.nSlice := (Nat.succ_mul _ _).symm
      exact hbd'.trans (Nat.mul_le_mul_right _ hgt)
  have h0 : (L.toSliceRef b' role').hdrIdx ≠ (L.toSliceRef b role).hdrIdx ∧
      (L.toSliceRef b' role').hdrIdx + 1 ≠ (L.toSliceRef b role).hdrIdx := by
    dsimp only [toSliceRef]
    omega
  have h1 : tR = true → (L.toSliceRef b' role').hdrIdx ≠ (L.toSliceRef b role).hdrIdx + 1 ∧
      (L.toSliceRef b' role').hdrIdx + 1 ≠ (L.toSliceRef b role).hdrIdx + 1 := by
    intro _
    dsimp only [toSliceRef]
    omega
  exact SuccinctWhp.other_slice_memRep (r := L.toSliceRef b role) (r' := L.toSliceRef b' role')
    rfl rfl hr'.hhdrIdx h0 h1 hr'.hnodeRange hdisj hhef hnef hrep₂

/-- Preservation of bucket scalar slots outside `{16 * b + 6 + 2 * role}` (and
`{16 * b + 7 + 2 * role}` when `tR = true`) under `HdrEntryFrame`. -/
theorem other_bkt_slot_eq_of_hdrFrame {L : BTreeEpochLayout} {b role slot : ℕ}
    {tR : Bool} {m₁ m₂ : ℕ → ℕ}
    (hslot : slot < 16 * L.numBuckets)
    (h0 : slot ≠ 16 * b + 6 + 2 * role)
    (h1 : tR = true → slot ≠ 16 * b + 7 + 2 * role)
    (hhef : (L.toSliceRef b role).HdrEntryFrame L.toPoolBounds tR m₁ m₂) :
    readPacked (L.metaBase + L.offBkt) L.ptrB L.w m₂ slot =
      readPacked (L.metaBase + L.offBkt) L.ptrB L.w m₁ slot := by
  refine hhef slot hslot h0 fun ht => ?_
  have hne := h1 ht
  dsimp only [toSliceRef]
  omega

/-- Preservation of all `16 * L.numBuckets` bucket scalar slots whenever memory agrees outside
slice `(b, role)`'s `nodeOwnedSet`. -/
theorem nodeOut_other_bkt_slot_eq {L : BTreeEpochLayout} {wM b role slot : ℕ}
    {m₁ m₂ : ℕ → ℕ} (hv : L.Valid wM) (hb : b < L.numBuckets) (hrole : role < 3)
    (hslot : slot < 16 * L.numBuckets)
    (hout : ∀ a, a ∉ (L.toSliceRef b role).nodeOwnedSet L.toPoolBounds → m₂ a = m₁ a) :
    readPacked (L.metaBase + L.offBkt) L.ptrB L.w m₂ slot =
      readPacked (L.metaBase + L.offBkt) L.ptrB L.w m₁ slot :=
  (hv.toSliceRefValid hb hrole).rdHdr_congr_of_nodeOut hslot hout

/-- Slice `MemRep` is invariant across memories agreeing on `L.OwnsAddr`. -/
theorem memRep_congr_owned {L : BTreeEpochLayout} {wM b role : ℕ} {sl : BTreeSlice}
    {m₁ m₂ : ℕ → ℕ} (hv : L.Valid wM) (hb : b < L.numBuckets) (hrole : role < 3)
    (hmem : ∀ a ∈ L.OwnsAddr, m₂ a = m₁ a)
    (hrep : (L.toSliceRef b role).MemRep L.nSlice sl m₁) :
    (L.toSliceRef b role).MemRep L.nSlice sl m₂ :=
  let hr := hv.toSliceRefValid hb hrole
  BTreeSliceRef.MemRep.congr hr.w_pos hrep hmem hr.hhdrIdx hr.hnodeRange

end BTreeEpochLayout

/-! ## Section 3: SOSA `ValidWhpSlice` & `FramedTriple` Specifications -/

private theorem epoch_slice_setup {c w N b role insCount : ℕ} {L : BTreeEpochLayout}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (hv : L.Valid w) (hm : L.MatchesWhp N) (hb : b < L.numBuckets) (hrole : role < 3)
    (hth : whpThreshold c ≤ N) (hins : insCount ≤ 8 * (slabScale N) ^ 12)
    (hv_sl : ValidWhpSlice N insCount sl mapFn) :
    let r := L.toSliceRef b role
    r.Valid L.toPoolBounds w ∧
    sl.alloc + hMaxBTree + 4 < L.nSlice ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mapFn := by
  have ⟨halloc, hvalid⟩ := toBTreeSliceValid hth hins hv_sl
  refine ⟨hv.toSliceRefValid hb hrole, hm.hns ▸ halloc, ?_⟩
  simpa only [BTreeEpochLayout.toSliceRef, hm.hfp, hm.hwv, hm.htm] using hvalid

private theorem nodeOut_of_modifies {L : BTreeEpochLayout} {w b role : ℕ}
    {s t : Memory.State} (hv : L.Valid w) (hb : b < L.numBuckets) (hrole : role < 3)
    (hfr : L.inFrontier s.frontier)
    (hmod : Memory.Modifies ((L.toSliceRef b role).nodeOwnedSet L.toPoolBounds) s t) :
    ∀ a ∈ (L.toSliceRef b role).hdrOwnedSet L.toPoolBounds, t.mem a = s.mem a := by
  have hr := hv.toSliceRefValid hb hrole
  have hdisj0 := hr.hdisj0
  have hdisj1 := hr.hdisj1
  have hdisj2 := hr.hdisj2
  have hfitEnd : L.endAddr ≤ s.frontier := hfr
  dsimp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg,
    BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
    BTreeEpochLayout.endAddr] at *
  intro a ha
  have ha_fr : a < s.frontier := by
    rw [Set.mem_Ico] at ha
    omega
  refine hmod.mem_eq_of_not_mem ha_fr ?_
  simp only [Set.mem_union, Set.mem_Ico] at ha ⊢
  omega

private theorem nodeOp_preserve_other {L : BTreeEpochLayout} {w b role bd : ℕ}
    {s t : Memory.State} (hv : L.Valid w) (hb : b < L.numBuckets) (hrole : role < 3)
    (hfr : L.inFrontier s.frontier) (hbd : bd ≤ L.nSlice)
    (hmod : Memory.Modifies ((L.toSliceRef b role).nodeOwnedSet L.toPoolBounds) s t)
    (hnef : (L.toSliceRef b role).NodeEntryFrame L.toPoolBounds bd s.mem t.mem) :
    (∀ b' < L.numBuckets, ∀ role' < 3, (b' ≠ b ∨ role' ≠ role) →
      ∀ sl₂, (L.toSliceRef b' role').MemRep L.nSlice sl₂ s.mem →
        (L.toSliceRef b' role').MemRep L.nSlice sl₂ t.mem) ∧
    (∀ slot < 16 * L.numBuckets,
      readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
        readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot) := by
  have hr := hv.toSliceRefValid hb hrole
  have hhdr : ∀ a ∈ (L.toSliceRef b role).hdrOwnedSet L.toPoolBounds, t.mem a = s.mem a :=
    nodeOut_of_modifies hv hb hrole hfr hmod
  have hslot_eq : ∀ slot < 16 * L.numBuckets,
      readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
        readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot := fun slot hs =>
    readPacked_congr hr.w_pos (hidx := hs) fun a ha => hhdr a ha
  have hhef : (L.toSliceRef b role).HdrEntryFrame L.toPoolBounds true s.mem t.mem :=
    fun i hi _ _ => hslot_eq i hi
  exact ⟨fun b' hb' role' hrole' hne sl₂ hrep₂ =>
    L.other_slice_memRep hv hb hrole hb' hrole' hne hbd hhef hnef hrep₂, hslot_eq⟩

/-- Reset `(b, role)` via `resetBTreeSliceLayoutProg` (`cost = 8`, modifies `hdrOwnedSet`),
establishing empty `ValidWhpSlice N 0` and preserving all other slices and non-`(b, role)` bucket
scalars. -/
theorem resetBTreeSliceLayoutProg_validWhpSlice {w N b role : ℕ} {L : BTreeEpochLayout}
    {s : Memory.State}
    (hv : L.Valid w) (hwf : Memory.WellFormed w s) (hfr : L.inFrontier s.frontier)
    (hb : b < L.numBuckets) (hrole : role < 3) :
    let r := L.toSliceRef b role
    Memory.FramedTriple w s (resetBTreeSliceLayoutProg r) 8 (r.hdrOwnedSet L.toPoolBounds)
      fun _ t =>
        r.MemRep L.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice N 0 zeroBTreeSlice (fun _ => none) ∧
        (∀ b' < L.numBuckets, ∀ role' < 3, (b' ≠ b ∨ role' ≠ role) →
          ∀ sl₂, (L.toSliceRef b' role').MemRep L.nSlice sl₂ s.mem →
            (L.toSliceRef b' role').MemRep L.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * L.numBuckets,
          slot ≠ 16 * b + 6 + 2 * role → slot ≠ 16 * b + 7 + 2 * role →
          readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
            readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot) ∧
        Memory.WellFormed w t := by
  have hr := hv.toSliceRefValid hb hrole
  have hft := framedTriple_resetBTreeSliceLayout hr hwf hfr
  obtain ⟨hvh, hmc, hmod, hrep, hhef, hwt⟩ := framedTriple_iff.mp hft
  have hfr_eq :
      ((Memory.spec w).clientState s (resetBTreeSliceLayoutProg (L.toSliceRef b role))).frontier =
        s.frontier :=
    (resetBTreeSliceLayoutProg_spec hr hwf hfr).1
  have hne : (L.toSliceRef b role).NodeEntryFrame L.toPoolBounds 0 s.mem
      ((Memory.spec w).clientState s (resetBTreeSliceLayoutProg (L.toSliceRef b role))).mem :=
    fun i hi _ => hr.rdNode_congr_of_hdrOut hi fun a ha =>
      hft.mem_eq_of_frontier_eq hfr_eq a ha
  refine framedTriple_iff.mpr ⟨hvh, hmc, hmod, hrep, validWhpSlice_zero N 0 _,
    fun b' hb' role' hrole' hne' sl₂ hrep₂ =>
      L.other_slice_memRep hv hb hrole hb' hrole' hne' (Nat.zero_le _) hhef hne hrep₂,
    fun slot hslot h0 h1 => L.other_bkt_slot_eq_of_hdrFrame hslot h0 (fun _ => h1) hhef, hwt⟩

/-- SOSA `Memory.FramedTriple` specification for `btreeLookupLayoutProg` (`cost ≤ 262`,
read-only `∅`). -/
theorem framedTriple_btreeLookup {c w N b role insCount q : ℕ} {L : BTreeEpochLayout}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : L.Valid w) (hm : L.MatchesWhp N) (hfr : L.inFrontier s.frontier)
    (hb : b < L.numBuckets) (hrole : role < 3)
    (hth : whpThreshold c ≤ N) (hins : insCount ≤ 8 * (slabScale N) ^ 12)
    (hrep : (L.toSliceRef b role).MemRep L.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice N insCount sl mapFn) (hq : q < 2 ^ fpBitsWhp N) :
    Memory.FramedTriple w s (btreeLookupLayoutProg (L.toSliceRef b role, q)) 262 ∅
      fun res t =>
        res = (match mapFn q with | some v => (1, v) | none => (0, 0)) ∧ t = s := by
  obtain ⟨hr, _, hvalid⟩ := epoch_slice_setup hv hm hb hrole hth hins hv_sl
  exact framedTriple_btreeLookupLayout hr hfr hrep hvalid
    (by
      change q < 2 ^ L.fpBits
      rw [hm.hfp]
      exact hq)

/-- SOSA `Memory.FramedTriple` specification for `btreeDeleteLayoutProg` (`cost ≤ 274`,
modifies `nodeOwnedSet`), preserving all other slices and all `16 * L.numBuckets` bucket slots. -/
theorem framedTriple_btreeDelete {c w N b role insCount q : ℕ} {L : BTreeEpochLayout}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : L.Valid w) (hm : L.MatchesWhp N) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hb : b < L.numBuckets) (hrole : role < 3)
    (hth : whpThreshold c ≤ N) (hins : insCount ≤ 8 * (slabScale N) ^ 12)
    (hrep : (L.toSliceRef b role).MemRep L.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice N insCount sl mapFn) (hq : q < 2 ^ fpBitsWhp N) :
    let r := L.toSliceRef b role
    let sl' := btreeDelete (fpBitsWhp N) (valLaneBitsWhp N) (tMinWhp N) sl q
    Memory.FramedTriple w s (btreeDeleteLayoutProg (r, q)) 274 (r.nodeOwnedSet L.toPoolBounds)
      fun _ t =>
        r.MemRep L.nSlice sl' t.mem ∧
        ValidWhpSlice N insCount sl' (Function.update mapFn q none) ∧
        (∀ b' < L.numBuckets, ∀ role' < 3, (b' ≠ b ∨ role' ≠ role) →
          ∀ sl₂, (L.toSliceRef b' role').MemRep L.nSlice sl₂ s.mem →
            (L.toSliceRef b' role').MemRep L.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * L.numBuckets,
          readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
            readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot) ∧
        Memory.WellFormed w t := by
  obtain ⟨hr, _, hvalid⟩ := epoch_slice_setup hv hm hb hrole hth hins hv_sl
  have hfp : (L.toSliceRef b role).fpBits = fpBitsWhp N := hm.hfp
  have hwv : (L.toSliceRef b role).wValLane = valLaneBitsWhp N := hm.hwv
  have htm : (L.toSliceRef b role).tMin = tMinWhp N := hm.htm
  have hft := framedTriple_btreeDeleteLayout hr hwf hfr hrep hvalid (hfp ▸ hq)
  obtain ⟨hvh, hmc, hmod, hrep', hnef, hwt⟩ := framedTriple_iff.mp hft
  have hpres := nodeOp_preserve_other hv hb hrole hfr hrep.1 hmod hnef
  rw [hfp, hwv, htm] at hrep'
  exact framedTriple_iff.mpr ⟨hvh, hmc, hmod, hrep', hv_sl.delete_spec hth hins hq, hpres.1,
    hpres.2, hwt⟩

/-- SOSA `Memory.FramedTriple` specification for `btreeUpdateLayoutProg` (`cost ≤ 274`,
modifies `nodeOwnedSet`, requires no `sl.alloc` headroom guard), preserving all other slices and
all `16 * L.numBuckets` bucket slots. -/
theorem framedTriple_btreeUpdate {c w N b role insCount q newVal : ℕ} {L : BTreeEpochLayout}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : L.Valid w) (hm : L.MatchesWhp N) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hb : b < L.numBuckets) (hrole : role < 3)
    (hth : whpThreshold c ≤ N) (hins : insCount ≤ 8 * (slabScale N) ^ 12)
    (hrep : (L.toSliceRef b role).MemRep L.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice N insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp N) (hval : newVal < 2 ^ valLaneBitsWhp N) :
    let r := L.toSliceRef b role
    let sl' := btreeUpdate (fpBitsWhp N) (valLaneBitsWhp N) (tMinWhp N) sl q newVal
    Memory.FramedTriple w s (btreeUpdateLayoutProg ((r, q), newVal)) 274
      (r.nodeOwnedSet L.toPoolBounds)
      fun _ t =>
        r.MemRep L.nSlice sl' t.mem ∧
        ValidWhpSlice N insCount sl'
          (if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn) ∧
        (∀ b' < L.numBuckets, ∀ role' < 3, (b' ≠ b ∨ role' ≠ role) →
          ∀ sl₂, (L.toSliceRef b' role').MemRep L.nSlice sl₂ s.mem →
            (L.toSliceRef b' role').MemRep L.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * L.numBuckets,
          readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
            readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot) ∧
        Memory.WellFormed w t := by
  obtain ⟨hr, _, hvalid⟩ := epoch_slice_setup hv hm hb hrole hth hins hv_sl
  have hfp : (L.toSliceRef b role).fpBits = fpBitsWhp N := hm.hfp
  have hwv : (L.toSliceRef b role).wValLane = valLaneBitsWhp N := hm.hwv
  have htm : (L.toSliceRef b role).tMin = tMinWhp N := hm.htm
  have hft := framedTriple_btreeUpdateLayout hr hwf hfr hrep hvalid (hfp ▸ hq) (hwv ▸ hval)
  obtain ⟨hvh, hmc, hmod, hrep', hnef, hwt⟩ := framedTriple_iff.mp hft
  have hpres := nodeOp_preserve_other hv hb hrole hfr hrep.1 hmod hnef
  rw [hfp, hwv, htm] at hrep'
  exact framedTriple_iff.mpr ⟨hvh, hmc, hmod, hrep', hv_sl.update_spec hth hins hq hval, hpres.1,
    hpres.2, hwt⟩

/-- SOSA `Memory.FramedTriple` specification for `btreeInsertLayoutProg` (`cost ≤ 2426`,
modifies `ownedSet`), producing `ValidWhpSlice N (insCount + 1)` and preserving all other slices
and non-`(b, role)` bucket scalars. -/
theorem framedTriple_btreeInsert {c w N b role insCount q val : ℕ} {L : BTreeEpochLayout}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hv : L.Valid w) (hm : L.MatchesWhp N) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hb : b < L.numBuckets) (hrole : role < 3)
    (hth : whpThreshold c ≤ N) (hins : insCount ≤ 8 * (slabScale N) ^ 12)
    (hrep : (L.toSliceRef b role).MemRep L.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice N insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp N) (hval : val < 2 ^ valLaneBitsWhp N) :
    let r := L.toSliceRef b role
    let sl' := btreeInsert (fpBitsWhp N) (valLaneBitsWhp N) (tMinWhp N) sl q val
    Memory.FramedTriple w s (btreeInsertLayoutProg ((r, q), val)) 2426 (r.ownedSet L.toPoolBounds)
      fun _ t =>
        r.MemRep L.nSlice sl' t.mem ∧
        ValidWhpSlice N (insCount + 1) sl' (Function.update mapFn q (some val)) ∧
        (∀ b' < L.numBuckets, ∀ role' < 3, (b' ≠ b ∨ role' ≠ role) →
          ∀ sl₂, (L.toSliceRef b' role').MemRep L.nSlice sl₂ s.mem →
            (L.toSliceRef b' role').MemRep L.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * L.numBuckets,
          slot ≠ 16 * b + 6 + 2 * role → slot ≠ 16 * b + 7 + 2 * role →
          readPacked (L.metaBase + L.offBkt) L.ptrB L.w t.mem slot =
            readPacked (L.metaBase + L.offBkt) L.ptrB L.w s.mem slot) ∧
        Memory.WellFormed w t := by
  obtain ⟨hr, halloc, hvalid⟩ := epoch_slice_setup hv hm hb hrole hth hins hv_sl
  have hfp : (L.toSliceRef b role).fpBits = fpBitsWhp N := hm.hfp
  have hwv : (L.toSliceRef b role).wValLane = valLaneBitsWhp N := hm.hwv
  have htm : (L.toSliceRef b role).tMin = tMinWhp N := hm.htm
  have halloc' : sl.alloc + hMaxBTree + 2 ≤ L.toPoolBounds.nSlice := by
    dsimp only [BTreeEpochLayout.toPoolBounds]
    omega
  have hft := framedTriple_btreeInsertLayout hr hwf hfr hrep hvalid halloc'
    (hfp ▸ hq) (hwv ▸ hval)
  obtain ⟨hvh, hmc, hmod, hrep', hnef, hhef, hwt⟩ := framedTriple_iff.mp hft
  obtain ⟨hsl_lt, hv_sl'⟩ := hv_sl.insert_spec hth hins hq hval
  have hsl'_lt :
      (btreeInsert (L.toSliceRef b role).fpBits (L.toSliceRef b role).wValLane
        (L.toSliceRef b role).tMin sl q val).alloc ≤ L.nSlice := by
    rw [hfp, hwv, htm, hm.hns]
    exact hsl_lt.le
  rw [hfp, hwv, htm] at hrep'
  exact framedTriple_iff.mpr ⟨hvh, hmc, hmod, hrep', hv_sl',
    fun b' hb' role' hrole' hne sl₂ hrep₂ =>
      L.other_slice_memRep hv hb hrole hb' hrole' hne hsl'_lt hhef hnef hrep₂,
    fun slot hslot h0 h1 => L.other_bkt_slot_eq_of_hdrFrame hslot h0 (fun _ => h1) hhef, hwt⟩

/-! ## Section 4: Concrete Layout & Execution Non-Vacuity Checks -/

private def sampleEpochLayout : BTreeEpochLayout where
  metaBase := 0
  offBkt := 0
  offMeta := 3
  offKeys := 13
  offVals := 159
  ptrB := 8
  w := 256
  wMeta := 5
  wKeys := 96
  wVals := 112
  fpBits := 4
  wValLane := 7
  tMin := 8
  nSlice := 64
  numBuckets := 2

private theorem sampleEpochLayout_valid : sampleEpochLayout.Valid 256 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private theorem sampleEpoch_insert_valid :
    1 ≤ (btreeInsert 4 7 8 zeroBTreeSlice 5 42).alloc ∧
    BTreeSliceValid 4 7 8 (btreeInsert 4 7 8 zeroBTreeSlice 5 42)
      (Function.update (fun _ => none) 5 (some 42)) := by
  set sl₀ : BTreeSlice :=
    ⟨1, 0, Function.update zeroBTreeSlice.nodes 0 ⟨mkNodeMeta true 0, 0, 0⟩⟩
  have hv₀ : ValidSubtree true 4 7 8 sl₀.alloc sl₀.nodes 0 (2 ^ 4 - 1) (fun _ => none)
      (.leaf 0 0) :=
    ⟨by decide, rfl, by decide, by decide, by decide,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩⟩
  have hh_lt : BTreeTree.height (.leaf 0 0) < hMaxBTree := by
    rw [BTreeTree.height, hMaxBTree_eq]
    decide
  have hal_val : sl₀.alloc + hMaxBTree + 2 < 2 ^ 7 := by
    change 1 + hMaxBTree + 2 < 2 ^ 7
    rw [hMaxBTree_eq]
    decide
  obtain ⟨ha_pos, _, T', hrt', hht', _, hT'⟩ := btreeInsert_subtree_spec (sl := sl₀) (q := 5)
    (val := 42) (by decide) (by decide) le_rfl hal_val rfl hv₀ hh_lt (by decide) (by decide)
  have hins_eq : btreeInsert 4 7 8 zeroBTreeSlice 5 42 = btreeInsert 4 7 8 sl₀ 5 42 := by
    simp only [btreeInsert, ensureRootSlice, zeroBTreeSlice, ↓reduceIte, Nat.one_ne_zero, sl₀]
  have hht_lt : T'.height < hMaxBTree := by
    rw [BTreeTree.height] at hht'
    rw [hMaxBTree_eq]
    omega
  rw [hins_eq]
  exact ⟨ha_pos, Or.inr ⟨ha_pos, T', hrt', hht_lt, hT'⟩⟩

private example :
    let r := sampleEpochLayout.toSliceRef 1 2
    let s₀ : Memory.State := ⟨fun _ => 0, 512⟩
    let prog : Memory.Prog (ℕ × ℕ) := do
      resetBTreeSliceLayoutProg r
      btreeInsertLayoutProg ((r, 5), 42)
      btreeLookupLayoutProg (r, 5)
    let res := (Memory.spec 256).clientResult s₀ prog
    let s₃ := (Memory.spec 256).clientState s₀ prog
    r.hdrIdx = 26 ∧ r.nodeBase = 320 ∧ res = (1, 42) ∧ s₃.mem ≠ s₀.mem := by
  have hr := sampleEpochLayout_valid.toSliceRefValid (b := 1) (role := 2) (by decide) (by decide)
  have hwf₀ : Memory.WellFormed 256 ⟨fun _ => 0, 512⟩ :=
    ⟨by decide, fun _ => Nat.two_pow_pos 256⟩
  have hfr₀ :
      (sampleEpochLayout.toSliceRef 1 2).inFrontier sampleEpochLayout.toPoolBounds 512 := by
    change 0 + 159 + packedWords (3 * 2 * 64) 112 256 ≤ 512
    decide
  have hft0 := framedTriple_resetBTreeSliceLayout hr hwf₀ hfr₀
  obtain ⟨hrep1, _, hwf1⟩ := hft0.post
  set s₁ := (Memory.spec 256).clientState ⟨fun _ => 0, 512⟩
    (resetBTreeSliceLayoutProg (sampleEpochLayout.toSliceRef 1 2))
  have hfr₁ :
      (sampleEpochLayout.toSliceRef 1 2).inFrontier sampleEpochLayout.toPoolBounds s₁.frontier :=
    hfr₀.trans hft0.frontier_le
  have hsl0 : BTreeSliceValid 4 7 8 zeroBTreeSlice (fun _ => none) := Or.inl ⟨rfl, rfl⟩
  have halloc0 : zeroBTreeSlice.alloc + hMaxBTree + 2 ≤ sampleEpochLayout.toPoolBounds.nSlice := by
    change 0 + hMaxBTree + 2 ≤ 64
    rw [hMaxBTree_eq]
    decide
  have hft1 := framedTriple_btreeInsertLayout hr hwf1 hfr₁ hrep1 hsl0
    halloc0 (q := 5) (val := 42) (by decide) (by decide)
  obtain ⟨hrep2, _, _, _⟩ := hft1.post
  set s₂ := (Memory.spec 256).clientState s₁
    (btreeInsertLayoutProg ((sampleEpochLayout.toSliceRef 1 2, 5), 42))
  have hfr₂ :
      (sampleEpochLayout.toSliceRef 1 2).inFrontier sampleEpochLayout.toPoolBounds s₂.frontier :=
    hfr₁.trans hft1.frontier_le
  have hft2 := framedTriple_btreeLookupLayout hr hfr₂ hrep2 sampleEpoch_insert_valid.2
    (by decide) (q := 5)
  obtain ⟨hres2, hst2⟩ := hft2.post
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simpa only [StateTransitionSpec.clientResult_bind, Function.update_self] using hres2
  · intro heq
    have hmem_eq : ((Memory.spec 256).clientState s₂
        (btreeLookupLayoutProg (sampleEpochLayout.toSliceRef 1 2, 5))).mem = s₂.mem :=
      congrArg Memory.State.mem hst2
    have hcs_mem : ((Memory.spec 256).clientState ⟨fun _ => 0, 512⟩ (do
        resetBTreeSliceLayoutProg (sampleEpochLayout.toSliceRef 1 2)
        btreeInsertLayoutProg ((sampleEpochLayout.toSliceRef 1 2, 5), 42)
        btreeLookupLayoutProg (sampleEpochLayout.toSliceRef 1 2, 5))).mem = s₂.mem := by
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
      exact hmem_eq
    obtain ⟨_, hrd2, _⟩ := hrep2
    rw [← hcs_mem, heq] at hrd2
    have h0 : (sampleEpochLayout.toSliceRef 1 2).rdHdr (fun _ => 0) 26 = 0 :=
      readPacked_zero rfl rfl
    have hal := (h0.symm.trans hrd2).symm
    dsimp only [sampleEpochLayout, BTreeEpochLayout.toSliceRef] at hal
    have hpos := sampleEpoch_insert_valid.1
    omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
