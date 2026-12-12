/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTreeInsert
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined
import CslibFrontier.Tactic.Realize

/-!
# Layout-Parameterized SWAR B+-Tree Slice Reference, Primitives, and Bridge

This module generalizes the packed SWAR B+-tree header and node accessors from fixed
`WhpCoreParams` bucket-pool indexing to an arbitrary 15-word `BTreeSliceRef` descriptor, enabling
shared `RealizesBounded .exact`, `Memory.RWConfined`, and `Memory.FramedTriple` subroutines across
static `SuccinctWhp`, SOSA, and SODA B+-tree tracks.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BTreeSliceRef`,
  `BTreePoolBounds`, `BTreeSliceRef.Valid`, `BTreeSliceRef.MemRep`,
  `BTreeSliceRef.NodeEntryFrame`, `BTreeSliceRef.HdrEntryFrame`, `extractBTreeSlice`,
  `BTreeSliceValid`: 15-word layout descriptor, validity predicate, slice representation, and
  entry-level frame predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.readSliceHeaderLayoutProg`,
  `writeSliceHeaderLayoutProg`, `writeSliceAllocLayoutProg`, `resetBTreeSliceLayoutProg`,
  `readBTreeNodeLayoutProg`, `writeBTreeNodeLayoutProg`: layout-parameterized `Memory.Prog`
  slice primitives.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.whpBTreePoolBounds`,
  `whpBTreeSliceRef`, `whpBTreeSliceRefProg`: bridge from `WhpCoreParams` to `BTreeSliceRef`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_readSliceHeaderLayout`,
  `realizesBounded_writeSliceHeaderLayout`, `realizesBounded_resetBTreeSliceLayout`,
  `realizesBounded_readBTreeNodeLayout`, `realizesBounded_writeBTreeNodeLayout`:
  frontier-bounded `RealizesBounded .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.framedTriple_readSliceHeaderLayout`,
  `framedTriple_writeSliceHeaderLayout`, `framedTriple_writeSliceAllocLayout`,
  `framedTriple_resetBTreeSliceLayout`, `framedTriple_readBTreeNodeLayout`,
  `framedTriple_writeBTreeNodeLayout`: framed correctness-and-cost triples.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.valid_whpBTreeSliceRef`,
  `whpBTreeSliceRef_memRep_iff`, `toBTreeSliceValid`, `MemRep.extract_eq`,
  `other_slice_memRep`: bridge and cross-slice framing lemmas.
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
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Base address and packed-array offsets for a B+-tree slice pool. -/
structure BTreeArrayOffsets where
  /-- Base word address of the enclosing memory block. -/
  base : ℕ
  /-- Word offset of the packed slice-header array `(alloc, root)`. -/
  offHdr : ℕ
  /-- Word offset of the packed node-metadata array. -/
  offMeta : ℕ
  /-- Word offset of the packed node-keys array. -/
  offKeys : ℕ
  /-- Word offset of the packed node-values array. -/
  offVals : ℕ
  deriving DecidableEq

/-- Bit widths for packed headers, machine words, and node components. -/
structure BTreeWordWidths where
  /-- Bit width of each packed header field (`alloc` and `root`). -/
  hdrBits : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Bit width of packed `metaWord` entries. -/
  wMeta : ℕ
  /-- Bit width of packed `keysWord` entries (`2 * tMin * (fpBits + 2)`). -/
  wKeys : ℕ
  /-- Bit width of packed `valsWord` entries (`2 * tMin * wValLane`). -/
  wVals : ℕ
  deriving DecidableEq

/-- Slice-level SWAR geometry and pool-index placement `(hdrIdx, nodeBase)`. -/
structure BTreeSliceGeom where
  /-- Fingerprint bit width `fpBits`. -/
  fpBits : ℕ
  /-- Value/child-pointer lane width `wValLane`. -/
  wValLane : ℕ
  /-- Minimum B+-tree degree `tMin ≥ 3`. -/
  tMin : ℕ
  /-- Packed header index for `alloc` (`root` sits at `hdrIdx + 1`). -/
  hdrIdx : ℕ
  /-- Starting node-array index for nodes `0 .. alloc - 1` of this slice. -/
  nodeBase : ℕ
  deriving DecidableEq

/-- 5-word register encoding of `BTreeArrayOffsets`. -/
word_enc_structure encBTreeArrayOffsets : BTreeArrayOffsets where
  base : wordWords, offHdr : wordWords, offMeta : wordWords,
  offKeys : wordWords, offVals : wordWords

instance : WordEncoding BTreeArrayOffsets := ⟨5, encBTreeArrayOffsets⟩

/-- 5-word register encoding of `BTreeWordWidths`. -/
word_enc_structure encBTreeWordWidths : BTreeWordWidths where
  hdrBits : wordWords, w : wordWords, wMeta : wordWords,
  wKeys : wordWords, wVals : wordWords

instance : WordEncoding BTreeWordWidths := ⟨5, encBTreeWordWidths⟩

/-- 5-word register encoding of `BTreeSliceGeom`. -/
word_enc_structure encBTreeSliceGeom : BTreeSliceGeom where
  fpBits : wordWords, wValLane : wordWords, tMin : wordWords,
  hdrIdx : wordWords, nodeBase : wordWords

instance : WordEncoding BTreeSliceGeom := ⟨5, encBTreeSliceGeom⟩

/-- Unified 15-word layout descriptor for a packed SWAR B+-tree slice. -/
structure BTreeSliceRef extends BTreeArrayOffsets, BTreeWordWidths, BTreeSliceGeom where
  deriving DecidableEq

/-- 15-word register encoding of `BTreeSliceRef`. -/
word_enc_structure encBTreeSliceRef : BTreeSliceRef where
  toBTreeArrayOffsets : encBTreeArrayOffsets,
  toBTreeWordWidths : encBTreeWordWidths,
  toBTreeSliceGeom : encBTreeSliceGeom

instance : WordEncoding BTreeSliceRef := ⟨15, encBTreeSliceRef⟩

/-- Pool capacity bounds (`hdrCap`, `totalNodes`, `nSlice`) for `BTreeSliceRef`. -/
structure BTreePoolBounds where
  /-- Total number of packed entries in the header array. -/
  hdrCap : ℕ
  /-- Total number of node slots across all slices in the pool. -/
  totalNodes : ℕ
  /-- Maximum number of nodes allocated to a single slice. -/
  nSlice : ℕ
  deriving DecidableEq

namespace BTreeSliceRef

variable (r : BTreeSliceRef) (B : BTreePoolBounds)

/-- Read packed header entry `i`. -/
abbrev rdHdr (m : ℕ → ℕ) (i : ℕ) :=
  readPacked (r.base + r.offHdr) r.hdrBits r.w m i

/-- Read packed node `metaWord` at pool index `i`. -/
abbrev rdMeta (m : ℕ → ℕ) (i : ℕ) :=
  readPacked (r.base + r.offMeta) r.wMeta r.w m i

/-- Read packed node `keysWord` at pool index `i`. -/
abbrev rdKeys (m : ℕ → ℕ) (i : ℕ) :=
  readPacked (r.base + r.offKeys) r.wKeys r.w m i

/-- Read packed node `valsWord` at pool index `i`. -/
abbrev rdVals (m : ℕ → ℕ) (i : ℕ) :=
  readPacked (r.base + r.offVals) r.wVals r.w m i

/-- Read the full `BTreeNode` at pool index `i`. -/
abbrev rdNode (m : ℕ → ℕ) (i : ℕ) : BTreeNode :=
  ⟨r.rdMeta m i, r.rdKeys m i, r.rdVals m i⟩

/-- Word-address interval `[r.base + off, r.base + off + packedWords N k r.w)`. -/
abbrev seg (off N k : ℕ) : Set ℕ :=
  Set.Ico (r.base + off) (r.base + off + packedWords N k r.w)

/-- Exclusive upper word bound of the packed B+-tree arrays. -/
@[expose] def endAddr :=
  r.base + r.offVals + packedWords B.totalNodes r.wVals r.w

/-- Frontier guard ensuring all four packed B+-tree arrays lie below `fr`. -/
@[expose] def inFrontier (fr : ℕ) :=
  r.endAddr B ≤ fr

/-- Minimal structural, word-width, disjointness, and address-fit invariant for `r` against `B`
at word width `wM`. -/
structure Valid (wM : ℕ) : Prop where
  /-- Machine word width matches `r.w`. -/
  hwEq : wM = r.w
  /-- Header entries fit in a machine word. -/
  hhdrBits : r.hdrBits ≤ wM
  /-- Minimum degree is at least `3`. -/
  htMin : 3 ≤ r.tMin
  /-- Node metadata width fits in a machine word. -/
  hwMeta : r.wMeta ≤ wM
  /-- Key word width equals `2 * tMin * (fpBits + 2)`. -/
  hwKeys : r.wKeys = 2 * r.tMin * (r.fpBits + 2)
  /-- Value word width equals `2 * tMin * wValLane`. -/
  hwVals : r.wVals = 2 * r.tMin * r.wValLane
  /-- SWAR rank convolution fits strictly within `wM` bits. -/
  h4key : 4 * r.tMin * (r.fpBits + 2) ≤ wM
  /-- Packed value words fit strictly within `wM` bits. -/
  h2val : 2 * r.tMin * r.wValLane < wM
  /-- `wMeta` bits can represent leaf/internal metadata up to `2 * tMin - 1`. -/
  hmetaCap : 4 * r.tMin ≤ 2 ^ r.wMeta
  /-- Key lanes can represent `2 * tMin`. -/
  hkeyCap : 2 * r.tMin < 2 ^ (r.fpBits + 2)
  /-- Value lanes can represent any node index `≤ B.nSlice`. -/
  hnSliceVal : B.nSlice < 2 ^ r.wValLane
  /-- Header words can represent any node index `≤ B.nSlice`. -/
  hnSliceHdr : B.nSlice < 2 ^ r.hdrBits
  /-- Header indices `(hdrIdx, hdrIdx + 1)` lie within `B.hdrCap`. -/
  hhdrIdx : r.hdrIdx + 1 < B.hdrCap
  /-- Header capacity fits in a machine word. -/
  hhdrCap : Fits wM B.hdrCap
  /-- Slice node range `[nodeBase, nodeBase + nSlice)` lies within `B.totalNodes`. -/
  hnodeRange : r.nodeBase + B.nSlice ≤ B.totalNodes
  /-- Total node capacity fits in a machine word. -/
  htot : Fits wM B.totalNodes
  /-- Header array lies strictly before the node metadata array. -/
  hdisj0 : r.offHdr + packedWords B.hdrCap r.hdrBits r.w ≤ r.offMeta
  /-- Node metadata array lies strictly before the node keys array. -/
  hdisj1 : r.offMeta + packedWords B.totalNodes r.wMeta r.w ≤ r.offKeys
  /-- Node keys array lies strictly before the node values array. -/
  hdisj2 : r.offKeys + packedWords B.totalNodes r.wKeys r.w ≤ r.offVals
  /-- End of the node values array fits in a machine word. -/
  hfitEnd : Fits wM (r.endAddr B)

/-- Word-address footprint of the packed header array. -/
@[expose] def hdrOwnedSet := r.seg r.offHdr B.hdrCap r.hdrBits

/-- Word-address footprint of the three packed node arrays. -/
@[expose] def nodeOwnedSet :=
  r.seg r.offMeta B.totalNodes r.wMeta ∪ r.seg r.offKeys B.totalNodes r.wKeys ∪
    r.seg r.offVals B.totalNodes r.wVals

/-- Full word-address footprint of the packed B+-tree pool arrays. -/
@[expose] def ownedSet := r.hdrOwnedSet B ∪ r.nodeOwnedSet B

/-- Memory representation of `sl : BTreeSlice` up to `sl.alloc ≤ nS`. -/
@[expose] def MemRep (nS : ℕ) (sl : BTreeSlice) (m : ℕ → ℕ) : Prop :=
  sl.alloc ≤ nS ∧ r.rdHdr m r.hdrIdx = sl.alloc ∧ r.rdHdr m (r.hdrIdx + 1) = sl.root ∧
  ∀ u < sl.alloc, r.rdNode m (r.nodeBase + u) = sl.nodes u

/-- Entry-level frame on the node arrays outside `[r.nodeBase, r.nodeBase + bd)`. -/
@[expose] def NodeEntryFrame (bd : ℕ) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ i < B.totalNodes, (i < r.nodeBase ∨ r.nodeBase + bd ≤ i) →
    r.rdNode m₂ i = r.rdNode m₁ i

/-- Entry-level frame on the header array outside `{hdrIdx}` (and `{hdrIdx + 1}` when `tR`). -/
@[expose] def HdrEntryFrame (tR : Bool) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ i < B.hdrCap, i ≠ r.hdrIdx → (tR = true → i ≠ r.hdrIdx + 1) →
    r.rdHdr m₂ i = r.rdHdr m₁ i

end BTreeSliceRef

/-- Extract the pure `BTreeSlice` stored at `r` (`u < nS` from memory, `⟨0, 0, 0⟩` above). -/
@[expose] def extractBTreeSlice (r : BTreeSliceRef) (nS : ℕ) (m : ℕ → ℕ) : BTreeSlice where
  alloc := r.rdHdr m r.hdrIdx
  root := r.rdHdr m (r.hdrIdx + 1)
  nodes u := if u < nS then r.rdNode m (r.nodeBase + u) else ⟨0, 0, 0⟩

/-- Height-bounded validity of a pure `BTreeSlice` representing partial map `mf`. -/
@[expose] def BTreeSliceValid (fp wV t : ℕ) (sl : BTreeSlice) (mf : ℕ → Option ℕ) : Prop :=
  (sl.alloc = 0 ∧ mf = fun _ => none) ∨
  (1 ≤ sl.alloc ∧ ∃ T : BTreeTree, T.rootIdx = sl.root ∧
    T.height < hMaxBTree ∧ ValidSubtree true fp wV t sl.alloc sl.nodes 0 (2 ^ fp - 1) mf T)

namespace BTreeSliceRef

section ValidFacts

variable {r : BTreeSliceRef} {B : BTreePoolBounds} {wM : ℕ}

theorem Valid.w_pos (hv : r.Valid B wM) : 0 < r.w := by
  have := hv.hwEq
  have := hv.htMin
  have := hv.h4key
  nlinarith

theorem Valid.twentyfour_le_w (hv : r.Valid B wM) : 24 ≤ r.w := by
  have := hv.htMin
  have := hv.h4key
  have := hv.hwEq
  nlinarith

theorem Valid.one_le_fpBits (hv : r.Valid B wM) : 1 ≤ r.fpBits := by
  have h6 : 6 < 2 ^ (r.fpBits + 2) := by
    have := hv.htMin
    have := hv.hkeyCap
    omega
  by_contra h0
  have hfp : r.fpBits = 0 := by omega
  rw [hfp] at h6
  omega

theorem Valid.fits_hMaxBTree (hv : r.Valid B wM) : Fits r.w hMaxBTree := by
  have hw := hv.twentyfour_le_w
  rw [Fits, hMaxBTree_eq]
  have h42 : 42 < 2 ^ 24 := by decide
  exact h42.trans_le (Nat.pow_le_pow_right (by decide) hw)

theorem Valid.wKeys_lt (hv : r.Valid B wM) : r.wKeys < r.w := by
  have := hv.htMin
  have := hv.hwKeys
  have := hv.h4key
  have := hv.hwEq
  nlinarith

theorem Valid.four_tMin_lt (hv : r.Valid B wM) : 4 * r.tMin < r.w := by
  have := hv.htMin
  have := hv.h4key
  have := hv.hwEq
  nlinarith

private theorem Valid.two_tMin_lt (hv : r.Valid B wM) : 2 * r.tMin < r.w := by
  have := hv.four_tMin_lt
  omega

theorem Valid.fits_two_tMin (hv : r.Valid B wM) : Fits r.w (2 * r.tMin) :=
  hv.two_tMin_lt.trans Nat.lt_two_pow_self

theorem Valid.one_lt_pow_w (hv : r.Valid B wM) : 1 < 2 ^ r.w :=
  (by decide : (1 : ℕ) < 2 ^ 24).trans_le (Nat.pow_le_pow_right (by decide) hv.twentyfour_le_w)

theorem Valid.two_lt_pow_w (hv : r.Valid B wM) : 2 < 2 ^ r.w :=
  (by decide : (2 : ℕ) < 2 ^ 24).trans_le (Nat.pow_le_pow_right (by decide) hv.twentyfour_le_w)

theorem Valid.two_le_tMin (hv : r.Valid B wM) : 2 ≤ r.tMin :=
  Nat.le_trans (by decide) hv.htMin

private theorem Valid.hdrIdx_lt (hv : r.Valid B wM) : r.hdrIdx < B.hdrCap :=
  Nat.lt_of_succ_lt hv.hhdrIdx

private theorem Valid.nodeBase_add_lt (hv : r.Valid B wM) {u : ℕ} (hu : u < B.nSlice) :
    r.nodeBase + u < B.totalNodes :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) hv.hnodeRange

private theorem Valid.wVals_le_w (hv : r.Valid B wM) : r.wVals ≤ r.w := by
  have := hv.hwEq
  have := hv.hwVals
  have := hv.h2val
  omega

theorem Valid.wValLane_pos_of_nSlice_pos (hv : r.Valid B wM) (hns : 1 ≤ B.nSlice) :
    0 < r.wValLane := by
  have h1 : 1 < 2 ^ r.wValLane := hns.trans_lt hv.hnSliceVal
  by_contra h0
  have : r.wValLane = 0 := by omega
  simp [this] at h1

theorem Valid.hdr_end_le (hv : r.Valid B wM) :
    r.base + r.offHdr + packedWords B.hdrCap r.hdrBits r.w ≤ r.endAddr B := by
  unfold endAddr
  have := hv.hdisj0
  have := hv.hdisj1
  have := hv.hdisj2
  omega

theorem Valid.meta_end_le (hv : r.Valid B wM) :
    r.base + r.offMeta + packedWords B.totalNodes r.wMeta r.w ≤ r.endAddr B := by
  unfold endAddr
  have := hv.hdisj1
  have := hv.hdisj2
  omega

private theorem Valid.keys_end_le (hv : r.Valid B wM) :
    r.base + r.offKeys + packedWords B.totalNodes r.wKeys r.w ≤ r.endAddr B := by
  unfold endAddr
  have := hv.hdisj2
  omega

private theorem vals_end_le (B : BTreePoolBounds) :
    r.base + r.offVals + packedWords B.totalNodes r.wVals r.w ≤ r.endAddr B :=
  le_rfl

theorem Valid.hdr_safe (hv : r.Valid B wM) {idx : ℕ} (hidx : idx < B.hdrCap) :
    ∃ N, wM = r.w ∧ 0 < wM ∧ r.hdrBits ≤ wM ∧ idx < N ∧
      Fits wM (r.base + r.offHdr + packedWords N r.hdrBits wM) :=
  ⟨B.hdrCap, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hhdrBits, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ hv.hdr_end_le)⟩

theorem Valid.meta_safe (hv : r.Valid B wM) {idx : ℕ} (hidx : idx < B.totalNodes) :
    ∃ N, wM = r.w ∧ 0 < wM ∧ r.wMeta ≤ wM ∧ idx < N ∧
      Fits wM (r.base + r.offMeta + packedWords N r.wMeta wM) :=
  ⟨B.totalNodes, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwMeta, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ hv.meta_end_le)⟩

theorem Valid.keys_safe (hv : r.Valid B wM) {idx : ℕ} (hidx : idx < B.totalNodes) :
    ∃ N, wM = r.w ∧ 0 < wM ∧ r.wKeys ≤ wM ∧ idx < N ∧
      Fits wM (r.base + r.offKeys + packedWords N r.wKeys wM) :=
  ⟨B.totalNodes, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.wKeys_lt.le, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ hv.keys_end_le)⟩

theorem Valid.vals_safe (hv : r.Valid B wM) {idx : ℕ} (hidx : idx < B.totalNodes) :
    ∃ N, wM = r.w ∧ 0 < wM ∧ r.wVals ≤ wM ∧ idx < N ∧
      Fits wM (r.base + r.offVals + packedWords N r.wVals wM) :=
  ⟨B.totalNodes, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.wVals_le_w, hidx,
    hv.hfitEnd.of_le (hv.hwEq ▸ r.vals_end_le B)⟩

theorem Valid.fits_encode (hv : r.Valid B wM) : ∀ i, Fits wM (encode r i) := by
  have hf_end := hv.hfitEnd
  have h1 := hv.hdr_end_le
  have h2 := hv.meta_end_le
  have h3 := hv.keys_end_le
  have h4k := hv.h4key
  have hwk := hv.wKeys_lt
  have ht := hv.htMin
  have hweq := hv.hwEq
  have hwv := hv.hwVals
  have h2v := hv.h2val
  have hhdr := hv.hhdrIdx
  have hnr := hv.hnodeRange
  unfold endAddr at h1 h2 h3 hf_end
  exact encBTreeSliceRef_fits
    (encBTreeArrayOffsets_fits (by fits) (by fits) (by fits) (by fits) (by fits))
    (encBTreeWordWidths_fits (hv.hhdrBits.trans_lt (by simpa [← hweq] using Nat.lt_two_pow_self))
      (hweq ▸ Nat.lt_two_pow_self)
      (hv.hwMeta.trans_lt (by simpa [← hweq] using Nat.lt_two_pow_self))
      ((hweq ▸ hwk).trans Nat.lt_two_pow_self)
      ((hwv ▸ h2v).trans Nat.lt_two_pow_self))
    (encBTreeSliceGeom_fits ((show r.fpBits < wM by nlinarith).trans Nat.lt_two_pow_self)
      ((show r.wValLane ≤ wM by nlinarith).trans_lt Nat.lt_two_pow_self)
      ((show r.tMin < wM by nlinarith).trans Nat.lt_two_pow_self)
      (by fits [hv.hhdrCap]) (by fits [hv.htot]))

theorem Valid.ownedSet_lt_frontier (hv : r.Valid B wM) {fr : ℕ} (hfr : r.inFrontier B fr) :
    ∀ a ∈ r.ownedSet B, a < fr := by
  intro a ha
  have he0 := hv.hdr_end_le
  have he1 := hv.meta_end_le
  have he2 := hv.keys_end_le
  have he3 := r.vals_end_le B
  simp only [ownedSet, hdrOwnedSet, nodeOwnedSet, seg, Set.mem_union, Set.mem_Ico] at ha
  rcases ha with ⟨_, _⟩ | ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> exact lt_of_lt_of_le (by omega) hfr

end ValidFacts

/-! ### Framing helpers on `BTreeSliceRef` -/

theorem HdrEntryFrame.refl (r : BTreeSliceRef) (B : BTreePoolBounds) (tR : Bool) (m : ℕ → ℕ) :
    r.HdrEntryFrame B tR m m :=
  fun _ _ _ _ => rfl

theorem HdrEntryFrame.trans {r : BTreeSliceRef} {B : BTreePoolBounds} {tR : Bool}
    {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : r.HdrEntryFrame B tR m₁ m₂) (h₂ : r.HdrEntryFrame B tR m₂ m₃) :
    r.HdrEntryFrame B tR m₁ m₃ :=
  fun i hi h1 h2 => (h₂ i hi h1 h2).trans (h₁ i hi h1 h2)

theorem HdrEntryFrame.mono_false {r : BTreeSliceRef} {B : BTreePoolBounds} {m₁ m₂ : ℕ → ℕ}
    (h : r.HdrEntryFrame B false m₁ m₂) : r.HdrEntryFrame B true m₁ m₂ :=
  fun i hi h1 _ => h i hi h1 (fun h => by cases h)

theorem NodeEntryFrame.refl (r : BTreeSliceRef) (B : BTreePoolBounds) (bd : ℕ) (m : ℕ → ℕ) :
    r.NodeEntryFrame B bd m m :=
  fun _ _ _ => rfl

theorem NodeEntryFrame.trans {r : BTreeSliceRef} {B : BTreePoolBounds} {bd₁ bd₂ : ℕ}
    {m₁ m₂ m₃ : ℕ → ℕ} (hbd : bd₁ ≤ bd₂)
    (h₁ : r.NodeEntryFrame B bd₁ m₁ m₂) (h₂ : r.NodeEntryFrame B bd₂ m₂ m₃) :
    r.NodeEntryFrame B bd₂ m₁ m₃ :=
  fun i hi hor =>
    (h₂ i hi hor).trans (h₁ i hi (hor.elim Or.inl fun h => Or.inr (by omega)))

theorem NodeEntryFrame.mono {r : BTreeSliceRef} {B : BTreePoolBounds} {bd₁ bd₂ : ℕ}
    {m₁ m₂ : ℕ → ℕ} (hbd : bd₁ ≤ bd₂) (h : r.NodeEntryFrame B bd₁ m₁ m₂) :
    r.NodeEntryFrame B bd₂ m₁ m₂ :=
  fun i hi hor => h i hi (hor.elim Or.inl fun h => Or.inr (by omega))

theorem MemRep.congr {r : BTreeSliceRef} {B : BTreePoolBounds} {nS : ℕ} {sl : BTreeSlice}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < r.w) (hrep : r.MemRep nS sl m₁)
    (hmem : ∀ a ∈ r.ownedSet B, m₂ a = m₁ a) (hhdr : r.hdrIdx + 1 < B.hdrCap)
    (hnod : r.nodeBase + nS ≤ B.totalNodes) : r.MemRep nS sl m₂ := by
  have hhdr_eq : ∀ i < B.hdrCap, r.rdHdr m₂ i = r.rdHdr m₁ i := fun i hi =>
    readPacked_congr hw (hidx := hi) fun a ha =>
      hmem a (Or.inl ⟨ha.1, ha.2⟩)
  refine ⟨hrep.1, (hhdr_eq _ (by omega)).trans hrep.2.1,
    (hhdr_eq _ hhdr).trans hrep.2.2.1, fun u hu => ?_⟩
  have := hrep.1
  have hidx : r.nodeBase + u < B.totalNodes := by omega
  have h1 := readPacked_congr hw (hidx := hidx) fun a ha =>
    hmem a (Or.inr (Or.inl (Or.inl ⟨ha.1, ha.2⟩)))
  have h2 := readPacked_congr hw (hidx := hidx) fun a ha =>
    hmem a (Or.inr (Or.inl (Or.inr ⟨ha.1, ha.2⟩)))
  have h3 := readPacked_congr hw (hidx := hidx) fun a ha =>
    hmem a (Or.inr (Or.inr ⟨ha.1, ha.2⟩))
  dsimp only [rdNode, rdMeta, rdKeys, rdVals]
  rw [h1, h2, h3]
  exact hrep.2.2.2 u hu

theorem Valid.rdNode_congr_of_hdrOut {r : BTreeSliceRef} {B : BTreePoolBounds}
    {wM i : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hv : r.Valid B wM) (hi : i < B.totalNodes)
    (hout : ∀ a, a ∉ r.hdrOwnedSet B → m₂ a = m₁ a) :
    r.rdNode m₂ i = r.rdNode m₁ i := by
  have hw := hv.w_pos
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hM : r.rdMeta m₂ i = r.rdMeta m₁ i := readPacked_congr hw (hidx := hi) fun a ha => by
    refine hout a ?_
    simp only [hdrOwnedSet, seg, Set.mem_Ico] at ha ⊢
    omega
  have hK : r.rdKeys m₂ i = r.rdKeys m₁ i := readPacked_congr hw (hidx := hi) fun a ha => by
    refine hout a ?_
    simp only [hdrOwnedSet, seg, Set.mem_Ico] at ha ⊢
    omega
  have hV : r.rdVals m₂ i = r.rdVals m₁ i := readPacked_congr hw (hidx := hi) fun a ha => by
    refine hout a ?_
    simp only [hdrOwnedSet, seg, Set.mem_Ico] at ha ⊢
    omega
  dsimp only [rdNode]
  rw [hM, hK, hV]

theorem Valid.rdHdr_congr_of_nodeOut {r : BTreeSliceRef} {B : BTreePoolBounds}
    {wM i : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hv : r.Valid B wM) (hi : i < B.hdrCap)
    (hout : ∀ a, a ∉ r.nodeOwnedSet B → m₂ a = m₁ a) :
    r.rdHdr m₂ i = r.rdHdr m₁ i := by
  have hw := hv.w_pos
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  exact readPacked_congr hw (hidx := hi) fun a ha => hout a (by
    simp only [nodeOwnedSet, seg, Set.mem_union, Set.mem_Ico] at ha ⊢
    omega)

theorem NodeEntryFrame.of_hdrOut {r : BTreeSliceRef} {B : BTreePoolBounds}
    {wM bd : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hv : r.Valid B wM) (hnef : r.NodeEntryFrame B bd m₀ m₁)
    (hout : ∀ a, a ∉ r.hdrOwnedSet B → m₂ a = m₁ a) :
    r.NodeEntryFrame B bd m₀ m₂ := fun i hi hor =>
  (hv.rdNode_congr_of_hdrOut hi hout).trans (hnef i hi hor)

end BTreeSliceRef

/-! ### Extract and `BTreeSliceValid` helpers -/

theorem extractBTreeSlice_memRep {r : BTreeSliceRef} {nS : ℕ} {m : ℕ → ℕ}
    (ha : r.rdHdr m r.hdrIdx ≤ nS) :
    r.MemRep nS (extractBTreeSlice r nS m) m :=
  ⟨ha, rfl, rfl, fun u hu => by simp [extractBTreeSlice, hu.trans_le ha]⟩

theorem BTreeSliceRef.MemRep.extract_eq {r : BTreeSliceRef} {B : BTreePoolBounds}
    {sl' : BTreeSlice} {m₁ m₂ : ℕ → ℕ} (hrep : r.MemRep B.nSlice sl' m₂)
    (hnodeRange : r.nodeBase + B.nSlice ≤ B.totalNodes)
    (hframe : r.NodeEntryFrame B sl'.alloc m₁ m₂)
    (hge : ∀ u, sl'.alloc ≤ u →
      sl'.nodes u = if u < B.nSlice then r.rdNode m₁ (r.nodeBase + u) else ⟨0, 0, 0⟩) :
    extractBTreeSlice r B.nSlice m₂ = sl' := by
  rcases sl' with ⟨al, rt, nds⟩
  dsimp only [BTreeSliceRef.MemRep] at hrep
  dsimp only [extractBTreeSlice]
  rw [hrep.2.1, hrep.2.2.1]
  congr 1
  funext u
  by_cases hu_lt : u < al
  · simp [hu_lt.trans_le hrep.1, hrep.2.2.2 u hu_lt]
  · have hle : al ≤ u := Nat.le_of_not_lt hu_lt
    dsimp only at hge hframe
    rw [hge u hle]
    split_ifs with hu_ns
    · exact hframe (r.nodeBase + u) (by omega) (Or.inr (by omega))
    · rfl

theorem other_slice_memRep {r r' : BTreeSliceRef} {B : BTreePoolBounds} {tR : Bool} {bd : ℕ}
    {sl' : BTreeSlice} {m₁ m₂ : ℕ → ℕ}
    (hoff : r'.toBTreeArrayOffsets = r.toBTreeArrayOffsets)
    (hwid : r'.toBTreeWordWidths = r.toBTreeWordWidths)
    (hhdr : r'.hdrIdx + 1 < B.hdrCap)
    (h0 : r'.hdrIdx ≠ r.hdrIdx ∧ r'.hdrIdx + 1 ≠ r.hdrIdx)
    (h1 : tR = true → r'.hdrIdx ≠ r.hdrIdx + 1 ∧ r'.hdrIdx + 1 ≠ r.hdrIdx + 1)
    (hnode : r'.nodeBase + B.nSlice ≤ B.totalNodes)
    (hdisj : r'.nodeBase + B.nSlice ≤ r.nodeBase ∨ r.nodeBase + bd ≤ r'.nodeBase)
    (hhef : r.HdrEntryFrame B tR m₁ m₂) (hnef : r.NodeEntryFrame B bd m₁ m₂)
    (hrep : r'.MemRep B.nSlice sl' m₁) :
    r'.MemRep B.nSlice sl' m₂ := by
  have hb : r'.base = r.base := congrArg BTreeArrayOffsets.base hoff
  have hoH : r'.offHdr = r.offHdr := congrArg BTreeArrayOffsets.offHdr hoff
  have hoM : r'.offMeta = r.offMeta := congrArg BTreeArrayOffsets.offMeta hoff
  have hoK : r'.offKeys = r.offKeys := congrArg BTreeArrayOffsets.offKeys hoff
  have hoV : r'.offVals = r.offVals := congrArg BTreeArrayOffsets.offVals hoff
  have hhb : r'.hdrBits = r.hdrBits := congrArg BTreeWordWidths.hdrBits hwid
  have hw : r'.w = r.w := congrArg BTreeWordWidths.w hwid
  have hwM : r'.wMeta = r.wMeta := congrArg BTreeWordWidths.wMeta hwid
  have hwK : r'.wKeys = r.wKeys := congrArg BTreeWordWidths.wKeys hwid
  have hwV : r'.wVals = r.wVals := congrArg BTreeWordWidths.wVals hwid
  have hrdH : ∀ i, r'.rdHdr m₂ i = r.rdHdr m₂ i ∧ r'.rdHdr m₁ i = r.rdHdr m₁ i := by
    intro i
    simp [BTreeSliceRef.rdHdr, hb, hoH, hhb, hw]
  have hrdN : ∀ i, r'.rdNode m₂ i = r.rdNode m₂ i ∧ r'.rdNode m₁ i = r.rdNode m₁ i := by
    intro i
    simp only [BTreeSliceRef.rdNode, BTreeSliceRef.rdMeta, BTreeSliceRef.rdKeys,
      BTreeSliceRef.rdVals, hb, hoM, hoK, hoV, hwM, hwK, hwV, hw, and_self]
  have := hrep.1
  refine ⟨hrep.1, ?_, ?_, fun u hu => ?_⟩
  · rw [(hrdH _).1, hhef _ (by omega) h0.1 (fun ht => (h1 ht).1), ← (hrdH _).2]
    exact hrep.2.1
  · rw [(hrdH _).1, hhef _ hhdr h0.2 (fun ht => (h1 ht).2), ← (hrdH _).2]
    exact hrep.2.2.1
  · have hbu : r'.nodeBase + u < B.totalNodes := by omega
    have hdisj_u : r'.nodeBase + u < r.nodeBase ∨ r.nodeBase + bd ≤ r'.nodeBase + u := by
      rcases hdisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [(hrdN _).1, hnef _ hbu hdisj_u, ← (hrdN _).2]
    exact hrep.2.2.2 u hu

/-! ## Section 1: Six Layout-Parameterized B+-Tree Slice Primitives -/

/-- Read `(alloc, root)` of slice `r`. -/
@[expose] def readSliceHeaderLayoutProg (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let alloc ← readPackedGenProg (((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx)
  let root ← readPackedGenProg (((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx + 1)
  pure (alloc, root)

theorem rwConfined_readSliceHeaderLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} (hw : 0 < r.w) (hhdr : r.hdrIdx + 1 < B.hdrCap) :
    Memory.RWConfined (r.hdrOwnedSet B) ∅ s (readSliceHeaderLayoutProg r) := by
  unfold readSliceHeaderLayoutProg
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen (N := B.hdrCap) hw (by omega) Set.Subset.rfl) ?_
  rw [Memory.RWConfined.clientState_eq_of_empty
    (rwConfined_readPackedGen (N := B.hdrCap) hw (by omega) Set.Subset.rfl)]
  exact Memory.RWConfined.bind_same
    (rwConfined_readPackedGen (N := B.hdrCap) hw hhdr Set.Subset.rfl) (Memory.RWConfined.pure _)

theorem realizesBounded_readSliceHeaderLayout :
    RealizesBounded .exact readSliceHeaderLayoutProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      (fun w r _ => ∃ B, r.Valid B w) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  · exact h.choose_spec.hdr_safe h.choose_spec.hdrIdx_lt
  · exact h.choose_spec.hhdrCap.of_le h.choose_spec.hhdrIdx.le
  · exact h.choose_spec.hdr_safe h.choose_spec.hhdrIdx

theorem clientState_readSliceHeaderLayout (r : BTreeSliceRef) (s : Memory.State) :
    (Memory.spec 0).clientState s (readSliceHeaderLayoutProg r) = s := rfl

theorem clientResult_readSliceHeaderLayout {r : BTreeSliceRef} {nS : ℕ} {sl : BTreeSlice}
    {s : Memory.State} (hrep : r.MemRep nS sl s.mem) :
    (Memory.spec 0).clientResult s (readSliceHeaderLayoutProg r) = (sl.alloc, sl.root) := by
  unfold readSliceHeaderLayoutProg
  dsimp only [readPackedGenProg]
  rw [clientResult_bind, clientState_readPackedProg, clientResult_bind,
    clientState_readPackedProg, StateTransitionSpec.clientResult_pure,
    clientResult_readPackedProg, clientResult_readPackedProg]
  exact Prod.ext hrep.2.1 hrep.2.2.1

theorem memoryCost_readSliceHeaderLayout (r : BTreeSliceRef) (s : Memory.State) :
    memoryCost (readSliceHeaderLayoutProg r) s = 4 := rfl

theorem framedTriple_readSliceHeaderLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) :
    Memory.FramedTriple w s (readSliceHeaderLayoutProg r) 4 ∅
      fun res t => res = (sl.alloc, sl.root) ∧ t = s := by
  rcases hv.hwEq with rfl
  have hw := hv.w_pos
  have hhdr := hv.hhdrIdx
  have ha : r.base + r.offHdr + packedWords B.hdrCap r.hdrBits r.w ≤ s.frontier :=
    hv.hdr_end_le.trans hfr
  have hr0 := framedTriple_readPackedGen (w := r.w) (idx := r.hdrIdx) hw (by omega) ha (s := s)
  have hr1 := framedTriple_readPackedGen (w := r.w) (idx := r.hdrIdx + 1) hw hhdr ha (s := s)
  unfold readSliceHeaderLayoutProg
  framed_triple
  exact ⟨Prod.ext hrep.2.1 hrep.2.2.1, rfl⟩

/-- Write `(alloc, root) = (newA, newR)` for slice `r`. -/
@[expose] def writeSliceHeaderLayoutProg : BTreeSliceRef × (ℕ × ℕ) → Memory.Prog Unit
  | (r, (newA, newR)) => do
    writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), newA)
    writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx + 1), newR)

theorem rwConfined_writeSliceHeaderLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {newA newR : ℕ} (hw : 0 < r.w) (hhdr : r.hdrIdx + 1 < B.hdrCap) :
    Memory.RWConfined (r.hdrOwnedSet B) (r.hdrOwnedSet B) s
      (writeSliceHeaderLayoutProg (r, (newA, newR))) := by
  unfold writeSliceHeaderLayoutProg
  refine Memory.RWConfined.bind_same
    (rwConfined_writePackedGen (N := B.hdrCap) hw (by omega) Set.Subset.rfl Set.Subset.rfl) ?_
  exact rwConfined_writePackedGen (N := B.hdrCap) hw hhdr Set.Subset.rfl Set.Subset.rfl

theorem realizesBounded_writeSliceHeaderLayout :
    RealizesBounded .exact writeSliceHeaderLayoutProg
      (encode (α := BTreeSliceRef × (ℕ × ℕ))) (encode (α := Unit))
      (fun w (r, _) _ => ∃ B, r.Valid B w) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals
    rcases d with ⟨r, ⟨newA, newR⟩⟩
    obtain ⟨B, hv⟩ := h
    dsimp only
    first
    | exact hv.hdr_safe hv.hdrIdx_lt
    | exact hv.hhdrCap.of_le hv.hhdrIdx.le
    | exact hv.hdr_safe hv.hhdrIdx

private theorem writeSliceHeaderLayout_post {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {newA newR : ℕ} {nodes : ℕ → BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hA : newA ≤ B.nSlice) (hR : newR ≤ B.nSlice)
    (hnodes : ∀ u < newA, r.rdNode s.mem (r.nodeBase + u) = nodes u) :
    let m₁ := writePacked (r.base + r.offHdr) r.hdrBits r.w s.mem r.hdrIdx newA
    let m₂ := writePacked (r.base + r.offHdr) r.hdrBits r.w m₁ (r.hdrIdx + 1) newR
    r.MemRep B.nSlice ⟨newA, newR, nodes⟩ m₂ ∧
    r.HdrEntryFrame B true s.mem m₂ ∧
    ∀ a, a ∉ r.hdrOwnedSet B → m₂ a = s.mem a := by
  have hw := hv.w_pos
  have hhdr := hv.hhdrIdx
  have hA_lt : newA < 2 ^ r.hdrBits := hA.trans_lt hv.hnSliceHdr
  have hR_lt : newR < 2 ^ r.hdrBits := hR.trans_lt hv.hnSliceHdr
  have hdisj0 := hv.hdisj0
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hnr := hv.hnodeRange
  intro m₁ m₂
  have hout : ∀ a, a ∉ r.hdrOwnedSet B → m₂ a = s.mem a := fun a ha => by
    simp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, Set.mem_Ico] at ha
    exact (writePacked_outside hw m₁ hhdr newR ha).trans
      (writePacked_outside hw s.mem (by omega : r.hdrIdx < B.hdrCap) newA ha)
  have hhef : r.HdrEntryFrame B true s.mem m₂ := fun i _ hne0 hne1 =>
    (readPacked_writePacked_of_ne hw m₁ (hne1 rfl) newR).trans
      (readPacked_writePacked_of_ne hw s.mem hne0 newA)
  refine ⟨⟨hA, ?_, readPacked_writePacked_self _ _ _ m₁ (r.hdrIdx + 1) hR_lt, fun u hu => ?_⟩,
    hhef, hout⟩
  · exact (readPacked_writePacked_of_ne hw m₁ (by omega) newR).trans
      (readPacked_writePacked_self _ _ _ s.mem r.hdrIdx hA_lt)
  · dsimp only at hu
    rw [hv.rdNode_congr_of_hdrOut (by omega) hout]
    exact hnodes u hu

theorem memoryCost_writeSliceHeaderLayout (d : BTreeSliceRef × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (writeSliceHeaderLayoutProg d) s = 8 := by
  rcases d with ⟨r, ⟨newA, newR⟩⟩
  rfl

theorem writeSliceHeaderLayout_memRep {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {newA newR : ℕ} {nodes : ℕ → BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hA : newA ≤ B.nSlice) (hR : newR ≤ B.nSlice)
    (hnodes : ∀ u < newA, r.rdNode s.mem (r.nodeBase + u) = nodes u) :
    let s' := (Memory.spec 0).clientState s (writeSliceHeaderLayoutProg (r, (newA, newR)))
    s'.frontier = s.frontier ∧
    r.MemRep B.nSlice ⟨newA, newR, nodes⟩ s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.hdrOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hrep, hhef, hout⟩ := writeSliceHeaderLayout_post hv hA hR hnodes
  exact ⟨rfl, hrep, hhef, hout⟩

private theorem writeSliceAlloc_ft0 {r : BTreeSliceRef} {B : BTreePoolBounds} {w newA : ℕ}
    {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) :
    Memory.FramedTriple r.w s
      (writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), newA))
      4 (r.hdrOwnedSet B)
      (fun x t => x = () ∧
        t = ⟨writePacked (r.base + r.offHdr) r.hdrBits r.w s.mem r.hdrIdx newA, s.frontier⟩) ∧
    Memory.WellFormed r.w
      ⟨writePacked (r.base + r.offHdr) r.hdrBits r.w s.mem r.hdrIdx newA, s.frontier⟩ := by
  have hw := hv.w_pos
  have hhb : r.hdrBits ≤ r.w := hv.hwEq ▸ hv.hhdrBits
  have hhdr_lt : r.hdrIdx < B.hdrCap := hv.hdrIdx_lt
  have ha : r.base + r.offHdr + packedWords B.hdrCap r.hdrBits r.w ≤ s.frontier :=
    hv.hdr_end_le.trans hfr
  rcases hv.hwEq with rfl
  exact ⟨framedTriple_writePackedGen (w := r.w) (idx := r.hdrIdx) (val := newA)
    hw hhb hhdr_lt hwf ha Set.Subset.rfl (s := s),
    wellFormed_clientState_writePackedProg (w' := 0) hhb hwf (s := s)
      (base := r.base) (offset := r.offHdr) (idx := r.hdrIdx) (val := newA)⟩

theorem framedTriple_writeSliceHeaderLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {newA newR : ℕ} {nodes : ℕ → BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hA : newA ≤ B.nSlice) (hR : newR ≤ B.nSlice)
    (hnodes : ∀ u < newA, r.rdNode s.mem (r.nodeBase + u) = nodes u) :
    Memory.FramedTriple w s (writeSliceHeaderLayoutProg (r, (newA, newR))) 8 (r.hdrOwnedSet B)
      fun _ t => r.MemRep B.nSlice ⟨newA, newR, nodes⟩ t.mem ∧
        r.HdrEntryFrame B true s.mem t.mem ∧ Memory.WellFormed w t := by
  obtain ⟨hw0, hwf1⟩ := writeSliceAlloc_ft0 hv hwf hfr (newA := newA)
  rcases hv.hwEq with rfl
  have hw1 := framedTriple_writePackedGen (w := r.w) (idx := r.hdrIdx + 1) (val := newR)
    hv.w_pos hv.hhdrBits hv.hhdrIdx hwf1 (hv.hdr_end_le.trans hfr) Set.Subset.rfl
  have hwf2 := wellFormed_clientState_writePackedProg (w' := 0) hv.hhdrBits hwf1
    (base := r.base) (offset := r.offHdr) (idx := r.hdrIdx + 1) (val := newR)
  obtain ⟨hrep, hhef, _⟩ := writeSliceHeaderLayout_post hv hA hR hnodes
  unfold writeSliceHeaderLayoutProg
  framed_triple

/-- Write `alloc := newA` (`≤ B.nSlice`) for slice `r`. -/
@[expose] def writeSliceAllocLayoutProg : BTreeSliceRef × ℕ → Memory.Prog Unit
  | (r, newA) =>
    writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), newA)

theorem rwConfined_writeSliceAllocLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {newA : ℕ} (hw : 0 < r.w) (hhdr : r.hdrIdx + 1 < B.hdrCap) :
    Memory.RWConfined (r.hdrOwnedSet B) (r.hdrOwnedSet B) s
      (writeSliceAllocLayoutProg (r, newA)) :=
  rwConfined_writePackedGen (N := B.hdrCap) hw (by omega) Set.Subset.rfl Set.Subset.rfl

theorem memoryCost_writeSliceAllocLayout (d : BTreeSliceRef × ℕ) (s : Memory.State) :
    memoryCost (writeSliceAllocLayoutProg d) s = 4 := by
  rcases d with ⟨r, newA⟩
  rfl

theorem framedTriple_writeSliceAllocLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {newA root0 : ℕ} {nodes : ℕ → BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hA : newA ≤ B.nSlice) (hroot : r.rdHdr s.mem (r.hdrIdx + 1) = root0)
    (hnodes : ∀ u < newA, r.rdNode s.mem (r.nodeBase + u) = nodes u) :
    Memory.FramedTriple w s (writeSliceAllocLayoutProg (r, newA)) 4 (r.hdrOwnedSet B)
      fun _ t => r.MemRep B.nSlice ⟨newA, root0, nodes⟩ t.mem ∧
        r.HdrEntryFrame B false s.mem t.mem ∧ Memory.WellFormed w t := by
  have hw := hv.w_pos
  have hA_lt : newA < 2 ^ r.hdrBits := hA.trans_lt hv.hnSliceHdr
  rcases hv.hwEq with rfl
  obtain ⟨hw0, hwf1⟩ := writeSliceAlloc_ft0 hv hwf hfr (newA := newA)
  unfold writeSliceAllocLayoutProg
  framed_triple
  refine ⟨⟨hA, ?_, ?_, ?_⟩, ?_, hwf1⟩
  · exact readPacked_writePacked_self _ _ _ s.mem r.hdrIdx hA_lt
  · exact (readPacked_writePacked_of_ne hw s.mem (by omega) newA).trans hroot
  · intro u hu
    dsimp only at hu
    have hout : ∀ a, a ∉ r.hdrOwnedSet B →
        writePacked (r.base + r.offHdr) r.hdrBits r.w s.mem r.hdrIdx newA a = s.mem a :=
      fun a ha_out => writePacked_outside hw _ hv.hdrIdx_lt _ (by
        simp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, Set.mem_Ico] at ha_out
        exact ha_out)
    have hidx : r.nodeBase + u < B.totalNodes := by
      have := hv.hnodeRange
      omega
    rw [hv.rdNode_congr_of_hdrOut hidx hout]
    exact hnodes u hu
  · exact fun i _ hne _ => readPacked_writePacked_of_ne hw s.mem hne newA

/-- Well-formedness framed triple for `writeSliceAllocLayoutProg` without bounds on `newA`. -/
theorem framedTriple_writeSliceAllocLayout_wf {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w newA : ℕ} {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) :
    Memory.FramedTriple w s (writeSliceAllocLayoutProg (r, newA)) 4 (r.hdrOwnedSet B)
      fun _ t => Memory.WellFormed w t := by
  obtain ⟨hw0, hwf1⟩ := writeSliceAlloc_ft0 hv hwf hfr (newA := newA)
  rcases hv.hwEq with rfl
  unfold writeSliceAllocLayoutProg
  framed_triple

/-- Reset slice `r` to `zeroBTreeSlice` (`alloc := 0`, `root := 0`). -/
@[expose] def resetBTreeSliceLayoutProg (r : BTreeSliceRef) : Memory.Prog Unit := do
  let z0 ← pure 0
  writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx), z0)
  writePackedGenProg ((((r.base, r.offHdr), (r.hdrBits, r.w)), r.hdrIdx + 1), z0)

theorem rwConfined_resetBTreeSliceLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} (hw : 0 < r.w) (hhdr : r.hdrIdx + 1 < B.hdrCap) :
    Memory.RWConfined (r.hdrOwnedSet B) (r.hdrOwnedSet B) s (resetBTreeSliceLayoutProg r) := by
  unfold resetBTreeSliceLayoutProg
  refine Memory.RWConfined.bind_same (Memory.RWConfined.pure _) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_writePackedGen (N := B.hdrCap) hw (by omega) Set.Subset.rfl Set.Subset.rfl) ?_
  exact rwConfined_writePackedGen (N := B.hdrCap) hw hhdr Set.Subset.rfl Set.Subset.rfl

theorem realizesBounded_resetBTreeSliceLayout :
    RealizesBounded .exact resetBTreeSliceLayoutProg
      (encode (α := BTreeSliceRef)) (encode (α := Unit))
      (fun w r _ => ∃ B, r.Valid B w) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  · obtain ⟨B, hv⟩ := h
    exact hv.hdr_safe hv.hdrIdx_lt
  · obtain ⟨B, hv⟩ := h
    exact hv.hhdrCap.of_le hv.hhdrIdx.le
  · obtain ⟨B, hv⟩ := h
    exact hv.hdr_safe hv.hhdrIdx

theorem framedTriple_resetBTreeSliceLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) :
    Memory.FramedTriple w s (resetBTreeSliceLayoutProg r) 8 (r.hdrOwnedSet B)
      fun _ t => r.MemRep B.nSlice zeroBTreeSlice t.mem ∧
        r.HdrEntryFrame B true s.mem t.mem ∧ Memory.WellFormed w t := by
  have hwh := framedTriple_writeSliceHeaderLayout hv hwf hfr (Nat.zero_le _) (Nat.zero_le _)
    (nodes := zeroBTreeSlice.nodes) (fun _ hu => absurd hu (Nat.not_lt_zero _))
  simpa [resetBTreeSliceLayoutProg, writeSliceHeaderLayoutProg, zeroBTreeSlice] using hwh

theorem resetBTreeSliceLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) :
    let prog := resetBTreeSliceLayoutProg r
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 8 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w s' ∧
    r.MemRep B.nSlice zeroBTreeSlice s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.hdrOwnedSet B → s'.mem a = s.mem a := by
  have hft := framedTriple_resetBTreeSliceLayout hv hwf hfr
  obtain ⟨hvh, _, _, hrep, hhef, hwf'⟩ := framedTriple_iff_realization.mp hft
  have hfr_eq : ((Memory.spec 0).clientState s (resetBTreeSliceLayoutProg r)).frontier =
      s.frontier :=
    (rwConfined_resetBTreeSliceLayout hv.w_pos hv.hhdrIdx).frontier_eq
  exact ⟨hfr_eq, rfl, hvh, hwf', hrep, hhef, fun a ha =>
    (rwConfined_resetBTreeSliceLayout hv.w_pos hv.hhdrIdx).mem_eq_of_not_mem ha⟩

/-- Read node `u` of slice `r` as a `BTreeNode`. -/
@[expose] def readBTreeNodeLayoutProg : BTreeSliceRef × ℕ → Memory.Prog BTreeNode
  | (r, u) => do
    let idx ← pure (r.nodeBase + u)
    let mW ← readPackedGenProg (((r.base, r.offMeta), (r.wMeta, r.w)), idx)
    let kW ← readPackedGenProg (((r.base, r.offKeys), (r.wKeys, r.w)), idx)
    let vW ← readPackedGenProg (((r.base, r.offVals), (r.wVals, r.w)), idx)
    pure ⟨mW, kW, vW⟩

theorem rwConfined_readBTreeNodeLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {u : ℕ} (hw : 0 < r.w) (hu : u < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s (readBTreeNodeLayoutProg (r, u)) := by
  have hidx : r.nodeBase + u < B.totalNodes := by omega
  unfold readBTreeNodeLayoutProg
  refine Memory.RWConfined.bind_same (Memory.RWConfined.pure _) ?_
  dsimp only [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen (N := B.totalNodes) hw hidx
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)) ?_
  rw [Memory.RWConfined.clientState_eq_of_empty (rwConfined_readPackedGen (N := B.totalNodes)
    hw hidx Set.Subset.rfl)]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen (N := B.totalNodes) hw hidx
      (Set.Subset.trans Set.subset_union_right Set.subset_union_left)) ?_
  rw [Memory.RWConfined.clientState_eq_of_empty (rwConfined_readPackedGen (N := B.totalNodes)
    hw hidx Set.Subset.rfl)]
  exact Memory.RWConfined.bind_same
    (rwConfined_readPackedGen (N := B.totalNodes) hw hidx Set.subset_union_right)
    (Memory.RWConfined.pure _)

theorem realizesBounded_readBTreeNodeLayout :
    RealizesBounded .exact readBTreeNodeLayoutProg
      (encode (α := BTreeSliceRef × ℕ)) (encode (α := BTreeNode))
      (fun w (r, u) _ => ∃ B, r.Valid B w ∧ u < B.nSlice) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals
    rcases d with ⟨r, u⟩
    obtain ⟨B, hv, hu⟩ := h
    rcases hv.hwEq with rfl
    have hidx : r.nodeBase + u < B.totalNodes := hv.nodeBase_add_lt hu
    first
    | exact hv.htot.of_le hidx.le
    | exact hv.meta_safe hidx
    | exact hv.keys_safe hidx
    | exact hv.vals_safe hidx

theorem clientState_readBTreeNodeLayout (d : BTreeSliceRef × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readBTreeNodeLayoutProg d) = s := by
  rcases d with ⟨r, u⟩
  rfl

theorem clientResult_readBTreeNodeLayout {r : BTreeSliceRef} {nS u : ℕ} {sl : BTreeSlice}
    {s : Memory.State} (hu : u < sl.alloc) (hrep : r.MemRep nS sl s.mem) :
    (Memory.spec 0).clientResult s (readBTreeNodeLayoutProg (r, u)) = sl.nodes u := by
  unfold readBTreeNodeLayoutProg
  simp only [readPackedGenProg, clientResult_bind,
    StateTransitionSpec.clientResult_pure, clientResult_readPackedProg]
  exact hrep.2.2.2 u hu

theorem memoryCost_readBTreeNodeLayout (d : BTreeSliceRef × ℕ) (s : Memory.State) :
    memoryCost (readBTreeNodeLayoutProg d) s = 6 := by
  rcases d with ⟨r, u⟩
  rfl

theorem framedTriple_readBTreeNodeLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier)
    (hu : u < sl.alloc) (hrep : r.MemRep B.nSlice sl s.mem) :
    Memory.FramedTriple w s (readBTreeNodeLayoutProg (r, u)) 6 ∅
      fun nd t => nd = sl.nodes u ∧ t = s := by
  rcases hv.hwEq with rfl
  have hw := hv.w_pos
  have hu_ns : u < B.nSlice := hu.trans_le hrep.1
  have hidx : r.nodeBase + u < B.totalNodes := hv.nodeBase_add_lt hu_ns
  have hm := framedTriple_readPackedGen (w := r.w) hw hidx (hv.meta_end_le.trans hfr) (s := s)
  have hk := framedTriple_readPackedGen (w := r.w) hw hidx (hv.keys_end_le.trans hfr) (s := s)
  have hvl := framedTriple_readPackedGen (w := r.w) hw hidx ((r.vals_end_le B).trans hfr) (s := s)
  unfold readBTreeNodeLayoutProg
  simp only [pure_bind]
  framed_triple
  exact ⟨hrep.2.2.2 u hu, rfl⟩

/-- Write `nd` to node `u` of slice `r`. -/
@[expose] def writeBTreeNodeLayoutProg : (BTreeSliceRef × ℕ) × BTreeNode → Memory.Prog Unit
  | ((r, u), nd) => do
    let idx ← pure (r.nodeBase + u)
    writePackedGenProg ((((r.base, r.offMeta), (r.wMeta, r.w)), idx), nd.metaWord)
    writePackedGenProg ((((r.base, r.offKeys), (r.wKeys, r.w)), idx), nd.keysWord)
    writePackedGenProg ((((r.base, r.offVals), (r.wVals, r.w)), idx), nd.valsWord)

theorem rwConfined_writeBTreeNodeLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {s : Memory.State} {u : ℕ} {nd : BTreeNode} (hw : 0 < r.w) (hu : u < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) (r.nodeOwnedSet B) s
      (writeBTreeNodeLayoutProg ((r, u), nd)) := by
  have hidx : r.nodeBase + u < B.totalNodes := by omega
  unfold writeBTreeNodeLayoutProg
  refine Memory.RWConfined.bind_same (Memory.RWConfined.pure _) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_writePackedGen (N := B.totalNodes) hw hidx
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_writePackedGen (N := B.totalNodes) hw hidx
      (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
      (Set.Subset.trans Set.subset_union_right Set.subset_union_left)) ?_
  exact rwConfined_writePackedGen (N := B.totalNodes) hw hidx
    Set.subset_union_right Set.subset_union_right

theorem realizesBounded_writeBTreeNodeLayout :
    RealizesBounded .exact writeBTreeNodeLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × BTreeNode)) (encode (α := Unit))
      (fun w ((r, u), _) _ => ∃ B, r.Valid B w ∧ u < B.nSlice) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals
    rcases d with ⟨⟨r, u⟩, nd⟩
    obtain ⟨B, hv, hu⟩ := h
    rcases hv.hwEq with rfl
    have hidx : r.nodeBase + u < B.totalNodes := hv.nodeBase_add_lt hu
    first
    | exact hv.htot.of_le hidx.le
    | exact hv.meta_safe hidx
    | exact hv.keys_safe hidx
    | exact hv.vals_safe hidx

private theorem writeBTreeNodeLayout_post {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {nd : BTreeNode} {s : Memory.State} (hv : r.Valid B w) (hu : u < B.nSlice)
    (hm_lt : nd.metaWord < 2 ^ r.wMeta) (hk_lt : nd.keysWord < 2 ^ r.wKeys)
    (hv_lt : nd.valsWord < 2 ^ r.wVals) :
    let idx := r.nodeBase + u
    let m₁ := writePacked (r.base + r.offMeta) r.wMeta r.w s.mem idx nd.metaWord
    let m₂ := writePacked (r.base + r.offKeys) r.wKeys r.w m₁ idx nd.keysWord
    let m₃ := writePacked (r.base + r.offVals) r.wVals r.w m₂ idx nd.valsWord
    r.rdNode m₃ idx = nd ∧
    (∀ i < B.totalNodes, i ≠ idx → r.rdNode m₃ i = r.rdNode s.mem i) := by
  have hw := hv.w_pos
  have hdisj1 := hv.hdisj1
  have hdisj2 := hv.hdisj2
  have hnr := hv.hnodeRange
  have hidx : r.nodeBase + u < B.totalNodes := by omega
  intro idx m₁ m₂ m₃
  have hrM : ∀ i < B.totalNodes, r.rdMeta m₃ i = r.rdMeta m₁ i := fun i hi =>
    (readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))).trans
      (readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega)))
  have hrK : ∀ i < B.totalNodes, r.rdKeys m₃ i = r.rdKeys m₂ i := fun i hi =>
    readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))
  refine ⟨?_, fun i hi hne => ?_⟩
  · dsimp only [BTreeSliceRef.rdNode]
    rw [hrM idx hidx, hrK idx hidx]
    dsimp only [BTreeSliceRef.rdMeta, BTreeSliceRef.rdKeys, BTreeSliceRef.rdVals]
    rw [readPacked_writePacked_self _ _ _ s.mem idx hm_lt,
      readPacked_writePacked_self _ _ _ m₁ idx hk_lt,
      readPacked_writePacked_self _ _ _ m₂ idx hv_lt]
  · dsimp only [BTreeSliceRef.rdNode]
    rw [hrM i hi, hrK i hi]
    dsimp only [BTreeSliceRef.rdMeta, BTreeSliceRef.rdKeys, BTreeSliceRef.rdVals]
    rw [readPacked_writePacked_of_ne hw s.mem hne nd.metaWord,
      readPacked_writePacked_of_ne hw m₁ hne nd.keysWord,
      readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega)),
      readPacked_writePacked_of_ne hw m₂ hne nd.valsWord,
      readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega)),
      readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]

theorem memoryCost_writeBTreeNodeLayout (d : (BTreeSliceRef × ℕ) × BTreeNode) (s : Memory.State) :
    memoryCost (writeBTreeNodeLayoutProg d) s = 12 := by
  rcases d with ⟨⟨r, u⟩, nd⟩
  rfl

theorem writeBTreeNodeLayout_memRep {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {nd : BTreeNode} {s : Memory.State} (hv : r.Valid B w) (hu : u < B.nSlice)
    (hm_lt : nd.metaWord < 2 ^ r.wMeta) (hk_lt : nd.keysWord < 2 ^ r.wKeys)
    (hv_lt : nd.valsWord < 2 ^ r.wVals) :
    let s' := (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, u), nd))
    s'.frontier = s.frontier ∧
    r.rdNode s'.mem (r.nodeBase + u) = nd ∧
    (∀ i < B.totalNodes, i ≠ r.nodeBase + u → r.rdNode s'.mem i = r.rdNode s.mem i) ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hself, hoth⟩ := writeBTreeNodeLayout_post hv hu hm_lt hk_lt hv_lt
  have hrw := rwConfined_writeBTreeNodeLayout (nd := nd) (s := s) hv.w_pos hu hv.hnodeRange
  exact ⟨rfl, hself, hoth, fun _ ha => hrw.mem_eq_of_not_mem ha⟩

private theorem writeBTreeNodeLayout_inPlace_lift {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w u : ℕ} {sl : BTreeSlice} {nd : BTreeNode} {s s' : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hu : u < sl.alloc)
    (hself : r.rdNode s'.mem (r.nodeBase + u) = nd)
    (hoth : ∀ i < B.totalNodes, i ≠ r.nodeBase + u → r.rdNode s'.mem i = r.rdNode s.mem i)
    (hout : ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a) :
    r.MemRep B.nSlice { sl with nodes := Function.update sl.nodes u nd } s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem := by
  refine ⟨⟨hrep.1, (hv.rdHdr_congr_of_nodeOut hv.hdrIdx_lt hout).trans hrep.2.1,
      (hv.rdHdr_congr_of_nodeOut hv.hhdrIdx hout).trans hrep.2.2.1, fun v hv_lt => ?_⟩,
    fun i hi hor => hoth i hi (by omega)⟩
  by_cases hvu : v = u
  · subst hvu
    simpa [Function.update_self] using hself
  · have hnr := hv.hnodeRange
    have hsl := hrep.1
    dsimp only at hv_lt ⊢
    rw [Function.update_of_ne hvu]
    exact (hoth _ (by omega) (by omega)).trans (hrep.2.2.2 v hv_lt)

theorem writeBTreeNodeLayout_inPlace_memRep {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {sl : BTreeSlice} {nd : BTreeNode} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem) (hu : u < sl.alloc)
    (hm_lt : nd.metaWord < 2 ^ r.wMeta) (hk_lt : nd.keysWord < 2 ^ r.wKeys)
    (hv_lt : nd.valsWord < 2 ^ r.wVals) :
    let s' := (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, u), nd))
    let sl' := { sl with nodes := Function.update sl.nodes u nd }
    s'.frontier = s.frontier ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  obtain ⟨hfr', hself, hoth, hout⟩ :=
    writeBTreeNodeLayout_memRep hv (hu.trans_le hrep.1) hm_lt hk_lt hv_lt
  obtain ⟨hrep', hnef⟩ := writeBTreeNodeLayout_inPlace_lift hv hrep hu hself hoth hout
  exact ⟨hfr', hrep', hnef, hout⟩

/-- Well-formedness framed triple for `writeBTreeNodeLayoutProg` without payload width
bounds. -/
theorem framedTriple_writeBTreeNodeLayout_wf {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w u : ℕ} {nd : BTreeNode} {s : Memory.State} (hv : r.Valid B w)
    (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier) (hu : u < B.nSlice) :
    Memory.FramedTriple w s (writeBTreeNodeLayoutProg ((r, u), nd)) 12 (r.nodeOwnedSet B)
      fun _ t => Memory.WellFormed w t := by
  have hw := hv.w_pos
  have hidx : r.nodeBase + u < B.totalNodes := hv.nodeBase_add_lt hu
  have hwM : r.wMeta ≤ r.w := hv.hwEq ▸ hv.hwMeta
  have hwK : r.wKeys ≤ r.w := hv.wKeys_lt.le
  have hwV : r.wVals ≤ r.w := hv.wVals_le_w
  rcases hv.hwEq with rfl
  have ft1 := framedTriple_writePackedGen (w := r.w) (val := nd.metaWord) hw hwM hidx hwf
    (hv.meta_end_le.trans hfr) Set.Subset.rfl (s := s)
  have hwf1 := wellFormed_clientState_writePackedProg (w' := 0) hwM hwf (s := s)
    (base := r.base) (offset := r.offMeta) (idx := r.nodeBase + u) (val := nd.metaWord)
  have ft2 := framedTriple_writePackedGen (w := r.w) (val := nd.keysWord) hw hwK hidx hwf1
    (hv.keys_end_le.trans hfr) Set.Subset.rfl
  have hwf2 := wellFormed_clientState_writePackedProg (w' := 0) hwK hwf1
    (base := r.base) (offset := r.offKeys) (idx := r.nodeBase + u) (val := nd.keysWord)
  have ft3 := framedTriple_writePackedGen (w := r.w) (val := nd.valsWord) hw hwV hidx hwf2
    ((r.vals_end_le B).trans hfr) Set.Subset.rfl
  have hwf3 := wellFormed_clientState_writePackedProg (w' := 0) hwV hwf2
    (base := r.base) (offset := r.offVals) (idx := r.nodeBase + u) (val := nd.valsWord)
  unfold writeBTreeNodeLayoutProg
  simp only [pure_bind]
  dsimp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg]
  framed_triple

theorem framedTriple_writeBTreeNodeLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {nd : BTreeNode} {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) (hu : u < B.nSlice)
    (hm_lt : nd.metaWord < 2 ^ r.wMeta) (hk_lt : nd.keysWord < 2 ^ r.wKeys)
    (hv_lt : nd.valsWord < 2 ^ r.wVals) :
    Memory.FramedTriple w s (writeBTreeNodeLayoutProg ((r, u), nd)) 12 (r.nodeOwnedSet B)
      fun _ t => r.rdNode t.mem (r.nodeBase + u) = nd ∧
        (∀ i < B.totalNodes, i ≠ r.nodeBase + u → r.rdNode t.mem i = r.rdNode s.mem i) ∧
        Memory.WellFormed w t := by
  obtain ⟨hvh, hcost, hmod, hwf'⟩ :=
    framedTriple_iff_realization.mp (framedTriple_writeBTreeNodeLayout_wf hv hwf hfr hu)
  obtain ⟨_, hself, hoth, _⟩ := writeBTreeNodeLayout_memRep hv hu hm_lt hk_lt hv_lt
  exact framedTriple_iff_realization.mpr ⟨hvh, hcost, hmod, hself, hoth, hwf'⟩

theorem writeBTreeNodeLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w u : ℕ}
    {nd : BTreeNode} {s : Memory.State} (hv : r.Valid B w) (hwf : Memory.WellFormed w s)
    (hfr : r.inFrontier B s.frontier) (hu : u < B.nSlice)
    (hm_lt : nd.metaWord < 2 ^ r.wMeta) (hk_lt : nd.keysWord < 2 ^ r.wKeys)
    (hv_lt : nd.valsWord < 2 ^ r.wVals) :
    let prog := writeBTreeNodeLayoutProg ((r, u), nd)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 12 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w s' ∧
    r.rdNode s'.mem (r.nodeBase + u) = nd ∧
    (∀ i < B.totalNodes, i ≠ r.nodeBase + u → r.rdNode s'.mem i = r.rdNode s.mem i) ∧
    ∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a := by
  have hft := framedTriple_writeBTreeNodeLayout hv hwf hfr hu hm_lt hk_lt hv_lt
  obtain ⟨hvh, _, _, hself, hoth, hwf'⟩ := framedTriple_iff_realization.mp hft
  have hrw := rwConfined_writeBTreeNodeLayout (nd := nd) (s := s) hv.w_pos hu hv.hnodeRange
  exact ⟨hrw.frontier_eq, rfl, hvh, hwf', hself, hoth, fun _ ha => hrw.mem_eq_of_not_mem ha⟩

/-! ## Section 2: Bridge from Static `WhpCoreParams` to `BTreeSliceRef` -/

/-- Pool bounds for the static `SuccinctWhp` `3 * M`-slice array. -/
@[expose] def whpBTreePoolBounds (n_max : ℕ) : BTreePoolBounds where
  hdrCap := 16 * numBucketsWhp n_max
  totalNodes := totalBTreeNodesWhp n_max
  nSlice := nSliceWhp n_max

/-- `BTreeSliceRef` projection of `(cp, base, sIdx)` in `SuccinctWhp`. -/
@[expose] def whpBTreeSliceRef (cp : WhpCoreParams) (base sIdx : ℕ) : BTreeSliceRef where
  base := base
  offHdr := wpOffBktMeta cp
  offMeta := wpOffBtMeta cp
  offKeys := wpOffBtKeys cp
  offVals := wpOffBtVals cp
  hdrBits := wpGlobalPtrBits cp
  w := wpW cp
  wMeta := wpNodeMetaBits cp
  wKeys := wpKeysWordBits cp
  wVals := wpValsWordBits cp
  fpBits := wpFpBits cp
  wValLane := wpWVal cp
  tMin := wpTMin cp
  hdrIdx := 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3)
  nodeBase := sIdx * wpNSlice cp

/-- `Memory.Prog` computing `whpBTreeSliceRef cp base sIdx`. -/
@[expose] def whpBTreeSliceRefProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog BTreeSliceRef
  | ((cp, base), sIdx) => do
    let b ← pure (sIdx / 3)
    let role ← pure (sIdx % 3)
    let hdrIdx ← pure (16 * b + 10 + 2 * role)
    let nodeBase ← pure (sIdx * wpNSlice cp)
    pure {
      base := base
      offHdr := wpOffBktMeta cp
      offMeta := wpOffBtMeta cp
      offKeys := wpOffBtKeys cp
      offVals := wpOffBtVals cp
      hdrBits := wpGlobalPtrBits cp
      w := wpW cp
      wMeta := wpNodeMetaBits cp
      wKeys := wpKeysWordBits cp
      wVals := wpValsWordBits cp
      fpBits := wpFpBits cp
      wValLane := wpWVal cp
      tMin := wpTMin cp
      hdrIdx := hdrIdx
      nodeBase := nodeBase }

theorem whpBTreeSliceRefProg_eq_pure (cp : WhpCoreParams) (base sIdx : ℕ) :
    whpBTreeSliceRefProg ((cp, base), sIdx) = pure (whpBTreeSliceRef cp base sIdx) := by
  simp only [whpBTreeSliceRefProg, pure_bind]
  rfl

theorem btree_slice_param_bounds {c n_max : ℕ} (hth : whpThreshold c ≤ n_max) :
    (3 ≤ tMinWhp n_max ∧
      4 * tMinWhp n_max ≤ 2 ^ nodeMetaBitsWhp n_max ∧
      2 * tMinWhp n_max < 2 ^ keyLaneBitsWhp n_max ∧
      nSliceWhp n_max < 2 ^ valLaneBitsWhp n_max) ∧
    8 ≤ tMinWhp n_max := by
  have h8 := eight_le_tMinWhp hth
  have ht_le := tMinWhp_le_slabScale n_max
  have hmeta : 4 * tMinWhp n_max ≤ 2 ^ nodeMetaBitsWhp n_max := by
    calc 4 * tMinWhp n_max ≤ 4 * slabScale n_max := Nat.mul_le_mul_left 4 ht_le
      _ = 2 ^ (logLogFactor n_max + 2) := by
          rw [slabScale, Nat.pow_add, mul_comm]
      _ ≤ 2 ^ nodeMetaBitsWhp n_max := by
          unfold nodeMetaBitsWhp
          exact Nat.pow_le_pow_right (by decide) (by omega)
  have hkey : 2 * tMinWhp n_max < 2 ^ keyLaneBitsWhp n_max := by
    have hpow : slabScale n_max ≤ 2 ^ fpBitsWhp n_max := by
      unfold slabScale fpBitsWhp
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * tMinWhp n_max ≤ 2 * 2 ^ fpBitsWhp n_max := Nat.mul_le_mul_left 2 (ht_le.trans hpow)
      _ < 4 * 2 ^ fpBitsWhp n_max := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ = 2 ^ keyLaneBitsWhp n_max := by
          unfold keyLaneBitsWhp
          rw [Nat.pow_add]
          ring
  have hns : nSliceWhp n_max < 2 ^ valLaneBitsWhp n_max := by
    have hL12 : 4096 ≤ (slabScale n_max) ^ 12 :=
      (by decide : 4096 = 2 ^ 12).trans_le (Nat.pow_le_pow_left (two_le_slabScale n_max) 12)
    have hdiv := Nat.div_le_self (32 * (slabScale n_max) ^ 12) (tMinWhp n_max - 1)
    unfold nSliceWhp
    rw [two_pow_valLaneBitsWhp]
    omega
  exact ⟨⟨by omega, hmeta, hkey, hns⟩, h8⟩

theorem valid_whpBTreeSliceRef {c U V w n_max base sIdx : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hsIdx : sIdx < 3 * numBucketsWhp n_max) :
    (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).Valid
      (whpBTreePoolBounds n_max) w := by
  have hth := henv.2.2.2.1
  have hnU := henv.2.2.2.2.1
  have hU := henv.2.2.2.2.2.1
  have hlog := henv.log_lt_w
  have hlog_nm := log_n_max_lt_w hth hnU hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hBM, hFB, hBP, hBA, hPF, hPO, hBtM, hBtK, hBtV, _⟩ :=
    largeOffsetChain c U V w n_max
  have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := log_ge_mul_ell hth
  have h2 := one_le_logLogFactor n_max
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have htot_le := totalBTreeNodesWhp_le_n_max hth
  have hns_lt := (large_bounds_lt_n_max hth).2.1
  have hconv := (swarConvBits_lt_log hth).trans hlog
  obtain ⟨⟨_, hmeta_cap, hkey_cap, hns_val⟩, ht8⟩ := btree_slice_param_bounds hth
  have htot_eq : totalBTreeNodesWhp n_max = 3 * numBucketsWhp n_max * nSliceWhp n_max := by
    unfold totalBTreeNodesWhp
    ring
  have hns_pos : 0 < nSliceWhp n_max :=
    lt_of_lt_of_le (by decide) (sixty_four_le_nSliceWhp n_max)
  have hnr : sIdx * nSliceWhp n_max + nSliceWhp n_max ≤ totalBTreeNodesWhp n_max := by
    rw [htot_eq, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hsIdx
  have hnm : nodeMetaBitsWhp n_max ≤ w := by
    unfold nodeMetaBitsWhp
    omega
  have hdiv3 : sIdx / 3 < numBucketsWhp n_max := Nat.div_lt_of_lt_mul (by omega)
  have hmod3 : sIdx % 3 < 3 := Nat.mod_lt _ (by decide)
  simp only [whpBTreeSliceRef, whpBTreePoolBounds, wp_large_offBktMeta hth, wp_large_offBtMeta hth,
    wp_large_offBtKeys hth, wp_large_offBtVals hth, wp_large_globalPtrBits hth, wp_large_w hth,
    wp_large_nodeMetaBits hth, wp_large_keysWordBits hth, wp_large_valsWordBits hth,
    wp_large_fpBits hth, wp_large_wVal hth, wp_large_tMin hth, wp_large_nSlice hth]
  refine ⟨rfl, globalPtrBits_le_w hnU hU, ht8.trans' (by decide), hnm,
    rfl, rfl, hconv.le, henv.valsWordBits_lt_w, hmeta_cap, hkey_cap, hns_val,
    lt_two_pow_globalPtrBits_of_le_n_max hns_lt.le, ?_,
    henv.fits_of_le_n_max h16M, hnr, henv.fits_of_le_n_max htot_le, ?_, ?_, ?_,
    henv.fits_largeSpace.of_le ?_⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp [BTreeSliceRef.endAddr]
    omega

theorem realizesBounded_whpBTreeSliceRef :
    RealizesBounded .exact whpBTreeSliceRefProg
      (encode (α := (WhpCoreParams × ℕ) × ℕ)) (encode (α := BTreeSliceRef))
      (fun w ((cp, base), sIdx) _ => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨cp, base⟩, sIdx⟩
    obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hsIdx⟩ := h
    rcases henv.2.2.1 with rfl
    have hth := henv.2.2.2.1
    rw [wp_large_M hth] at hsIdx
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have htot_le := totalBTreeNodesWhp_le_n_max hth
    have hns_pos : 0 < nSliceWhp n_max :=
      lt_of_lt_of_le (by decide) (sixty_four_le_nSliceWhp n_max)
    have hdiv3 : sIdx / 3 < numBucketsWhp n_max := Nat.div_lt_of_lt_mul (by omega)
    have hmod3 : sIdx % 3 < 3 := Nat.mod_lt _ (by decide)
    have htot_eq : totalBTreeNodesWhp n_max = 3 * numBucketsWhp n_max * nSliceWhp n_max := by
      unfold totalBTreeNodesWhp
      ring
    have hnb_le : sIdx * nSliceWhp n_max ≤ totalBTreeNodesWhp n_max := by
      rw [htot_eq]
      exact Nat.mul_le_mul_right _ hsIdx.le
    try simp only [wp_large_nSlice hth]
    first
    | exact Nat.succ_ne_zero _
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by
        have := (large_bounds_lt_n_max hth).2.1
        have := (large_bounds_lt_n_max hth).1
        have := henv.numBuckets_le_n_max
        omega)

theorem whpBTreeSliceRef_memRep_iff {base c U V w n_max sIdx : ℕ} {sl : BTreeSlice}
    {m : ℕ → ℕ} (hth : whpThreshold c ≤ n_max) :
    BTreeSliceMemRep base c U V w n_max sIdx sl m ↔
      (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).MemRep
        (nSliceWhp n_max) sl m := by
  simp only [BTreeSliceMemRep, BTreeSliceRef.MemRep, BTreeSliceRef.rdHdr, BTreeSliceRef.rdNode,
    BTreeSliceRef.rdMeta, BTreeSliceRef.rdKeys, BTreeSliceRef.rdVals, whpBTreeSliceRef,
    wp_large_offBktMeta hth, wp_large_offBtMeta hth, wp_large_offBtKeys hth,
    wp_large_offBtVals hth, wp_large_globalPtrBits hth, wp_large_w hth,
    wp_large_nodeMetaBits hth, wp_large_keysWordBits hth, wp_large_valsWordBits hth,
    wp_large_nSlice hth]
  rw [show 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) + 1 =
    16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) from by omega]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun u hu => ?_⟩
    obtain ⟨hm, hk, hv⟩ := h4 u hu
    rw [hm, hk, hv]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun u hu => ?_⟩
    have := BTreeNode.mk.inj (h4 u hu)
    exact ⟨this.1, this.2.1, this.2.2⟩

theorem toBTreeSliceValid {c n_max insCount : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    (hth : whpThreshold c ≤ n_max) (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hv : ValidWhpSlice n_max insCount sl mf) :
    sl.alloc + hMaxBTree + 4 < nSliceWhp n_max ∧
    BTreeSliceValid (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl mf := by
  obtain ⟨halloc_lt, ⟨h0, hmf⟩ | ⟨ha_pos, T, hrt, hht, _, _, hT⟩⟩ :=
    hv.alloc_and_height_lt hth hins
  · exact ⟨halloc_lt, Or.inl ⟨h0, hmf⟩⟩
  · exact ⟨halloc_lt, Or.inr ⟨ha_pos, T, hrt, hht, hT⟩⟩

theorem whp_endAddr_le {c U V w n_max base sIdx : ℕ} (hth : whpThreshold c ≤ n_max) :
    (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).endAddr
        (whpBTreePoolBounds n_max) ≤
      base + largeSpaceWhp c U V w n_max := by
  have := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.2.2.2.1
  dsimp [BTreeSliceRef.endAddr, whpBTreeSliceRef, whpBTreePoolBounds]
  rw [wp_large_offBtVals hth, wp_large_valsWordBits hth, wp_large_w hth]
  omega

theorem whpBTreeSlice_gen_setup {c U V w n_max base sIdx insCount q : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {m : ℕ → ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl m)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
    r.Valid (whpBTreePoolBounds n_max) w ∧
    r.MemRep (whpBTreePoolBounds n_max).nSlice sl m ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mapFn ∧
    q < 2 ^ r.fpBits ∧
    r.endAddr (whpBTreePoolBounds n_max) ≤ base + largeSpaceWhp c U V w n_max := by
  have hth := henv.2.2.2.1
  let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
  have hr_val := valid_whpBTreeSliceRef henv hsIdx
  have hr_rep := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) (sl := sl) (m := m) hth).mp hrep
  have hr_sl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mapFn := by
    simpa only [r, whpBTreeSliceRef, wp_large_fpBits hth, wp_large_wVal hth,
      wp_large_tMin hth] using (toBTreeSliceValid hth hins hv).2
  have hq' : q < 2 ^ r.fpBits := by
    simpa only [r, whpBTreeSliceRef, wp_large_fpBits hth] using hq
  exact ⟨hr_val, hr_rep, hr_sl, hq', whp_endAddr_le hth⟩

theorem whp_nodeOwned_outside {c U V w n_max base sIdx a : ℕ} (hth : whpThreshold c ≤ n_max)
    (ha : a < base + offBtMeta c U V w n_max ∨ base + offTrieChild0 c U V w n_max ≤ a) :
    a ∉ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).nodeOwnedSet
      (whpBTreePoolBounds n_max) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBtM, hBtK, hBtV, _⟩ :=
    largeOffsetChain c U V w n_max
  dsimp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, whpBTreeSliceRef,
    whpBTreePoolBounds]
  rw [wp_large_offBtMeta hth, wp_large_offBtKeys hth, wp_large_offBtVals hth,
    wp_large_nodeMetaBits hth, wp_large_keysWordBits hth, wp_large_valsWordBits hth, wp_large_w hth]
  simp only [Set.mem_union, Set.mem_Ico]
  intro hmem
  rcases hmem with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega

theorem whp_ownedSet_outside {c U V w n_max base sIdx a : ℕ}
    (hth : whpThreshold c ≤ n_max)
    (ha : a < base + offBktMeta c U V w n_max ∨
      (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
      base + offTrieChild0 c U V w n_max ≤ a) :
    a ∉ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).ownedSet
      (whpBTreePoolBounds n_max) := by
  have hoff := largeOffsetChain c U V w n_max
  simp only [BTreeSliceRef.ownedSet, BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.nodeOwnedSet,
    BTreeSliceRef.seg, whpBTreeSliceRef, whpBTreePoolBounds, wp_large_offBktMeta hth,
    wp_large_offBtMeta hth, wp_large_offBtKeys hth, wp_large_offBtVals hth,
    wp_large_globalPtrBits hth, wp_large_nodeMetaBits hth, wp_large_keysWordBits hth,
    wp_large_valsWordBits hth, wp_large_w hth, Set.mem_union, Set.mem_Ico]
  omega

theorem whp_other_slice_memRep {c U V w n_max base sIdx sIdx' bd : ℕ}
    {sl₂ : BTreeSlice} {m₁ m₂ : ℕ → ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hsIdx' : sIdx' < 3 * numBucketsWhp n_max)
    (hne : sIdx' ≠ sIdx) (hbd : bd ≤ nSliceWhp n_max)
    (hhef : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).HdrEntryFrame
      (whpBTreePoolBounds n_max) true m₁ m₂)
    (hnef : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).NodeEntryFrame
      (whpBTreePoolBounds n_max) bd m₁ m₂)
    (hrep₂ : BTreeSliceMemRep base c U V w n_max sIdx' sl₂ m₁) :
    BTreeSliceMemRep base c U V w n_max sIdx' sl₂ m₂ := by
  have hth := henv.2.2.2.1
  let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
  let r' := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx'
  let B := whpBTreePoolBounds n_max
  have hr₂ := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx') (sl := sl₂) (m := m₁) hth).mp hrep₂
  have hns_pos : 0 < nSliceWhp n_max :=
    lt_of_lt_of_le (by decide) (sixty_four_le_nSliceWhp n_max)
  have hdisj_nb : r'.nodeBase + B.nSlice ≤ r.nodeBase ∨ r.nodeBase + bd ≤ r'.nodeBase := by
    dsimp only [r, r', B, whpBTreeSliceRef, whpBTreePoolBounds]
    rw [wp_large_nSlice hth]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have h1 : sIdx' * nSliceWhp n_max + nSliceWhp n_max = (sIdx' + 1) * nSliceWhp n_max := by
        ring
      rw [h1]
      exact Nat.mul_le_mul_right _ hlt
    · right
      have h2 : sIdx * nSliceWhp n_max + bd ≤ (sIdx + 1) * nSliceWhp n_max := by
        rw [Nat.add_one_mul]
        omega
      exact h2.trans (Nat.mul_le_mul_right _ hgt)
  have hoth := other_slice_memRep (r := r) (r' := r') (B := B) (tR := true) (bd := bd)
    rfl rfl (by
      dsimp [r', B, whpBTreeSliceRef, whpBTreePoolBounds]
      omega)
    (by
      dsimp [r, r', whpBTreeSliceRef]
      omega)
    (fun _ => by
      dsimp [r, r', whpBTreeSliceRef]
      omega)
    (by
      have htot_eq : totalBTreeNodesWhp n_max = 3 * numBucketsWhp n_max * nSliceWhp n_max := by
        unfold totalBTreeNodesWhp
        ring
      dsimp [r', B, whpBTreeSliceRef, whpBTreePoolBounds]
      rw [wp_large_nSlice hth, htot_eq, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hsIdx')
    hdisj_nb hhef hnef hr₂
  exact (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx') hth).mpr hoth

theorem whp_nodeOut_hdrFrame {c U V w n_max base sIdx : ℕ} {m₁ m₂ : ℕ → ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hout : ∀ a, a ∉ (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).nodeOwnedSet
      (whpBTreePoolBounds n_max) → m₂ a = m₁ a) :
    (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx).HdrEntryFrame
      (whpBTreePoolBounds n_max) true m₁ m₂ := by
  have hr_val := valid_whpBTreeSliceRef henv hsIdx
  have hdisj0 := hr_val.hdisj0
  have hdisj1 := hr_val.hdisj1
  have hdisj2 := hr_val.hdisj2
  intro i hi _ _
  refine readPacked_congr hr_val.w_pos (hidx := hi) fun a ha => hout a ?_
  simp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, Set.mem_union, Set.mem_Ico] at ha ⊢
  omega

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end

