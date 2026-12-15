/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Space
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Unified Bitstream Layout, Split-Leaf Helpers, and `TreeMemRep` Invariant

Assembles the runtime `TreeLayout` (`TreeDepthLayout`, `TreeWorkLayout`, `RootForestEnv`,
`MinimapEnv`, `MinimapReplaceLayout`, `LeafSpillParams`, `DfsEnv`), base relocation
(`relocateTreeLayout`), split-leaf header `Memory.Prog` helpers (`leafSubBitOffGenProg`,
`stageLeafHdrGenProg`, `commitLeafHdrGenProg`), and the full-tree Word-RAM representation
invariant (`SplitLeafRep`, `TreeMemRep`) for the multi-level subconstant-redundancy dictionary
toward `#5349` ([LiLiangYuZhou2024, Section 5]).

1. **Per-level offset schedule**: defines `seedBaseOffOf`, `waitBaseOffOf`, `metaBaseOffOf`, and
   `canonicalLayoutOffsets` matching `LevelDescTableRep` and `Layout.Schedule`.
2. **Relocatable `TreeLayout`**: bundles the `92`-word `WordEncoding` record (`TreeDepthLayout`
   with `16` fields, `TreeWorkLayout` with `20` fields, and `TreeLayout` with `7` sub-records)
   and proves `relocateTreeLayout_canonical`.
3. **`O(1)` split-leaf header helpers**: computes `leafSubBitOff` (`sub3BaseOff` when
   `3 ≤ depth`, `leafSub2BaseOff` otherwise) and verifies `Realizes .exact` for
   `leafSubBitOffGenProg`, `stageLeafHdrGenProg`, and `commitLeafHdrGenProg`.
4. **Full-tree representation invariant**: couples `ClmulTabRep`, `extractScheme`,
   `MinimapTablesRep`, `MinimapTransRep`, `ChooseTabRep`, `LevelDescTableRep`, `DfsLookupTabRep`,
   `Sub3SubtreeMatches`, `RootStorageRep`, `InnerTableRep`, `WaitingListRep`, `SplitLeafRep`,
   sentinel count (`bitOffset = 0`), and pad-cardinality flag (`bitOffset = sentCountBits`) into
   `TreeMemRep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.seedBaseOffOf`,
  `waitBaseOffOf`, `metaBaseOffOf`, `canonicalLayoutOffsets`: per-level hash-seed, waiting-list,
  and inner-metadata offsets.
* `TreeDepthLayout`, `TreeWorkLayout`, `TreeLayout`, `canonicalTreeLayout`, `relocateTreeLayout`:
  unified `92`-word runtime layout record and `base`-relocation map.
* `leafSubBitOff`, `leafSpillHdrBitOff`, `leafSlotsBitOff`, `leafSubBitOffGenProg`,
  `LeafSubBitOffPre`, `stageLeafHdrGenProg`, `commitLeafHdrGenProg`, `StageLeafHdrPre`,
  `CommitLeafHdrPre`: split leaf-header bit offsets and parameter-free staging/commit programs.
* `nodeWaitEnv`, `nodeInnerTableEnv`, `SplitLeafRep`, `TreeMemRep`: child node environments and
  full-tree Word-RAM memory representation invariant.

## Main results

* `relocateTreeLayout_canonical`: relocating `canonicalTreeLayout h w 0` by `base` yields
  `canonicalTreeLayout h w base`.
* `leafSubBitOffGenProg_eq`, `stageLeafHdrGenProg_eq`, `commitLeafHdrGenProg_eq`: unfolding
  equations for the split-leaf header programs.
* `realizes_leafSubBitOffGen`, `clientState_leafSubBitOffGenProg`,
  `clientResult_leafSubBitOffGenProg`, `realizes_stageLeafHdrGen`,
  `realizes_commitLeafHdrGen`: exact Word-RAM realization certificates for split-leaf header
  addressing, staging, and commit.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Finset
open scoped BigOperators

/-! ## Section 1: Per-Level Offset Schedule and `LayoutOffsets` -/

/-- Starting bit offset of level `ℓ`'s primary hash-seed slice. -/
@[expose] def seedBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  seedRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j

/-- Starting bit offset of level `ℓ`'s waiting-list slice. -/
@[expose] def waitBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  waitRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelWaitSliceBits P j

/-- Starting bit offset of level `ℓ`'s inner-node metadata slice. -/
@[expose] def metaBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  metaRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelInnerMetaSliceBits P j

/-- Bundle of per-level layout offset functions matching `Layout.Schedule` and `Layout.Space`. -/
@[expose] def canonicalLayoutOffsets (P : TreeSchedule) : LayoutOffsets where
  seedBaseOff := seedBaseOffOf P
  waitBaseOff := waitBaseOffOf P
  metaBaseOff := metaBaseOffOf P
  cumPayloadQuotBits := cumPayloadQuotBitsOf P
  cumPayloadSlots := cumPayloadSlotsOf P
  leafSubBits := leafSubBitsOf P

/-! ## Section 2: `TreeLayout` and `relocateTreeLayout` -/

/-- Depth-level and Part-A/Part-B boundary offsets bundled into `16` machine words. -/
structure TreeDepthLayout where
  /-- Key universe `P.univ`. -/
  univ : ℕ
  /-- Root branching bits `P.branchBits 0`. -/
  branchBits0 : ℕ
  /-- Tree capacity `P.cap`. -/
  cap : ℕ
  /-- Sentinel count bit width `sentCountBitsOf P` (`bitOffset = 0`). -/
  sentCountBits : ℕ
  /-- Starting bit offset of the sampled Fisher-Yates leaf permutation schemes. -/
  schemeBitOff : ℕ
  /-- Element bit width `schemeElemBitsOf P` of the leaf permutation schemes. -/
  schemeElemBits : ℕ
  /-- Bit offset of the minimap active-element scratch table `actTab`. -/
  mmActOff : ℕ
  /-- Bit offset of the minimap slot-decoding scratch buffer `bufTab`. -/
  mmBufOff : ℕ
  /-- Base bit offset of the alternate (global-rehash) hash-seed region. -/
  altSeedRegionOff : ℕ
  /-- Base bit offset of the depth-`< 3` leaf subset-index slice. -/
  leafSub2BaseOff : ℕ
  /-- Base bit offset of the per-leaf spillover header array. -/
  leafSpillHdrBaseOff : ℕ
  /-- Per-leaf spillover-vector header bit width `leafSpillHdrBitsOf P`. -/
  leafSpillHdrBits : ℕ
  /-- Starting bit offset of the inner-node `(quot, val)` payload region. -/
  payloadBaseOff : ℕ
  /-- Starting bit offset of the leaf spillover slot arrays. -/
  leafSlotsBaseOff : ℕ
  /-- Cumulative branching bits up to `P.depth`. -/
  cumBranchBitsDepth : ℕ
  /-- Relative offset of leaves inside `sub3BaseOff` when `3 ≤ P.depth` (`0` otherwise). -/
  sub3RelOffDepth : ℕ
  deriving DecidableEq

/-- Faithful `16`-word encoding of `TreeDepthLayout`. -/
word_enc_structure encTreeDepthLayout : TreeDepthLayout where
  univ : wordWords, branchBits0 : wordWords, cap : wordWords, sentCountBits : wordWords,
  schemeBitOff : wordWords, schemeElemBits : wordWords, mmActOff : wordWords,
  mmBufOff : wordWords, altSeedRegionOff : wordWords, leafSub2BaseOff : wordWords,
  leafSpillHdrBaseOff : wordWords, leafSpillHdrBits : wordWords, payloadBaseOff : wordWords,
  leafSlotsBaseOff : wordWords, cumBranchBitsDepth : wordWords, sub3RelOffDepth : wordWords

instance : WordEncoding TreeDepthLayout := ⟨16, encTreeDepthLayout⟩

/-- Workspace and relocation word-offset scalars bundled into `20` machine words. -/
structure TreeWorkLayout where
  /-- Leaf ID-compressor seed bit width. -/
  idSeedBitsDepth : ℕ
  /-- Leaf quotient bit width `⌈log₂(P.quotUniv P.depth)⌉`. -/
  quotDepthBits : ℕ
  /-- Scratch word count `scratchWords P w`. -/
  scratchWords : ℕ
  /-- Four-Russians `clmul` table word count `clmulWords P w`. -/
  clmulWords : ℕ
  /-- Maximum items in a level-1 subtree during rehashing. -/
  workMaxItems : ℕ
  /-- Maximum radix pass bit width for sorting level-1 subtree IDs. -/
  maxRadBits : ℕ
  /-- Bit offset of the temporary minimap spillover-header scratch slot. -/
  workTmpHdrOff : ℕ
  /-- Bit offset of the `depth + 1` path descriptor stack in workspace. -/
  workPathOff : ℕ
  /-- Bit offset of the primary radix-sort array for subtree rehashing. -/
  workRadixArrOff : ℕ
  /-- Bit offset of the auxiliary radix-sort scratch array. -/
  workRadixTmpOff : ℕ
  /-- Bit offset of the radix-sort histogram count array. -/
  workRadixCntOff : ℕ
  /-- Bit offset of the packed subtree-items scratch buffer. -/
  workSubtreeItemsOff : ℕ
  /-- Bit offset of the workspace bucket-count array. -/
  workBucketCntOff : ℕ
  /-- Bit offset of the root-bucket prefix-sum array during global rehash. -/
  workRootPrefOff : ℕ
  /-- Bit offset of the temporary bridge-router seed buffer during global rehash. -/
  workBridgeSeedOff : ℕ
  /-- Bit offset of the per-root-bucket overflow count array during global rehash. -/
  workRootOverflowCntOff : ℕ
  /-- Bit offset of the root overflow-slot scratch buffer during global rehash. -/
  workRootOverflowSlotsOff : ℕ
  /-- Bit offset of the global-rehash root-key scratch array. -/
  workRKeysOff : ℕ
  /-- Bit width of the gradual global-rehash bridge round index. -/
  bridgeStepBits : ℕ
  /-- Seed bit width for the temporary root bridge router. -/
  bridgeSeedBits : ℕ
  deriving DecidableEq

/-- Faithful `20`-word encoding of `TreeWorkLayout`. -/
word_enc_structure encTreeWorkLayout : TreeWorkLayout where
  idSeedBitsDepth : wordWords, quotDepthBits : wordWords, scratchWords : wordWords,
  clmulWords : wordWords, workMaxItems : wordWords, maxRadBits : wordWords,
  workTmpHdrOff : wordWords, workPathOff : wordWords, workRadixArrOff : wordWords,
  workRadixTmpOff : wordWords, workRadixCntOff : wordWords, workSubtreeItemsOff : wordWords,
  workBucketCntOff : wordWords, workRootPrefOff : wordWords, workBridgeSeedOff : wordWords,
  workRootOverflowCntOff : wordWords, workRootOverflowSlotsOff : wordWords,
  workRKeysOff : wordWords, bridgeStepBits : wordWords, bridgeSeedBits : wordWords

instance : WordEncoding TreeWorkLayout := ⟨20, encTreeWorkLayout⟩

/-- Unified `92`-word runtime layout record for the Word-RAM subconstant-redundancy dictionary. -/
structure TreeLayout where
  /-- Level-1 root storage forest descriptor (`14` words). -/
  fe : RootForestEnv
  /-- Shared `Minimap` lookup-table parameters and offsets (`9` words). -/
  mm : MinimapEnv
  /-- Shared `Minimap` transition and relocation sub-table layout (`5` words). -/
  mmRep : MinimapReplaceLayout
  /-- Leaf spillover packing parameters (`5` words). -/
  sp : LeafSpillParams
  /-- Level-3 DFS runtime descriptor (`23` words). -/
  dfs : DfsEnv
  /-- Depth-level and boundary offsets (`16` words). -/
  dl : TreeDepthLayout
  /-- Workspace and bridge-router scalars (`20` words). -/
  wl : TreeWorkLayout
  deriving DecidableEq

/-- Faithful `92`-word encoding of `TreeLayout`. -/
word_enc_structure encTreeLayout : TreeLayout where
  fe : encRootForestEnv, mm : encMinimapEnv, mmRep : encMinimapReplaceLayout,
  sp : encLeafSpillParams, dfs : encDfsEnv, dl : encTreeDepthLayout, wl : encTreeWorkLayout

instance : WordEncoding TreeLayout := ⟨92, encTreeLayout⟩

/-- Canonical `TreeLayout` for `h : ValidRegime ...` at word width `w` and allocation base `base`.
At `base = 0`, every encoded word fits in `< 2 ^ w`, allowing `subroutineCode` to load
`canonicalTreeLayout h w 0` and relocate base addresses via `relocateTreeLayout`. -/
@[expose] noncomputable def canonicalTreeLayout {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : TreeLayout :=
  let P := canonicalSchedule h
  let sw := scratchWords P w
  let cw := clmulWords P w
  let scratchBase := base
  let clmulBase := base + sw
  let streamBase := clmulBase + cw
  let fbo := forestBitOffOf P
  let fe := canonicalRootForestEnv h w streamBase fbo
  let mm := canonicalMinimapEnv P w streamBase
  let mmRep := canonicalMinimapReplaceLayout P
  let sp : LeafSpillParams :=
    { w := w
      valBound := P.valBound
      muLo := barrettMuLo w P.valBound
      muHi := barrettMuHi w P.valBound
      memBits := Spillover.memBits (leafX P) (leafN P) }
  let dfs := mkCanonicalDfsEnv P w streamBase clmulBase scratchBase P.cap
    (descBaseOffOf P) (descFieldBits P) (sub3BaseOffOf P) (dfsScratchOffOf P) (dfsTabOffOf P)
    (leafSubBitsOf P) mm.subTabOff mm.subEntryBits
  let dl : TreeDepthLayout :=
    { univ := P.univ
      branchBits0 := P.branchBits 0
      cap := P.cap
      sentCountBits := sentCountBitsOf P
      schemeBitOff := schemeBitOffOf P
      schemeElemBits := schemeElemBitsOf P
      mmActOff := mmActOffOf P
      mmBufOff := mmBufOffOf P
      altSeedRegionOff := altSeedRegionOffOf P
      leafSub2BaseOff := leafSub2BaseOffOf P
      leafSpillHdrBaseOff := leafSpillHdrBaseOffOf P
      leafSpillHdrBits := leafSpillHdrBitsOf P
      payloadBaseOff := payloadBaseOffOf h
      leafSlotsBaseOff := leafSlotsBaseOffOf h
      cumBranchBitsDepth := P.cumBranchBits P.depth
      sub3RelOffDepth := if 3 ≤ P.depth then sub3RelOff P (leafSubBitsOf P) P.depth else 0 }
  let wl : TreeWorkLayout :=
    { idSeedBitsDepth :=
        FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth)
      quotDepthBits := Nat.clog 2 (P.quotUniv P.depth)
      scratchWords := sw
      clmulWords := cw
      workMaxItems := workMaxSubtreeItems P
      maxRadBits := maxRadBitsOf P
      workTmpHdrOff := workTmpHdrOffOf P
      workPathOff := workPathOffOf P
      workRadixArrOff := workRadixArrOffOf P
      workRadixTmpOff := workRadixTmpOffOf P
      workRadixCntOff := workRadixCntOffOf P
      workSubtreeItemsOff := workSubtreeItemsOffOf P
      workBucketCntOff := workBucketCntOffOf P
      workRootPrefOff := workRootPrefOffOf P
      workBridgeSeedOff := workBridgeSeedOffOf P
      workRootOverflowCntOff := workRootOverflowCntOffOf P
      workRootOverflowSlotsOff := workRootOverflowSlotsOffOf P
      workRKeysOff := workRKeysOffOf P
      bridgeStepBits := bridgeStepBits P
      bridgeSeedBits := bridgeSeedBitsOf P }
  { fe := fe, mm := mm, mmRep := mmRep, sp := sp, dfs := dfs, dl := dl, wl := wl }

/-- Relocate a `base = 0` `TreeLayout` template to runtime allocation address `base`. -/
@[expose] def relocateTreeLayout (base : ℕ) (tl : TreeLayout) : TreeLayout :=
  let clmulBase := base + tl.wl.scratchWords
  let streamBase := clmulBase + tl.wl.clmulWords
  let fe0 := tl.fe
  let mm0 := tl.mm
  let dfs0 := tl.dfs
  let sc0 := dfs0.sc
  { fe :=
      { w := fe0.w
        streamBase := streamBase
        forestBitOff := fe0.forestBitOff
        numRoots := fe0.numRoots
        tableCap1 := fe0.tableCap1
        poolCap := fe0.poolCap
        slabSize := fe0.slabSize
        ptrBits := fe0.ptrBits
        quot1Bits := fe0.quot1Bits
        valBits := fe0.valBits
        fpBits := fe0.fpBits
        valLaneBits := fe0.valLaneBits
        tMin := fe0.tMin
        nSlice := fe0.nSlice }
    mm :=
      { w := mm0.w
        streamBase := streamBase
        uLeaf := mm0.uLeaf
        nLeaf := mm0.nLeaf
        spillRadix := mm0.spillRadix
        hdrBits := mm0.hdrBits
        subEntryBits := mm0.subEntryBits
        mmTabBitOff := mm0.mmTabBitOff
        subTabOff := mm0.subTabOff }
    mmRep := tl.mmRep
    sp := tl.sp
    dfs :=
      { sc :=
          { w := sc0.w
            streamBase := streamBase
            clmulBase := clmulBase
            scratchBase := base
            bTri := sc0.bTri
            dtChars := sc0.dtChars
            dtRep := sc0.dtRep }
        depth := dfs0.depth
        descBaseOff := dfs0.descBaseOff
        descFieldBits := dfs0.descFieldBits
        cumBranchBits3 := dfs0.cumBranchBits3
        idBits3 := dfs0.idBits3
        sub3BaseOff := dfs0.sub3BaseOff
        sub3TotalBits := dfs0.sub3TotalBits
        dfsScratchOff := dfs0.dfsScratchOff
        dfsTabOff := dfs0.dfsTabOff
        tagBits := dfs0.tagBits
        dfsEntryBits := dfs0.dfsEntryBits
        leafSubBits := dfs0.leafSubBits
        leafChooseUn := dfs0.leafChooseUn
        leafU := dfs0.leafU
        leafSubTabOff := dfs0.leafSubTabOff
        leafSubEntryBits := dfs0.leafSubEntryBits }
    dl := tl.dl
    wl := tl.wl }

/-- Relocating `canonicalTreeLayout h w 0` to `base` equals `canonicalTreeLayout h w base`. -/
@[simp]
theorem relocateTreeLayout_canonical {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    relocateTreeLayout base (canonicalTreeLayout h w 0) = canonicalTreeLayout h w base := by
  dsimp only [relocateTreeLayout, canonicalTreeLayout, canonicalRootForestEnv,
    canonicalMinimapEnv, canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, mkCanonicalScalars]

/-! ## Section 3: Split-Leaf Bit Offsets and `O(1)` Header Staging/Commit Programs -/

/-- Authoritative bit offset of leaf `u`'s `leafSubBits`-bit `subsetEquiv` index: inside
`sub3BaseOff` when `3 ≤ depth`, or inside `leafSub2BaseOff` when `depth < 3`. -/
@[expose] def leafSubBitOff (tl : TreeLayout) (u : ℕ) : ℕ :=
  if tl.dfs.depth < 3 then
    tl.dl.leafSub2BaseOff + u * tl.mmRep.subBits
  else
    let cb3d := tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3
    let u3 := u >>> cb3d
    let vRel := u &&& (2 ^ cb3d - 1)
    let nodeBits := tl.wl.idSeedBitsDepth + tl.mmRep.subBits
    tl.dfs.sub3BaseOff + u3 * tl.dfs.sub3TotalBits + tl.dl.sub3RelOffDepth +
      vRel * nodeBits + tl.wl.idSeedBitsDepth

/-- Bit offset of leaf `u`'s `leafSpillHdrBits`-bit spillover-vector header. -/
@[expose] def leafSpillHdrBitOff (tl : TreeLayout) (u : ℕ) : ℕ :=
  tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits

/-- Bit offset of leaf `u`'s `nLeaf * mSp`-bit spillover slot array. -/
@[expose] def leafSlotsBitOff (tl : TreeLayout) (u : ℕ) : ℕ :=
  tl.dl.leafSlotsBaseOff + u * (tl.mm.nLeaf * tl.sp.memBits)

/-- Parameter-free `Memory.Prog` computation of `leafSubBitOff tl u` (`0` memory calls). -/
def leafSubBitOffGenProg : TreeLayout × ℕ → Memory.Prog ℕ
  | (tl, u) =>
    if tl.dfs.depth < 3 then
      pure (tl.dl.leafSub2BaseOff + u * tl.mmRep.subBits)
    else
      let cb3d := tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3
      let u3 := u >>> cb3d
      let vRel := u &&& ((1 <<< cb3d) - 1)
      let nodeBits := tl.wl.idSeedBitsDepth + tl.mmRep.subBits
      pure (tl.dfs.sub3BaseOff + u3 * tl.dfs.sub3TotalBits + tl.dl.sub3RelOffDepth +
        vRel * nodeBits + tl.wl.idSeedBitsDepth)

/-- Unfolding equation for `leafSubBitOffGenProg`. -/
theorem leafSubBitOffGenProg_eq (tl : TreeLayout) (u : ℕ) :
    leafSubBitOffGenProg (tl, u) =
      (if tl.dfs.depth < 3 then
        pure (tl.dl.leafSub2BaseOff + u * tl.mmRep.subBits)
      else
        let cb3d := tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3
        let u3 := u >>> cb3d
        let vRel := u &&& ((1 <<< cb3d) - 1)
        let nodeBits := tl.wl.idSeedBitsDepth + tl.mmRep.subBits
        pure (tl.dfs.sub3BaseOff + u3 * tl.dfs.sub3TotalBits + tl.dl.sub3RelOffDepth +
          vRel * nodeBits + tl.wl.idSeedBitsDepth)) := by
  rfl

/-- Safety domain for `leafSubBitOffGenProg`. -/
@[expose] def LeafSubBitOffPre (w : ℕ) : TreeLayout × ℕ → Memory.State → Prop
  | (tl, u), _ =>
    2 ≤ w ∧
    (tl.dfs.depth < 3 → Fits w (tl.dl.leafSub2BaseOff + u * tl.mmRep.subBits)) ∧
    (¬ tl.dfs.depth < 3 →
      tl.dfs.cumBranchBits3 ≤ tl.dl.cumBranchBitsDepth ∧
      tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3 < w ∧
      Fits w (tl.wl.idSeedBitsDepth + tl.mmRep.subBits) ∧
      Fits w (tl.dfs.sub3BaseOff +
        (u >>> (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3)) * tl.dfs.sub3TotalBits +
        tl.dl.sub3RelOffDepth +
        (u &&& (2 ^ (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) - 1)) *
          (tl.wl.idSeedBitsDepth + tl.mmRep.subBits) +
        tl.wl.idSeedBitsDepth))

/-- Uniform parameter-free `Realizes .exact` certificate for `leafSubBitOffGenProg`. -/
theorem realizes_leafSubBitOffGen :
    Realizes .exact leafSubBitOffGenProg
      (WordEncoding.encode (α := TreeLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      LeafSubBitOffPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨tl, u⟩
    obtain ⟨hw2, hlt3, hge3⟩ := h
    dsimp only [Fits] at *
    have h3_lt_2w : 3 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw2)
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    by_cases hcond : tl.dfs.depth < 3
    · have := hlt3 hcond
      omega
    · obtain ⟨_, hcb_w, hnode_fit, hfit_out⟩ := hge3 hcond
      have hsh : 1 <<< (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) =
          2 ^ (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) := by
        rw [Nat.shiftLeft_eq, one_mul]
      have hpow_pos : 1 ≤ 2 ^ (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) :=
        Nat.one_le_two_pow
      have hpow_lt : 2 ^ (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) < 2 ^ w :=
        Nat.pow_lt_pow_right Nat.one_lt_two hcb_w
      have hv_le : u &&& (2 ^ (tl.dl.cumBranchBitsDepth - tl.dfs.cumBranchBits3) - 1) ≤ u :=
        Nat.and_le_left
      try rw [hsh]
      omega)

/-- `leafSubBitOffGenProg` leaves the memory state unchanged. -/
theorem clientState_leafSubBitOffGenProg (d : TreeLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (leafSubBitOffGenProg d) = s := by
  rcases d with ⟨tl, u⟩
  dsimp only [leafSubBitOffGenProg]
  split_ifs
  · rfl
  · rfl

/-- `leafSubBitOffGenProg` returns `leafSubBitOff tl u`. -/
@[simp]
theorem clientResult_leafSubBitOffGenProg (tl : TreeLayout) (u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (leafSubBitOffGenProg (tl, u)) = leafSubBitOff tl u := by
  dsimp only [leafSubBitOffGenProg, leafSubBitOff]
  split_ifs
  · rfl
  · rw [StateTransitionSpec.clientResult_pure, Nat.shiftLeft_eq, one_mul]

/-- Stage leaf `u`'s split `(subIdx, spillIdx)` header into `tl.wl.workTmpHdrOff` (`3` bitstream
reads and `1` bitstream write; `memoryCost = 10`). -/
def stageLeafHdrGenProg : TreeLayout × ℕ → Memory.Prog Unit
  | (tl, u) => do
    let subOff ← leafSubBitOffGenProg (tl, u)
    let subIdx ← readBitsAtGenProg ⟨tl.mm.streamBase, subOff, tl.mmRep.subBits, tl.mm.w⟩
    let spOff := tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits
    let spillIdx ← readBitsAtGenProg ⟨tl.mm.streamBase, spOff, tl.dl.leafSpillHdrBits, tl.mm.w⟩
    let kPowN ← readBitsAtGenProg
      ⟨tl.mm.streamBase, tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits,
        tl.mm.hdrBits, tl.mm.w⟩
    let hdr := spillIdx + kPowN * subIdx
    writeBitsAtGenProg (⟨tl.mm.streamBase, tl.wl.workTmpHdrOff, tl.mm.hdrBits, tl.mm.w⟩, hdr)

/-- Unfolding equation for `stageLeafHdrGenProg`. -/
theorem stageLeafHdrGenProg_eq (tl : TreeLayout) (u : ℕ) :
    stageLeafHdrGenProg (tl, u) = (do
      let subOff ← leafSubBitOffGenProg (tl, u)
      let subIdx ← readBitsAtGenProg ⟨tl.mm.streamBase, subOff, tl.mmRep.subBits, tl.mm.w⟩
      let spOff := tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits
      let spillIdx ← readBitsAtGenProg ⟨tl.mm.streamBase, spOff, tl.dl.leafSpillHdrBits, tl.mm.w⟩
      let kPowN ← readBitsAtGenProg
        ⟨tl.mm.streamBase, tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits,
          tl.mm.hdrBits, tl.mm.w⟩
      let hdr := spillIdx + kPowN * subIdx
      writeBitsAtGenProg
        (⟨tl.mm.streamBase, tl.wl.workTmpHdrOff, tl.mm.hdrBits, tl.mm.w⟩, hdr)) := by
  rfl

/-- Commit `hdr` from `tl.wl.workTmpHdrOff` back into leaf `u`'s split `(subIdx, spillIdx)` header
(automatically updating `sub3BaseOff` when `3 ≤ depth`; `2` bitstream reads and `2` bitstream
writes, `memoryCost = 12`). -/
def commitLeafHdrGenProg : TreeLayout × ℕ → Memory.Prog Unit
  | (tl, u) => do
    let subOff ← leafSubBitOffGenProg (tl, u)
    let hdr ← readBitsAtGenProg
      ⟨tl.mm.streamBase, tl.wl.workTmpHdrOff, tl.mm.hdrBits, tl.mm.w⟩
    let kPowN ← readBitsAtGenProg
      ⟨tl.mm.streamBase, tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits,
        tl.mm.hdrBits, tl.mm.w⟩
    let subIdx := hdr / kPowN
    let spillIdx := hdr % kPowN
    writeBitsAtGenProg (⟨tl.mm.streamBase, subOff, tl.mmRep.subBits, tl.mm.w⟩, subIdx)
    let spOff := tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits
    writeBitsAtGenProg (⟨tl.mm.streamBase, spOff, tl.dl.leafSpillHdrBits, tl.mm.w⟩, spillIdx)

/-- Unfolding equation for `commitLeafHdrGenProg`. -/
theorem commitLeafHdrGenProg_eq (tl : TreeLayout) (u : ℕ) :
    commitLeafHdrGenProg (tl, u) = (do
      let subOff ← leafSubBitOffGenProg (tl, u)
      let hdr ← readBitsAtGenProg
        ⟨tl.mm.streamBase, tl.wl.workTmpHdrOff, tl.mm.hdrBits, tl.mm.w⟩
      let kPowN ← readBitsAtGenProg
        ⟨tl.mm.streamBase, tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits,
          tl.mm.hdrBits, tl.mm.w⟩
      let subIdx := hdr / kPowN
      let spillIdx := hdr % kPowN
      writeBitsAtGenProg (⟨tl.mm.streamBase, subOff, tl.mmRep.subBits, tl.mm.w⟩, subIdx)
      let spOff := tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits
      writeBitsAtGenProg
        (⟨tl.mm.streamBase, spOff, tl.dl.leafSpillHdrBits, tl.mm.w⟩, spillIdx)) := by
  rfl

/-- Safety domain for `stageLeafHdrGenProg`. -/
@[expose] def StageLeafHdrPre (w : ℕ) : TreeLayout × ℕ → Memory.State → Prop
  | (tl, u), s =>
    ∃ totalBits,
      tl.mm.w = w ∧
      tl.mmRep.subBits ≤ w ∧ tl.dl.leafSpillHdrBits ≤ w ∧ tl.mm.hdrBits ≤ w ∧
      LeafSubBitOffPre w (tl, u) s ∧
      leafSubBitOff tl u + tl.mmRep.subBits < totalBits ∧
      leafSpillHdrBitOff tl u + tl.dl.leafSpillHdrBits < totalBits ∧
      tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits < totalBits ∧
      tl.wl.workTmpHdrOff + tl.mm.hdrBits < totalBits ∧
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl u) tl.dl.leafSpillHdrBits w s.mem +
        readBitsAt tl.mm.streamBase (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits)
          tl.mm.hdrBits w s.mem *
          readBitsAt tl.mm.streamBase (leafSubBitOff tl u) tl.mmRep.subBits w s.mem < 2 ^ w ∧
      Fits w totalBits ∧
      tl.mm.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Uniform parameter-free `Realizes .exact` certificate for `stageLeafHdrGenProg`. -/
theorem realizes_stageLeafHdrGen :
    Realizes .exact stageLeafHdrGenProg
      (WordEncoding.encode (α := TreeLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      StageLeafHdrPre (fun _ _ => 0) := by
  realize [realizes_leafSubBitOffGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨tl, u⟩
    obtain ⟨totalBits, hw_eq, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd,
      htab_bd, htmp_bd, hhdr_lt, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < w := lt_of_lt_of_le (by decide) hl_pre.1
    repeat rw [clientState_leafSubBitOffGenProg] at *
    repeat rw [clientResult_leafSubBitOffGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    rw [hw_eq] at *
    dsimp only [Fits, leafSpillHdrBitOff] at *
    have hpow_n : tl.mm.nLeaf * tl.mm.hdrBits + tl.mm.hdrBits =
        (tl.mm.nLeaf + 1) * tl.mm.hdrBits := by ring
    have hsub_lt_w :
        readBitsAt tl.mm.streamBase (leafSubBitOff tl u) tl.mmRep.subBits w s.mem < 2 ^ w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hsb_w)
    have hsp_lt_w : readBitsAt tl.mm.streamBase
        (tl.dl.leafSpillHdrBaseOff + u * tl.dl.leafSpillHdrBits)
        tl.dl.leafSpillHdrBits w s.mem < 2 ^ w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hsp_w)
    have hk_lt_w : readBitsAt tl.mm.streamBase
        (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits) tl.mm.hdrBits w s.mem < 2 ^ w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    try dsimp only [BitAccessPre]
    first
      | exact hl_pre
      | omega
      | exact ⟨totalBits, rfl, hw_pos, hsb_w, by omega, hfr⟩
      | exact ⟨totalBits, rfl, hw_pos, hsp_w, by omega, hfr⟩
      | exact ⟨totalBits, rfl, hw_pos, hhb_w, by omega, hfr⟩)

/-- Safety domain for `commitLeafHdrGenProg`. -/
@[expose] def CommitLeafHdrPre (w : ℕ) : TreeLayout × ℕ → Memory.State → Prop
  | (tl, u), s =>
    ∃ totalBits,
      tl.mm.w = w ∧
      tl.mmRep.subBits ≤ w ∧ tl.dl.leafSpillHdrBits ≤ w ∧ tl.mm.hdrBits ≤ w ∧
      LeafSubBitOffPre w (tl, u) s ∧
      leafSubBitOff tl u + tl.mmRep.subBits < totalBits ∧
      leafSpillHdrBitOff tl u + tl.dl.leafSpillHdrBits < totalBits ∧
      tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits < totalBits ∧
      tl.wl.workTmpHdrOff + tl.mm.hdrBits < totalBits ∧
      1 ≤ readBitsAt tl.mm.streamBase (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits)
        tl.mm.hdrBits w s.mem ∧
      Fits w totalBits ∧
      tl.mm.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Uniform parameter-free `Realizes .exact` certificate for `commitLeafHdrGenProg`. -/
theorem realizes_commitLeafHdrGen :
    Realizes .exact commitLeafHdrGenProg
      (WordEncoding.encode (α := TreeLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      CommitLeafHdrPre (fun _ _ => 0) := by
  realize [realizes_leafSubBitOffGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨tl, u⟩
    obtain ⟨totalBits, hw_eq, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd,
      htab_bd, htmp_bd, hk_pos, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < w := lt_of_lt_of_le (by decide) hl_pre.1
    repeat rw [clientState_leafSubBitOffGenProg] at *
    repeat rw [clientResult_leafSubBitOffGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    repeat rw [clientState_writeBitsAtGenProg] at *
    rw [hw_eq] at *
    dsimp only [Fits, leafSpillHdrBitOff] at *
    have hpow_n : tl.mm.nLeaf * tl.mm.hdrBits + tl.mm.hdrBits =
        (tl.mm.nLeaf + 1) * tl.mm.hdrBits := by ring
    set hdr := readBitsAt tl.mm.streamBase tl.wl.workTmpHdrOff tl.mm.hdrBits w s.mem
    set kPowN := readBitsAt tl.mm.streamBase
      (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits) tl.mm.hdrBits w s.mem
    have hhdr_lt_w : hdr < 2 ^ w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    have hk_lt_w : kPowN < 2 ^ w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    have hdiv_lt_w : hdr / kPowN < 2 ^ w := (Nat.div_le_self _ _).trans_lt hhdr_lt_w
    have hmod_lt_w : hdr % kPowN < 2 ^ w := (Nat.mod_lt _ hk_pos).trans hk_lt_w
    try dsimp only [BitAccessPre]
    first
      | exact hl_pre
      | omega
      | exact ⟨totalBits, rfl, hw_pos, hhb_w, by omega, hfr⟩
      | exact ⟨totalBits, rfl, hw_pos, hsb_w, by omega, hfr⟩
      | exact ⟨totalBits, rfl, hw_pos, hsp_w, by omega, hfr⟩)

/-! ## Section 4: Child Environments, `SplitLeafRep`, and `TreeMemRep` -/

/-- Child `WaitListEnv` for node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`). -/
@[expose] def nodeWaitEnv (P : TreeSchedule) (w streamBase ℓ u : ℕ) : WaitListEnv where
  w := w
  streamBase := streamBase
  waitBitOff := waitBaseOffOf P ℓ + u * nodeWaitSliceBits P ℓ
  cap := P.waitCap ℓ
  cntBits := Nat.clog 2 (P.waitCap ℓ + 1)
  idCurBits := P.idBits ℓ
  idPrevBits := P.idBits (ℓ - 1)

/-- Child `InnerTableEnv` for inner node `(ℓ, u)` (`2 ≤ ℓ < depth`). -/
@[expose] def nodeInnerTableEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w streamBase ℓ u : ℕ) : InnerTableEnv :=
  let P := canonicalSchedule h
  let qb := Nat.clog 2 (P.quotUniv ℓ)
  let vb := Nat.clog 2 P.valBound
  let basePay := payloadBaseOffOf h + cumPayloadQuotBitsOf P ℓ + cumPayloadSlotsOf P ℓ * vb
  { w := w
    streamBase := streamBase
    metaBitOff := metaBaseOffOf P ℓ + u * nodeInnerMetaBits P ℓ
    payloadBitOff := basePay + u * (P.tableCap ℓ * (qb + vb))
    cap := P.tableCap ℓ
    idBits := P.idBits ℓ
    quotBits := qb
    valBits := vb }

/-- Split-header representation invariant for leaf `u : Fin (P.numNodes P.depth)` tying
`(leafSubBitOff tl u, leafSpillHdrBitOff tl u, leafSlotsBitOff tl u)` to `enc`. -/
structure SplitLeafRep (tl : TreeLayout) (Q V : ℕ)
    (scheme : DynamicMatching.Scheme tl.mm.uLeaf tl.mm.nLeaf)
    (u : ℕ) (enc : Minimap.FixedEncoded tl.mm.uLeaf tl.mm.nLeaf (Q * V))
    (mem : ℕ → ℕ) : Prop where
  /-- Leaf minimap encoding `enc` is well-formed under `scheme`. -/
  wf : Minimap.WellFormed le_rfl scheme enc
  /-- Leaf subset index stored at `leafSubBitOff tl u`. -/
  sub_eq : readBitsAt tl.mm.streamBase (leafSubBitOff tl u) tl.mmRep.subBits tl.mm.w mem =
    enc.header.val / tl.mm.spillRadix ^ tl.mm.nLeaf
  /-- Leaf spillover-vector header stored at `leafSpillHdrBitOff tl u`. -/
  spill_eq : readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl u)
    tl.dl.leafSpillHdrBits tl.mm.w mem =
    enc.header.val % tl.mm.spillRadix ^ tl.mm.nLeaf
  /-- Packed leaf spillover slot `b` stored at `leafSlotsBitOff tl u + b.val * tl.sp.memBits`. -/
  slots_eq : ∀ b : Fin tl.mm.nLeaf,
    readLeafSlotVal tl.mm.streamBase (leafSlotsBitOff tl u + b.val * tl.sp.memBits)
      tl.sp.memBits tl.mm.w mem = (enc.slots b).val

/-- Full-tree Word-RAM memory representation invariant coupling `mem` at `base` to the pure
multi-level dictionary tree state `st : (canonicalSchedule h).TreeState`, leaf permutation scheme
`scheme`, and `padCard` occupancy flag (`1` iff `#(paddedDom) = cap`). -/
structure TreeMemRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState)
    (padCard : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Four-Russians carryless-multiplication table invariant at `tl.dfs.sc.clmulBase`. -/
  clmulRep :
    let tl := canonicalTreeLayout h w base
    ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits (canonicalSchedule h).cap) w mem
  /-- Sampled Fisher-Yates leaf permutation scheme at `tl.dl.schemeBitOff`. -/
  schemeExtracted :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    extractScheme tl.mm.streamBase tl.dl.schemeBitOff tl.dl.schemeElemBits w
      (2 ^ P.idBits P.depth) (P.nLow P.depth) mem = scheme
  /-- Shared leaf minimap `powK` and `subTab` tables invariant. -/
  mmTabRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    MinimapTablesRep tl.mm (leafX P) scheme mem
  /-- Shared leaf minimap transition and relocation sub-tables invariant. -/
  mmTransRep :
    let tl := canonicalTreeLayout h w base
    MinimapTransRep tl.mm tl.mmRep scheme mem
  /-- Persistent Pascal binomial table `chooseTab` invariant. -/
  chooseRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ChooseTabRep tl.mm tl.mmRep (chooseTabOffOf P) mem
  /-- Precomputed per-level `LevelDesc` table invariant. -/
  descRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
      tl.dfs.descFieldBits w P.cap mem
  /-- Precomputed level-3 DFS lookup table invariant. -/
  dfsTabRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    DfsLookupTabRep P tl.dfs P.cap mem
  /-- Top-level router seed invariant at level `0`. -/
  topSeedRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    st.seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 tl.mm.streamBase (seedBaseOffOf P 0) P.cap w mem
  /-- Per-node hash seed invariant for all levels `1 ≤ ℓ ≤ depth`. -/
  nodeSeedsRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ (ℓ : ℕ) (_ : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      st.seeds.seed ℓ hℓ u =
        extractNodeSeed P ℓ tl.mm.streamBase
          (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem
  /-- Level-3 DFS subtree metadata match invariant when `3 ≤ P.depth`. -/
  sub3Matches :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    3 ≤ P.depth → ∀ u₃ : Fin (P.numNodes 3),
      Sub3SubtreeMatches P P.cap w tl.mm.streamBase (leafSubBitsOf P) st u₃
        (readBitsAt tl.mm.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
          (sub3TotalBits P (leafSubBitsOf P)) w mem)
  /-- Level-1 root storage forest invariant. -/
  rootRep :
    let tl := canonicalTreeLayout h w base
    RootStorageRep h tl.fe (fun u₁ => (st.roots u₁).table) mem
  /-- Inner-node storage table invariant for all levels `2 ≤ ℓ < depth`. -/
  innerRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
      InnerTableRep (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val)
        (P.quotUniv ℓ) P.valBound (st.inner ℓ h2 hlt u).table mem
  /-- Node waiting-list invariant for all levels `2 ≤ ℓ ≤ depth`. -/
  waitRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      WaitingListRep (nodeWaitEnv P w tl.mm.streamBase ℓ u.val)
        (st.nodeWait ℓ h2 hℓ u) mem
  /-- Per-leaf split-header and spillover-slot invariant. -/
  leavesRep :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ u : Fin (P.numNodes P.depth),
      SplitLeafRep tl (P.quotUniv P.depth) P.valBound scheme u.val
        (st.leaves u).toFixedEncoded mem
  /-- Sentinel counter stored at bit offset `0`. -/
  sentCount_eq :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase 0 tl.dl.sentCountBits w mem = st.sentCount
  /-- Pad-cardinality flag (`≤ 1`) stored at bit offset `tl.dl.sentCountBits`. -/
  padCard_eq :
    let tl := canonicalTreeLayout h w base
    padCard ≤ 1 ∧
    readBitsAt tl.mm.streamBase tl.dl.sentCountBits 1 w mem = padCard

/-! ## Section 5: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let s : Memory.State :=
        ⟨fun _ => 0, tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w⟩
      relocateTreeLayout base (canonicalTreeLayout h w 0) = tl ∧
      (canonicalLayoutOffsets P).leafSubBits = tl.mmRep.subBits ∧
      (nodeWaitEnv P w tl.mm.streamBase 2 0).cap = P.waitCap 2 ∧
      (nodeInnerTableEnv h w tl.mm.streamBase 2 0).cap = P.tableCap 2 ∧
      LeafSubBitOffPre w (tl, 0) s ∧
      (Memory.spec 0).clientResult s (leafSubBitOffGenProg (tl, 0)) = leafSubBitOff tl 0 := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (pow_one (2 ^ (2 * L))).symm ▸
      (Nat.pow_mul 2 L 2).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm L 2))
  let h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hfit : Fits w (layoutTotalBits h) :=
    (fits_layoutTotalBits_and_space h le_rfl
      ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))).2.1
  have hls_le : leafSpillHdrBaseOffOf (canonicalSchedule h) ≤ layoutTotalBits h := by
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf, forestBitOffOf,
      workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf, workBridgeSeedOffOf,
      workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf, workRadixCntOffOf,
      workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf, workTmpHdrOffOf]
    omega
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, 0, h, relocateTreeLayout_canonical h w 0, rfl, rfl,
    rfl, ⟨by omega, fun _ => ?_, fun hge => ?_⟩, clientResult_leafSubBitOffGenProg _ 0 _⟩
  · dsimp only [leafSpillHdrBaseOffOf] at hls_le
    exact (hls_le.trans' (by omega :
      leafSub2BaseOffOf (canonicalSchedule h) +
        0 * leafSubBitsOf (canonicalSchedule h) ≤ _)).trans_lt hfit
  · dsimp only [canonicalTreeLayout, canonicalMinimapReplaceLayout, mkCanonicalDfsEnv] at hge ⊢
    set C := canonicalSchedule h
    have h3 : 3 ≤ C.depth := by omega
    have htot := sub3RelOff_add_level_le_total C (leafSubBitsOf C) h3 le_rfl
    rw [numNodes_div_eq_two_pow_cumBranchFrom C h3] at htot
    dsimp only [cumBranchFrom] at htot
    have hsub3_le : sub3BaseOffOf C + sub3TotalBits C (leafSubBitsOf C) ≤ layoutTotalBits h := by
      dsimp only [leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3RegionBitsOf] at hls_le ⊢
      rw [ite_eq_left h3] at hls_le
      have := Nat.le_mul_of_pos_left (sub3TotalBits C (leafSubBitsOf C)) (C.numNodes_pos 3)
      omega
    have hsb1 : 1 ≤ leafSubBitsOf C := Nat.clog_pos Nat.one_lt_two
      (Nat.succ_lt_succ (Nat.choose_pos (canonicalMinimapEnv_valid h le_rfl 0).nLeaf_le_uLeaf))
    have hnb_eq : sub3NodeBits C (leafSubBitsOf C) C.depth =
        FeistelPerm.idCompressorSeedBits (C.idBits C.depth) (C.idCompRightUniv C.depth) +
          leafSubBitsOf C := by
      dsimp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits]
      rw [ite_eq_right (by omega : C.depth ≠ 0), ite_eq_right (Nat.lt_irrefl _), zero_add,
        ite_eq_right (Nat.lt_irrefl _)]
    have hsub3_fit : Fits w (sub3TotalBits C (leafSubBitsOf C)) :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_le_of_lt hsub3_le hfit)
    have hle3 : sub3RelOff C (leafSubBitsOf C) C.depth +
        sub3NodeBits C (leafSubBitsOf C) C.depth ≤ sub3TotalBits C (leafSubBitsOf C) :=
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) _).trans htot
    refine ⟨cumBranchBits_mono C h3,
      (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
        (((Nat.le_mul_of_pos_right _ (hsb1.trans (hnb_eq ▸ Nat.le_add_left _ _))).trans
          (Nat.le_trans (Nat.le_add_left _ _) htot)).trans_lt hsub3_fit),
      hnb_eq ▸ (hle3.trans' (Nat.le_add_left _ _)).trans_lt hsub3_fit, ?_⟩
    dsimp only [Fits] at hfit ⊢
    rw [ite_eq_left h3, Nat.zero_shiftRight, Nat.zero_and, zero_mul, zero_mul, add_zero, add_zero]
    rw [hnb_eq] at hle3
    omega

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
