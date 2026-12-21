/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.CompressLeaf
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteSlice
import CslibFrontier.Tactic.Realize

/-!
# Runtime Environment Builders and Slice-Scan Loop (`SubtreeSample.LoopEnv`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.5,
Algorithm 4, `arXiv:2310.20536v1`). Provides parameter-free (`¬ReadsWidth`) `Memory.Prog`
environment builders, `Realizes .exact` certificates, `Memory.FramedTriple` specifications, and
the `scanSliceCode` slice-scan loop for the top-down subtree seed-sampling loop.

## Main definitions

* `SubtreeLoopCfg`, `toSubtreeLoopCfg`, `RadixScratchBases`: `17`-word loop configuration and
  `3`-word radix-sort scratch bases.
* `checkItemNodeEqProg`, `readSubtreeLevelSpanProg`, `resolveSeedBaseProg`, `prepCompressLeafProg`,
  `prepNodeSeedInnerProg`, `prepNodeSeedLeafProg`, `prepRouteNodeSliceProg`: parameter-free
  runtime environment builders.
* `scanSliceCode`: deterministic `Code .exact` slice-scanning loop.

## Main results

* `realizes_checkItemNodeEq`, `checkItemNodeEq_framedTriple`,
  `realizes_readSubtreeLevelSpan`, `readSubtreeLevelSpan_spec`,
  `realizes_resolveSeedBase`, `resolveSeedBase_spec`, `realizes_prepCompressLeaf`,
  `realizes_prepNodeSeedInner`, `realizes_prepNodeSeedLeaf`, `realizes_prepRouteNodeSlice`:
  `Realizes .exact` certificates and canonical `LevelDescTableRep` specifications.
* `scanSliceCode_not_readsWidth`, `execWithin_scanSliceCode`: width-freedom and
  `O(hiEnd - lo + 1)` execution bound for `scanSliceCode`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

/-! ## Section 1: Compact Loop Configuration and Named Argument/Result Records -/

/-- Compact `17`-word projection of `TreeLayout` for the top-down subtree seed-sampling loop. -/
structure SubtreeLoopCfg where
  /-- Shared machine-word, bitstream, and Four-Russians scalar bundle (`7` words). -/
  sc : SharedEvalScalars
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Base bit offset of the `LevelDesc` table in `sc.streamBase`. -/
  descBaseOff : ℕ
  /-- Bit width per `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Base bit offset of the alternate seed region in `sc.streamBase`. -/
  altSeedRegionOff : ℕ
  /-- Pointer/index bit width `ptrBitsOf P`. -/
  ptrBits : ℕ
  /-- Bit offset of `workRadixArrOff` (also scratch target array `tgtBitOff` during routing). -/
  workRadixArrOff : ℕ
  /-- Bit offset of `workRadixTmpOff`. -/
  workRadixTmpOff : ℕ
  /-- Bit offset of `workRadixCntOff`. -/
  workRadixCntOff : ℕ
  /-- Bit offset of the packed subtree-items buffer `workSubtreeItemsOff`. -/
  workSubtreeItemsOff : ℕ
  /-- Bit offset of the packed child-bucket counter array `workBucketCntOff`. -/
  workBucketCntOff : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `SubtreeLoopCfg`. -/
word_enc_structure encSubtreeLoopCfg : SubtreeLoopCfg where
  sc : encSharedEvalScalars, depth : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, altSeedRegionOff : wordWords, ptrBits : wordWords,
  workRadixArrOff : wordWords, workRadixTmpOff : wordWords, workRadixCntOff : wordWords,
  workSubtreeItemsOff : wordWords, workBucketCntOff : wordWords

instance : WordEncoding SubtreeLoopCfg := ⟨17, encSubtreeLoopCfg⟩

/-- Project the `17`-word `SubtreeLoopCfg` from a full `TreeLayout`. -/
@[expose] def toSubtreeLoopCfg (tl : TreeLayout) : SubtreeLoopCfg where
  sc := tl.dfs.sc
  depth := tl.dfs.depth
  descBaseOff := tl.dfs.descBaseOff
  descFieldBits := tl.dfs.descFieldBits
  altSeedRegionOff := tl.dl.altSeedRegionOff
  ptrBits := tl.fe.ptrBits
  workRadixArrOff := tl.wl.workRadixArrOff
  workRadixTmpOff := tl.wl.workRadixTmpOff
  workRadixCntOff := tl.wl.workRadixCntOff
  workSubtreeItemsOff := tl.wl.workSubtreeItemsOff
  workBucketCntOff := tl.wl.workBucketCntOff

/-- Word-aligned scratch array bases (`keysBase`, `tmpKeysBase`, `cntBase`) for key-only
(`valBits = 0`) LSD radix sorting inside `checkNodeSeedGenProg`. -/
structure RadixScratchBases where
  /-- Base word address of the primary key array. -/
  keysBase : ℕ
  /-- Base word address of the temporary key array. -/
  tmpKeysBase : ℕ
  /-- Base word address of the histogram bucket-count array. -/
  cntBase : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `RadixScratchBases`. -/
word_enc_structure encRadixScratchBases : RadixScratchBases where
  keysBase : wordWords, tmpKeysBase : wordWords, cntBase : wordWords

instance : WordEncoding RadixScratchBases := ⟨3, encRadixScratchBases⟩

/-- Arguments for `checkItemNodeEqProg`. -/
structure CheckItemNodeEqArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Active item slice length. -/
  len : ℕ
  /-- Target node index to match against field `f3`. -/
  curNode : ℕ
  /-- Item index in the buffer. -/
  hi : ℕ
  deriving DecidableEq

/-- Faithful `20`-word register encoding of `CheckItemNodeEqArgs`. -/
word_enc_structure encCheckItemNodeEqArgs : CheckItemNodeEqArgs where
  cfg : encSubtreeLoopCfg, len : wordWords, curNode : wordWords, hi : wordWords

instance : WordEncoding CheckItemNodeEqArgs := ⟨20, encCheckItemNodeEqArgs⟩

/-- Arguments for `readSubtreeLevelSpanProg`. -/
structure ReadSubtreeLevelSpanArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Subtree root level `ℓ₀`. -/
  lvl0 : ℕ
  /-- Subtree root node index `u₀`. -/
  rootNode : ℕ
  /-- Target descendant level `j ≥ ℓ₀`. -/
  j : ℕ
  deriving DecidableEq

/-- Faithful `20`-word register encoding of `ReadSubtreeLevelSpanArgs`. -/
word_enc_structure encReadSubtreeLevelSpanArgs : ReadSubtreeLevelSpanArgs where
  cfg : encSubtreeLoopCfg, lvl0 : wordWords, rootNode : wordWords, j : wordWords

instance : WordEncoding ReadSubtreeLevelSpanArgs := ⟨20, encReadSubtreeLevelSpanArgs⟩

/-- Level-`j` subtree span `(baseJ, subCnt, isInner)` returned by `readSubtreeLevelSpanProg`. -/
structure SubtreeSpanResult where
  /-- First level-`j` node index in the subtree (`subtreeBase`). -/
  baseJ : ℕ
  /-- Number of level-`j` nodes in the subtree (`subtreeCount`). -/
  subCnt : ℕ
  /-- Indicator `1` if `j < depth`, else `0`. -/
  isInner : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `SubtreeSpanResult`. -/
word_enc_structure encSubtreeSpanResult : SubtreeSpanResult where
  baseJ : wordWords, subCnt : wordWords, isInner : wordWords

instance : WordEncoding SubtreeSpanResult := ⟨3, encSubtreeSpanResult⟩

/-- Arguments for `resolveSeedBaseProg`. -/
structure ResolveSeedBaseArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Level index `j`. -/
  j : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `19`-word register encoding of `ResolveSeedBaseArgs`. -/
word_enc_structure encResolveSeedBaseArgs : ResolveSeedBaseArgs where
  cfg : encSubtreeLoopCfg, j : wordWords, useAlt : wordWords

instance : WordEncoding ResolveSeedBaseArgs := ⟨19, encResolveSeedBaseArgs⟩

/-- Level descriptor and resolved seed base offset returned by `resolveSeedBaseProg`. -/
structure SeedBaseResult where
  /-- Level-`j` descriptor `LevelDesc`. -/
  desc : LevelDesc
  /-- Resolved level-`j` seed-region starting bit offset (`seedLevelBaseOff`). -/
  seedBaseOff : ℕ
  deriving DecidableEq

/-- Faithful `25`-word register encoding of `SeedBaseResult`. -/
word_enc_structure encSeedBaseResult : SeedBaseResult where
  desc : encLevelDesc, seedBaseOff : wordWords

instance : WordEncoding SeedBaseResult := ⟨25, encSeedBaseResult⟩

/-- Per-node step arguments for `prepCompressLeafProg` and `prepRouteNodeSliceProg`. -/
structure RouteSliceStepArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Level index `j`. -/
  j : ℕ
  /-- Current node index at level `j`. -/
  curNode : ℕ
  /-- Starting item index `lo` of the node's slice. -/
  lo : ℕ
  /-- Length `lenR` of the node's slice. -/
  lenR : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `22`-word register encoding of `RouteSliceStepArgs`. -/
word_enc_structure encRouteSliceStepArgs : RouteSliceStepArgs where
  cfg : encSubtreeLoopCfg, j : wordWords, curNode : wordWords,
  lo : wordWords, lenR : wordWords, useAlt : wordWords

instance : WordEncoding RouteSliceStepArgs := ⟨22, encRouteSliceStepArgs⟩

/-- Per-node step arguments for `prepNodeSeedInnerProg` and `prepNodeSeedLeafProg`. -/
structure NodeSeedStepArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Word-aligned scratch bases for radix sorting. -/
  rsBases : RadixScratchBases
  /-- Level index `j`. -/
  j : ℕ
  /-- Current node index at level `j`. -/
  curNode : ℕ
  /-- Starting item index `lo` of the node's slice. -/
  lo : ℕ
  /-- Length `lenR` of the node's slice. -/
  lenR : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `25`-word register encoding of `NodeSeedStepArgs`. -/
word_enc_structure encNodeSeedStepArgs : NodeSeedStepArgs where
  cfg : encSubtreeLoopCfg, rsBases : encRadixScratchBases, j : wordWords,
  curNode : wordWords, lo : wordWords, lenR : wordWords, useAlt : wordWords

instance : WordEncoding NodeSeedStepArgs := ⟨25, encNodeSeedStepArgs⟩

/-! ## Section 2: Read-Only Runtime Env Builders (`Memory.Prog` + `Realizes .exact`) -/

/-- Check `hi < len ∧ f3[hi] = curNode` inside `workSubtreeItemsOff`, returning `1` or `0`. -/
@[expose] def checkItemNodeEqProg (d : CheckItemNodeEqArgs) : Memory.Prog ℕ := do
  if d.hi < d.len then
    let fb := d.cfg.descFieldBits
    let stride := 6 * fb + 1
    let off := d.cfg.workSubtreeItemsOff + d.hi * stride + 3 * fb
    let v ← readBitsAtGenProg ⟨d.cfg.sc.streamBase, off, fb, d.cfg.sc.w⟩
    if v = d.curNode then pure 1 else pure 0
  else
    pure 0

/-- Safety domain for `checkItemNodeEqProg`. -/
@[expose] def CheckItemNodeEqPre (w : ℕ) (d : CheckItemNodeEqArgs) (s : Memory.State) : Prop :=
  ∃ totalBits,
    d.cfg.sc.w = w ∧ 0 < w ∧ 1 ≤ d.cfg.descFieldBits ∧ d.cfg.descFieldBits ≤ w ∧
    Fits w d.curNode ∧ Fits w d.len ∧ Fits w d.hi ∧
    (d.hi < d.len →
      d.cfg.workSubtreeItemsOff + (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) < totalBits) ∧
    Fits w totalBits ∧
    Fits w (d.cfg.sc.streamBase + packedWords totalBits 1 w) ∧
    d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Parameter-free `Realizes .exact` certificate for `checkItemNodeEqProg`. -/
theorem realizes_checkItemNodeEq :
    Realizes .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨totalBits, hw_eq, hw_pos, hfb1, hfbw, hfc, hfl, hfh, hbd, hfit_tb, hfit_st, hfr⟩ := h
    rw [hw_eq] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact Nat.one_lt_two_pow hw_pos.ne'
      | (have hmul : (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) =
            d.hi * (6 * d.cfg.descFieldBits + 1) + (6 * d.cfg.descFieldBits + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
         have hbd' := hbd (by assumption)
         first
           | exact ⟨totalBits, rfl, hw_pos, hfbw, by omega, hfr⟩
           | omega)

/-- `Memory.FramedTriple` specification for `checkItemNodeEqProg` (`cost ≤ 2`, read-only `∅`). -/
theorem checkItemNodeEq_framedTriple {w : ℕ} {d : CheckItemNodeEqArgs} {s : Memory.State}
    (hpre : CheckItemNodeEqPre w d s) :
    Memory.FramedTriple w s (checkItemNodeEqProg d) 2 ∅ fun res t =>
      t = s ∧
      res =
        if d.hi < d.len ∧
            readBitsAt d.cfg.sc.streamBase
              (d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
                3 * d.cfg.descFieldBits)
              d.cfg.descFieldBits w s.mem = d.curNode
        then 1 else 0 := by
  obtain ⟨tb, hw_eq, hw_pos, hfb1, hfbw, _, _, _, hbd, _, _, hfr⟩ := hpre
  dsimp only [checkItemNodeEqProg]
  by_cases hlt : d.hi < d.len
  · rw [ite_eq_left hlt]
    have hmul : (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) =
        d.hi * (6 * d.cfg.descFieldBits + 1) + (6 * d.cfg.descFieldBits + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbd' := hbd hlt
    have hpos : d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
        3 * d.cfg.descFieldBits < tb := by
      omega
    have hr := readBitsAtGenProg_framedTriple (s := s)
      (a := ⟨d.cfg.sc.streamBase,
        d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
          3 * d.cfg.descFieldBits,
        d.cfg.descFieldBits, d.cfg.sc.w⟩) hw_eq hw_pos hpos hfr
    set v := readBitsAt d.cfg.sc.streamBase
      (d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
        3 * d.cfg.descFieldBits)
      d.cfg.descFieldBits w s.mem
    refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 0)
      (hr.mono le_rfl fun r t ⟨hr_eq, ht⟩ => ?_)).frame_mono
      (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
    subst hr_eq ht
    by_cases hv : v = d.curNode
    · rw [ite_eq_left hv, ite_eq_left ⟨hlt, hv⟩]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
    · rw [ite_eq_right hv, ite_eq_right (fun hp => hv hp.2)]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · rw [ite_eq_right hlt, ite_eq_right (fun hp => hlt hp.1)]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Read `(baseJ, subCnt, isInner)` for level `j` inside subtree `(lvl0, rootNode)`. -/
@[expose] def readSubtreeLevelSpanProg (d : ReadSubtreeLevelSpanArgs) :
    Memory.Prog SubtreeSpanResult := do
  let d0 ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.lvl0⟩
  let dj ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩
  let diff := dj.cumBranchBits - d0.cumBranchBits
  let subCnt := 1 <<< diff
  let baseJ := d.rootNode <<< diff
  let isInner := if d.j < d.cfg.depth then 1 else 0
  pure ⟨baseJ, subCnt, isInner⟩

/-- Safety domain for `readSubtreeLevelSpanProg`. -/
@[expose] def ReadSubtreeLevelSpanPre (w : ℕ) (d : ReadSubtreeLevelSpanArgs)
    (s : Memory.State) : Prop :=
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.lvl0⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩ s ∧
  let d0 := (Memory.spec 0).clientResult s
    (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, d.lvl0⟩)
  let dj := (Memory.spec 0).clientResult s
    (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, d.j⟩)
  d0.cumBranchBits ≤ dj.cumBranchBits ∧
  dj.cumBranchBits - d0.cumBranchBits < w ∧
  Fits w (d.rootNode * 2 ^ (dj.cumBranchBits - d0.cumBranchBits)) ∧
  0 < w

/-- Parameter-free `Realizes .exact` certificate for `readSubtreeLevelSpanProg`. -/
theorem realizes_readSubtreeLevelSpan :
    Realizes .exact readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeLevelSpanPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    obtain ⟨hp0, hpj, hle, hlt_w, hfit_r, hw⟩ := h
    dsimp only [Fits] at *
    have hsc0 := (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩ s).1
    rw [hsc0] at *
    first
      | exact hp0
      | exact hpj
      | exact Nat.one_lt_two_pow hw.ne'
      | exact (Nat.shiftLeft_eq d.rootNode _).trans_lt hfit_r
      | exact (Nat.shiftLeft_eq 1 _).trans_lt
          ((one_mul _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hlt_w))
      | omega

private theorem levelDesc_access_of_le
    {w wordBits streamBase descBaseOff fb depth level totalBits : ℕ} {s : Memory.State}
    (hw_eq : wordBits = w) (hfb_pos : 0 < fb) (hfb_w : fb ≤ w)
    (hbd : descBaseOff + (depth + 1) * (24 * fb) ≤ totalBits)
    (hfit_tb : Fits w totalBits) (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hℓ : level ≤ depth) :
    descBaseOff + (level + 1) * (24 * fb) ≤ totalBits ∧
    LevelDescAccessPre w ⟨streamBase, descBaseOff, fb, wordBits, level⟩ s := by
  have hm := Nat.mul_le_mul_right (24 * fb) (show level + 1 ≤ depth + 1 by omega)
  have hbd_le : descBaseOff + (level + 1) * (24 * fb) ≤ totalBits := by omega
  exact ⟨hbd_le, ⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd_le, Fits.of_le hfit_tb hbd_le, hfr⟩⟩

/-- Canonical `ReadSubtreeLevelSpanPre` and `Memory.FramedTriple` specification (`cost ≤ 96`)
for `readSubtreeLevelSpanProg` against `LevelDescTableRep`. -/
theorem readSubtreeLevelSpan_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {n_clmul w totalBits : ℕ} {d : ReadSubtreeLevelSpanArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hw_pos : 0 < w)
    (hfb_pos : 0 < d.cfg.descFieldBits) (hfb_w : d.cfg.descFieldBits ≤ w)
    (hdepth_eq : d.cfg.depth = P.depth)
    (hdesc_rep : LevelDescTableRep P lo d.cfg.sc.streamBase d.cfg.descBaseOff
      d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h0j : d.lvl0 ≤ d.j) (hjd : d.j ≤ P.depth) (hr_lt : d.rootNode < P.numNodes d.lvl0)
    (hfit_nn : Fits w (P.numNodes d.j)) :
    ReadSubtreeLevelSpanPre w d s ∧
    Memory.FramedTriple w s (readSubtreeLevelSpanProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨subtreeBase P d.lvl0 d.rootNode d.j, subtreeCount P d.lvl0 d.j,
          if d.j < P.depth then 1 else 0⟩ := by
  have hr0_eq := hdesc_rep d.lvl0 (h0j.trans hjd)
  have hrj_eq := hdesc_rep d.j hjd
  have hst0 := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩ s
  have hstj := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s
  rw [← hw_eq] at hr0_eq hrj_eq
  have hcb_le : P.cumBranchBits d.lvl0 ≤ P.cumBranchBits d.j := P.cumBranchBits_mono h0j
  have hsub_le : subtreeCount P d.lvl0 d.j ≤ P.numNodes d.j := by
    dsimp only [subtreeCount, cumBranchFrom, TreeSchedule.numNodes]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)
  have hsub_lt_w : P.cumBranchBits d.j - P.cumBranchBits d.lvl0 < w := by
    by_contra hge
    have hpow : 2 ^ w ≤ 2 ^ (P.cumBranchBits d.j - P.cumBranchBits d.lvl0) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hle_nn : 2 ^ w ≤ P.numNodes d.j := hpow.trans hsub_le
    dsimp only [Fits] at hfit_nn
    omega
  have hbase_lt : d.rootNode * subtreeCount P d.lvl0 d.j < P.numNodes d.j := by
    have hbd := subtreeBase_add_count_le P h0j ⟨d.rootNode, hr_lt⟩
    have hc : 0 < subtreeCount P d.lvl0 d.j := Nat.two_pow_pos _
    dsimp only [subtreeBase] at hbd
    omega
  let loc0 : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩
  let locj : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩
  obtain ⟨hbd0, hp0⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr
    (h0j.trans hjd)
  obtain ⟨hbdj, hpj⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr hjd
  have hpre : ReadSubtreeLevelSpanPre w d s := by
    refine ⟨hp0, hpj, ?_⟩
    dsimp only
    rw [hst0.2.2, hstj.2.2, hr0_eq, hrj_eq]
    dsimp only [mkCanonicalLevelDesc]
    exact ⟨hcb_le, hsub_lt_w, hbase_lt.trans hfit_nn, hw_pos⟩
  refine ⟨hpre, ?_⟩
  have hft0 := readLevelDesc_framedTriple (s := s) (loc := loc0)
    hw_eq hfb_pos hbd0 hw_pos hfr
  have hftj := readLevelDesc_framedTriple (s := s) (loc := locj)
    hw_eq hfb_pos hbdj hw_pos hfr
  dsimp only [readSubtreeLevelSpanProg]
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 48)
      (hft0.mono le_rfl fun d0 t0 ⟨hd0, ht0⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hd0 ht0
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 0)
      (hftj.mono le_rfl fun dj tj ⟨hdj, htj⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hdj htj
  rw [hr0_eq, hrj_eq]
  dsimp only [mkCanonicalLevelDesc, subtreeBase, subtreeCount, cumBranchFrom]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, hdepth_eq]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Resolve the level-`j` descriptor and seed-region base offset (`seedLevelBaseOff`). -/
@[expose] def resolveSeedBaseProg (d : ResolveSeedBaseArgs) : Memory.Prog SeedBaseResult := do
  let dj ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩
  if d.useAlt = 0 then
    pure ⟨dj, dj.seedBaseOff⟩
  else do
    let d0 ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, 0⟩
    pure ⟨dj, d.cfg.altSeedRegionOff + (dj.seedBaseOff - d0.seedBaseOff)⟩

/-- Safety domain for `resolveSeedBaseProg`. -/
@[expose] def ResolveSeedBasePre (w : ℕ) (d : ResolveSeedBaseArgs) (s : Memory.State) : Prop :=
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩ s ∧
  (d.useAlt ≠ 0 →
    LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, 0⟩ s ∧
    let dj := (Memory.spec 0).clientResult s
      (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
        d.cfg.sc.w, d.j⟩)
    let d0 := (Memory.spec 0).clientResult s
      (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
        d.cfg.sc.w, 0⟩)
    d0.seedBaseOff ≤ dj.seedBaseOff ∧
    Fits w (d.cfg.altSeedRegionOff + (dj.seedBaseOff - d0.seedBaseOff)))

/-- Parameter-free `Realizes .exact` certificate for `resolveSeedBaseProg`. -/
theorem realizes_resolveSeedBase :
    Realizes .exact resolveSeedBaseProg WordEncoding.encode WordEncoding.encode
      ResolveSeedBasePre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    obtain ⟨hpj, halt⟩ := h
    have hst := (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s).1
    rw [hst] at *
    first
      | exact hpj
      | exact (halt (by assumption)).1
      | exact (halt (by assumption)).2.1
      | exact (halt (by assumption)).2.2

private theorem altSeed_add_sub_eq (P : TreeSchedule) (j : ℕ) :
    altSeedRegionOffOf P + (seedBaseOffOf P j - seedBaseOffOf P 0) = altSeedBaseOffOf P j := by
  dsimp only [seedBaseOffOf, altSeedBaseOffOf]
  rw [Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_cancel_left]

/-- Canonical `ResolveSeedBasePre` and `Memory.FramedTriple` specification (`cost ≤ 96`) for
`resolveSeedBaseProg` against `LevelDescTableRep`. -/
theorem resolveSeedBase_spec {P : TreeSchedule} {n_clmul w totalBits : ℕ}
    {d : ResolveSeedBaseArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hw_pos : 0 < w)
    (hfb_pos : 0 < d.cfg.descFieldBits) (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) d.cfg.sc.streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hseed_le_tb : altSeedBaseOffOf P d.j ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hj : d.j ≤ P.depth) :
    ResolveSeedBasePre w d s ∧
    Memory.FramedTriple w s (resolveSeedBaseProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul d.j,
          seedLevelBaseOff P d.useAlt d.j⟩ := by
  have hrj_eq := hdesc_rep d.j hj
  have hr0_eq := hdesc_rep 0 (Nat.zero_le _)
  have hstj := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s
  have hst0 := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, 0⟩ s
  rw [← hw_eq] at hrj_eq hr0_eq
  let locj : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩
  let loc0 : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, 0⟩
  obtain ⟨hbdj, hpj⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr hj
  obtain ⟨hbd0, hp0⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr
    (Nat.zero_le P.depth)
  have hsb0_le : seedBaseOffOf P 0 ≤ seedBaseOffOf P d.j := by
    dsimp only [seedBaseOffOf, canonicalLayoutOffsets]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.le_add_right]
  have halt_fit : Fits w (altSeedRegionOffOf P + (seedBaseOffOf P d.j - seedBaseOffOf P 0)) := by
    rw [altSeed_add_sub_eq]
    exact Fits.of_le hfit_tb hseed_le_tb
  have hpre : ResolveSeedBasePre w d s := by
    refine ⟨hpj, fun _ => ⟨hp0, ?_⟩⟩
    dsimp only
    rw [hstj.2.2, hst0.2.2, hrj_eq, hr0_eq, halt_eq]
    exact ⟨hsb0_le, halt_fit⟩
  refine ⟨hpre, ?_⟩
  have hftj := readLevelDesc_framedTriple (s := s) (loc := locj)
    hw_eq hfb_pos hbdj hw_pos hfr
  have hft0 := readLevelDesc_framedTriple (s := s) (loc := loc0)
    hw_eq hfb_pos hbd0 hw_pos hfr
  dsimp only [resolveSeedBaseProg, seedLevelBaseOff]
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 48)
      (hftj.mono le_rfl fun dj tj ⟨hdj, htj⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hdj htj
  rw [hrj_eq]
  by_cases ha : d.useAlt = 0
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩).mono (Nat.zero_le 48) fun _ _ h => h
  · rw [ite_eq_right ha, ite_eq_right ha]
    refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 0)
        (hft0.mono le_rfl fun d0 t0 ⟨hd0, ht0⟩ => ?_)).frame_mono
      (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
    subst hd0 ht0
    rw [hr0_eq, halt_eq]
    dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets]
    rw [altSeed_add_sub_eq]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem clientState_resolveSeedBase (d : ResolveSeedBaseArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (resolveSeedBaseProg d) = s := by
  dsimp only [resolveSeedBaseProg]
  rw [StateTransitionSpec.clientState_bind,
    (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s).1]
  by_cases ha : d.useAlt = 0
  · rw [ite_eq_left ha, StateTransitionSpec.clientState_pure]
  · rw [ite_eq_right ha, StateTransitionSpec.clientState_bind,
      (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
        d.cfg.descFieldBits, d.cfg.sc.w, 0⟩ s).1,
      StateTransitionSpec.clientState_pure]

private structure BuildIdTriArgs where
  sc : SharedEvalScalars
  cEff : ℕ
  halfLimbs : ℕ
  idBits : ℕ
  seedBitOff : ℕ
  deriving DecidableEq

private word_enc_structure encBuildIdTriArgs : BuildIdTriArgs where
  sc : encSharedEvalScalars, cEff : wordWords, halfLimbs : wordWords,
  idBits : wordWords, seedBitOff : wordWords

private instance : WordEncoding BuildIdTriArgs := ⟨11, encBuildIdTriArgs⟩

private def buildIdTriProg (a : BuildIdTriArgs) : Memory.Prog TrinomialEvalParams :=
  pure
    { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := a.seedBitOff,
      clmulBase := a.sc.clmulBase, bTri := a.sc.bTri, scratchBase := a.sc.scratchBase,
      cEff := a.cEff, halfLimbs := a.halfLimbs, kDeg := 2, sOut := a.idBits }

private theorem realizes_buildIdTri :
    Realizes .exact buildIdTriProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 < w) (fun _ _ => 0) := by
  realize
  exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos h)

private structure SetRouterBitOffArgs where
  rt : RouterEvalParams
  rOff : ℕ
  deriving DecidableEq

private word_enc_structure encSetRouterBitOffArgs : SetRouterBitOffArgs where
  rt : encRouterEvalParams, rOff : wordWords

private instance : WordEncoding SetRouterBitOffArgs := ⟨19, encSetRouterBitOffArgs⟩

private def setRouterBitOffProg (a : SetRouterBitOffArgs) : Memory.Prog RouterEvalParams :=
  pure (setRouterBitOff a.rt a.rOff)

private theorem realizes_setRouterBitOff :
    Realizes .exact setRouterBitOffProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private structure BuildStepRouterArgs where
  sc : SharedEvalScalars
  sp : StepParentDesc
  descBaseOff : ℕ
  descFieldBits : ℕ
  j : ℕ
  nodeBitOff : ℕ
  idSeedBits : ℕ
  deriving DecidableEq

private word_enc_structure encBuildStepRouterArgs : BuildStepRouterArgs where
  sc : encSharedEvalScalars, sp : encStepParentDesc, descBaseOff : wordWords,
  descFieldBits : wordWords, j : wordWords, nodeBitOff : wordWords, idSeedBits : wordWords

private instance : WordEncoding BuildStepRouterArgs := ⟨20, encBuildStepRouterArgs⟩

private def buildStepRouterProg (a : BuildStepRouterArgs) : Memory.Prog RouterEvalParams := do
  let dNext ← readLevelDescGenProg ⟨a.sc.streamBase, a.descBaseOff, a.descFieldBits,
    a.sc.w, a.j + 1⟩
  let scp ← buildStepCoordGenProg ⟨a.sc, a.sp, dNext.toStepChild, 0, 0, 0, 0⟩
  setRouterBitOffProg ⟨scp.routerTemplate, a.nodeBitOff + a.idSeedBits⟩

private theorem realizes_buildStepRouter :
    Realizes .exact buildStepRouterProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        LevelDescAccessPre w ⟨a.sc.streamBase, a.descBaseOff, a.descFieldBits,
          a.sc.w, a.j + 1⟩ s ∧
        BuildStepCoordPre w ⟨a.sc, a.sp,
          ((Memory.spec 0).clientResult s
            (readLevelDescGenProg ⟨a.sc.streamBase, a.descBaseOff, a.descFieldBits,
              a.sc.w, a.j + 1⟩)).toStepChild,
          0, 0, 0, 0⟩ s ∧
        0 < w ∧ Fits w (a.j + 1) ∧ Fits w (a.nodeBitOff + a.idSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_buildStepCoordGen, realizes_setRouterBitOff]
  all_goals
    obtain ⟨hpr, hbc, hw, hfitj, hfit⟩ := h
    have hst := (readLevelDesc_state_and_cost ⟨d.sc.streamBase, d.descBaseOff, d.descFieldBits,
      d.sc.w, d.j + 1⟩ s).1
    rw [hst] at *
    dsimp only [Fits] at *
    first
      | exact hpr
      | exact hbc
      | omega

private theorem clientState_buildStepRouter (a : BuildStepRouterArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildStepRouterProg a) = s := by
  dsimp only [buildStepRouterProg]
  rw [StateTransitionSpec.clientState_bind,
    (readLevelDesc_state_and_cost ⟨a.sc.streamBase, a.descBaseOff, a.descFieldBits,
      a.sc.w, a.j + 1⟩ s).1,
    StateTransitionSpec.clientState_bind, clientState_buildStepCoordGenProg]
  rfl

/-- Build `CompressLeafEnv` directly from `LevelDesc` for leaf level `j = depth`. -/
def prepCompressLeafProg (d : RouteSliceStepArgs) : Memory.Prog CompressLeafEnv := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let tp ← buildIdTriProg ⟨d.cfg.sc, dj.triIdCeff, dj.triIdHalfLimbs, dj.idBits, nodeBitOff⟩
  let dPrev ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j - 1⟩
  let fb := d.cfg.descFieldBits
  let buf : ItemBufEnv :=
    ⟨d.cfg.sc.w, d.cfg.sc.streamBase, d.cfg.workSubtreeItemsOff, fb, 6 * fb + 1⟩
  pure ⟨buf, d.lo, d.lenR, dPrev.remBits, tp⟩

/-- Safety domain for `prepCompressLeafProg`. -/
@[expose] def PrepCompressLeafPre (w : ℕ) (d : RouteSliceStepArgs) (s : Memory.State) : Prop :=
  1 < w ∧ 1 ≤ d.j ∧ d.cfg.sc.w = w ∧ Fits w 6 ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j - 1⟩ s ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   Fits w (6 * d.cfg.descFieldBits + 1) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepCompressLeafProg`. -/
theorem realizes_prepCompressLeaf :
    Realizes .exact prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) := by
  unfold prepCompressLeafProg
  realize [realizes_resolveSeedBase, realizes_buildIdTri, realizes_readLevelDescGen]
  all_goals
    obtain ⟨hw, h1, hw_eq, hfit6, hrm_p, hpPrev, hfit_st, hfit_nb⟩ := h
    try rw [clientState_resolveSeedBase] at *
    dsimp only [Fits] at *
    first
      | exact hrm_p
      | exact hpPrev
      | omega

/-! ### Section 2b: Unified `Realizes .exact` Environment Builders via `realizes_tripleParts` -/

private def tripleGlueIdx {kD kA kB kC kH : ℕ} (hsum : kA + kB + kC = kH) (i : Fin kH) :
    Fin (((kD + kA) + kB) + kC) :=
  if hA : i.val < kA then
    Fin.castAdd kC (Fin.castAdd kB (Fin.natAdd kD ⟨i.val, hA⟩))
  else if hB : i.val < kA + kB then
    Fin.castAdd kC (Fin.natAdd (kD + kA) ⟨i.val - kA, by omega⟩)
  else
    Fin.natAdd ((kD + kA) + kB) ⟨i.val - (kA + kB), by omega⟩

private theorem tripleGlueIdx_apply {kD kA kB kC kH : ℕ} (hsum : kA + kB + kC = kH)
    (d : Fin kD → ℕ) (a : Fin kA → ℕ) (b : Fin kB → ℕ) (c : Fin kC → ℕ) (i : Fin kH) :
    Fin.append (Fin.append (Fin.append d a) b) c (tripleGlueIdx hsum i) =
      if hA : i.val < kA then a ⟨i.val, hA⟩
      else if hB : i.val < kA + kB then b ⟨i.val - kA, by omega⟩
      else c ⟨i.val - (kA + kB), by omega⟩ := by
  dsimp only [tripleGlueIdx]
  split_ifs with hA hB
  · rw [Fin.append_left, Fin.append_left, Fin.append_right]
  · rw [Fin.append_left, Fin.append_right]
  · rw [Fin.append_right]

private theorem realizes_tripleParts {δ α β γ η : Type}
    [WordEncoding δ] [WordEncoding α] [WordEncoding β] [WordEncoding γ] [WordEncoding η]
    {pA : δ → Memory.Prog α} {pB : δ → Memory.Prog β} {pC : δ → Memory.Prog γ}
    {safeA safeB safeC : ℕ → δ → Memory.State → Prop}
    {workA workB workC : δ → Memory.State → ℕ}
    (assemble : α → β → γ → η)
    (hsum : WordEncoding.width α + WordEncoding.width β + WordEncoding.width γ =
      WordEncoding.width η)
    (heq : ∀ (a : α) (b : β) (c : γ) (i : Fin (WordEncoding.width η)),
      WordEncoding.encode (assemble a b c) i =
        if hA : i.val < WordEncoding.width α then WordEncoding.encode a ⟨i.val, hA⟩
        else if hB : i.val < WordEncoding.width α + WordEncoding.width β then
          WordEncoding.encode b ⟨i.val - WordEncoding.width α, by omega⟩
        else
          WordEncoding.encode c
            ⟨i.val - (WordEncoding.width α + WordEncoding.width β), by omega⟩)
    (hA : Realizes .exact pA WordEncoding.encode WordEncoding.encode safeA workA)
    (hB : Realizes .exact pB WordEncoding.encode WordEncoding.encode safeB workB)
    (hC : Realizes .exact pC WordEncoding.encode WordEncoding.encode safeC workC) :
    Realizes .exact
      (fun d => do
        let a ← pA d
        let b ← pB d
        let c ← pC d
        pure (assemble a b c))
      WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        let s1 := (Memory.spec 0).clientState s (pA d)
        let s2 := (Memory.spec 0).clientState s1 (pB d)
        safeA w d s ∧ safeB w d s1 ∧ safeC w d s2)
      (fun d s =>
        let s1 := (Memory.spec 0).clientState s (pA d)
        let s2 := (Memory.spec 0).clientState s1 (pB d)
        workA d s + workB d s1 + workC d s2 + 2 * WordEncoding.width η + 3) := by
  let encD := WordEncoding.encode (α := δ)
  let encA := WordEncoding.encode (α := α)
  let encB := WordEncoding.encode (α := β)
  let encC := WordEncoding.encode (α := γ)
  let encH := WordEncoding.encode (α := η)
  let kD := WordEncoding.width δ
  let kA := WordEncoding.width α
  let kB := WordEncoding.width β
  let kC := WordEncoding.width γ
  let kH := WordEncoding.width η
  let idx : Fin kH → Fin (((kD + kA) + kB) + kC) := tripleGlueIdx hsum
  have hB_re : Realizes .exact (fun (p : δ × α) => pB p.1)
      (appendWords encD encA) encB (fun w p s => safeB w p.1 s) (fun p s => workB p.1 s) :=
    hB.reindex Prod.fst (appendWords encD encA) (Fin.castAdd kA)
      (fun ⟨d, a⟩ i => (Fin.append_left (encD d) (encA a) i).symm)
  have hC_re : Realizes .exact (fun (p : (δ × α) × β) => pC p.1.1)
      (appendWords (appendWords encD encA) encB) encC
      (fun w p s => safeC w p.1.1 s) (fun p s => workC p.1.1 s) :=
    hC.reindex (fun p => p.1.1) (appendWords (appendWords encD encA) encB)
      (fun i => Fin.castAdd kB (Fin.castAdd kA i))
      (fun ⟨⟨d, a⟩, b⟩ i =>
        ((Fin.append_left (appendWords encD encA (d, a)) (encB b) (Fin.castAdd kA i)).trans
          (Fin.append_left (encD d) (encA a) i)).symm)
  have hG : Realizes .exact (fun (q : ((δ × α) × β) × γ) => pure (assemble q.1.1.2 q.1.2 q.2))
      (appendWords (appendWords (appendWords encD encA) encB) encC) encH
      (fun _ _ _ => True) (fun _ _ => 2 * kH) := by
    refine (Realizes.glueVector (appendWords (appendWords (appendWords encD encA) encB) encC)
      encH (fun q => assemble q.1.1.2 q.1.2 q.2)
      (fun i v => v (idx i)) (fun i v => v (idx i)) (fun _ => 1)
      (fun ⟨⟨⟨d, a⟩, b⟩, c⟩ i => (heq a b c i).trans
        (tripleGlueIdx_apply hsum (encD d) (encA a) (encB b) (encC c) i).symm)
      (fun i => GlueComputes.proj (P := fun _ => True) (idx i)
        (fun _ _ => le_rfl))).consequence_work
      (fun _ _ _ hwords _ _ _ => ⟨trivial, fun i => hwords (idx i)⟩)
      (fun _ _ _ _ _ _ _ => by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega)
  refine (hA.bind (hB_re.bind (hC_re.bind hG))).consequence_work
    (fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, trivial⟩)
    (fun _ _ _ _ _ _ _ => by
      dsimp only
      omega)

private structure NodeSeedPartA where
  tp : TrinomialEvalParams
  rs : RadixSortEnv
  deriving DecidableEq

private word_enc_structure encNodeSeedPartA : NodeSeedPartA where
  tp : encTrinomialEvalParams, rs : encRadixSortEnv

private instance : WordEncoding NodeSeedPartA := ⟨22, encNodeSeedPartA⟩

private structure NodeSeedPartB where
  rp : RouterEvalParams
  cnt : BucketCntEnv
  deriving DecidableEq

private word_enc_structure encNodeSeedPartB : NodeSeedPartB where
  rp : encRouterEvalParams, cnt : encBucketCntEnv

private instance : WordEncoding NodeSeedPartB := ⟨23, encNodeSeedPartB⟩

private structure NodeSeedPartC where
  w : ℕ
  streamBase : ℕ
  isInner : ℕ
  itemsBitOff : ℕ
  itemStride : ℕ
  xRRelOff : ℕ
  xLBits : ℕ
  xRBits : ℕ
  branchBits : ℕ
  maskBranch : ℕ
  nLowNext : ℕ
  nHighNext : ℕ
  sb : SampleBitEnv
  seedBitOff : ℕ
  seedBits : ℕ
  deriving DecidableEq

private word_enc_structure encNodeSeedPartC : NodeSeedPartC where
  w : wordWords, streamBase : wordWords, isInner : wordWords, itemsBitOff : wordWords,
  itemStride : wordWords, xRRelOff : wordWords, xLBits : wordWords, xRBits : wordWords,
  branchBits : wordWords, maskBranch : wordWords, nLowNext : wordWords, nHighNext : wordWords,
  sb : encSampleBitEnv, seedBitOff : wordWords, seedBits : wordWords

private instance : WordEncoding NodeSeedPartC := ⟨17, encNodeSeedPartC⟩

private def assembleNS (a : NodeSeedPartA) (b : NodeSeedPartB) (c : NodeSeedPartC) :
    NodeSeedTrialInput where
  env :=
    { tp := a.tp, rs := a.rs, rp := b.rp, cnt := b.cnt,
      w := c.w, streamBase := c.streamBase, isInner := c.isInner,
      itemsBitOff := c.itemsBitOff, itemStride := c.itemStride, xRRelOff := c.xRRelOff,
      xLBits := c.xLBits, xRBits := c.xRBits, branchBits := c.branchBits,
      maskBranch := c.maskBranch, nLowNext := c.nLowNext, nHighNext := c.nHighNext }
  sb := c.sb
  seedBitOff := c.seedBitOff
  seedBits := c.seedBits

private theorem fin_ext_eq {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ :=
  Fin.ext h

private theorem fin_coord_eq {nF nG : ℕ} {f : Fin nF → ℕ} {g : Fin nG → ℕ}
    {i : Fin nF} {offOut kF kG : ℕ} {hkF : kF < nF} {hkG : kG < nG} {h3 : i.val - offOut < nG}
    {v : ℕ} (hi : i.val = kF) (hj : i.val - offOut = kG)
    (hf : f ⟨kF, hkF⟩ = v) (hg : g ⟨kG, hkG⟩ = v) :
    f i = g ⟨i.val - offOut, h3⟩ :=
  ((congrArg f (Fin.ext hi)).trans hf).trans (hg.symm.trans (congrArg g (Fin.ext hj.symm)))

private theorem fin_pair_coord_eq {nF nG : ℕ} {f : Fin nF → ℕ} {g : Fin nG → ℕ}
    {i : Fin nF} {offOut : ℕ} (k0 k1 g0 g1 : ℕ) {hk0 : k0 < nF} {hk1 : k1 < nF}
    {hg0 : g0 < nG} {hg1 : g1 < nG} {h3 : i.val - offOut < nG} {v0 v1 : ℕ}
    (hlo : k0 ≤ i.val) (hhi : i.val < k0 + 2) (hk1_eq : k1 = k0 + 1)
    (hj0 : k0 - offOut = g0) (hj1 : k1 - offOut = g1)
    (hf0 : f ⟨k0, hk0⟩ = v0) (hg0' : g ⟨g0, hg0⟩ = v0)
    (hf1 : f ⟨k1, hk1⟩ = v1) (hg1' : g ⟨g1, hg1⟩ = v1) :
    f i = g ⟨i.val - offOut, h3⟩ := by
  have h : i.val = k0 ∨ i.val = k1 := by omega
  rcases h with h | h
  · exact fin_coord_eq h (by rw [h, hj0]) hf0 hg0'
  · exact fin_coord_eq h (by rw [h, hj1]) hf1 hg1'

private theorem enc_slice_eq {nF nM nG nW : ℕ}
    (f : Fin nF → ℕ) (mid : Fin nM → ℕ) (g : Fin nG → ℕ) (sub : Fin nW → ℕ)
    (offM offOut : ℕ) (i : Fin nF) {jG : Fin nG}
    (hiM : i.val < nM) (hk : i.val - offM < nW) (h1 : offM + (i.val - offM) < nM)
    (h3 : i.val - offOut < nG)
    (hf : f i = mid ⟨i.val, hiM⟩)
    (hm : mid ⟨offM + (i.val - offM), h1⟩ = sub ⟨i.val - offM, hk⟩)
    (hg : g jG = sub ⟨i.val - offM, hk⟩)
    (hm_eq : i.val = offM + (i.val - offM)) (hg_eq : jG.val = i.val - offOut) :
    f i = g ⟨i.val - offOut, h3⟩ := by
  calc f i = mid ⟨i.val, hiM⟩ := hf
    _ = mid ⟨offM + (i.val - offM), h1⟩ := congrArg mid (fin_ext_eq hm_eq)
    _ = sub ⟨i.val - offM, hk⟩ := hm
    _ = g jG := hg.symm
    _ = g ⟨i.val - offOut, h3⟩ := congrArg g (Fin.ext hg_eq)

private theorem enc_slice_eq_natAdd {nF nM nW : ℕ} (offM offG offOut : ℕ)
    (f : Fin nF → ℕ) (mid : Fin nM → ℕ) (g : Fin (offG + nW) → ℕ) (sub : Fin nW → ℕ)
    (i : Fin nF)
    (hiM : i.val < nM) (hk : i.val - offM < nW) (h1 : offM + (i.val - offM) < nM)
    (h3 : i.val - offOut < offG + nW)
    (hf : f i = mid ⟨i.val, hiM⟩)
    (hm : mid ⟨offM + (i.val - offM), h1⟩ = sub ⟨i.val - offM, hk⟩)
    (hg : g (Fin.natAdd offG ⟨i.val - offM, hk⟩) = sub ⟨i.val - offM, hk⟩)
    (hm_eq : i.val = offM + (i.val - offM)) (h_eq : offG + (i.val - offM) = i.val - offOut) :
    f i = g ⟨i.val - offOut, h3⟩ :=
  enc_slice_eq f mid g sub offM offOut i hiM hk h1 h3 hf hm hg hm_eq
    ((Fin.val_natAdd offG ⟨i.val - offM, hk⟩).trans h_eq)

private theorem enc_slice_same_off {nF nM nG nW : ℕ}
    (f : Fin nF → ℕ) (mid : Fin nM → ℕ) (g : Fin nG → ℕ) (sub : Fin nW → ℕ)
    (off : ℕ) (i : Fin nF) (hiM : i.val < nM) (hk : i.val - off < nW)
    (h1 : off + (i.val - off) < nM) (h3 : i.val - off < nG)
    (hf : f i = mid ⟨i.val, hiM⟩) (hm : mid ⟨off + (i.val - off), h1⟩ = sub ⟨i.val - off, hk⟩)
    (hg : g ⟨i.val - off, h3⟩ = sub ⟨i.val - off, hk⟩) (hoff : off ≤ i.val) :
    f i = g ⟨i.val - off, h3⟩ :=
  enc_slice_eq f mid g sub off off i hiM hk h1 h3 hf hm hg (by omega) rfl

private theorem encode_assembleNS (a : NodeSeedPartA) (b : NodeSeedPartB) (c : NodeSeedPartC)
    (i : Fin (WordEncoding.width NodeSeedTrialInput)) :
    WordEncoding.encode (assembleNS a b c) i =
      if hA : i.val < 22 then WordEncoding.encode a ⟨i.val, hA⟩
      else if hB : i.val < 22 + 23 then WordEncoding.encode b ⟨i.val - 22, by
          have : WordEncoding.width NodeSeedPartB = 23 := rfl
          omega⟩
      else WordEncoding.encode c ⟨i.val - (22 + 23), by
          have : WordEncoding.width NodeSeedTrialInput = 62 := rfl
          have : WordEncoding.width NodeSeedPartC = 17 := rfl
          have := i.isLt
          omega⟩ := by
  revert i
  intro (i : Fin 62)
  change encNodeSeedTrialInput (assembleNS a b c) i = _
  dsimp only [WordEncoding.encode]
  let f := encNodeSeedTrialInput (assembleNS a b c)
  let m := encNodeSeedCheckEnv (assembleNS a b c).env
  have henv (j : Fin 57) : f ⟨j.val, by omega⟩ = m j := encNodeSeedTrialInput_env _ j
  split_ifs with hA hB
  · by_cases h10 : i.val < 10
    · exact (henv ⟨i.val, by omega⟩).trans
        ((encNodeSeedCheckEnv_tp _ ⟨i.val, h10⟩).trans (encNodeSeedPartA_tp a ⟨i.val, h10⟩).symm)
    · exact enc_slice_eq_natAdd 10 10 0 f m (encNodeSeedPartA a) (encRadixSortEnv a.rs) i
        (by omega) (by omega) (by omega) hA (henv ⟨i.val, by omega⟩)
        (encNodeSeedCheckEnv_rs _ ⟨i.val - 10, by omega⟩)
        (encNodeSeedPartA_rs a ⟨i.val - 10, by omega⟩) (by omega) (by omega)
  · by_cases h40 : i.val < 40
    · exact enc_slice_same_off f m (encNodeSeedPartB b) (encRouterEvalParams b.rp) 22 i
        (by omega) (by omega) (by omega) (by omega) (henv ⟨i.val, by omega⟩)
        (encNodeSeedCheckEnv_rp _ ⟨i.val - 22, by omega⟩)
        (encNodeSeedPartB_rp b ⟨i.val - 22, by omega⟩) (by omega)
    · exact enc_slice_eq_natAdd 40 18 22 f m (encNodeSeedPartB b) (encBucketCntEnv b.cnt) i
        (by omega) (by omega) (by omega) (by omega) (henv ⟨i.val, by omega⟩)
        (encNodeSeedCheckEnv_cnt _ ⟨i.val - 40, by omega⟩)
        (encNodeSeedPartB_cnt b ⟨i.val - 40, by omega⟩) (by omega) (by omega)
  · by_cases h57 : i.val < 57
    · have hbd : 45 ≤ i.val ∧ i.val < 57 := ⟨by omega, h57⟩
      rcases i with ⟨k, hk⟩
      have : 45 ≤ k := hbd.1
      have : k < 57 := hbd.2
      interval_cases k
      · exact (encNodeSeedTrialInput_coord_45 _).trans (encNodeSeedPartC_coord_0 _).symm
      · exact (encNodeSeedTrialInput_coord_46 _).trans (encNodeSeedPartC_coord_1 _).symm
      · exact (encNodeSeedTrialInput_coord_47 _).trans (encNodeSeedPartC_coord_2 _).symm
      · exact (encNodeSeedTrialInput_coord_48 _).trans (encNodeSeedPartC_coord_3 _).symm
      · exact (encNodeSeedTrialInput_coord_49 _).trans (encNodeSeedPartC_coord_4 _).symm
      · exact (encNodeSeedTrialInput_coord_50 _).trans (encNodeSeedPartC_coord_5 _).symm
      · exact (encNodeSeedTrialInput_coord_51 _).trans (encNodeSeedPartC_coord_6 _).symm
      · exact (encNodeSeedTrialInput_coord_52 _).trans (encNodeSeedPartC_coord_7 _).symm
      · exact (encNodeSeedTrialInput_coord_53 _).trans (encNodeSeedPartC_coord_8 _).symm
      · exact (encNodeSeedTrialInput_coord_54 _).trans (encNodeSeedPartC_coord_9 _).symm
      · exact (encNodeSeedTrialInput_coord_55 _).trans (encNodeSeedPartC_coord_10 _).symm
      · exact (encNodeSeedTrialInput_coord_56 _).trans (encNodeSeedPartC_coord_11 _).symm
    · by_cases h60 : i.val < 60
      · exact enc_slice_eq f f (encNodeSeedPartC c) (encSampleBitEnv c.sb) 57 45 i (by omega)
          (by omega) (by omega) (by omega) rfl (encNodeSeedTrialInput_sb _ ⟨i.val - 57, by omega⟩)
          (encNodeSeedPartC_sb c ⟨i.val - 57, by omega⟩) (by omega)
          ((Fin.val_castAdd _ _).trans ((Fin.val_natAdd _ _).trans
            (show 12 + (i.val - 57) = i.val - 45 by omega)))
      · exact fin_pair_coord_eq (f := f) (g := encNodeSeedPartC c) 60 61 15 16 (by omega) i.isLt
          rfl rfl rfl (encNodeSeedTrialInput_coord_60 _) (encNodeSeedPartC_coord_15 _)
          (encNodeSeedTrialInput_coord_61 _) (encNodeSeedPartC_coord_16 _)

private def mkNodeRadixEnvProg (c : SubtreeLoopCfg) (rb : RadixScratchBases)
    (lenR idBits : ℕ) : Memory.Prog RadixSortEnv :=
  let radBits := idBits / 4
  let cntWords := ((1 <<< radBits) * c.ptrBits + c.sc.w - 1) / c.sc.w + 2
  pure
    { keysBase := rb.keysBase, valsBase := 0, tmpKeysBase := rb.tmpKeysBase, tmpValsBase := 0,
      cntBase := rb.cntBase, cntWords := cntWords, len := lenR, keyBits := idBits, valBits := 0,
      radBits := radBits, cntBits := c.ptrBits, w := c.sc.w }

private def prepNodeSeedPartAProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedPartA := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let tp ← buildIdTriProg ⟨d.cfg.sc, dj.triIdCeff, dj.triIdHalfLimbs, dj.idBits, nodeBitOff⟩
  let rs ← mkNodeRadixEnvProg d.cfg d.rsBases d.lenR dj.idBits
  pure ⟨tp, rs⟩

private theorem realizes_prepNodeSeedPartA :
    Realizes .exact prepNodeSeedPartAProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        1 < w ∧ d.cfg.sc.w = w ∧ Fits w 4 ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits) ∧
        res.desc.idBits / 4 < w ∧
        Fits w (2 ^ (res.desc.idBits / 4) * d.cfg.ptrBits + w) ∧
        Fits w (packedWords (2 ^ (res.desc.idBits / 4)) d.cfg.ptrBits w))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_buildIdTri]
  all_goals
    obtain ⟨hw1, hw_eq, hfit4, hrm_p, hfit_nb, hrad_w, hfit_mul, hfit_pw⟩ := h
    dsimp only [mkNodeRadixEnvProg, packedWords, Fits] at *
    try rw [Nat.shiftLeft_eq, one_mul]
    try rw [hw_eq]
    first
      | exact hw1
      | exact hrm_p
      | exact hfit4
      | exact Nat.pow_lt_pow_right Nat.one_lt_two hrad_w
      | omega

private theorem clientState_prepNodeSeedPartA (d : NodeSeedStepArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (prepNodeSeedPartAProg d) = s := by
  dsimp only [prepNodeSeedPartAProg]
  rw [StateTransitionSpec.clientState_bind, clientState_resolveSeedBase,
    StateTransitionSpec.clientState_bind,
    show (Memory.spec 0).clientState s (buildIdTriProg _) = s from rfl,
    StateTransitionSpec.clientState_bind]
  rfl

private def mkNodeBucketCntProg (c : SubtreeLoopCfg) (isInner branchBits : ℕ) :
    Memory.Prog BucketCntEnv :=
  pure ⟨c.sc.w, c.sc.streamBase, c.workBucketCntOff, c.ptrBits,
    if isInner = 1 then 1 <<< branchBits else 0⟩

private def prepNSInnerPartBProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedPartB := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let rp ← buildStepRouterProg ⟨d.cfg.sc, dj.toStepParent, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.j, nodeBitOff, dj.idSeedBits⟩
  let cnt ← mkNodeBucketCntProg d.cfg 1 dj.branchBits
  pure ⟨rp, cnt⟩

private theorem realizes_prepNSInnerPartB :
    Realizes .exact prepNSInnerPartBProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        0 < w ∧ Fits w (d.j + 1) ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
          d.cfg.sc.w, d.j + 1⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        let dNext := (Memory.spec 0).clientResult s
          (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
            d.cfg.sc.w, d.j + 1⟩)
        BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
        res.desc.branchBits < w ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits) ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_buildStepRouter]
  all_goals
    obtain ⟨hw, hfj, hrm_p, hnx_p, hbc_p, hbb_w, hfit_nb, hfit_id⟩ := h
    try rw [clientState_resolveSeedBase] at *
    dsimp only [mkNodeBucketCntProg, Fits] at *
    first
      | exact hrm_p
      | exact hnx_p
      | exact hbc_p
      | exact hfit_id
      | exact (Nat.shiftLeft_eq 1 _).trans_lt
          ((one_mul _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hbb_w))
      | omega

private theorem clientState_prepNSInnerPartB (d : NodeSeedStepArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (prepNSInnerPartBProg d) = s := by
  dsimp only [prepNSInnerPartBProg]
  rw [StateTransitionSpec.clientState_bind, clientState_resolveSeedBase,
    StateTransitionSpec.clientState_bind, clientState_buildStepRouter,
    StateTransitionSpec.clientState_bind]
  rfl

private def prepNSInnerPartCProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedPartC := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let dNext ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩
  let stride := 6 * d.cfg.descFieldBits + 1
  let itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * stride
  let maskBranch := (1 <<< dj.branchBits) - 1
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let sb : SampleBitEnv := { streamBase := d.cfg.sc.streamBase, w := d.cfg.sc.w, oneConst := 1 }
  pure
    { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, isInner := 1,
      itemsBitOff := itemsBitOff, itemStride := stride, xRRelOff := d.cfg.descFieldBits,
      xLBits := dj.idBits, xRBits := d.cfg.descFieldBits, branchBits := dj.branchBits,
      maskBranch := maskBranch, nLowNext := dNext.nLow, nHighNext := dNext.nHigh,
      sb := sb, seedBitOff := nodeBitOff, seedBits := dj.nodeHashSeedBits }

private theorem realizes_prepNSInnerPartC :
    Realizes .exact prepNSInnerPartCProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        0 < w ∧ Fits w 6 ∧ Fits w (d.j + 1) ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
          d.cfg.sc.w, d.j + 1⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        res.desc.branchBits < w ∧
        Fits w (6 * d.cfg.descFieldBits + 1) ∧
        Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_readLevelDescGen]
  all_goals
    obtain ⟨hw, hfit6, hfj, hrm_p, hnx_p, hbb_w, hfit_st, hfit_it, hfit_nb⟩ := h
    try rw [clientState_resolveSeedBase] at *
    dsimp only [Fits] at *
    have hpow_pos : 0 < 2 ^ (((Memory.spec 0).clientResult s
        (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)).desc.branchBits) := Nat.two_pow_pos _
    have hpow_lt : 2 ^ (((Memory.spec 0).clientResult s
        (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)).desc.branchBits) < 2 ^ w :=
      Nat.pow_lt_pow_right Nat.one_lt_two hbb_w
    try rw [Nat.shiftLeft_eq, one_mul]
    first
      | exact hrm_p
      | exact hnx_p
      | exact Nat.one_lt_two_pow hw.ne'
      | omega

private def prepNSLeafPartBProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedPartB := do
  let cnt ← mkNodeBucketCntProg d.cfg 0 0
  let zRp : RouterEvalParams :=
    { usesDoubleTab := 0, dt := ⟨0, 0, 0, 0, 0, 0, 0⟩, tri := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ }
  pure ⟨zRp, cnt⟩

private theorem realizes_prepNSLeafPartB :
    Realizes .exact prepNSLeafPartBProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 0 < w) (fun _ _ => 0) := by
  realize

private def prepNSLeafPartCProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedPartC := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let stride := 6 * d.cfg.descFieldBits + 1
  let itemsBitOff := d.cfg.workSubtreeItemsOff + d.lo * stride
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let sb : SampleBitEnv := { streamBase := d.cfg.sc.streamBase, w := d.cfg.sc.w, oneConst := 1 }
  pure
    { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase, isInner := 0,
      itemsBitOff := itemsBitOff, itemStride := stride, xRRelOff := d.cfg.descFieldBits,
      xLBits := dj.idBits, xRBits := d.cfg.descFieldBits, branchBits := 0,
      maskBranch := 0, nLowNext := 0, nHighNext := 0,
      sb := sb, seedBitOff := nodeBitOff, seedBits := dj.nodeHashSeedBits }

private theorem realizes_prepNSLeafPartC :
    Realizes .exact prepNSLeafPartCProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        0 < w ∧ Fits w 6 ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        Fits w (6 * d.cfg.descFieldBits + 1) ∧
        Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase]
  all_goals
    obtain ⟨hw, hfit6, hrm_p, hfit_st, hfit_it, hfit_nb⟩ := h
    dsimp only [Fits] at *
    first
      | exact hrm_p
      | exact Nat.one_lt_two_pow hw.ne'
      | omega

/-- Unified `Memory.Prog` building `NodeSeedTrialInput` for inner level `1 ≤ j < depth`. -/
def prepNodeSeedInnerProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedTrialInput := do
  let a ← prepNodeSeedPartAProg d
  let b ← prepNSInnerPartBProg d
  let c ← prepNSInnerPartCProg d
  pure (assembleNS a b c)

/-- Safety domain for `prepNodeSeedInnerProg`. -/
@[expose] def PrepNodeSeedInnerPre (w : ℕ) (d : NodeSeedStepArgs) (s : Memory.State) : Prop :=
  1 < w ∧ d.cfg.sc.w = w ∧ Fits w 6 ∧ Fits w (d.j + 1) ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩ s ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   let dNext := (Memory.spec 0).clientResult s
     (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
       d.cfg.sc.w, d.j + 1⟩)
   BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
   res.desc.idBits / 4 < w ∧
   Fits w (2 ^ (res.desc.idBits / 4) * d.cfg.ptrBits + w) ∧
   Fits w (packedWords (2 ^ (res.desc.idBits / 4)) d.cfg.ptrBits w) ∧
   res.desc.branchBits < w ∧
   Fits w (6 * d.cfg.descFieldBits + 1) ∧
   Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepNodeSeedInnerProg`. -/
theorem realizes_prepNodeSeedInner :
    Realizes .exact prepNodeSeedInnerProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedInnerPre (fun _ _ => 127) := by
  unfold prepNodeSeedInnerProg
  refine (realizes_tripleParts assembleNS rfl encode_assembleNS
    realizes_prepNodeSeedPartA realizes_prepNSInnerPartB realizes_prepNSInnerPartC).consequence_work
    (fun w d s _ _ _ h => ?_) (fun _ _ _ _ _ _ _ => by decide)
  dsimp only
  rw [clientState_prepNodeSeedPartA, clientState_prepNSInnerPartB]
  obtain ⟨hw1, hw_eq, hf6, hfj, hrm, hnx, hbc, hrad, hmul, hpw, hbb, hfst, hfit, hfnb, hfid⟩ := h
  have hf4 : Fits w 4 := Fits.of_le hf6 (by decide)
  exact ⟨⟨hw1, hw_eq, hf4, hrm, hfnb, hrad, hmul, hpw⟩,
    ⟨Nat.zero_lt_of_lt hw1, hfj, hrm, hnx, hbc, hbb, hfnb, hfid⟩,
    ⟨Nat.zero_lt_of_lt hw1, hf6, hfj, hrm, hnx, hbb, hfst, hfit, hfnb⟩⟩

/-- Unified `Memory.Prog` building `NodeSeedTrialInput` for leaf level `j = depth`. -/
def prepNodeSeedLeafProg (d : NodeSeedStepArgs) : Memory.Prog NodeSeedTrialInput := do
  let a ← prepNodeSeedPartAProg d
  let b ← prepNSLeafPartBProg d
  let c ← prepNSLeafPartCProg d
  pure (assembleNS a b c)

/-- Safety domain for `prepNodeSeedLeafProg`. -/
@[expose] def PrepNodeSeedLeafPre (w : ℕ) (d : NodeSeedStepArgs) (s : Memory.State) : Prop :=
  1 < w ∧ d.cfg.sc.w = w ∧ Fits w 6 ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   res.desc.idBits / 4 < w ∧
   Fits w (2 ^ (res.desc.idBits / 4) * d.cfg.ptrBits + w) ∧
   Fits w (packedWords (2 ^ (res.desc.idBits / 4)) d.cfg.ptrBits w) ∧
   Fits w (6 * d.cfg.descFieldBits + 1) ∧
   Fits w (d.cfg.workSubtreeItemsOff + d.lo * (6 * d.cfg.descFieldBits + 1)) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepNodeSeedLeafProg`. -/
theorem realizes_prepNodeSeedLeaf :
    Realizes .exact prepNodeSeedLeafProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedLeafPre (fun _ _ => 127) := by
  unfold prepNodeSeedLeafProg
  refine (realizes_tripleParts assembleNS rfl encode_assembleNS
    realizes_prepNodeSeedPartA realizes_prepNSLeafPartB realizes_prepNSLeafPartC).consequence_work
    (fun w d s _ _ _ h => ?_) (fun _ _ _ _ _ _ _ => by decide)
  have hstB : (Memory.spec 0).clientState s (prepNSLeafPartBProg d) = s := by
    dsimp only [prepNSLeafPartBProg, mkNodeBucketCntProg]
    rw [StateTransitionSpec.clientState_bind]
    rfl
  dsimp only
  rw [clientState_prepNodeSeedPartA, hstB]
  obtain ⟨hw1, hw_eq, hf6, hrm, hrad, hmul, hpw, hfst, hfit, hfnb⟩ := h
  have hf4 : Fits w 4 := Fits.of_le hf6 (by decide)
  exact ⟨⟨hw1, hw_eq, hf4, hrm, hfnb, hrad, hmul, hpw⟩, Nat.zero_lt_of_lt hw1,
    ⟨Nat.zero_lt_of_lt hw1, hf6, hrm, hfst, hfit, hfnb⟩⟩

private structure RouteSlicePartA where
  buf : ItemBufEnv
  cnt : BucketCntEnv
  lo : ℕ
  len : ℕ
  isLvlOne : ℕ
  remPrev : ℕ
  baseChild : ℕ
  branchBits : ℕ
  maskBranch : ℕ
  idBitsSucc : ℕ
  maskIdSucc : ℕ
  deriving DecidableEq

private word_enc_structure encRouteSlicePartA : RouteSlicePartA where
  buf : encItemBufEnv, cnt : encBucketCntEnv, lo : wordWords, len : wordWords,
  isLvlOne : wordWords, remPrev : wordWords, baseChild : wordWords, branchBits : wordWords,
  maskBranch : wordWords, idBitsSucc : wordWords, maskIdSucc : wordWords

private instance : WordEncoding RouteSlicePartA := ⟨19, encRouteSlicePartA⟩

private structure RouteSlicePartC where
  rp : RouterEvalParams
  tgtBitOff : ℕ
  ptrBits : ℕ
  deriving DecidableEq

private word_enc_structure encRouteSlicePartC : RouteSlicePartC where
  rp : encRouterEvalParams, tgtBitOff : wordWords, ptrBits : wordWords

private instance : WordEncoding RouteSlicePartC := ⟨20, encRouteSlicePartC⟩

private def assembleRt (a : RouteSlicePartA) (tp : TrinomialEvalParams) (c : RouteSlicePartC) :
    RouteNodeSliceEnv where
  route :=
    { buf := a.buf, cnt := a.cnt, lo := a.lo, len := a.len, isLvlOne := a.isLvlOne,
      remPrev := a.remPrev, baseChild := a.baseChild, branchBits := a.branchBits,
      maskBranch := a.maskBranch, idBitsSucc := a.idBitsSucc, maskIdSucc := a.maskIdSucc,
      tp := tp, rp := c.rp }
  tgtBitOff := c.tgtBitOff
  ptrBits := c.ptrBits

private theorem encode_assembleRt (a : RouteSlicePartA) (tp : TrinomialEvalParams)
    (c : RouteSlicePartC) (i : Fin (WordEncoding.width RouteNodeSliceEnv)) :
    WordEncoding.encode (assembleRt a tp c) i =
      if hA : i.val < 19 then WordEncoding.encode a ⟨i.val, hA⟩
      else if hB : i.val < 19 + 10 then
        WordEncoding.encode tp ⟨i.val - 19, by
          have : WordEncoding.width TrinomialEvalParams = 10 := rfl
          omega⟩
      else WordEncoding.encode c ⟨i.val - (19 + 10), by
          have : WordEncoding.width RouteNodeSliceEnv = 49 := rfl
          have : WordEncoding.width RouteSlicePartC = 20 := rfl
          have := i.isLt
          omega⟩ := by
  revert i
  intro (i : Fin 49)
  change encRouteNodeSliceEnv (assembleRt a tp c) i = _
  dsimp only [WordEncoding.encode]
  let f := encRouteNodeSliceEnv (assembleRt a tp c)
  let m := encRouteItemsEnv (assembleRt a tp c).route
  have hrt (j : Fin 47) : f ⟨j.val, by omega⟩ = m j := encRouteNodeSliceEnv_route _ j
  split_ifs with hA hB
  · by_cases h5 : i.val < 5
    · exact (hrt ⟨i.val, by omega⟩).trans
        ((encRouteItemsEnv_buf _ ⟨i.val, h5⟩).trans (encRouteSlicePartA_buf a ⟨i.val, h5⟩).symm)
    · by_cases h10 : i.val < 10
      · exact enc_slice_eq f m (encRouteSlicePartA a) (encBucketCntEnv a.cnt) 5 0 i (by omega)
          (by omega) (by omega) hA (hrt ⟨i.val, by omega⟩) (encRouteItemsEnv_cnt _ ⟨i.val - 5,
            by omega⟩) (encRouteSlicePartA_cnt a ⟨i.val - 5, by omega⟩) (by omega)
          ((Fin.val_castAdd _ _).trans ((Fin.val_natAdd _ _).trans
            (show 5 + (i.val - 5) = i.val - 0 by omega)))
      · rcases i with ⟨k, hk⟩
        dsimp only at *
        have : 10 ≤ k := by omega
        interval_cases k
        · exact (encRouteNodeSliceEnv_coord_10 _).trans (encRouteSlicePartA_coord_10 _).symm
        · exact (encRouteNodeSliceEnv_coord_11 _).trans (encRouteSlicePartA_coord_11 _).symm
        · exact (encRouteNodeSliceEnv_coord_12 _).trans (encRouteSlicePartA_coord_12 _).symm
        · exact (encRouteNodeSliceEnv_coord_13 _).trans (encRouteSlicePartA_coord_13 _).symm
        · exact (encRouteNodeSliceEnv_coord_14 _).trans (encRouteSlicePartA_coord_14 _).symm
        · exact (encRouteNodeSliceEnv_coord_15 _).trans (encRouteSlicePartA_coord_15 _).symm
        · exact (encRouteNodeSliceEnv_coord_16 _).trans (encRouteSlicePartA_coord_16 _).symm
        · exact (encRouteNodeSliceEnv_coord_17 _).trans (encRouteSlicePartA_coord_17 _).symm
        · exact (encRouteNodeSliceEnv_coord_18 _).trans (encRouteSlicePartA_coord_18 _).symm
  · exact enc_slice_same_off f m (encTrinomialEvalParams tp) (encTrinomialEvalParams tp) 19 i
      (by omega) (by omega) (by omega) (by omega)
      (hrt ⟨i.val, by omega⟩) (encRouteItemsEnv_tp _ ⟨i.val - 19, by omega⟩) rfl (by omega)
  · by_cases h47 : i.val < 47
    · exact enc_slice_same_off f m (encRouteSlicePartC c) (encRouterEvalParams c.rp) 29 i
        (by omega) (by omega) (by omega) (by omega)
        (hrt ⟨i.val, by omega⟩) (encRouteItemsEnv_rp _ ⟨i.val - 29, by omega⟩)
        (encRouteSlicePartC_rp c ⟨i.val - 29, by omega⟩) (by omega)
    · exact fin_pair_coord_eq (f := f) (g := encRouteSlicePartC c) 47 48 18 19 (by omega) i.isLt
        rfl rfl rfl (encRouteNodeSliceEnv_coord_47 _) (encRouteSlicePartC_coord_18 _)
        (encRouteNodeSliceEnv_coord_48 _) (encRouteSlicePartC_coord_19 _)

private def prepRtPartAProg (d : RouteSliceStepArgs) : Memory.Prog RouteSlicePartA := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let dNext ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩
  let remPrev ←
    if d.j = 1 then pure 0
    else do
      let dPrev ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
        d.cfg.sc.w, d.j - 1⟩
      pure dPrev.remBits
  let buf : ItemBufEnv :=
    { w := d.cfg.sc.w, streamBase := d.cfg.sc.streamBase,
      itemsBitOff := d.cfg.workSubtreeItemsOff, fieldBits := d.cfg.descFieldBits,
      stride := 6 * d.cfg.descFieldBits + 1 }
  let cnt ← mkNodeBucketCntProg d.cfg 1 dj.branchBits
  let isLvlOne := if d.j = 1 then 1 else 0
  let baseChild := d.curNode <<< dj.branchBits
  let maskBranch := (1 <<< dj.branchBits) - 1
  let maskIdSucc := (1 <<< dNext.idBits) - 1
  pure
    { buf := buf, cnt := cnt, lo := d.lo, len := d.lenR, isLvlOne := isLvlOne,
      remPrev := remPrev, baseChild := baseChild, branchBits := dj.branchBits,
      maskBranch := maskBranch, idBitsSucc := dNext.idBits, maskIdSucc := maskIdSucc }

private theorem realizes_prepRtPartA :
    Realizes .exact prepRtPartAProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        0 < w ∧ 1 ≤ d.j ∧ Fits w 6 ∧ Fits w (d.j + 1) ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
          d.cfg.sc.w, d.j + 1⟩ s ∧
        (d.j ≠ 1 → LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
          d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩ s) ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        let dNext := (Memory.spec 0).clientResult s
          (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
            d.cfg.sc.w, d.j + 1⟩)
        res.desc.branchBits < w ∧
        dNext.idBits < w ∧
        Fits w (6 * d.cfg.descFieldBits + 1) ∧
        Fits w (d.curNode * 2 ^ res.desc.branchBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_readLevelDescGen]
  all_goals
    obtain ⟨hw, h1, hf6, hfj, hrm_p, hnx_p, hpPrev, hbb_w, hid_w, hfst, hfbc⟩ := h
    try rw [clientState_resolveSeedBase] at *
    try rw [(readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩ s).1] at *
    dsimp only [mkNodeBucketCntProg, Fits] at *
    have hbb0 := Nat.two_pow_pos ((Memory.spec 0).clientResult s
      (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)).desc.branchBits
    have hid0 := Nat.two_pow_pos ((Memory.spec 0).clientResult s (readLevelDescGenProg
      ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩)).idBits
    have hbb := Nat.pow_lt_pow_right Nat.one_lt_two hbb_w
    have hid := Nat.pow_lt_pow_right Nat.one_lt_two hid_w
    try rw [Nat.shiftLeft_eq]
    try rw [one_mul]
    first | exact hrm_p | exact hnx_p | exact hpPrev (by assumption) |
      exact Nat.one_lt_two_pow hw.ne' | exact hfbc | omega

private theorem clientState_prepRtPartA (d : RouteSliceStepArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (prepRtPartAProg d) = s := by
  dsimp only [prepRtPartAProg]
  rw [StateTransitionSpec.clientState_bind, clientState_resolveSeedBase,
    StateTransitionSpec.clientState_bind, (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase,
      d.cfg.descBaseOff, d.cfg.descFieldBits, d.cfg.sc.w, d.j + 1⟩ s).1]
  by_cases hj : d.j = 1
  · rw [ite_eq_left hj, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientState_bind]
    rfl
  · rw [ite_eq_right hj, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
        d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩ s).1,
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_bind]
    rfl

private def prepRtPartBProg (d : RouteSliceStepArgs) : Memory.Prog TrinomialEvalParams := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  buildIdTriProg ⟨d.cfg.sc, dj.triIdCeff, dj.triIdHalfLimbs, dj.idBits, nodeBitOff⟩

private theorem realizes_prepRtPartB :
    Realizes .exact prepRtPartBProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        1 < w ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_buildIdTri]
  all_goals
    obtain ⟨hw1, hrm_p, hfnb⟩ := h
    first | exact hw1 | exact hrm_p | exact hfnb

private theorem clientState_prepRtPartB (d : RouteSliceStepArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (prepRtPartBProg d) = s := by
  dsimp only [prepRtPartBProg]
  rw [StateTransitionSpec.clientState_bind, clientState_resolveSeedBase]
  rfl

private def prepRtPartCProg (d : RouteSliceStepArgs) : Memory.Prog RouteSlicePartC := do
  let res ← resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩
  let dj := res.desc
  let nodeBitOff := res.seedBaseOff + d.curNode * dj.nodeHashSeedBits
  let rp ← buildStepRouterProg ⟨d.cfg.sc, dj.toStepParent, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.j, nodeBitOff, dj.idSeedBits⟩
  pure { rp := rp, tgtBitOff := d.cfg.workRadixArrOff, ptrBits := d.cfg.ptrBits }

private theorem realizes_prepRtPartC :
    Realizes .exact prepRtPartCProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        0 < w ∧ Fits w (d.j + 1) ∧
        ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
        LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
          d.cfg.sc.w, d.j + 1⟩ s ∧
        let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
        let dNext := (Memory.spec 0).clientResult s
          (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
            d.cfg.sc.w, d.j + 1⟩)
        BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits) ∧
        Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))
      (fun _ _ => 0) := by
  realize [realizes_resolveSeedBase, realizes_buildStepRouter]
  all_goals
    obtain ⟨hw, hfj, hrm_p, hnx_p, hbc_p, hfnb, hfid⟩ := h
    try rw [clientState_resolveSeedBase] at *
    first | exact hrm_p | exact hnx_p | exact hbc_p | exact hw | exact hfj | exact hfnb | exact hfid

/-- Unified `Memory.Prog` building `RouteNodeSliceEnv` for inner level `1 ≤ j < depth`. -/
def prepRouteNodeSliceProg (d : RouteSliceStepArgs) :
    Memory.Prog RouteNodeSliceEnv := do
  let a ← prepRtPartAProg d
  let b ← prepRtPartBProg d
  let c ← prepRtPartCProg d
  pure (assembleRt a b c)

/-- Safety domain for `prepRouteNodeSliceProg`. -/
@[expose] def PrepRouteNodeSlicePre (w : ℕ) (d : RouteSliceStepArgs) (s : Memory.State) : Prop :=
  1 < w ∧ 1 ≤ d.j ∧ Fits w 6 ∧ Fits w (d.j + 1) ∧
  ResolveSeedBasePre w ⟨d.cfg, d.j, d.useAlt⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j + 1⟩ s ∧
  (d.j ≠ 1 → LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j - 1⟩ s) ∧
  (let res := (Memory.spec 0).clientResult s (resolveSeedBaseProg ⟨d.cfg, d.j, d.useAlt⟩)
   let dNext := (Memory.spec 0).clientResult s
     (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
       d.cfg.sc.w, d.j + 1⟩)
   BuildStepCoordPre w ⟨d.cfg.sc, res.desc.toStepParent, dNext.toStepChild, 0, 0, 0, 0⟩ s ∧
   res.desc.branchBits < w ∧
   dNext.idBits < w ∧
   Fits w (6 * d.cfg.descFieldBits + 1) ∧
   Fits w (d.curNode * 2 ^ res.desc.branchBits) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits) ∧
   Fits w (res.seedBaseOff + d.curNode * res.desc.nodeHashSeedBits + res.desc.idSeedBits))

/-- Parameter-free `Realizes .exact` certificate for `prepRouteNodeSliceProg`. -/
theorem realizes_prepRouteNodeSlice :
    Realizes .exact prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 101) := by
  unfold prepRouteNodeSliceProg
  refine (realizes_tripleParts assembleRt rfl encode_assembleRt
    realizes_prepRtPartA realizes_prepRtPartB realizes_prepRtPartC).consequence_work
    (fun w d s _ _ _ h => ?_) (fun _ _ _ _ _ _ _ => by decide)
  dsimp only
  rw [clientState_prepRtPartA, clientState_prepRtPartB]
  obtain ⟨hw1, h1, hf6, hfj, hrm, hnx, hpr, hbc, hbb, hid, hfst, hfbc, hfnb, hfid⟩ := h
  exact ⟨⟨Nat.zero_lt_of_lt hw1, h1, hf6, hfj, hrm, hnx, hpr, hbb, hid, hfst, hfbc⟩,
    ⟨hw1, hrm, hfnb⟩,
    ⟨Nat.zero_lt_of_lt hw1, hfj, hrm, hnx, hbc, hfnb, hfid⟩⟩

/-! ## Section 3: Slice-Scan `Code.loop` (`O(lenR + 1)` Deterministic Step) -/

/-- Compiled `Code .exact r` scanning `hi` forward from `lo` while `checkCode` sets `rFlag = 1`,
returning the slice end in `rHi` and `lenR = hi - lo` in `rLenR`. -/
@[expose] def scanSliceCode {r : ℕ}
    (r1 rLo rHi rLenR rFlag : Fin r) (checkCode : Code .exact r) : Code .exact r :=
  .seq (.op (.copy rHi rLo))
    (.seq checkCode
      (.seq (.loop (.eq rFlag r1)
              (.seq (.op (.exactBin .add rHi rHi r1)) checkCode))
        (.op (.exactBin .sub rLenR rHi rLo))))

/-- `scanSliceCode` is width-free whenever `checkCode` is width-free. -/
theorem scanSliceCode_not_readsWidth {r : ℕ}
    {r1 rLo rHi rLenR rFlag : Fin r} {checkCode : Code .exact r}
    (h : ¬ checkCode.ReadsWidth) :
    ¬ (scanSliceCode r1 rLo rHi rLenR rFlag checkCode).ReadsWidth := by
  simp only [scanSliceCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
  exact ⟨False.elim, h, ⟨⟨by decide, h⟩, by decide⟩⟩

private theorem bounded_set {r w v : ℕ} {z : Data r} (r0 : Fin r) (hb : z.Bounded w)
    (hv : Fits w v) : (z.set r0 v).Bounded w := by
  refine ⟨fun i => ?_, hb.2⟩
  by_cases h : i = r0
  · subst h
    simp only [Data.set_regs, Function.update_self]
    exact hv
  · simp only [Data.set_regs, Function.update_of_ne h]
    exact hb.1 i

private theorem scanSliceCode_loop {r w T_chk lo hiEnd : ℕ}
    {r1 rLo rHi rLenR rFlag : Fin r} {checkCode : Code .exact r}
    {S_mod : Fin r → Prop} {mem0 : ℕ → ℕ} {regs0 : Fin r → ℕ}
    (hfit_hi : Fits w hiEnd)
    (h1_ne_hi : r1 ≠ rHi) (hlo_ne_hi : rLo ≠ rHi)
    (hmod_1 : ¬ S_mod r1) (hmod_lo : ¬ S_mod rLo) (hmod_hi : ¬ S_mod rHi)
    (hchk : ∀ z : Data r, z.Bounded w → z.mem = mem0 →
      z.regs r1 = 1 → z.regs rLo = lo → lo ≤ z.regs rHi → z.regs rHi ≤ hiEnd →
      (∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → z.regs i = regs0 i) →
      ∃ z' : Data r,
        ExecWithin w checkCode z z' T_chk ∧
        z'.Bounded w ∧ z'.mem = z.mem ∧
        z'.regs rFlag = (if z.regs rHi < hiEnd then 1 else 0) ∧
        ∀ i, ¬ S_mod i → z'.regs i = z.regs i) :
    ∀ rem cur, cur + rem = hiEnd → lo ≤ cur →
      ∀ z : Data r, z.Bounded w → z.mem = mem0 →
        z.regs r1 = 1 → z.regs rLo = lo → z.regs rHi = cur →
        z.regs rFlag = (if cur < hiEnd then 1 else 0) →
        (∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → z.regs i = regs0 i) →
        ∃ z' : Data r,
          ExecWithin w (.loop (.eq rFlag r1)
            (.seq (.op (.exactBin .add rHi rHi r1)) checkCode)) z z'
            ((T_chk + 3) * rem + 2) ∧
          z'.Bounded w ∧ z'.mem = mem0 ∧
          z'.regs r1 = 1 ∧ z'.regs rLo = lo ∧ z'.regs rHi = hiEnd ∧
          ∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → z'.regs i = regs0 i := by
  intro rem
  induction rem with
  | zero =>
    intro cur hcur _ z hzb hzm hz1 hzlo hzhi hzfl hzfr
    have hce : cur = hiEnd := by omega
    subst hce
    have hnh : ¬ (Cond.eq rFlag r1).Holds z := by
      simp only [Cond.Holds, hzfl, lt_irrefl, ↓reduceIte, hz1]
      exact Nat.zero_ne_one
    exact ⟨z, (ExecWithin.loop_exit hnh).mono (by omega), hzb, hzm, hz1, hzlo, hzhi, hzfr⟩
  | succ rem ih =>
    intro cur hcur _ z hzb hzm hz1 hzlo hzhi hzfl hzfr
    have hlt : cur < hiEnd := by omega
    have hh : (Cond.eq rFlag r1).Holds z := by
      simp only [Cond.Holds, hzfl, hlt, ↓reduceIte, hz1]
    have hfit_succ : Fits w (cur + 1) := Fits.of_le hfit_hi (by omega)
    have hadd_eval : (Op.exactBin .add rHi rHi r1).eval w z = some (z.set rHi (cur + 1)) := by
      rw [Op.eval_exactBin, hzhi, hz1]
      exact Data.put_of_fits hfit_succ
    set z_a := z.set rHi (cur + 1)
    have hza_b : z_a.Bounded w := bounded_set rHi hzb hfit_succ
    have hza_1 : z_a.regs r1 = 1 := by
      simp only [z_a, Data.set_regs, Function.update_of_ne h1_ne_hi, hz1]
    have hza_lo : z_a.regs rLo = lo := by
      simp only [z_a, Data.set_regs, Function.update_of_ne hlo_ne_hi, hzlo]
    have hza_hi : z_a.regs rHi = cur + 1 := by simp only [z_a, Data.set_regs, Function.update_self]
    obtain ⟨z_c, hexc, hzc_b, hzc_m, hzc_fl, hzc_fr⟩ :=
      hchk z_a hza_b hzm hza_1 hza_lo (hza_hi.symm ▸ (by omega : lo ≤ cur + 1))
        (hza_hi.symm ▸ hlt)
        (fun i hih hil hsm => by
          simp only [z_a, Data.set_regs, Function.update_of_ne hih]
          exact hzfr i hih hil hsm)
    obtain ⟨z_end, hex_end, hze_b, hze_m, hze_1, hze_lo, hze_hi, hze_fr⟩ :=
      ih (cur + 1) (by omega) (by omega) z_c hzc_b (hzc_m.trans hzm)
        ((hzc_fr r1 hmod_1).trans hza_1) ((hzc_fr rLo hmod_lo).trans hza_lo)
        ((hzc_fr rHi hmod_hi).trans hza_hi) (by rw [hzc_fl, hza_hi])
        (fun i hih hil hsm => by
          rw [hzc_fr i hsm]
          simp only [z_a, Data.set_regs, Function.update_of_ne hih]
          exact hzfr i hih hil hsm)
    refine ⟨z_end, ?_, hze_b, hze_m, hze_1, hze_lo, hze_hi, hze_fr⟩
    have hbody := (ExecWithin.op hadd_eval).seq hexc
    exact (ExecWithin.loop_iter hh hbody hex_end).mono (by
      rw [Nat.mul_succ]
      omega)

/-- Linear-time deterministic execution of `scanSliceCode`: when `checkCode` sets `rFlag = 1`
for `hi ∈ [lo, hiEnd)` and `0` at `hi = hiEnd`, `scanSliceCode` terminates in
`≤ (T_chk + 3) * (hiEnd - lo + 1) + 4` steps with `rHi = hiEnd`, `rLenR = hiEnd - lo`, and memory
and non-scan registers preserved. -/
theorem execWithin_scanSliceCode {r w T_chk lo hiEnd : ℕ}
    {r1 rLo rHi rLenR rFlag : Fin r} {checkCode : Code .exact r}
    {S_mod : Fin r → Prop} {x₀ : Data r}
    (hlo_hi : lo ≤ hiEnd) (hfit_hi : Fits w hiEnd)
    (h1_ne_hi : r1 ≠ rHi) (hlo_ne_hi : rLo ≠ rHi) (hhi_ne_lenR : rHi ≠ rLenR)
    (hmod_1 : ¬ S_mod r1) (hmod_lo : ¬ S_mod rLo) (hmod_hi : ¬ S_mod rHi)
    (hx_b : x₀.Bounded w) (hx_1 : x₀.regs r1 = 1) (hx_lo : x₀.regs rLo = lo)
    (hchk : ∀ z : Data r, z.Bounded w → z.mem = x₀.mem →
      z.regs r1 = 1 → z.regs rLo = lo → lo ≤ z.regs rHi → z.regs rHi ≤ hiEnd →
      (∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → z.regs i = x₀.regs i) →
      ∃ z' : Data r,
        ExecWithin w checkCode z z' T_chk ∧
        z'.Bounded w ∧ z'.mem = z.mem ∧
        z'.regs rFlag = (if z.regs rHi < hiEnd then 1 else 0) ∧
        ∀ i, ¬ S_mod i → z'.regs i = z.regs i) :
    ∃ y : Data r,
      ExecWithin w (scanSliceCode r1 rLo rHi rLenR rFlag checkCode) x₀ y
        ((T_chk + 3) * (hiEnd - lo + 1) + 4) ∧
      y.Bounded w ∧ y.mem = x₀.mem ∧
      y.regs rHi = hiEnd ∧ y.regs rLenR = hiEnd - lo ∧
      ∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → y.regs i = x₀.regs i := by
  have hcopy_eval : (Op.copy (B := .exact) rHi rLo).eval w x₀ = some (x₀.set rHi lo) := by
    simp only [Op.eval, hx_lo]
  set x₁ := x₀.set rHi lo
  have hx₁_b : x₁.Bounded w := bounded_set rHi hx_b (Fits.of_le hfit_hi hlo_hi)
  have hx₁_1 : x₁.regs r1 = 1 := by
    simp only [x₁, Data.set_regs, Function.update_of_ne h1_ne_hi, hx_1]
  have hx₁_lo : x₁.regs rLo = lo := by
    simp only [x₁, Data.set_regs, Function.update_of_ne hlo_ne_hi, hx_lo]
  have hx₁_hi : x₁.regs rHi = lo := by simp only [x₁, Data.set_regs, Function.update_self]
  obtain ⟨x₂, hex₂, hx₂_b, hx₂_m, hx₂_fl, hx₂_fr⟩ :=
    hchk x₁ hx₁_b rfl hx₁_1 hx₁_lo (hx₁_hi ▸ le_rfl) (hx₁_hi ▸ hlo_hi)
      (fun i hih _ _ => by simp only [x₁, Data.set_regs, Function.update_of_ne hih])
  obtain ⟨x₃, hex₃, hx₃_b, hx₃_m, _, hx₃_lo, hx₃_hi, hx₃_fr⟩ :=
    scanSliceCode_loop hfit_hi h1_ne_hi hlo_ne_hi hmod_1 hmod_lo hmod_hi hchk (hiEnd - lo) lo
      (by omega) le_rfl x₂ hx₂_b hx₂_m ((hx₂_fr r1 hmod_1).trans hx₁_1)
      ((hx₂_fr rLo hmod_lo).trans hx₁_lo) ((hx₂_fr rHi hmod_hi).trans hx₁_hi)
      (by rw [hx₂_fl, hx₁_hi])
      (fun i hih _ hsm => by
        rw [hx₂_fr i hsm]
        simp only [x₁, Data.set_regs, Function.update_of_ne hih])
  have hfit_sub : Fits w (hiEnd - lo) := Fits.of_le hfit_hi (Nat.sub_le _ _)
  have hsub_eval : (Op.exactBin .sub rLenR rHi rLo).eval w x₃ =
      some (x₃.set rLenR (hiEnd - lo)) := by
    rw [Op.eval_exactBin, hx₃_hi, hx₃_lo, BinOp.evalExact, ite_eq_left hlo_hi]
    exact Data.put_of_fits hfit_sub
  refine ⟨x₃.set rLenR (hiEnd - lo), ?_, bounded_set rLenR hx₃_b hfit_sub, hx₃_m, ?_, ?_, ?_⟩
  · exact ((ExecWithin.op hcopy_eval).seq
      (hex₂.seq (hex₃.seq (ExecWithin.op hsub_eval)))).mono (by
        rw [Nat.mul_add, Nat.mul_one]
        omega)
  · simp only [Data.set_regs, Function.update_of_ne hhi_ne_lenR, hx₃_hi]
  · simp only [Data.set_regs, Function.update_self]
  · intro i hih hil hsm
    simp only [Data.set_regs, Function.update_of_ne hil]
    exact hx₃_fr i hih hil hsm

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let cfg := toSubtreeLoopCfg tl
      ∃ (s : Memory.State),
        CheckItemNodeEqPre w ⟨cfg, 0, 0, 0⟩ s ∧
        Memory.FramedTriple w s (checkItemNodeEqProg ⟨cfg, 0, 0, 0⟩) 2 ∅ (fun r t =>
          t = s ∧ r = 0) ∧
        (LevelDescTableRep P (canonicalLayoutOffsets P) cfg.sc.streamBase cfg.descBaseOff
            cfg.descFieldBits w P.cap s.mem →
          ReadSubtreeLevelSpanPre w ⟨cfg, 0, 0, 0⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 0⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 1⟩ s) ∧
        ∃ (x₀ y : Data 5),
          ExecWithin w (scanSliceCode 0 1 2 3 4 (.op (.copy 4 1))) x₀ y 8 ∧
          y.regs 2 = 0 ∧ y.regs 3 = 0 := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos hL4)
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L 2, pow_one]
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L, le_rfl,
      Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩
  let P := canonicalSchedule h
  let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w 0)
  have hfb := canonical_descFieldBits_bounds h (le_refl (2 ^ (2 * L)))
  obtain ⟨_, hfit_tb, htot_space⟩ := fits_layoutTotalBits_and_space h (w := w) le_rfl
    (h2L.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  let s : Memory.State := ⟨fun _ => 0, cfg.sc.streamBase + packedWords (layoutTotalBits h) 1 w⟩
  have hchk : CheckItemNodeEqPre w ⟨cfg, 0, 0, 0⟩ s :=
    ⟨layoutTotalBits h, rfl, by omega, hfb.1, hfb.2, Nat.two_pow_pos w, Nat.two_pow_pos w,
      Nat.two_pow_pos w, fun h0 => absurd h0 (Nat.not_lt_zero _), hfit_tb,
      (lt_of_le_of_lt (Nat.add_le_add_right (by
        dsimp only [cfg, canonicalTreeLayout, toSubtreeLoopCfg,
          DfsProbe.mkCanonicalDfsEnv, mkCanonicalScalars, totalSpaceWords]
        omega) _) htot_space).trans (validRegime_eight_mul_n_mul_w_lt_two_pow h le_rfl), le_rfl⟩
  let x₀ : Data 5 := ⟨fun i => if i = 0 then 1 else 0, fun _ => 0⟩
  have hx₀_b : x₀.Bounded w := ⟨fun i => show Fits w (if i = 0 then 1 else 0) from if hi : i = 0
    then (ite_eq_left hi).symm ▸ Nat.one_lt_two_pow (by omega)
    else (ite_eq_right hi).symm ▸ Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  obtain ⟨y, hy_ex, _, _, hy2, hy3, _⟩ := execWithin_scanSliceCode (r1 := 0) (rLo := 1)
    (rHi := 2) (rLenR := 3) (rFlag := 4) (checkCode := .op (.copy 4 1)) (S_mod := (· = (4 : Fin 5)))
    le_rfl (Nat.two_pow_pos w) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hx₀_b rfl rfl fun z hzb _ _ hz1 _ hz2 _ => ⟨z.set 4 (z.regs 1),
      ExecWithin.op (by simp only [Op.eval]), bounded_set 4 hzb (hz1.symm ▸ Nat.two_pow_pos w),
      rfl, by rw [ite_eq_right (by omega), Data.set_regs, Function.update_self, hz1],
      fun i hi => by simp only [Data.set_regs, Function.update_of_ne hi]⟩
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, s, hchk, (checkItemNodeEq_framedTriple hchk).mono
    le_rfl fun r t ⟨ht, hr⟩ => ⟨ht, by rw [hr, ite_eq_right fun hp => Nat.not_lt_zero 0 hp.1]⟩,
    fun hrep => ?_, x₀, y, hy_ex, hy2, hy3⟩
  have hreg := seedRegion_le_waitRegion P
  have hfb_lt : forestBitOffOf P < layoutTotalBits h := forestBitOff_lt_layoutTotalBits h
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
    workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
    workRadixCntOffOf, workRadixTmpOffOf] at hfb_lt
  have hsl := (seedBaseOffOf_add_levelSeedSliceBits_le P 1).2
  have hdesc_bd : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ layoutTotalBits h :=
    by omega
  have halt_bd : altSeedBaseOffOf P 1 ≤ layoutTotalBits h := by omega
  let hs (u : ℕ) := resolveSeedBase_spec (P := P) (w := w) (d := ⟨cfg, 1, u⟩) rfl (by omega)
    hfb.1 hfb.2 rfl hrep hdesc_bd halt_bd hfit_tb le_rfl (Nat.one_le_of_lt P.two_le_depth)
  exact ⟨(readSubtreeLevelSpan_spec (P := P) (w := w) (d := ⟨cfg, 0, 0, 0⟩) rfl (by omega)
    hfb.1 hfb.2 rfl hrep hdesc_bd hfit_tb le_rfl le_rfl (Nat.zero_le _) (P.numNodes_pos 0)
    (P.numNodes_zero.symm ▸ Nat.one_lt_two_pow (by omega))).1, (hs 0).1, (hs 1).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
end
