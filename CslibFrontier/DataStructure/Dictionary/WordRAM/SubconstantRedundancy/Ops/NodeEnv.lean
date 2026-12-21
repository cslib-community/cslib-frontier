/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Runtime Node Environment Builders and Split-Leaf Header Staging/Commit

Word-RAM environment builders and split-leaf header staging/commit subroutines (`#5349`,
[LiLiangYuZhou2024], `arXiv:2310.20536v1`, Sections 5.3 and 5.6) over `Ops.Frame`, `Ops.Ready`,
`DfsLevelDesc`, and `Layout`:
1. `buildNodeInnerEnvGenProg` (`cost ≤ 48`, `∅`): inner-node `InnerTableEnv` (`2 ≤ ℓ < depth`).
2. `buildNodeWaitEnvGenProg` (`cost ≤ 144`, `∅`): waiting-list `WaitListEnv` (`2 ≤ ℓ ≤ depth`).
3. `stageLeafHdrEnvGenProg` (`cost ≤ 10`) / `commitLeafHdrEnvGenProg` (`cost ≤ 12`):
   `leafSubOffEnv`, header staging at `workTmpHdrOff`, and split writeback.

## Main definitions
* `InnerEnvParams`, `encInnerEnvParams`, `innerParamsOf`, `innerEnvOfDesc`,
  `buildNodeInnerEnvGenProg`, `BuildNodeInnerEnvPre`
* `WaitEnvParams`, `encWaitEnvParams`, `waitParamsOf`, `readDescIdBitsGenProg`,
  `readWaitEndOffGenProg`, `ReadWaitEndOffPre`, `waitEnvOfDesc`, `buildNodeWaitEnvGenProg`,
  `BuildNodeWaitEnvPre`
* `LeafHdrEnv`, `encLeafHdrEnv`, `leafHdrEnvOf`, `leafSubOffEnv`, `leafSubOffEnvGenProg`,
  `LeafSubOffEnvPre`, `stageLeafHdrEnvGenProg`, `StageLeafHdrEnvPre`, `commitLeafHdrEnvGenProg`,
  `CommitLeafHdrEnvPre`

## Main results
* `realizes_buildNodeInnerEnvGen`, `buildNodeInnerEnvGenProg_framedTriple`,
  `buildNodeInnerEnv_canonical_spec`, `realizes_buildNodeWaitEnvGen`,
  `buildNodeWaitEnvGenProg_framedTriple`, `buildNodeWaitEnv_canonical_spec`,
  `realizes_leafSubOffEnvGen`, `leafSubOffEnvGenProg_framedTriple`, `realizes_stageLeafHdrEnvGen`,
  `stageLeafHdrEnvGenProg_framedTriple`, `realizes_commitLeafHdrEnvGen`,
  `commitLeafHdrEnvGenProg_framedTriple`, `stageLeaf_canonical_spec`

## Implementation notes
Helper `_state_and_cost` and sub-program `FramedTriple` lemmas support downstream callers.

## References
* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability Cslib.Tactic
open Finset

/-! ## Shared Canonical Layout and Framing Helpers -/

private theorem sum_range_add_le (f : ℕ → ℕ) {ℓ N : ℕ} (h : ℓ < N) :
    (∑ j ∈ Finset.range ℓ, f j) + f ℓ ≤ ∑ j ∈ Finset.range N, f j :=
  Finset.sum_range_succ f ℓ ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem canonical_workTmpHdr_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    workTmpHdrOffOf P + leafHdrBits P ≤ forestBitOffOf P ∧ forestBitOffOf P < layoutTotalBits h ∧
    sub3BaseOffOf P < workTmpHdrOffOf P ∧ metaRegionOffOf P < workTmpHdrOffOf P := by
  intro P
  have h1 : workTmpHdrOffOf P + leafHdrBits P ≤ forestBitOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
    omega
  have h2 := forestBitOff_lt_layoutTotalBits h
  have hsp_pos : 1 ≤ P.numNodes P.depth * leafSpillHdrBitsOf P :=
    Nat.mul_pos (P.numNodes_pos _) (le_max_left 1 _)
  dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf] at h1 h2 ⊢
  exact ⟨h1, h2, by omega, by omega⟩

private theorem canonical_desc_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    0 < descFieldBits P ∧ descFieldBits P ≤ w ∧
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ workTmpHdrOffOf P := by
  intro P
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hfb_pos : 0 < descFieldBits P := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ]
    exact Nat.clog_pos Nat.one_lt_two (by omega)
  have hfb_w : descFieldBits P ≤ w := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ]
    exact Nat.clog_le_of_le_pow hU
  have hle : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf]
    omega
  exact ⟨hfb_pos, hfb_w, hle⟩

private theorem canonical_desc_bd_le {U V n R p_min q_min p_max q_max w m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hm : m ≤ (canonicalSchedule h).depth) :
    descBaseOffOf (canonicalSchedule h) + (m + 1) * (24 * descFieldBits (canonicalSchedule h)) ≤
      layoutTotalBits h := by
  have hdesc := (canonical_desc_bounds h hU).2.2
  have hwth := (canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2.1.le
  have hm' := Nat.mul_le_mul_right (24 * descFieldBits (canonicalSchedule h))
    (Nat.add_le_add_right hm 1)
  omega

private theorem canonical_levelDescAccessPre {U V n R p_min q_min p_max q_max w base m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : ClmulTabRep ((canonicalTreeLayout h w base).dfs.sc.clmulBase)
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hm : m ≤ (canonicalSchedule h).depth) :
    let tl := canonicalTreeLayout h w base
    LevelDescAccessPre w ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, m⟩ s := by
  have hrdy := canonical_seedEvalReady h hU hV hfr htab
  obtain ⟨hfb_pos, hfb_w, _⟩ := canonical_desc_bounds h hU
  have hbd := canonical_desc_bd_le h hU hm
  have hfit_tb := hrdy.hfit_tb
  refine ⟨layoutTotalBits h, rfl, hfb_pos, hfb_w, hbd, ?_, hrdy.hfr_st⟩
  dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
  fits

private theorem writeBitsAtGenProg_tight_ft {w totalBits : ℕ} {a : BitAccess} {val : ℕ}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hkw : a.width ≤ w) (hpos : a.bitPos < totalBits)
    (hwf : Memory.WellFormed w s) (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (a, val)) 4
      (Set.Ico (a.base + a.bitPos / w) (a.base + a.bitPos / w + 2)) fun r t =>
      r = () ∧
        t = { mem := writeBitsAt a.base a.bitPos a.width w s.mem val, frontier := s.frontier } := by
  subst hw_eq
  have hw_pos : 0 < a.wordBits := pos_of_packedWords_le hwf hfr
  have hlt := wordOffset_add_one_lt_packedWords (k := 1) hw_pos hpos
  rw [wordOffset_eq_mul_div hw_pos, Nat.mul_one] at hlt
  have hft := framedTriple_iff_realization.mp
    (writeBitsAtGenProg_framedTriple (s := s) (val := val) rfl hkw hpos hwf hfr)
  have hst := clientState_writeBitsAtGenProg a val s
  refine framedTriple_iff_realization.mpr ⟨hft.1, hft.2.1, ?_, ⟨rfl, hst⟩⟩
  rw [hst]
  refine ⟨le_rfl, fun addr _ hnot => ?_⟩
  rw [Set.mem_Ico] at hnot
  exact writeBitSlice_outside (by omega) (by omega)

/-! ## Section 1: Inner-Node Environment Builder (`buildNodeInnerEnvGenProg`) -/

/-- Six-word runtime environment for `buildNodeInnerEnvGenProg`. -/
structure InnerEnvParams where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Base bit offset of the inner-node payload region. -/
  payloadBaseOff : ℕ
  /-- Value bit width `Nat.clog 2 valBound`. -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `6`-word encoding of `InnerEnvParams`. -/
word_enc_structure encInnerEnvParams : InnerEnvParams where
  streamBase : wordWords, w : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, payloadBaseOff : wordWords, valBits : wordWords

instance : WordEncoding InnerEnvParams := ⟨6, encInnerEnvParams⟩

/-- Project the `6`-word `InnerEnvParams` from `tl : TreeLayout`. -/
@[expose] def innerParamsOf (tl : TreeLayout) : InnerEnvParams :=
  ⟨tl.mm.streamBase, tl.mm.w, tl.dfs.descBaseOff, tl.dfs.descFieldBits,
    tl.dl.payloadBaseOff, tl.fe.valBits⟩

/-- Assemble `InnerTableEnv` for node `(ℓ, u)` from its decoded `LevelDesc` row `dℓ`. -/
@[expose] def innerEnvOfDesc (ip : InnerEnvParams) (u : ℕ) (dℓ : LevelDesc) : InnerTableEnv :=
  ⟨ip.w, ip.streamBase, dℓ.metaBaseOff + u * (dℓ.tableCap * (dℓ.idBits + 4)),
    ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * ip.valBits +
      u * (dℓ.tableCap * (dℓ.quotBits + ip.valBits)),
    dℓ.tableCap, dℓ.idBits, dℓ.quotBits, ip.valBits⟩

/-- Build `nodeInnerTableEnv h w streamBase ℓ u` in registers from `LevelDesc` row `ℓ`
(`2 ≤ ℓ < depth`, `48` memory calls). -/
@[expose] def buildNodeInnerEnvGenProg : (InnerEnvParams × ℕ) × ℕ → Memory.Prog InnerTableEnv
  | ((ip, ℓ), u) => do
    let dℓ ← readLevelDescGenProg ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩
    let mBits := dℓ.tableCap * (dℓ.idBits + 4)
    let capS := dℓ.tableCap * (dℓ.quotBits + ip.valBits)
    let pay0 := ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * ip.valBits
    pure ⟨ip.w, ip.streamBase, dℓ.metaBaseOff + u * mBits, pay0 + u * capS, dℓ.tableCap,
      dℓ.idBits, dℓ.quotBits, ip.valBits⟩

/-- Safety domain for `buildNodeInnerEnvGenProg`. -/
@[expose] def BuildNodeInnerEnvPre (w : ℕ) : (InnerEnvParams × ℕ) × ℕ → Memory.State → Prop
  | ((ip, ℓ), u), s =>
    let loc : LevelDescLoc := ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩
    LevelDescAccessPre w loc s ∧
    let dℓ := (Memory.spec 0).clientResult s (readLevelDescGenProg loc)
    let vb := ip.valBits
    Fits w (dℓ.idBits + 4) ∧ Fits w (dℓ.tableCap * (dℓ.idBits + 4)) ∧
    Fits w (dℓ.metaBaseOff + u * (dℓ.tableCap * (dℓ.idBits + 4))) ∧
    Fits w (dℓ.quotBits + vb) ∧ Fits w (dℓ.tableCap * (dℓ.quotBits + vb)) ∧
    Fits w (ip.payloadBaseOff + dℓ.cumPayloadQuotBits + dℓ.cumPayloadSlots * vb +
      u * (dℓ.tableCap * (dℓ.quotBits + vb)))

/-- Uniform parameter-free `Realizes .exact` certificate for `buildNodeInnerEnvGenProg`. -/
theorem realizes_buildNodeInnerEnvGen :
    Realizes .exact buildNodeInnerEnvGenProg
      (WordEncoding.encode (α := (InnerEnvParams × ℕ) × ℕ))
      (WordEncoding.encode (α := InnerTableEnv))
      BuildNodeInnerEnvPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    rcases d with ⟨⟨ip, ℓ⟩, u⟩
    obtain ⟨hrd_p, _, _, _, _, _, _⟩ := h
    first | exact hrd_p | fits

/-- State, cost (`48`), and result equations for `buildNodeInnerEnvGenProg`. -/
theorem buildNodeInnerEnv_state_and_cost (ip : InnerEnvParams) (ℓ u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) = s ∧
    memoryCost (buildNodeInnerEnvGenProg ((ip, ℓ), u)) s = 48 ∧
    (Memory.spec 0).clientResult s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) =
      innerEnvOfDesc ip u ((Memory.spec 0).clientResult s (readLevelDescGenProg
        ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩)) := by
  have hs := readLevelDesc_state_and_cost
    ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩ s
  dsimp only [buildNodeInnerEnvGenProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hs.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hs.1, hs.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hs.1, StateTransitionSpec.clientResult_pure]
    rfl

/-- `Memory.FramedTriple` specification for `buildNodeInnerEnvGenProg` (`cost ≤ 48`, read-only
`∅`). -/
theorem buildNodeInnerEnvGenProg_framedTriple {w totalBits : ℕ} {ip : InnerEnvParams}
    {ℓ u : ℕ} {s : Memory.State} (hw_eq : ip.w = w) (hfb_pos : 0 < ip.descFieldBits)
    (hbd : ip.descBaseOff + (ℓ + 1) * (24 * ip.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : ip.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((ip, ℓ), u)) 48 ∅ fun ie t =>
      ie = innerEnvOfDesc ip u (readLevelDescPure
        ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, w, ℓ⟩ s.mem) ∧ t = s := by
  subst hw_eq
  dsimp only [buildNodeInnerEnvGenProg]
  have hrd := readLevelDesc_framedTriple
    (loc := ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩) rfl hfb_pos hbd hw_pos hfr
  framed_triple

private theorem canonical_inner_bounds {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).metaBitOff +
      innerMetaBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).payloadBitOff +
      innerPayloadBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < layoutTotalBits h := by
  intro P tl
  have hm := StrideOmega.mul_add_le_of_lt (s := nodeInnerMetaBits P ℓ) u.isLt
  have hmeta_sum := sum_range_add_le (levelInnerMetaSliceBits P) hlt
  rw [levelInnerMetaSliceBits, ite_eq_left ⟨h2, hlt⟩] at hmeta_sum
  have hs3 := (canonical_workTmpHdr_bounds h).2.2.1
  have hmbd : (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).metaBitOff +
      innerMetaBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P := by
    dsimp only [nodeInnerTableEnv, innerMetaBits, nodeInnerMetaBits, metaBaseOffOf, sub3BaseOffOf,
      P] at hm hmeta_sum hs3 ⊢
    omega
  have hp_q := sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
    P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0) hlt
  have hp_s := sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
    P.numNodes j * P.tableCap j else 0) hlt
  rw [ite_eq_left ⟨h2, hlt⟩] at hp_q hp_s
  have hms := Nat.mul_le_mul_right (Nat.clog 2 P.valBound) hp_s
  rw [Nat.add_mul] at hms
  have hu_p := StrideOmega.mul_add_le_of_lt
    (s := P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) u.isLt
  have hu_p' : u.val * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) +
      P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound) ≤
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound := by
    refine hu_p.trans_eq ?_
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hpbd : (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).payloadBitOff +
      innerPayloadBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < layoutTotalBits h := by
    dsimp only [nodeInnerTableEnv, innerPayloadBits, innerSlotBits, layoutTotalBits,
      leafSlotsBaseOffOf, payloadBaseOffOf, cumPayloadQuotBitsOf, cumPayloadSlotsOf,
      P] at hp_q hms hu_p' ⊢
    omega
  exact ⟨hmbd, hpbd⟩

/-- Canonical specialization of `buildNodeInnerEnvGenProg` over `canonicalTreeLayout h w base` for
every inner node `(ℓ, u)` (`2 ≤ ℓ < depth`). -/
theorem buildNodeInnerEnv_canonical_spec {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val)
    BuildNodeInnerEnvPre w ((innerParamsOf tl, ℓ), u.val) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 48 ∧
    (Memory.spec 0).clientResult s prog = nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val ∧
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).metaBitOff +
      innerMetaBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val).payloadBitOff +
      innerPayloadBits (nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val) < layoutTotalBits h := by
  intro P tl prog
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  obtain ⟨hfb_pos, _, _⟩ := canonical_desc_bounds h hU
  have hrd_pre := canonical_levelDescAccessPre h hU hV hfr hrep.clmulRep hlt.le
  have hwth_tb := (canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2.1.le
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt
  have hft := buildNodeInnerEnvGenProg_framedTriple (ip := innerParamsOf tl) (u := u.val)
    rfl hfb_pos (canonical_desc_bd_le h hU hlt.le) hw_pos hrdy.hfr_st
  have hsc := buildNodeInnerEnv_state_and_cost (innerParamsOf tl) ℓ u.val s
  have hd_res := (readLevelDesc_state_and_cost
    ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ⟩ s).2.2
  have hd_eq : readLevelDescPure
      ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ⟩ s.mem =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ := hrep.descRep ℓ hlt.le
  obtain ⟨hmbd, hpbd⟩ := canonical_inner_bounds (w := w) (base := base) h h2 hlt u
  have hir := hrep.innerRep ℓ h2 hlt u
  have h2m : P.tableCap ℓ * (P.idBits ℓ + 4) ≤ w := by
    have := hir.metaRep.two_cap_le_w
    dsimp only [nodeInnerTableEnv] at this
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans this
  have hid_w : P.idBits ℓ + 4 ≤ w := hir.metaRep.id_le_w
  have h2w_lt := Nat.two_mul_lt_two_pow (by omega : 3 ≤ w)
  have hqv_le : Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound ≤ 2 * w := by
    have := hir.quotBits_le_w
    have := hir.valBits_le_w
    dsimp only [nodeInnerTableEnv, P] at *
    omega
  have hfit_tb := hrdy.hfit_tb
  have hcapS_fit : Fits w (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) := by
    dsimp only [nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P] at hpbd ⊢
    fits
  refine ⟨⟨hrd_pre, ?_⟩, hsc.1, hft.validHistory, hsc.2.1, ?_, hmbd, hpbd⟩
  · dsimp only [innerParamsOf]
    rw [show tl.mm.w = w from rfl, hd_res, hd_eq]
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalRootForestEnv,
      mkCanonicalLevelDesc, canonicalLayoutOffsets, P]
    simp only [ite_eq_left (by omega : 1 ≤ ℓ)]
    dsimp only [nodeInnerTableEnv, innerMetaBits, nodeInnerMetaBits, innerPayloadBits,
      innerSlotBits, tl, canonicalTreeLayout, canonicalMinimapEnv, P] at hmbd hpbd hwth_tb ⊢
    refine ⟨by fits, by fits, by fits, by fits, hcapS_fit, by fits⟩
  · dsimp only [prog]
    rw [hsc.2.2]
    dsimp only [innerParamsOf]
    rw [show tl.mm.w = w from rfl, hd_res, hd_eq]
    dsimp only [innerEnvOfDesc, tl, canonicalTreeLayout, canonicalMinimapEnv,
      canonicalRootForestEnv, mkCanonicalLevelDesc, canonicalLayoutOffsets, nodeInnerTableEnv,
      nodeInnerMetaBits, P]
    simp only [ite_eq_left (by omega : 1 ≤ ℓ)]

/-! ## Section 2: Node Waiting-List Environment Builder (`buildNodeWaitEnvGenProg`) -/

/-- Five-word runtime environment for `buildNodeWaitEnvGenProg`. -/
structure WaitEnvParams where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  deriving DecidableEq

/-- Faithful `5`-word encoding of `WaitEnvParams`. -/
word_enc_structure encWaitEnvParams : WaitEnvParams where
  streamBase : wordWords, w : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, depth : wordWords

instance : WordEncoding WaitEnvParams := ⟨5, encWaitEnvParams⟩

/-- Project the `5`-word `WaitEnvParams` from `tl : TreeLayout`. -/
@[expose] def waitParamsOf (tl : TreeLayout) : WaitEnvParams :=
  ⟨tl.mm.streamBase, tl.mm.w, tl.dfs.descBaseOff, tl.dfs.descFieldBits, tl.dfs.depth⟩

/-- Parameter-free `Memory.Prog` reading `idBits` from `LevelDesc` entry `loc` (`48` ops). -/
@[expose] def readDescIdBitsGenProg (loc : LevelDescLoc) : Memory.Prog ℕ := do
  let d ← readLevelDescGenProg loc
  pure d.idBits

private theorem realizes_readDescIdBitsGen :
    Realizes .exact readDescIdBitsGenProg
      (WordEncoding.encode (α := LevelDescLoc)) (WordEncoding.encode (α := ℕ))
      LevelDescAccessPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  exact h

private theorem readLevelDesc_bind_sc {α : Type} (loc : LevelDescLoc) (f : LevelDesc → α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (readLevelDescGenProg loc >>= fun d => pure (f d)) = s ∧
    memoryCost (readLevelDescGenProg loc >>= fun d => pure (f d)) s = 48 ∧
    (Memory.spec 0).clientResult s (readLevelDescGenProg loc >>= fun d => pure (f d)) =
      f (readLevelDescPure loc s.mem) := by
  have hs := readLevelDesc_state_and_cost loc s
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hs.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hs.1, hs.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hs.1, StateTransitionSpec.clientResult_pure, hs.2.2]

/-- Exact `Memory.spec 0` state, cost (`48`), and result equations for `readDescIdBitsGenProg`. -/
theorem readDescIdBits_state_and_cost (loc : LevelDescLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (readDescIdBitsGenProg loc) = s ∧
    memoryCost (readDescIdBitsGenProg loc) s = 48 ∧
    (Memory.spec 0).clientResult s (readDescIdBitsGenProg loc) =
      (readLevelDescPure loc s.mem).idBits :=
  readLevelDesc_bind_sc loc LevelDesc.idBits s

/-- `Memory.FramedTriple` specification for `readDescIdBitsGenProg` (`cost ≤ 48`, read-only `∅`). -/
theorem readDescIdBitsGenProg_framedTriple {w totalBits : ℕ} {loc : LevelDescLoc} {s : Memory.State}
    (hw_eq : loc.wordBits = w) (hfb_pos : 0 < loc.fieldBits)
    (hbd : loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : loc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readDescIdBitsGenProg loc) 48 ∅ fun idb t =>
      idb = (readLevelDescPure loc s.mem).idBits ∧ t = s := by
  dsimp only [readDescIdBitsGenProg]
  have hrd := readLevelDesc_framedTriple hw_eq hfb_pos hbd hw_pos hfr
  framed_triple

/-- Parameter-free `Memory.Prog` reading the exclusive end bit offset of level `ℓ`'s waiting-list
region (`waitBaseOff (ℓ + 1)` when `ℓ < wp.depth`, else `metaBaseOff 2`, `48` memory calls). -/
@[expose] def readWaitEndOffGenProg : WaitEnvParams × ℕ → Memory.Prog ℕ
  | (wp, ℓ) =>
    if ℓ < wp.depth then do
      let lnext ← pure (ℓ + 1)
      let dn ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, lnext⟩
      pure dn.waitBaseOff
    else do
      let l2 ← pure 2
      let d2 ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, l2⟩
      pure d2.metaBaseOff

/-- Safety domain for `readWaitEndOffGenProg`. -/
@[expose] def ReadWaitEndOffPre (w : ℕ) : WaitEnvParams × ℕ → Memory.State → Prop
  | (wp, ℓ), s =>
    (ℓ < wp.depth → Fits w (ℓ + 1) ∧
      LevelDescAccessPre w ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s) ∧
    (¬ ℓ < wp.depth →
      Fits w 2 ∧ LevelDescAccessPre w ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s)

private theorem realizes_readWaitEndOffGen :
    Realizes .exact readWaitEndOffGenProg
      (WordEncoding.encode (α := WaitEnvParams × ℕ)) (WordEncoding.encode (α := ℕ))
      ReadWaitEndOffPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    rcases d with ⟨wp, ℓ⟩
    obtain ⟨hr_lt, hr_ge⟩ := h
    first
    | exact (hr_lt ‹_›).1 | exact (hr_lt ‹_›).2
    | exact (hr_ge ‹_›).1 | exact (hr_ge ‹_›).2

/-- Exact `Memory.spec 0` state, cost (`48`), and result equations for `readWaitEndOffGenProg`. -/
theorem readWaitEndOff_state_and_cost (wp : WaitEnvParams) (ℓ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readWaitEndOffGenProg (wp, ℓ)) = s ∧
    memoryCost (readWaitEndOffGenProg (wp, ℓ)) s = 48 ∧
    (Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ)) =
      if ℓ < wp.depth then
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩ s.mem).waitBaseOff
      else
        (readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩ s.mem).metaBaseOff := by
  dsimp only [readWaitEndOffGenProg]
  split_ifs with hlt <;>
  · simp only [pure_bind]
    exact readLevelDesc_bind_sc _ _ s

/-- `Memory.FramedTriple` specification for `readWaitEndOffGenProg` (`cost ≤ 48`, read-only `∅`). -/
theorem readWaitEndOffGenProg_framedTriple {w totalBits : ℕ} {wp : WaitEnvParams} {ℓ : ℕ}
    {s : Memory.State} (hw_eq : wp.w = w) (hfb_pos : 0 < wp.descFieldBits)
    (hbd_lt : ℓ < wp.depth → wp.descBaseOff + (ℓ + 2) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_ge : ¬ ℓ < wp.depth → wp.descBaseOff + 3 * (24 * wp.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : wp.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readWaitEndOffGenProg (wp, ℓ)) 48 ∅ fun endOff t =>
      endOff = (if ℓ < wp.depth then
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ + 1⟩
          s.mem).waitBaseOff
      else
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, 2⟩
          s.mem).metaBaseOff) ∧ t = s := by
  subst hw_eq
  dsimp only [readWaitEndOffGenProg]
  by_cases hlt : ℓ < wp.depth
  · rw [ite_eq_left hlt, pure_bind]
    have hrd := readLevelDesc_framedTriple
      (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ + 1⟩) rfl hfb_pos
      (hbd_lt hlt) hw_pos hfr
    framed_triple
    exact ⟨(ite_eq_left hlt).symm, rfl⟩
  · rw [ite_eq_right hlt, pure_bind]
    have hrd := readLevelDesc_framedTriple
      (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, 2⟩) rfl hfb_pos
      (hbd_ge hlt) hw_pos hfr
    framed_triple
    exact ⟨(ite_eq_right hlt).symm, rfl⟩

/-- Assemble `WaitListEnv` for node `(ℓ, u)` from parent `idPrev`, row `dℓ`, and region boundary
`endOff`. -/
@[expose] def waitEnvOfDesc (wp : WaitEnvParams) (u idPrev : ℕ) (dℓ : LevelDesc) (endOff : ℕ) :
    WaitListEnv :=
  let wCap := dℓ.nHigh - dℓ.nLow
  let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
  ⟨wp.w, wp.streamBase, dℓ.waitBaseOff + u * sliceBits, wCap,
    sliceBits - wCap * (dℓ.idBits + 4) - wCap * idPrev, dℓ.idBits, idPrev⟩

/-- Build `nodeWaitEnv P w streamBase ℓ u` in registers from `LevelDesc` rows (`2 ≤ ℓ ≤ depth`,
`144` memory calls). -/
@[expose] def buildNodeWaitEnvGenProg : (WaitEnvParams × ℕ) × ℕ → Memory.Prog WaitListEnv
  | ((wp, ℓ), u) => do
    let idPrev ←
      readDescIdBitsGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
    let dℓ ← readLevelDescGenProg ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩
    let endOff ← readWaitEndOffGenProg (wp, ℓ)
    let wCap := dℓ.nHigh - dℓ.nLow
    let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
    let cntBits := sliceBits - wCap * (dℓ.idBits + 4) - wCap * idPrev
    pure ⟨wp.w, wp.streamBase, dℓ.waitBaseOff + u * sliceBits, wCap, cntBits, dℓ.idBits, idPrev⟩

/-- Safety domain for `buildNodeWaitEnvGenProg`. -/
@[expose] def BuildNodeWaitEnvPre (w : ℕ) : (WaitEnvParams × ℕ) × ℕ → Memory.State → Prop
  | ((wp, ℓ), u), s =>
    let locPrev : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
    let locCur : LevelDescLoc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩
    1 ≤ ℓ ∧ LevelDescAccessPre w locPrev s ∧ LevelDescAccessPre w locCur s ∧
    ReadWaitEndOffPre w (wp, ℓ) s ∧
    let idPrev := (Memory.spec 0).clientResult s (readDescIdBitsGenProg locPrev)
    let dℓ := (Memory.spec 0).clientResult s (readLevelDescGenProg locCur)
    let endOff := (Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ))
    let wCap := dℓ.nHigh - dℓ.nLow
    let sliceBits := (endOff - dℓ.waitBaseOff) >>> dℓ.cumBranchBits
    dℓ.nLow ≤ dℓ.nHigh ∧ dℓ.waitBaseOff ≤ endOff ∧ Fits w endOff ∧ dℓ.cumBranchBits < w ∧
    Fits w (dℓ.idBits + 4) ∧ wCap * (dℓ.idBits + 4) + wCap * idPrev ≤ sliceBits ∧
    Fits w (dℓ.waitBaseOff + u * sliceBits)

/-- Uniform parameter-free `Realizes .exact` certificate for `buildNodeWaitEnvGenProg`. -/
theorem realizes_buildNodeWaitEnvGen :
    Realizes .exact buildNodeWaitEnvGenProg
      (WordEncoding.encode (α := (WaitEnvParams × ℕ) × ℕ)) (WordEncoding.encode (α := WaitListEnv))
      BuildNodeWaitEnvPre (fun _ _ => 0) := by
  realize [realizes_readDescIdBitsGen, realizes_readLevelDescGen, realizes_readWaitEndOffGen]
  all_goals
    rcases d with ⟨⟨wp, ℓ⟩, u⟩
    dsimp only at *
    obtain ⟨h1ℓ, hr_prev, hr_cur, hr_end, hnl_nh, hw_end,
      hfit_end, hcbb_w, hib4, hsub_le, hfit_woff⟩ := h
    repeat rw [(readDescIdBits_state_and_cost _ _).1] at *
    repeat rw [(readLevelDesc_state_and_cost _ _).1] at *
    have hsh : ((Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ)) -
        ((Memory.spec 0).clientResult s (readLevelDescGenProg
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩)).waitBaseOff) >>>
        ((Memory.spec 0).clientResult s (readLevelDescGenProg
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩)).cumBranchBits ≤
        (Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ)) :=
      (Nat.shiftRight_le _ _).trans (Nat.sub_le _ _)
    first
    | exact h1ℓ | exact hr_prev | exact hr_cur
    | exact hr_end | exact hnl_nh | exact hw_end | fits | omega

/-- Exact `Memory.spec 0` state, cost (`144`), and result equations for `buildNodeWaitEnvGenProg`.
-/
theorem buildNodeWaitEnv_state_and_cost (wp : WaitEnvParams) (ℓ u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) = s ∧
    memoryCost (buildNodeWaitEnvGenProg ((wp, ℓ), u)) s = 144 ∧
    (Memory.spec 0).clientResult s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) =
      waitEnvOfDesc wp u
        ((readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩
          s.mem).idBits)
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s.mem)
        ((Memory.spec 0).clientResult s (readWaitEndOffGenProg (wp, ℓ))) := by
  have hi := readDescIdBits_state_and_cost
    ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩ s
  have hd := readLevelDesc_state_and_cost
    ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩ s
  have he := readWaitEndOff_state_and_cost wp ℓ s
  dsimp only [buildNodeWaitEnvGenProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hi.1,
      StateTransitionSpec.clientState_bind, hd.1,
      StateTransitionSpec.clientState_bind, he.1, StateTransitionSpec.clientState_pure]
  · prog_cost [hi.1, hi.2.1, hd.1, hd.2.1, he.1, he.2.1]
  · rw [StateTransitionSpec.clientResult_bind, hi.2.2, hi.1,
      StateTransitionSpec.clientResult_bind, hd.2.2, hd.1,
      StateTransitionSpec.clientResult_bind, he.1, StateTransitionSpec.clientResult_pure]
    rfl

/-- `Memory.FramedTriple` specification for `buildNodeWaitEnvGenProg` (`cost ≤ 144`, read-only
`∅`). -/
theorem buildNodeWaitEnvGenProg_framedTriple {w totalBits : ℕ} {wp : WaitEnvParams}
    {ℓ u : ℕ} {s : Memory.State} (hw_eq : wp.w = w) (hfb_pos : 0 < wp.descFieldBits)
    (h1ℓ : 1 ≤ ℓ)
    (hbd : wp.descBaseOff + (ℓ + 1) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_lt : ℓ < wp.depth → wp.descBaseOff + (ℓ + 2) * (24 * wp.descFieldBits) ≤ totalBits)
    (hbd_ge : ¬ ℓ < wp.depth → wp.descBaseOff + 3 * (24 * wp.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : wp.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (buildNodeWaitEnvGenProg ((wp, ℓ), u)) 144 ∅ fun we t =>
      we = waitEnvOfDesc wp u
        ((readLevelDescPure
          ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ - 1⟩ s.mem).idBits)
        (readLevelDescPure ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ⟩ s.mem)
        (if ℓ < wp.depth then
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, ℓ + 1⟩ s.mem).waitBaseOff
        else
          (readLevelDescPure
            ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, w, 2⟩ s.mem).metaBaseOff) ∧
        t = s := by
  subst hw_eq
  dsimp only [buildNodeWaitEnvGenProg]
  have hbd_prev : wp.descBaseOff + (ℓ - 1 + 1) * (24 * wp.descFieldBits) ≤ totalBits :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hbd
  have hi := readDescIdBitsGenProg_framedTriple
    (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ - 1⟩)
    rfl hfb_pos hbd_prev hw_pos hfr
  have hd := readLevelDesc_framedTriple
    (loc := ⟨wp.streamBase, wp.descBaseOff, wp.descFieldBits, wp.w, ℓ⟩)
    rfl hfb_pos hbd hw_pos hfr
  have he := readWaitEndOffGenProg_framedTriple (wp := wp) rfl hfb_pos hbd_lt hbd_ge hw_pos hfr
  framed_triple

private theorem canonical_wait_bounds {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    (if ℓ < P.depth then
      (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ + 1⟩
        s.mem).waitBaseOff
    else
      (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩
        s.mem).metaBaseOff) =
      waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ ∧
    (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    P.cumBranchBits ℓ < w ∧ P.idBits ℓ + 4 ≤ w ∧
    (P.numNodes ℓ * nodeWaitSliceBits P ℓ) >>> P.cumBranchBits ℓ = nodeWaitSliceBits P ℓ ∧
    waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ < workTmpHdrOffOf P := by
  intro P tl
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  have hm2_eq : metaBaseOffOf P 2 = metaRegionOffOf P := by
    dsimp only [metaBaseOffOf, levelInnerMetaSliceBits]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]
  change ℓ ≤ P.depth at hℓ
  have hend_val :
      (if ℓ < P.depth then
        (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ + 1⟩
          s.mem).waitBaseOff
      else
        (readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩
          s.mem).metaBaseOff) =
        waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ := by
    by_cases hlt : ℓ < P.depth
    · rw [ite_eq_left hlt, hrep.descRep (ℓ + 1) hlt]
      dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets, waitBaseOffOf, levelWaitSliceBits]
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, hℓ⟩, Nat.add_assoc]
    · obtain rfl : ℓ = P.depth := by omega
      rw [ite_eq_right (lt_irrefl _), hrep.descRep 2 P.two_le_depth]
      dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets]
      rw [hm2_eq]
      dsimp only [waitBaseOffOf, metaRegionOffOf, levelWaitSliceBits]
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, le_rfl⟩, Nat.add_assoc]
  have hm := StrideOmega.mul_add_le_of_lt (s := nodeWaitSliceBits P ℓ) u.isLt
  have hw_sum := sum_range_add_le (levelWaitSliceBits P) (Nat.lt_succ_of_le hℓ)
  rw [levelWaitSliceBits, ite_eq_left ⟨h2, hℓ⟩, Nat.succ_eq_add_one] at hw_sum
  have hm_wth := (canonical_workTmpHdr_bounds h).2.2.2
  have hwbd : (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P := by
    dsimp only [nodeWaitEnv, waitSliceBits, nodeWaitSliceBits, waitBaseOffOf, metaRegionOffOf,
      P] at hm hw_sum hm_wth ⊢
    omega
  have hcbb_w : P.cumBranchBits ℓ < w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_le_pow_right Nat.two_pos (P.cumBranchBits_mono hℓ)).trans_lt
        hrdy.hnumNodes_fit)
  have hib4_w : P.idBits ℓ + 4 ≤ w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (P.waitCap ℓ + 1))).trans
      (hrep.waitRep ℓ h2 hℓ u).two_cap_keys_le_w
  have hsh_eq : (P.numNodes ℓ * nodeWaitSliceBits P ℓ) >>> P.cumBranchBits ℓ =
      nodeWaitSliceBits P ℓ :=
    (Nat.shiftRight_eq_div_pow _ _).trans (Nat.mul_div_right _ (Nat.two_pow_pos _))
  have hw_wth : waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ < workTmpHdrOffOf P := by
    dsimp only [waitBaseOffOf, metaRegionOffOf, P] at hw_sum hm_wth ⊢
    omega
  exact ⟨hend_val, hwbd, hcbb_w, hib4_w, hsh_eq, hw_wth⟩

/-- Canonical specialization of `buildNodeWaitEnvGenProg` over `canonicalTreeLayout h w base` for
every node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`). -/
theorem buildNodeWaitEnv_canonical_spec {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := buildNodeWaitEnvGenProg ((waitParamsOf tl, ℓ), u.val)
    BuildNodeWaitEnvPre w ((waitParamsOf tl, ℓ), u.val) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 144 ∧
    (Memory.spec 0).clientResult s prog = nodeWaitEnv P w tl.mm.streamBase ℓ u.val ∧
    (nodeWaitEnv P w tl.mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w tl.mm.streamBase ℓ u.val) < workTmpHdrOffOf P := by
  intro P tl prog
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  obtain ⟨hfb_pos, _, _⟩ := canonical_desc_bounds h hU
  have hrd_pre (m : ℕ) (hm : m ≤ P.depth) :=
    canonical_levelDescAccessPre h hU hV hfr hrep.clmulRep hm
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt
  have hft := buildNodeWaitEnvGenProg_framedTriple (wp := waitParamsOf tl) (u := u.val) rfl
    hfb_pos (by omega) (canonical_desc_bd_le h hU hℓ) (fun hlt => canonical_desc_bd_le h hU hlt)
    (fun _ => canonical_desc_bd_le h hU P.two_le_depth) hw_pos hrdy.hfr_st
  have hsc := buildNodeWaitEnv_state_and_cost (waitParamsOf tl) ℓ u.val s
  have hre := (readWaitEndOff_state_and_cost (waitParamsOf tl) ℓ s).2.2
  have hd_eq (m : ℕ) (hm : m ≤ P.depth) :
      readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, m⟩ s.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap m := hrep.descRep m hm
  obtain ⟨hend_val, hwbd, hcbb_w, hib4_w, hsh_eq, hw_wth⟩ :=
    canonical_wait_bounds hU hV hfr hrep h2 hℓ u
  have hwth_tb := (canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2.1.le
  have hfit_tb := hrdy.hfit_tb
  have hend_fit : Fits w (waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ) := by fits
  have hread_end_pre : ReadWaitEndOffPre w (waitParamsOf tl, ℓ) s :=
    ⟨fun hlt => ⟨by
      have hmul := Nat.le_mul_of_pos_right (P.depth + 1) (Nat.mul_pos (by decide : 0 < 24) hfb_pos)
      dsimp only [P] at *
      fits, hrd_pre (ℓ + 1) hlt⟩,
      fun _ => ⟨by fits, hrd_pre 2 P.two_le_depth⟩⟩
  have hl_sub : ℓ - 1 ≤ P.depth := Nat.sub_le_of_le_add (hℓ.trans (Nat.le_succ _))
  have hite : ∀ a b : ℕ,
      (if ℓ < (waitParamsOf tl).depth then a else b) = if ℓ < P.depth then a else b :=
    fun _ _ => rfl
  refine ⟨⟨by omega, hrd_pre (ℓ - 1) hl_sub, hrd_pre ℓ hℓ,
    hread_end_pre, ?_⟩, hsc.1, hft.validHistory, hsc.2.1, ?_, hwbd⟩
  · dsimp only
    rw [(readDescIdBits_state_and_cost _ _).2.2, (readLevelDesc_state_and_cost _ _).2.2, hre, hite]
    dsimp only [waitParamsOf]
    rw [show tl.mm.w = w from rfl, hd_eq (ℓ - 1) hl_sub, hd_eq ℓ hℓ, hend_val]
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalLevelDesc,
      canonicalLayoutOffsets]
    rw [ite_eq_left (by omega : 1 ≤ ℓ - 1), ite_eq_left (by omega : 1 ≤ ℓ),
      Nat.add_sub_cancel_left, hsh_eq, P.nHigh_sub_nLow (by omega) hℓ]
    dsimp only [nodeWaitEnv, waitSliceBits, nodeWaitSliceBits, P] at hwbd hend_fit ⊢
    refine ⟨P.nLow_le_nHigh ℓ, Nat.le_add_right _ _, hend_fit, hcbb_w, by fits, by omega, by fits⟩
  · dsimp only [prog]
    rw [hsc.2.2, hre, hite]
    dsimp only [waitParamsOf]
    rw [show tl.mm.w = w from rfl, hd_eq (ℓ - 1) hl_sub, hd_eq ℓ hℓ, hend_val]
    dsimp only [waitEnvOfDesc, tl, canonicalTreeLayout, canonicalMinimapEnv,
      mkCanonicalLevelDesc, canonicalLayoutOffsets, nodeWaitEnv]
    rw [ite_eq_left (by omega : 1 ≤ ℓ - 1), ite_eq_left (by omega : 1 ≤ ℓ),
      Nat.add_sub_cancel_left, hsh_eq, P.nHigh_sub_nLow (by omega) hℓ]
    congr 1
    dsimp only [nodeWaitSliceBits, P]
    omega

/-! ## Section 3: Split Leaf Header Staging and Commit (`stageLeafHdrEnvGenProg`,
`commitLeafHdrEnvGenProg`) -/

/-- Seventeen-word runtime environment for split-leaf header staging and committing. -/
structure LeafHdrEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Number of slots `P.nLow P.depth` per leaf. -/
  nLeaf : ℕ
  /-- Subset-index field bit width `leafSubBitsOf P`. -/
  subBits : ℕ
  /-- Combined leaf header bit width `leafHdrBits P`. -/
  hdrBits : ℕ
  /-- Bit offset of the leaf minimap `powK` table. -/
  mmTabBitOff : ℕ
  /-- Base bit offset of the depth-`< 3` leaf subset-index array. -/
  leafSub2BaseOff : ℕ
  /-- Base bit offset of the level-3 `sub3` metadata region. -/
  sub3BaseOff : ℕ
  /-- Total bit width of one `sub3` subtree slice. -/
  sub3TotalBits : ℕ
  /-- Relative bit offset of leaves inside each `sub3` subtree slice. -/
  sub3RelOffDepth : ℕ
  /-- Cumulative branching bits up to level `3`. -/
  cumBranchBits3 : ℕ
  /-- Cumulative branching bits up to `P.depth`. -/
  cumBranchBitsDepth : ℕ
  /-- Leaf ID-compressor seed bit width `idSeedBitsDepth`. -/
  idSeedBitsDepth : ℕ
  /-- Base bit offset of the per-leaf spillover-header array. -/
  leafSpillHdrBaseOff : ℕ
  /-- Per-leaf spillover-header bit width `leafSpillHdrBitsOf P`. -/
  leafSpillHdrBits : ℕ
  /-- Bit offset of the temporary header staging slot in workspace. -/
  workTmpHdrOff : ℕ
  deriving DecidableEq

/-- Faithful `17`-word encoding of `LeafHdrEnv`. -/
word_enc_structure encLeafHdrEnv : LeafHdrEnv where
  w : wordWords, streamBase : wordWords, depth : wordWords, nLeaf : wordWords,
  subBits : wordWords, hdrBits : wordWords, mmTabBitOff : wordWords,
  leafSub2BaseOff : wordWords, sub3BaseOff : wordWords, sub3TotalBits : wordWords,
  sub3RelOffDepth : wordWords, cumBranchBits3 : wordWords, cumBranchBitsDepth : wordWords,
  idSeedBitsDepth : wordWords, leafSpillHdrBaseOff : wordWords, leafSpillHdrBits : wordWords,
  workTmpHdrOff : wordWords

instance : WordEncoding LeafHdrEnv := ⟨17, encLeafHdrEnv⟩

/-- Project the `17`-word `LeafHdrEnv` from `tl : TreeLayout`. -/
@[expose] def leafHdrEnvOf (tl : TreeLayout) : LeafHdrEnv :=
  ⟨tl.mm.w, tl.mm.streamBase, tl.dfs.depth, tl.mm.nLeaf, tl.mmRep.subBits, tl.mm.hdrBits,
    tl.mm.mmTabBitOff, tl.dl.leafSub2BaseOff, tl.dfs.sub3BaseOff, tl.dfs.sub3TotalBits,
    tl.dl.sub3RelOffDepth, tl.dfs.cumBranchBits3, tl.dl.cumBranchBitsDepth,
    tl.wl.idSeedBitsDepth, tl.dl.leafSpillHdrBaseOff, tl.dl.leafSpillHdrBits,
    tl.wl.workTmpHdrOff⟩

/-- Pure bit offset of leaf `u`'s `subBits`-bit `subsetEquiv` index inside `lh : LeafHdrEnv`. -/
@[expose] def leafSubOffEnv (lh : LeafHdrEnv) (u : ℕ) : ℕ :=
  if lh.depth < 3 then lh.leafSub2BaseOff + u * lh.subBits
  else
    let cb3d := lh.cumBranchBitsDepth - lh.cumBranchBits3
    let u3 := u >>> cb3d
    let vRel := u &&& (2 ^ cb3d - 1)
    let nodeBits := lh.idSeedBitsDepth + lh.subBits
    lh.sub3BaseOff + u3 * lh.sub3TotalBits + lh.sub3RelOffDepth +
      vRel * nodeBits + lh.idSeedBitsDepth

/-- Parameter-free `Memory.Prog` computation of `leafSubOffEnv lh u` (`0` memory calls). -/
@[expose] def leafSubOffEnvGenProg : LeafHdrEnv × ℕ → Memory.Prog ℕ
  | (lh, u) =>
    if lh.depth < 3 then pure (lh.leafSub2BaseOff + u * lh.subBits)
    else
      let cb3d := lh.cumBranchBitsDepth - lh.cumBranchBits3
      let u3 := u >>> cb3d
      let vRel := u &&& ((1 <<< cb3d) - 1)
      let nodeBits := lh.idSeedBitsDepth + lh.subBits
      pure (lh.sub3BaseOff + u3 * lh.sub3TotalBits + lh.sub3RelOffDepth +
        vRel * nodeBits + lh.idSeedBitsDepth)

/-- Propositional reduction of `leafSubOffEnvGenProg (lh, u)` to `pure (leafSubOffEnv lh u)`. -/
theorem leafSubOffEnvGenProg_eq_pure (lh : LeafHdrEnv) (u : ℕ) :
    leafSubOffEnvGenProg (lh, u) = pure (leafSubOffEnv lh u) := by
  dsimp only [leafSubOffEnvGenProg, leafSubOffEnv]
  rw [Nat.one_shiftLeft]
  split_ifs <;> rfl

/-- `leafSubOffEnvGenProg` leaves the memory state unchanged. -/
theorem clientState_leafSubOffEnvGenProg (lh : LeafHdrEnv) (u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (leafSubOffEnvGenProg (lh, u)) = s :=
  leafSubOffEnvGenProg_eq_pure lh u ▸ rfl

/-- `leafSubOffEnvGenProg` returns `leafSubOffEnv lh u`. -/
@[simp] theorem clientResult_leafSubOffEnvGenProg (lh : LeafHdrEnv) (u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (leafSubOffEnvGenProg (lh, u)) = leafSubOffEnv lh u :=
  leafSubOffEnvGenProg_eq_pure lh u ▸ StateTransitionSpec.clientResult_pure _ _

/-- `leafSubOffEnvGenProg` issues `0` memory operations. -/
@[simp] theorem memoryCost_leafSubOffEnvGenProg (lh : LeafHdrEnv) (u : ℕ) (s : Memory.State) :
    memoryCost (leafSubOffEnvGenProg (lh, u)) s = 0 :=
  leafSubOffEnvGenProg_eq_pure lh u ▸ rfl

/-- `Memory.FramedTriple` specification for `leafSubOffEnvGenProg` (`cost ≤ 0`, empty frame `∅`). -/
theorem leafSubOffEnvGenProg_framedTriple {w : ℕ} (lh : LeafHdrEnv) (u : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (leafSubOffEnvGenProg (lh, u)) 0 ∅ fun r t =>
      r = leafSubOffEnv lh u ∧ t = s := by
  rw [leafSubOffEnvGenProg_eq_pure]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Safety domain for `leafSubOffEnvGenProg`. -/
@[expose] def LeafSubOffEnvPre (w : ℕ) : LeafHdrEnv × ℕ → Memory.State → Prop
  | (lh, u), _ =>
    2 ≤ w ∧
    (lh.depth < 3 → Fits w (lh.leafSub2BaseOff + u * lh.subBits)) ∧
    (¬ lh.depth < 3 →
      lh.cumBranchBits3 ≤ lh.cumBranchBitsDepth ∧
      lh.cumBranchBitsDepth - lh.cumBranchBits3 < w ∧
      Fits w (lh.idSeedBitsDepth + lh.subBits) ∧
      Fits w (lh.sub3BaseOff +
        (u >>> (lh.cumBranchBitsDepth - lh.cumBranchBits3)) * lh.sub3TotalBits +
        lh.sub3RelOffDepth + (u &&& (2 ^ (lh.cumBranchBitsDepth - lh.cumBranchBits3) - 1)) *
        (lh.idSeedBitsDepth + lh.subBits) + lh.idSeedBitsDepth))

/-- Uniform parameter-free `Realizes .exact` certificate for `leafSubOffEnvGenProg`. -/
theorem realizes_leafSubOffEnvGen :
    Realizes .exact leafSubOffEnvGenProg
      (WordEncoding.encode (α := LeafHdrEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      LeafSubOffEnvPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨lh, u⟩
    try dsimp only at *
    obtain ⟨hw2, hlt3, hge3⟩ := h
    have h3w : 3 < 2 ^ w :=
      Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw2)
    by_cases hcond : lh.depth < 3
    · have hh := hlt3 hcond
      first | fits | omega
    · obtain ⟨hcb, hcb_w, _, hfit_out⟩ := hge3 hcond
      have hsh : 1 <<< (lh.cumBranchBitsDepth - lh.cumBranchBits3) =
          2 ^ (lh.cumBranchBitsDepth - lh.cumBranchBits3) := Nat.one_shiftLeft _
      have hpow_pos : 1 ≤ 2 ^ (lh.cumBranchBitsDepth - lh.cumBranchBits3) := Nat.one_le_two_pow
      have hpow_lt : 2 ^ (lh.cumBranchBitsDepth - lh.cumBranchBits3) < 2 ^ w :=
        Nat.pow_lt_pow_right Nat.one_lt_two hcb_w
      have hv_le := @Nat.and_le_left u (2 ^ (lh.cumBranchBitsDepth - lh.cumBranchBits3) - 1)
      try rw [hsh]
      first | exact hcb | exact hpow_pos | fits

/-- Stage leaf `u`'s combined `hdrBits`-bit header into `lh.workTmpHdrOff` (`10` memory calls). -/
@[expose] def stageLeafHdrEnvGenProg : LeafHdrEnv × ℕ → Memory.Prog Unit
  | (lh, u) => do
    let subOff ← leafSubOffEnvGenProg (lh, u)
    let subIdx ← readBitsAtGenProg ⟨lh.streamBase, subOff, lh.subBits, lh.w⟩
    let spOff := lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits
    let spillIdx ← readBitsAtGenProg ⟨lh.streamBase, spOff, lh.leafSpillHdrBits, lh.w⟩
    let kPowN ← readBitsAtGenProg
      ⟨lh.streamBase, lh.mmTabBitOff + lh.nLeaf * lh.hdrBits, lh.hdrBits, lh.w⟩
    let hdr := spillIdx + kPowN * subIdx
    writeBitsAtGenProg (⟨lh.streamBase, lh.workTmpHdrOff, lh.hdrBits, lh.w⟩, hdr)

/-- Safety domain for `stageLeafHdrEnvGenProg`. -/
@[expose] def StageLeafHdrEnvPre (w : ℕ) : LeafHdrEnv × ℕ → Memory.State → Prop
  | (lh, u), s =>
    ∃ totalBits,
      lh.w = w ∧ lh.subBits ≤ w ∧ lh.leafSpillHdrBits ≤ w ∧ lh.hdrBits ≤ w ∧
      LeafSubOffEnvPre w (lh, u) s ∧ leafSubOffEnv lh u < totalBits ∧
      lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits < totalBits ∧
      lh.mmTabBitOff + lh.nLeaf * lh.hdrBits < totalBits ∧ lh.workTmpHdrOff < totalBits ∧
      readBitsAt lh.streamBase (lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits)
          lh.leafSpillHdrBits w s.mem +
        readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits w s.mem *
          readBitsAt lh.streamBase (leafSubOffEnv lh u) lh.subBits w s.mem < 2 ^ w ∧
      Fits w totalBits ∧ lh.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `stageLeafHdrEnvGenProg` (`cost ≤ 10`), tightly confined
to the two words touched at `lh.workTmpHdrOff / w`. -/
theorem stageLeafHdrEnvGenProg_framedTriple {w totalBits : ℕ} {lh : LeafHdrEnv} {u : ℕ}
    {s : Memory.State} (hw_eq : lh.w = w) (hwf : Memory.WellFormed w s) (hhb_w : lh.hdrBits ≤ w)
    (hsub_bd : leafSubOffEnv lh u < totalBits)
    (hsp_bd : lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits < totalBits)
    (htab_bd : lh.mmTabBitOff + lh.nLeaf * lh.hdrBits < totalBits)
    (htmp_bd : lh.workTmpHdrOff < totalBits)
    (hfr : lh.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    let subIdx := readBitsAt lh.streamBase (leafSubOffEnv lh u) lh.subBits w s.mem
    let spillIdx := readBitsAt lh.streamBase (lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits)
      lh.leafSpillHdrBits w s.mem
    let kPowN :=
      readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits w s.mem
    Memory.FramedTriple w s (stageLeafHdrEnvGenProg (lh, u)) 10
      (Set.Ico (lh.streamBase + lh.workTmpHdrOff / w) (lh.streamBase + lh.workTmpHdrOff / w + 2))
      fun _ t =>
        t = { mem := writeBitsAt lh.streamBase lh.workTmpHdrOff lh.hdrBits w s.mem
                (spillIdx + kPowN * subIdx),
              frontier := s.frontier } := by
  subst hw_eq
  have hw_pos : 0 < lh.w := pos_of_packedWords_le hwf hfr
  dsimp only [stageLeafHdrEnvGenProg]
  rw [leafSubOffEnvGenProg_eq_pure, pure_bind]
  let spi := lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits
  have hr1 := readBitsAtGenProg_framedTriple
    (a := ⟨lh.streamBase, leafSubOffEnv lh u, lh.subBits, lh.w⟩) (s := s) rfl hw_pos hsub_bd hfr
  have hr2 := readBitsAtGenProg_framedTriple
    (a := ⟨lh.streamBase, spi, lh.leafSpillHdrBits, lh.w⟩) (s := s) rfl hw_pos hsp_bd hfr
  have hr3 := readBitsAtGenProg_framedTriple
    (a := ⟨lh.streamBase, lh.mmTabBitOff + lh.nLeaf * lh.hdrBits, lh.hdrBits, lh.w⟩)
    (s := s) rfl hw_pos htab_bd hfr
  have hw1 := writeBitsAtGenProg_tight_ft (a := ⟨lh.streamBase, lh.workTmpHdrOff, lh.hdrBits, lh.w⟩)
    (val := readBitsAt lh.streamBase spi lh.leafSpillHdrBits lh.w s.mem +
      readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits lh.w s.mem *
      readBitsAt lh.streamBase (leafSubOffEnv lh u) lh.subBits lh.w s.mem)
    (s := s) rfl hhb_w htmp_bd hwf hfr
  framed_triple

/-- Uniform parameter-free `Realizes .exact` certificate for `stageLeafHdrEnvGenProg`. -/
theorem realizes_stageLeafHdrEnvGen :
    Realizes .exact stageLeafHdrEnvGenProg
      (WordEncoding.encode (α := LeafHdrEnv × ℕ)) (WordEncoding.encode (α := Unit))
      StageLeafHdrEnvPre (fun _ _ => 0) := by
  realize [realizes_leafSubOffEnvGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨lh, u⟩
    obtain ⟨totalBits, hw_eq, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd,
      htab_bd, htmp_bd, hhdr_lt, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < w := lt_of_lt_of_le (by decide) hl_pre.1
    simp only [clientState_leafSubOffEnvGenProg, clientResult_leafSubOffEnvGenProg,
      clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg] at *
    rw [hw_eq] at *
    have hsub_lt_w := (readBitsAt_lt lh.streamBase (leafSubOffEnv lh u) lh.subBits w s.mem).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hsb_w)
    have hsp_lt_w := (readBitsAt_lt lh.streamBase
      (lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits) lh.leafSpillHdrBits w s.mem).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hsp_w)
    have hk_lt_w := (readBitsAt_lt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits)
      lh.hdrBits w s.mem).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    try dsimp only [BitAccessPre]
    first
    | exact hl_pre | exact ⟨totalBits, rfl, hw_pos, hsb_w, hsub_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hsp_w, hsp_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hhb_w, htab_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hhb_w, htmp_bd, hfr⟩ | fits

/-- Commit `hdr` from `lh.workTmpHdrOff` back into leaf `u`'s split `(subIdx, spillIdx)` header
(`12` memory calls). -/
@[expose] def commitLeafHdrEnvGenProg : LeafHdrEnv × ℕ → Memory.Prog Unit
  | (lh, u) => do
    let subOff ← leafSubOffEnvGenProg (lh, u)
    let hdr ← readBitsAtGenProg ⟨lh.streamBase, lh.workTmpHdrOff, lh.hdrBits, lh.w⟩
    let kPowN ← readBitsAtGenProg
      ⟨lh.streamBase, lh.mmTabBitOff + lh.nLeaf * lh.hdrBits, lh.hdrBits, lh.w⟩
    writeBitsAtGenProg (⟨lh.streamBase, subOff, lh.subBits, lh.w⟩, hdr / kPowN)
    writeBitsAtGenProg (⟨lh.streamBase,
      lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits, lh.leafSpillHdrBits, lh.w⟩, hdr % kPowN)

/-- Safety domain for `commitLeafHdrEnvGenProg`. -/
@[expose] def CommitLeafHdrEnvPre (w : ℕ) : LeafHdrEnv × ℕ → Memory.State → Prop
  | (lh, u), s =>
    ∃ totalBits,
      lh.w = w ∧ lh.subBits ≤ w ∧ lh.leafSpillHdrBits ≤ w ∧ lh.hdrBits ≤ w ∧
      LeafSubOffEnvPre w (lh, u) s ∧ leafSubOffEnv lh u < totalBits ∧
      lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits < totalBits ∧
      lh.mmTabBitOff + lh.nLeaf * lh.hdrBits < totalBits ∧ lh.workTmpHdrOff < totalBits ∧
      1 ≤ readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits w s.mem ∧
      Fits w totalBits ∧ lh.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `commitLeafHdrEnvGenProg` (`cost ≤ 12`), tightly
confined to the words at `leafSubOffEnv lh u` and `leafSpillHdrBaseOff + u * leafSpillHdrBits`. -/
theorem commitLeafHdrEnvGenProg_framedTriple {w totalBits : ℕ} {lh : LeafHdrEnv} {u : ℕ}
    {s : Memory.State} (hw_eq : lh.w = w) (hwf : Memory.WellFormed w s) (hsb_w : lh.subBits ≤ w)
    (hsp_w : lh.leafSpillHdrBits ≤ w) (hsub_bd : leafSubOffEnv lh u < totalBits)
    (hsp_bd : lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits < totalBits)
    (htab_bd : lh.mmTabBitOff + lh.nLeaf * lh.hdrBits < totalBits)
    (htmp_bd : lh.workTmpHdrOff < totalBits)
    (hfr : lh.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    let hdr := readBitsAt lh.streamBase lh.workTmpHdrOff lh.hdrBits w s.mem
    let kPowN :=
      readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits w s.mem
    let subOff := leafSubOffEnv lh u
    let spOff := lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits
    Memory.FramedTriple w s (commitLeafHdrEnvGenProg (lh, u)) 12
      (Set.Ico (lh.streamBase + subOff / w) (lh.streamBase + subOff / w + 2) ∪
        Set.Ico (lh.streamBase + spOff / w) (lh.streamBase + spOff / w + 2)) fun _ t =>
      t = { mem := writeBitsAt lh.streamBase spOff lh.leafSpillHdrBits w
              (writeBitsAt lh.streamBase subOff lh.subBits w s.mem (hdr / kPowN)) (hdr % kPowN),
            frontier := s.frontier } := by
  subst hw_eq
  have hw_pos : 0 < lh.w := pos_of_packedWords_le hwf hfr
  dsimp only [commitLeafHdrEnvGenProg]
  rw [leafSubOffEnvGenProg_eq_pure, pure_bind]
  have hr1 := readBitsAtGenProg_framedTriple
    (a := ⟨lh.streamBase, lh.workTmpHdrOff, lh.hdrBits, lh.w⟩) (s := s) rfl hw_pos htmp_bd hfr
  have hr2 := readBitsAtGenProg_framedTriple
    (a := ⟨lh.streamBase, lh.mmTabBitOff + lh.nLeaf * lh.hdrBits, lh.hdrBits, lh.w⟩)
    (s := s) rfl hw_pos htab_bd hfr
  set hdr := readBitsAt lh.streamBase lh.workTmpHdrOff lh.hdrBits lh.w s.mem
  set kPowN :=
    readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits) lh.hdrBits lh.w s.mem
  have hw1 := writeBitsAtGenProg_tight_ft
    (a := ⟨lh.streamBase, leafSubOffEnv lh u, lh.subBits, lh.w⟩) (val := hdr / kPowN)
    (s := s) rfl hsb_w hsub_bd hwf hfr
  let s₁ : Memory.State := {
    mem := writeBitsAt lh.streamBase (leafSubOffEnv lh u) lh.subBits lh.w s.mem (hdr / kPowN),
    frontier := s.frontier }
  have hw2 := writeBitsAtGenProg_tight_ft (a := ⟨lh.streamBase,
    lh.leafSpillHdrBaseOff + u * lh.leafSpillHdrBits, lh.leafSpillHdrBits, lh.w⟩)
    (val := hdr % kPowN) (s := s₁) rfl hsp_w hsp_bd (hwf.writeBitsAt hsb_w _) hfr
  framed_triple

/-- Uniform parameter-free `Realizes .exact` certificate for `commitLeafHdrEnvGenProg`. -/
theorem realizes_commitLeafHdrEnvGen :
    Realizes .exact commitLeafHdrEnvGenProg
      (WordEncoding.encode (α := LeafHdrEnv × ℕ)) (WordEncoding.encode (α := Unit))
      CommitLeafHdrEnvPre (fun _ _ => 0) := by
  realize [realizes_leafSubOffEnvGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨lh, u⟩
    obtain ⟨totalBits, hw_eq, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd,
      htab_bd, htmp_bd, hk_pos, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < w := lt_of_lt_of_le (by decide) hl_pre.1
    simp only [clientState_leafSubOffEnvGenProg, clientResult_leafSubOffEnvGenProg,
      clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      clientState_writeBitsAtGenProg] at *
    rw [hw_eq] at *
    set hdr := readBitsAt lh.streamBase lh.workTmpHdrOff lh.hdrBits w s.mem
    set kPowN := readBitsAt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits)
      lh.hdrBits w s.mem
    have hhdr_lt_w := (readBitsAt_lt lh.streamBase lh.workTmpHdrOff lh.hdrBits w s.mem).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    have hk_lt_w := (readBitsAt_lt lh.streamBase (lh.mmTabBitOff + lh.nLeaf * lh.hdrBits)
      lh.hdrBits w s.mem).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
    have hdiv_lt_w : hdr / kPowN < 2 ^ w := (Nat.div_le_self _ _).trans_lt hhdr_lt_w
    have hmod_lt_w : hdr % kPowN < 2 ^ w := (Nat.mod_lt _ hk_pos).trans hk_lt_w
    try dsimp only [BitAccessPre]
    first
    | exact hl_pre | exact ⟨totalBits, rfl, hw_pos, hhb_w, htmp_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hhb_w, htab_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hsb_w, hsub_bd, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hsp_w, hsp_bd, hfr⟩ | exact (Nat.ne_of_gt hk_pos) | fits

private theorem canonical_leaf_sub_wth {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    leafSubOffEnv (leafHdrEnvOf tl) u.val + tl.mmRep.subBits ≤ workTmpHdrOffOf P := by
  intro P tl
  have h1d : P.depth ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) P.two_le_depth)
  change leafSubBitOff tl u.val + tl.mmRep.subBits ≤ workTmpHdrOffOf P
  dsimp only [leafSubBitOff]
  split_ifs with hlt3
  · have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv, workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BitsOf, P] at hm hlt3 ⊢
    rw [ite_eq_left hlt3]
    omega
  · dsimp only [tl, canonicalTreeLayout, mkCanonicalDfsEnv] at hlt3
    have h3 : 3 ≤ P.depth := by
      dsimp only [P]
      omega
    let cb3d := P.cumBranchBits P.depth - P.cumBranchBits 3
    have hu3_lt : u.val >>> cb3d < P.numNodes 3 := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      dsimp only [TreeSchedule.numNodes, cb3d]
      rw [← Nat.pow_add, Nat.sub_add_cancel (P.cumBranchBits_mono h3)]
      exact u.isLt
    have hv_lt : (u.val &&& (2 ^ cb3d - 1)) < P.numNodes P.depth / P.numNodes 3 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, numNodes_div_eq_two_pow_cumBranchFrom P h3]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrel := sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3 le_rfl
    have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
        FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) +
          leafSubBitsOf P := by
      simp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits, ite_eq_right h1d,
        ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
    have hmv := StrideOmega.mul_add_le_of_lt (s := sub3NodeBits P (leafSubBitsOf P) P.depth) hv_lt
    have hmu3 := StrideOmega.mul_add_le_of_lt (s := sub3TotalBits P (leafSubBitsOf P)) hu3_lt
    rw [hsn] at hmv hrel
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv, workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf,
      sub3RegionBitsOf, leafSub2BitsOf, cb3d, P] at hmv hrel hmu3 h3 ⊢
    simp only [h3, ↓reduceIte, show ¬ (canonicalSchedule h).depth < 3 from by omega]
    omega

private theorem canonical_leaf_sub_pre {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    LeafSubOffEnvPre w (leafHdrEnvOf (canonicalTreeLayout h w base), u.val) s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hrdy := canonical_seedEvalReady h hU hV hfr hcl
  have h1d : P.depth ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) P.two_le_depth)
  have h2w : 2 ≤ w := by
    have := clmulChunkBits_pos (canonicalSchedule h).cap
    have := hrdy.h2bTri_lt
    omega
  have hfit_tb := hrdy.hfit_tb
  have hwth_tb := (canonical_workTmpHdr_bounds h).1.trans (canonical_workTmpHdr_bounds h).2.1.le
  refine ⟨h2w, fun hlt3 => ?_, fun hge3 => ?_⟩
  · have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    dsimp only [leafHdrEnvOf, tl, canonicalTreeLayout, canonicalMinimapEnv,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, workTmpHdrOffOf, leafSpillHdrBaseOffOf,
      leafSub2BitsOf, P] at hlt3 hm hwth_tb ⊢
    rw [ite_eq_left hlt3] at hwth_tb
    fits
  · have h3 : 3 ≤ P.depth := by
      dsimp only [leafHdrEnvOf, tl, canonicalTreeLayout, mkCanonicalDfsEnv, P] at hge3
      dsimp only [P]
      omega
    have hcb_w : (leafHdrEnvOf tl).cumBranchBitsDepth - (leafHdrEnvOf tl).cumBranchBits3 < w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hrdy.hnumNodes_fit)
    have hnode_le_w : tl.wl.idSeedBitsDepth + tl.mmRep.subBits ≤ w := by
      have h_tot := canonical_sub3TotalBits_add_idBits3_le h h3
      have hL_le : Nat.log 2 n ≤ w :=
        (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h.two_le_n))
          (by
            have := h.two_le_n
            have := h.two_mul_n_le_univ
            omega : n < 2 ^ w)).le
      have hrel := sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3 le_rfl
      have h1m := Nat.mul_le_mul_right (sub3NodeBits P (leafSubBitsOf P) P.depth)
        (numNodes_div_eq_two_pow_cumBranchFrom P h3 ▸ Nat.one_le_two_pow :
          1 ≤ P.numNodes P.depth / P.numNodes 3)
      have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
          tl.wl.idSeedBitsDepth + tl.mmRep.subBits := by
        dsimp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits, tl, canonicalTreeLayout,
          canonicalMinimapReplaceLayout, P]
        dsimp only [P] at h1d
        simp only [ite_eq_right h1d, ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
      rw [one_mul] at h1m
      rw [hsn] at h1m hrel
      dsimp only [P] at h1m hrel
      omega
    have hsub : leafSubOffEnv (leafHdrEnvOf tl) u.val ≤ layoutTotalBits h :=
      (Nat.le_add_right _ _).trans ((canonical_leaf_sub_wth h u).trans
        ((Nat.le_add_right (workTmpHdrOffOf P) (leafHdrBits P)).trans hwth_tb))
    dsimp only [leafSubOffEnv] at hsub
    dsimp only [tl] at hnode_le_w hsub
    rw [ite_eq_right hge3] at hsub
    refine ⟨P.cumBranchBits_mono h3, hcb_w, ?_, by fits⟩
    dsimp only [leafHdrEnvOf]
    have : w < 2 ^ w := Nat.lt_two_pow_self
    fits

private theorem canonical_leaf_stage_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm (leafX (canonicalSchedule h))
      scheme s.mem)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let tl := canonicalTreeLayout h w base
    let lh := leafHdrEnvOf tl
    tl.dl.leafSpillHdrBits ≤ w ∧ leafSubOffEnv lh u.val < layoutTotalBits h ∧
    lh.leafSpillHdrBaseOff + u.val * lh.leafSpillHdrBits < layoutTotalBits h ∧
    lh.mmTabBitOff + lh.nLeaf * lh.hdrBits < layoutTotalBits h ∧
    lh.workTmpHdrOff < layoutTotalBits h ∧ LeafSubOffEnvPre w (lh, u.val) s := by
  intro tl lh
  let P := canonicalSchedule h
  have h1d : P.depth ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) P.two_le_depth)
  have hcu_pos : 1 ≤ leafChooseUn P := Nat.choose_pos (by
    dsimp only [leafN, leafU, TreeSchedule.nLow]
    rw [ite_eq_right h1d]
    exact (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans
      (P.nHigh_le_two_pow_idBits P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)))
  have hsp_le : leafSpillHdrBitsOf P ≤ leafHdrBits P := by
    dsimp only [leafSpillHdrBitsOf, leafHdrBits, Minimap.headerBits, Minimap.headerUniv,
      leafU, leafN, leafX, leafSpillRadix]
    exact max_le_max le_rfl (Nat.clog_mono_right _ (Nat.le_mul_of_pos_left _ hcu_pos))
  have hsp_wth : leafSpillHdrBitOff tl u.val + tl.dl.leafSpillHdrBits ≤ workTmpHdrOffOf P := by
    have hm := StrideOmega.mul_add_le_of_lt (s := leafSpillHdrBitsOf P) u.isLt
    dsimp only [leafSpillHdrBitOff, tl, canonicalTreeLayout, canonicalMinimapEnv,
      workTmpHdrOffOf, P] at hm ⊢
    omega
  have htab_wth : tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits ≤ workTmpHdrOffOf P := by
    dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, canonicalMinimapReplaceLayout,
      workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf,
      waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf,
      descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf, chooseTabOffOf, mmTablesEndOff,
      mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff, P]
    omega
  obtain ⟨hwth_fbo, hfbo_tb, _, _⟩ := canonical_workTmpHdr_bounds h
  have hwth_lt : workTmpHdrOffOf P < layoutTotalBits h :=
    (Nat.le_add_right _ _).trans_lt (hwth_fbo.trans_lt hfbo_tb)
  exact ⟨hsp_le.trans htab.hdrBits_le_w,
    (Nat.le_add_right _ _).trans_lt ((canonical_leaf_sub_wth h u).trans_lt hwth_lt),
    (Nat.le_add_right _ _).trans_lt (hsp_wth.trans_lt hwth_lt),
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt
      (htab_wth.trans_lt hwth_lt),
    hwth_lt, canonical_leaf_sub_pre h hU hV hfr hcl u⟩

private theorem rootForestPot_eq_of_write_below {fe : RootForestEnv} {base bitPos width w val : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hfe_base : fe.streamBase = base) (hfe_w : fe.w = w)
    (hbelow : bitPos + width ≤ fe.forestBitOff) :
    rootForestPot fe (writeBitsAt base bitPos width w mem val) = rootForestPot fe mem := by
  dsimp only [rootForestPot, rootPoolPot, rootCountsOf, readRootCount, readRootInsCount,
    readDirField, rootPoolEnv]
  rw [hfe_base, hfe_w]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by wram_omega)) _ _,
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by wram_omega)) _ _]
  · congr 1
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    exact readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by wram_omega)) _ _

private theorem stageLeaf_canonical_hdr_recon {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm (leafX (canonicalSchedule h))
      scheme mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hl : SplitLeafRep (canonicalTreeLayout h w base)
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth) (canonicalSchedule h).valBound
      scheme u.val (st.leaves u).toFixedEncoded mem) :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl u.val) tl.dl.leafSpillHdrBits w mem +
      readBitsAt tl.mm.streamBase (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits) tl.mm.hdrBits
        w mem * readBitsAt tl.mm.streamBase (leafSubOffEnv (leafHdrEnvOf tl) u.val)
        tl.mmRep.subBits w mem = (st.leaves u).toFixedEncoded.header.val := by
  intro tl
  let P := canonicalSchedule h
  have hpowK := htab.powK_eq tl.mm.nLeaf le_rfl
  have hsub_eq := hl.sub_eq
  have hspill_eq := hl.spill_eq
  have hsr : leafSpillRadix P =
      Spillover.spillUniv (P.quotUniv P.depth * P.valBound) (P.nLow P.depth) := htab.spillRadix_eq
  rw [show leafSubOffEnv (leafHdrEnvOf tl) u.val = leafSubBitOff tl u.val from rfl]
  dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv] at hpowK hsub_eq hspill_eq ⊢
  rw [hpowK, hsub_eq, hspill_eq, hsr]
  exact Nat.mod_add_div _
    ((Spillover.spillUniv (P.quotUniv P.depth * P.valBound) (P.nLow P.depth)) ^ tl.mm.nLeaf)

private theorem stageLeaf_canonical_leaf_mm {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ} (hw_pos : 0 < w)
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm (leafX (canonicalSchedule h))
      scheme mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hl : SplitLeafRep (canonicalTreeLayout h w base)
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth) (canonicalSchedule h).valBound
      scheme u.val (st.leaves u).toFixedEncoded mem)
    (hwth_fbo : workTmpHdrOffOf (canonicalSchedule h) +
      (canonicalTreeLayout h w base).mm.hdrBits ≤ (canonicalTreeLayout h w base).fe.forestBitOff)
    (hmem' : mem' = writeBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workTmpHdrOffOf (canonicalSchedule h)) (canonicalTreeLayout h w base).mm.hdrBits w mem
      (st.leaves u).toFixedEncoded.header.val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    LeafMinimapRep tl.mm tl.sp.memBits (P.quotUniv P.depth * P.valBound) scheme
      ⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl u.val⟩ (st.leaves u).toFixedEncoded mem' := by
  intro P tl
  have hhdr_lt_pow : (st.leaves u).toFixedEncoded.header.val < 2 ^ tl.mm.hdrBits :=
    (st.leaves u).toFixedEncoded.header.isLt.trans_le htab.hdrUniv_le_pow
  have hdisj_slots : workTmpHdrOffOf P + tl.mm.hdrBits ≤ leafSlotsBitOff tl u.val := by
    dsimp only [leafSlotsBitOff, leafSlotsBaseOffOf, payloadBaseOffOf, tl, canonicalTreeLayout,
      canonicalMinimapEnv, canonicalRootForestEnv, P] at hwth_fbo ⊢
    omega
  refine ⟨hl.wf, hmem' ▸ readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr_lt_pow, fun b => ?_⟩
  have hsr : readLeafSlot tl.mm.streamBase (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits)
      tl.sp.memBits tl.mm.w mem' = readLeafSlot tl.mm.streamBase
      (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits) tl.sp.memBits tl.mm.w mem := by
    dsimp only [tl] at hdisj_slots ⊢
    rw [hmem', show (canonicalTreeLayout h w base).mm.w = w from rfl]
    exact readLeafSlot_writeBitsAt_of_disjoint hw_pos
      (Or.inl (hdisj_slots.trans (Nat.le_add_right _ _))) mem
  dsimp only [readLeafSlotVal]
  rw [hsr]
  exact hl.slots_eq b

/-- Reusable canonical specification for `stageLeafHdrEnvGenProg (leafHdrEnvOf tl, u.val)`,
establishing `LeafMinimapRep` at `⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl u.val⟩` while
preserving `TreeMemRep` and `rootForestPot`. -/
theorem stageLeaf_canonical_spec {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := stageLeafHdrEnvGenProg (leafHdrEnvOf tl, u.val)
    let s' := (Memory.spec 0).clientState s prog
    StageLeafHdrEnvPre w (leafHdrEnvOf tl, u.val) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 10 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    TreeMemRep h w base scheme st padCard s'.mem ∧
    LeafMinimapRep tl.mm tl.sp.memBits (P.quotUniv P.depth * P.valBound) scheme
      ⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl u.val⟩ (st.leaves u).toFixedEncoded s'.mem ∧
    rootForestPot tl.fe s'.mem = rootForestPot tl.fe s.mem ∧
    (∀ a, a < base → s'.mem a = s.mem a) := by
  intro P tl prog s'
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt
  have htab := hrep.mmTabRep
  have hl := hrep.leavesRep u
  set enc := (st.leaves u).toFixedEncoded
  obtain ⟨hwth_fbo, _, _, _⟩ := canonical_workTmpHdr_bounds h
  obtain ⟨hsp_w, hsub_bd, hsp_bd, htab_bd, htmp_bd, hl_pre⟩ :=
    canonical_leaf_stage_bounds h hU hV hfr htab hrep.clmulRep u
  have hsb_w : tl.mmRep.subBits ≤ w :=
    (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w
  have hhb_w : tl.mm.hdrBits ≤ w := htab.hdrBits_le_w
  have hhdr_recon := stageLeaf_canonical_hdr_recon htab u hl
  have hhdr_lt_w : enc.header.val < 2 ^ w :=
    (enc.header.isLt.trans_le htab.hdrUniv_le_pow).trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)
  have hpre : StageLeafHdrEnvPre w (leafHdrEnvOf tl, u.val) s :=
    ⟨layoutTotalBits h, rfl, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd, htab_bd, htmp_bd,
      hhdr_recon ▸ hhdr_lt_w, hrdy.hfit_tb, hrdy.hfr_st⟩
  have hft := stageLeafHdrEnvGenProg_framedTriple (w := w) (lh := leafHdrEnvOf tl) (u := u.val)
    rfl hwf hhb_w hsub_bd hsp_bd htab_bd htmp_bd hrdy.hfr_st
  obtain ⟨hvh, hcost, hmod, hpost⟩ := framedTriple_iff_realization.mp hft
  have hs'_eq : s' =
      { mem := writeBitsAt tl.mm.streamBase (workTmpHdrOffOf P) tl.mm.hdrBits w s.mem
          enc.header.val,
        frontier := s.frontier } := by
    dsimp only [leafHdrEnvOf] at hpost
    exact hhdr_recon ▸ hpost
  have hwf' : Memory.WellFormed w s' := hs'_eq ▸ hwf.writeBitsAt hhb_w _
  dsimp only [totalSpaceWords] at hfr
  have hcl_end : tl.dfs.sc.clmulBase + packedWords (2 ^ (2 * clmulChunkBits P.cap))
      (2 * clmulChunkBits P.cap) w = tl.mm.streamBase := rfl
  have hst_eq : (leafHdrEnvOf tl).streamBase = tl.mm.streamBase := rfl
  have hdiv : tl.mm.streamBase ≤ tl.mm.streamBase + (leafHdrEnvOf tl).workTmpHdrOff / w :=
    Nat.le_add_right _ _
  have hclmul' : ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w s'.mem :=
    hrep.clmulRep.congr hw_pos fun a _ ha2 => hmod.2 a
      (by
        have ha2' : a < tl.mm.streamBase := hcl_end ▸ ha2
        dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, P] at ha2'
        omega)
      fun hc => by
        rw [Set.mem_Ico, hst_eq] at hc
        have ha2' : a < tl.mm.streamBase := hcl_end ▸ ha2
        omega
  have hrep' : TreeMemRep h w base scheme st padCard s'.mem :=
    congrTreeMemRep_nonwork hU hrep hclmul'
    (fun off width hhi => hs'_eq ▸ readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hhi) _ _)
    (fun off width hlo _ => hs'_eq ▸
      readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (hwth_fbo.trans hlo)) _ _)
  have hleaf_mm :=
    stageLeaf_canonical_leaf_mm hw_pos htab u hl hwth_fbo (congrArg Memory.State.mem hs'_eq)
  refine ⟨hpre, hvh, hcost, by rw [hs'_eq], hwf', hrep', hleaf_mm,
    hs'_eq ▸ rootForestPot_eq_of_write_below (fe := tl.fe) hw_pos rfl rfl hwth_fbo,
    fun a ha => hmod.2 a (by omega) fun hc => by
      rw [Set.mem_Ico, hst_eq] at hc
      dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, P] at hc hdiv
      omega⟩

/-! ## Section 4: Closed Non-Vacuity Check -/

private theorem witnessBase_23 : 23 ≤ thresholdLogN 1 1 :=
  (by decide : 23 ≤ 2 ^ 5).trans ((Nat.pow_le_pow_right Nat.two_pos (by decide : 5 ≤ 250)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50)).trans (two_pow_300_le_thresholdLogN 1 1)))

private def witnessLogN : ℕ := 2 ^ thresholdN 1 1

private theorem witnessRegime :
    ValidRegime (2 ^ (2 * witnessLogN)) 2 (2 ^ witnessLogN) (2 ^ witnessLogN) 1 1 1 1 := by
  have hlog : thresholdLogN 1 1 ≤ witnessLogN :=
    ((Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le.trans_eq
      (thresholdN_eq 1 1).symm).trans Nat.lt_two_pow_self.le
  have hU : (2 ^ witnessLogN) ^ (1 + 1) = (2 ^ (2 * witnessLogN)) ^ 1 := by
    rw [show 1 + 1 = 2 from rfl, ← Nat.pow_mul, Nat.mul_comm witnessLogN 2, pow_one]
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, Nat.pow_le_pow_right Nat.two_pos hlog,
    hU.le, hU.symm.le, Nat.two_pow_pos _, le_rfl, ?_⟩
  rw [Nat.log_pow Nat.one_lt_two]
  exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow

private theorem witness_n0_ge : 1024 * (thresholdLogN 1 1 + 1) ≤ thresholdN 1 1 := by
  have h23 := witnessBase_23
  have hm := Nat.mul_le_mul_left (2 ^ 11) (Nat.lt_two_pow_self (n := thresholdLogN 1 1 - 11)).le
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega),
    show (2 ^ 11 : ℕ) = 1024 * 2 from by decide, Nat.mul_assoc] at hm
  exact (Nat.mul_le_mul_left 1024 (by omega)).trans (hm.trans_eq (thresholdN_eq 1 1).symm)

private theorem witnessBaseRegime :
    ValidRegime (thresholdN 1 1 ^ 2) 2 (thresholdN 1 1) (thresholdN 1 1) 1 1 1 1 :=
  ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, by rw [pow_one], by rw [pow_one],
    (thresholdN_eq 1 1).symm ▸ Nat.two_pow_pos _, le_rfl, by
      rw [thresholdN_eq, Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) witnessBase_23)⟩

private theorem witnessRegime_depth : 3 ≤ (canonicalSchedule witnessRegime).depth := by
  have h23 := witnessBase_23
  have h2ls : 2 ^ Nat.logStar (2 ^ witnessLogN) ≤ 128 * (thresholdLogN 1 1 + 1) := by
    have hls1 : Nat.logStar (2 ^ witnessLogN) = Nat.logStar witnessLogN + 1 :=
      (Nat.logStar_of_two_le witnessRegime.two_le_n).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hls2 : Nat.logStar witnessLogN = Nat.logStar (thresholdN 1 1) + 1 := by
      have hn0_pos : 1 ≤ thresholdN 1 1 := Nat.one_le_two_pow.trans_eq (thresholdN_eq 1 1).symm
      exact (Nat.logStar_of_two_le (Nat.pow_le_pow_right Nat.two_pos hn0_pos)).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hlog2 : Nat.log 2 (Nat.log 2 (thresholdN 1 1)) ≤ thresholdLogN 1 1 := by
      rw [thresholdN_eq 1 1, Nat.log_pow Nat.one_lt_two]
      exact Nat.log_le_self 2 _
    have hb := witnessBaseRegime.two_pow_logStar_le_log_log
    rw [hls1, hls2, Nat.pow_add, Nat.pow_add]
    omega
  let M := max minRedundancyRatio (2 ^ Nat.logStar (2 ^ witnessLogN))
  let r := redundancyRatio (2 ^ witnessLogN) (2 ^ witnessLogN)
  have hM_pos : 0 < M := (Nat.two_pow_pos _).trans_le (le_max_right _ _)
  have hM_le : M ≤ 128 * (thresholdLogN 1 1 + 1) := by
    dsimp only [M, minRedundancyRatio]
    omega
  have h128 : 128 * (thresholdLogN 1 1 + 1) ≤ 1024 * (thresholdLogN 1 1 + 1) := by omega
  have hM_le_n : M ≤ 2 ^ witnessLogN := hM_le.trans ((h128.trans witness_n0_ge).trans
    ((Nat.lt_two_pow_self (n := thresholdN 1 1)).le.trans
      (Nat.lt_two_pow_self (n := witnessLogN)).le))
  have hdiv_pos : 1 ≤ (2 ^ witnessLogN) / M :=
    (Nat.le_div_iff_mul_le hM_pos).mpr ((one_mul M).symm ▸ hM_le_n)
  have hr_le : r ≤ 2 * M := by
    dsimp only [r, redundancyRatio, effRedundancy]
    rw [max_eq_right hdiv_pos, min_eq_right (Nat.div_le_self _ _), max_eq_left hdiv_pos]
    refine Nat.div_le_of_le_mul ((Nat.lt_mul_div_succ _ (b := M) hM_pos).le.trans ?_)
    have hmul := Nat.mul_le_mul_left M
      (by omega : (2 ^ witnessLogN) / M + 1 ≤ 2 * ((2 ^ witnessLogN) / M))
    rw [Nat.mul_left_comm M 2, ← Nat.mul_assoc, Nat.mul_comm (2 * M)] at hmul
    exact hmul
  have hit2 : Nat.iterLog 2 (2 ^ (2 * witnessLogN)) = thresholdN 1 1 + 1 := by
    rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two,
      Nat.mul_comm 2 witnessLogN, witnessLogN,
      Nat.log_mul_base Nat.one_lt_two (Nat.ne_of_gt (Nat.two_pow_pos _)),
      Nat.log_pow Nat.one_lt_two]
  by_contra hlt
  have := two_le_treeDepth (2 ^ (2 * witnessLogN)) r
  have hle := iterLog_treeDepth_le (U := 2 ^ (2 * witnessLogN)) witnessRegime.one_le_redundancyRatio
  rw [canonicalSchedule_depth] at hlt
  change ¬ 3 ≤ treeDepth (2 ^ (2 * witnessLogN)) r at hlt
  rw [show treeDepth (2 ^ (2 * witnessLogN)) r = 2 by omega, hit2] at hle
  have := witness_n0_ge
  omega

/-- Closed non-vacuity check instantiating `buildNodeInnerEnv_canonical_spec`,
`buildNodeWaitEnv_canonical_spec`, and `stageLeaf_canonical_spec` under `TreeMemRep`. -/
private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧ 3 ≤ (canonicalSchedule h).depth ∧
      ∀ scheme st padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        let tl := canonicalTreeLayout h w base
        BuildNodeInnerEnvPre w ((innerParamsOf tl, 2), 0) s ∧
        BuildNodeWaitEnvPre w ((waitParamsOf tl, 2), 0) s ∧
        StageLeafHdrEnvPre w (leafHdrEnvOf tl, 0) s := by
  have hU_le := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ (2 * witnessLogN))
  have hV_le : 2 ≤ 2 ^ (2 * witnessLogN + 1) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left 1 _))
  refine ⟨2 ^ (2 * witnessLogN), 2, 2 ^ witnessLogN, 2 ^ witnessLogN, 2 * witnessLogN + 1, 0,
    witnessRegime, hU_le, hV_le, witnessRegime_depth, fun scheme st padCard s hfr hwf hrep =>
    ⟨(buildNodeInnerEnv_canonical_spec hU_le hV_le hfr hrep le_rfl witnessRegime_depth
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos 2⟩).1,
      (buildNodeWaitEnv_canonical_spec hU_le hV_le hfr hrep le_rfl
        (canonicalSchedule witnessRegime).two_le_depth
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos 2⟩).1,
      (stageLeaf_canonical_spec hU_le hV_le hfr hwf hrep
        ⟨0, (canonicalSchedule witnessRegime).numNodes_pos _⟩).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
