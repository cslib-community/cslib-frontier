/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.StepCoord
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.Realize

/-!
# Uniform Non-Root Node Query Program (`Ops.NodeQuery`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3 and 5.6). Implements the compact `31`-word non-root node environment (`NodeSubExtra`,
`NodeSubEnv`, `nodeSubEnvOf`) and the uniform `2 ≤ ℓ ≤ depth` single-node storage lookup
(`nodeQuerySubGenProg`), dispatching inner levels (`ℓ < depth`) to `buildNodeInnerEnvGenProg` and
`innerQueryGenProg` and leaf level (`ℓ = depth`) to split-header staging and `minimapQueryGenProg`:

1. **Compact node-operation records (`NodeSubExtra`, `NodeSubEnv`, `NodeQuerySubArgs`)**: flat
   `word_enc_structure` records with `WordEncoding` instances (`17`, `31`, and `34` words) and
   projections from `TreeLayout` (`nodeSubEnvOf`, `NodeSubEnv.innerParams`,
   `NodeSubEnv.leafSubBitOff`, `NodeSubEnv.leafSpillHdrBitOff`, `NodeSubEnv.leafSlotsBitOff`,
   `NodeSubEnv.stagedState`).
2. **Uniform single-node lookup (`nodeQuerySubGenProg`, `NodeQuerySubPre`,
   `realizes_nodeQuerySubGen`)**: parameter-free (`¬ReadsWidth`) `Realizes .exact` (`work = 0`)
   lookup returning `MinimapQueryResult` (`found`, `quot`, `val`).
3. **Canonical framed specification (`nodeQuerySub_spec`)**: proves `NodeQuerySubPre` and
   `Memory.FramedTriple` (`cost ≤ 54`, modifies confined to the pre-forest bitstream slice
   `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`) with
   `CanonicalCoordPost` matching `nodeQueryResultOf (st.nodeQuery scheme ℓ _ hℓ u k)` over
   `TreeMemRep` under `U ≤ 2 ^ w` and `V < 2 ^ w`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeSubExtra`,
  `encNodeSubExtra`, `NodeSubEnv`, `encNodeSubEnv`, `nodeSubEnvOf`: compact `17`-word extra
  layout bundle and `31`-word non-root node environment projected from `TreeLayout`.
* `NodeQuerySubArgs`, `encNodeQuerySubArgs`, `nodeQueryResultOf`: `34`-word input record and
  canonical `Option (Fin Q × Fin V) → MinimapQueryResult` encoder.
* `NodeLeafSubBitOffPre`, `StageNodeLeafHdrPre`, `nodeQuerySubGenProg`, `NodeQuerySubPre`:
  compact split-leaf staging safety domains and uniform non-root node lookup program.

## Main results

* `realizes_nodeQuerySubGen`: uniform parameter-free `Realizes .exact` certificate (`work = 0`)
  for `nodeQuerySubGenProg`.
* `nodeQuerySub_spec`: canonical `NodeQuerySubPre` and `Memory.FramedTriple` (`cost ≤ 54`,
  `CanonicalCoordPost`) refinement of `nodeQuerySubGenProg` against `TreeState.nodeQuery` over
  `TreeMemRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Compact Non-Root Node Environment Records -/

/-- Seventeen extra layout scalars beyond `MinimapEnv` and `LeafSpillParams` for `2 ≤ ℓ ≤ depth`
node operations (`31` words total in `NodeSubEnv`). -/
structure NodeSubExtra where
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Base bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Base bit offset of the inner-node payload region. -/
  payloadBaseOff : ℕ
  /-- Value bit width `Nat.clog 2 valBound`. -/
  valBits : ℕ
  /-- Bit width `leafSubBitsOf P` of each leaf `subsetEquiv` index. -/
  subBits : ℕ
  /-- Base bit offset of the packed leaf spillover-slot array. -/
  leafSlotsBaseOff : ℕ
  /-- Base bit offset of the `depth < 3` leaf subset-index array. -/
  leafSub2BaseOff : ℕ
  /-- Base bit offset of the level-3 DFS subtree metadata region (`3 ≤ depth`). -/
  sub3BaseOff : ℕ
  /-- Total bit width of one level-3 DFS subtree slice. -/
  sub3TotalBits : ℕ
  /-- Relative bit offset of the leaf level inside a level-3 DFS subtree slice. -/
  sub3RelOffDepth : ℕ
  /-- Cumulative branching bits through level `3`. -/
  cumBranchBits3 : ℕ
  /-- Cumulative branching bits through leaf level `depth`. -/
  cumBranchBitsDepth : ℕ
  /-- Leaf node ID-compressor seed bit width `idSeedBitsDepth`. -/
  idSeedBitsDepth : ℕ
  /-- Base bit offset of the leaf spillover-vector header array. -/
  leafSpillHdrBaseOff : ℕ
  /-- Bit width of each leaf spillover-vector header. -/
  leafSpillHdrBits : ℕ
  /-- Scratch bit offset `workTmpHdrOff` for staging a combined leaf minimap header. -/
  workTmpHdrOff : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `NodeSubExtra`. -/
word_enc_structure encNodeSubExtra : NodeSubExtra where
  depth : wordWords, descBaseOff : wordWords, descFieldBits : wordWords,
  payloadBaseOff : wordWords, valBits : wordWords, subBits : wordWords,
  leafSlotsBaseOff : wordWords, leafSub2BaseOff : wordWords, sub3BaseOff : wordWords,
  sub3TotalBits : wordWords, sub3RelOffDepth : wordWords, cumBranchBits3 : wordWords,
  cumBranchBitsDepth : wordWords, idSeedBitsDepth : wordWords, leafSpillHdrBaseOff : wordWords,
  leafSpillHdrBits : wordWords, workTmpHdrOff : wordWords

instance : WordEncoding NodeSubExtra := ⟨17, encNodeSubExtra⟩

/-- Compact `31`-word runtime environment for non-root (`2 ≤ ℓ ≤ depth`) node query, overwrite,
and replace operations. -/
structure NodeSubEnv where
  /-- Shared leaf `Minimap` lookup-table environment (`9` words). -/
  mm : MinimapEnv
  /-- Leaf spillover packing/unpacking parameters (`5` words). -/
  sp : LeafSpillParams
  /-- Remaining inner-table and split-leaf layout offsets (`17` words). -/
  ex : NodeSubExtra
  deriving DecidableEq

/-- Faithful `31`-word register encoding of `NodeSubEnv`. -/
word_enc_structure encNodeSubEnv : NodeSubEnv where
  mm : encMinimapEnv, sp : encLeafSpillParams, ex : encNodeSubExtra

instance : WordEncoding NodeSubEnv := ⟨31, encNodeSubEnv⟩

/-- Project the `6`-word `InnerEnvParams` from `ns : NodeSubEnv`. -/
@[expose] def NodeSubEnv.innerParams (ns : NodeSubEnv) : InnerEnvParams :=
  ⟨ns.mm.streamBase, ns.mm.w, ns.ex.descBaseOff, ns.ex.descFieldBits,
    ns.ex.payloadBaseOff, ns.ex.valBits⟩

/-- Authoritative bit offset of leaf `u`'s `subBits`-bit `subsetEquiv` index, matching
`Layout.leafSubBitOff`. -/
@[expose] def NodeSubEnv.leafSubBitOff (ns : NodeSubEnv) (u : ℕ) : ℕ :=
  if ns.ex.depth < 3 then
    ns.ex.leafSub2BaseOff + u * ns.ex.subBits
  else
    let cb3d := ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3
    let u3 := u >>> cb3d
    let vRel := u &&& (2 ^ cb3d - 1)
    let nodeBits := ns.ex.idSeedBitsDepth + ns.ex.subBits
    ns.ex.sub3BaseOff + u3 * ns.ex.sub3TotalBits + ns.ex.sub3RelOffDepth +
      vRel * nodeBits + ns.ex.idSeedBitsDepth

/-- Bit offset of leaf `u`'s `leafSpillHdrBits`-bit spillover-vector header. -/
@[expose] def NodeSubEnv.leafSpillHdrBitOff (ns : NodeSubEnv) (u : ℕ) : ℕ :=
  ns.ex.leafSpillHdrBaseOff + u * ns.ex.leafSpillHdrBits

/-- Bit offset of leaf `u`'s `nLeaf * memBits`-bit spillover slot array. -/
@[expose] def NodeSubEnv.leafSlotsBitOff (ns : NodeSubEnv) (u : ℕ) : ℕ :=
  ns.ex.leafSlotsBaseOff + u * (ns.mm.nLeaf * ns.sp.memBits)

/-- Post-state obtained by staging leaf `u`'s split `(subIdx, spillIdx)` header into
`ns.ex.workTmpHdrOff`. -/
@[expose] def NodeSubEnv.stagedState (ns : NodeSubEnv) (u : ℕ) (s : Memory.State) :
    Memory.State :=
  let subIdx := readBitsAt ns.mm.streamBase (ns.leafSubBitOff u) ns.ex.subBits ns.mm.w s.mem
  let spillIdx := readBitsAt ns.mm.streamBase (ns.leafSpillHdrBitOff u)
    ns.ex.leafSpillHdrBits ns.mm.w s.mem
  let kPowN := readBitsAt ns.mm.streamBase
    (ns.mm.mmTabBitOff + ns.mm.nLeaf * ns.mm.hdrBits) ns.mm.hdrBits ns.mm.w s.mem
  { mem := writeBitsAt ns.mm.streamBase ns.ex.workTmpHdrOff ns.mm.hdrBits ns.mm.w s.mem
      (spillIdx + kPowN * subIdx),
    frontier := s.frontier }

/-- Project the `31`-word `NodeSubEnv` from `tl : TreeLayout`. -/
@[expose] def nodeSubEnvOf (tl : TreeLayout) : NodeSubEnv :=
  ⟨tl.mm, tl.sp,
    ⟨tl.dfs.depth, tl.dfs.descBaseOff, tl.dfs.descFieldBits, tl.dl.payloadBaseOff,
      tl.fe.valBits, tl.mmRep.subBits, tl.dl.leafSlotsBaseOff, tl.dl.leafSub2BaseOff,
      tl.dfs.sub3BaseOff, tl.dfs.sub3TotalBits, tl.dl.sub3RelOffDepth, tl.dfs.cumBranchBits3,
      tl.dl.cumBranchBitsDepth, tl.wl.idSeedBitsDepth, tl.dl.leafSpillHdrBaseOff,
      tl.dl.leafSpillHdrBits, tl.wl.workTmpHdrOff⟩⟩

/-- `34`-word argument record `(env, level, node, key)` for `nodeQuerySubGenProg`. -/
structure NodeQuerySubArgs where
  /-- Compact non-root node environment (`31` words). -/
  env : NodeSubEnv
  /-- Target tree level `ℓ` (`2 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- Node index `u` at level `ℓ`. -/
  node : ℕ
  /-- Local node key ID `k < 2 ^ idBits ℓ`. -/
  key : ℕ
  deriving DecidableEq

/-- Faithful `34`-word register encoding of `NodeQuerySubArgs`. -/
word_enc_structure encNodeQuerySubArgs : NodeQuerySubArgs where
  env : encNodeSubEnv, level : wordWords, node : wordWords, key : wordWords

instance : WordEncoding NodeQuerySubArgs := ⟨34, encNodeQuerySubArgs⟩

/-- Encode an optional `(quot, val)` node-query hit into a `3`-word `MinimapQueryResult`. -/
@[expose] def nodeQueryResultOf {Q V : ℕ} : Option (Fin Q × Fin V) → MinimapQueryResult
  | none => ⟨0, 0, 0⟩
  | some (q, v) => ⟨1, q.val, v.val⟩

/-! ## Section 2: Split-Leaf Staging Subroutines and Uniform Node Query (`nodeQuerySubGenProg`) -/

/-- Safety domain for computing `ns.leafSubBitOff u` in registers. -/
@[expose] def NodeLeafSubBitOffPre (w : ℕ) (ns : NodeSubEnv) (u : ℕ) : Prop :=
  2 ≤ w ∧
  (ns.ex.depth < 3 → Fits w (ns.ex.leafSub2BaseOff + u * ns.ex.subBits)) ∧
  (¬ ns.ex.depth < 3 →
    ns.ex.cumBranchBits3 ≤ ns.ex.cumBranchBitsDepth ∧
    ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3 < w ∧
    Fits w (ns.ex.idSeedBitsDepth + ns.ex.subBits) ∧
    Fits w (ns.ex.sub3BaseOff +
      (u >>> (ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3)) * ns.ex.sub3TotalBits +
      ns.ex.sub3RelOffDepth +
      (u &&& (2 ^ (ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3) - 1)) *
        (ns.ex.idSeedBitsDepth + ns.ex.subBits) +
      ns.ex.idSeedBitsDepth))

/-- Safety domain for staging leaf `u`'s split header from `ns : NodeSubEnv`. -/
@[expose] def StageNodeLeafHdrPre (w : ℕ) (ns : NodeSubEnv) (u : ℕ) (s : Memory.State) : Prop :=
  ∃ totalBits,
    ns.mm.w = w ∧
    ns.ex.subBits ≤ w ∧ ns.ex.leafSpillHdrBits ≤ w ∧ ns.mm.hdrBits ≤ w ∧
    NodeLeafSubBitOffPre w ns u ∧
    ns.leafSubBitOff u + ns.ex.subBits < totalBits ∧
    ns.leafSpillHdrBitOff u + ns.ex.leafSpillHdrBits < totalBits ∧
    ns.mm.mmTabBitOff + (ns.mm.nLeaf + 1) * ns.mm.hdrBits < totalBits ∧
    ns.ex.workTmpHdrOff + ns.mm.hdrBits < totalBits ∧
    readBitsAt ns.mm.streamBase (ns.leafSpillHdrBitOff u) ns.ex.leafSpillHdrBits w s.mem +
      readBitsAt ns.mm.streamBase (ns.mm.mmTabBitOff + ns.mm.nLeaf * ns.mm.hdrBits)
        ns.mm.hdrBits w s.mem *
        readBitsAt ns.mm.streamBase (ns.leafSubBitOff u) ns.ex.subBits w s.mem < 2 ^ w ∧
    Fits w totalBits ∧
    ns.mm.streamBase + packedWords totalBits 1 w ≤ s.frontier

private def nodeLeafSubBitOffGenProg : NodeSubEnv × ℕ → Memory.Prog ℕ
  | (ns, u) =>
    if ns.ex.depth < 3 then
      pure (ns.ex.leafSub2BaseOff + u * ns.ex.subBits)
    else
      let cb3d := ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3
      let u3 := u >>> cb3d
      let vRel := u &&& ((1 <<< cb3d) - 1)
      let nodeBits := ns.ex.idSeedBitsDepth + ns.ex.subBits
      pure (ns.ex.sub3BaseOff + u3 * ns.ex.sub3TotalBits + ns.ex.sub3RelOffDepth +
        vRel * nodeBits + ns.ex.idSeedBitsDepth)

private theorem nodeLeafSubBitOffGenProg_eq_pure (ns : NodeSubEnv) (u : ℕ) :
    nodeLeafSubBitOffGenProg (ns, u) = pure (ns.leafSubBitOff u) := by
  dsimp only [nodeLeafSubBitOffGenProg, NodeSubEnv.leafSubBitOff]
  rw [Nat.one_shiftLeft]
  split_ifs <;> rfl

private theorem realizes_nodeLeafSubBitOffGen :
    Realizes .exact nodeLeafSubBitOffGenProg WordEncoding.encode WordEncoding.encode
      (fun w p _ => NodeLeafSubBitOffPre w p.1 p.2) (fun _ _ => 0) := by
  realize cases ⟨ns, u⟩
  all_goals
    obtain ⟨hw2, hlt3, hge3⟩ := h
    have h3 : Fits w 3 :=
      (by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right Nat.two_pos hw2)
    by_cases hcond : ns.ex.depth < 3
    · have := hlt3 hcond
      omega
    · obtain ⟨_, hcb_w, hnode_fit, hfit_out⟩ := hge3 hcond
      have hpow_pos : 1 ≤ 2 ^ (ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3) :=
        Nat.one_le_two_pow
      have hpow_fit : Fits w (2 ^ (ns.ex.cumBranchBitsDepth - ns.ex.cumBranchBits3)) :=
        Nat.pow_lt_pow_right Nat.one_lt_two hcb_w
      try rw [Nat.one_shiftLeft]
      omega

private def stageNodeLeafHdrGenProg : NodeSubEnv × ℕ → Memory.Prog Unit
  | (ns, u) => do
    let subOff ← nodeLeafSubBitOffGenProg (ns, u)
    let subIdx ← readBitsAtGenProg ⟨ns.mm.streamBase, subOff, ns.ex.subBits, ns.mm.w⟩
    let spOff := ns.ex.leafSpillHdrBaseOff + u * ns.ex.leafSpillHdrBits
    let spillIdx ← readBitsAtGenProg ⟨ns.mm.streamBase, spOff, ns.ex.leafSpillHdrBits, ns.mm.w⟩
    let kPowN ← readBitsAtGenProg
      ⟨ns.mm.streamBase, ns.mm.mmTabBitOff + ns.mm.nLeaf * ns.mm.hdrBits,
        ns.mm.hdrBits, ns.mm.w⟩
    let hdr := spillIdx + kPowN * subIdx
    writeBitsAtGenProg (⟨ns.mm.streamBase, ns.ex.workTmpHdrOff, ns.mm.hdrBits, ns.mm.w⟩, hdr)

private theorem clientState_stageNodeLeafHdrGenProg (ns : NodeSubEnv) (u : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (stageNodeLeafHdrGenProg (ns, u)) = ns.stagedState u s := by
  dsimp only [stageNodeLeafHdrGenProg, NodeSubEnv.stagedState, NodeSubEnv.leafSpillHdrBitOff]
  rw [nodeLeafSubBitOffGenProg_eq_pure, pure_bind,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientResult_readBitsAtGenProg, StateTransitionSpec.clientState_bind,
    clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientResult_readBitsAtGenProg, clientState_writeBitsAtGenProg]

private theorem realizes_stageNodeLeafHdrGen :
    Realizes .exact stageNodeLeafHdrGenProg WordEncoding.encode WordEncoding.encode
      (fun w p s => StageNodeLeafHdrPre w p.1 p.2 s) (fun _ _ => 0) := by
  realize [realizes_nodeLeafSubBitOffGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
    cases ⟨ns, u⟩
  all_goals
    obtain ⟨tb, hw_eq, hsb_w, hsp_w, hhb_w, hl_pre, hsub_bd, hsp_bd,
      htab_bd, htmp_bd, hhdr_lt, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < w := lt_of_lt_of_le (by decide) hl_pre.1
    simp only [nodeLeafSubBitOffGenProg_eq_pure, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, hw_eq] at *
    have hpow_n : ns.mm.nLeaf * ns.mm.hdrBits + ns.mm.hdrBits =
        (ns.mm.nLeaf + 1) * ns.mm.hdrBits := (Nat.succ_mul ns.mm.nLeaf ns.mm.hdrBits).symm
    dsimp only [BitAccessPre, Fits, NodeSubEnv.leafSpillHdrBitOff] at *
    first
    | exact hl_pre
    | exact ⟨tb, rfl, hw_pos, hsb_w, by omega, hfr⟩
    | exact ⟨tb, rfl, hw_pos, hsp_w, by omega, hfr⟩
    | exact ⟨tb, rfl, hw_pos, hhb_w, by omega, hfr⟩
    | omega

private theorem stageNodeLeafHdr_framedTriple {w totalBitsR totalBitsW : ℕ} {ns : NodeSubEnv}
    {u : ℕ} {s : Memory.State} (hw_eq : ns.mm.w = w) (hwf : Memory.WellFormed w s)
    (hhb_w : ns.mm.hdrBits ≤ w) (hsub_bd : ns.leafSubBitOff u < totalBitsR)
    (hsp_bd : ns.leafSpillHdrBitOff u < totalBitsR)
    (htab_bd : ns.mm.mmTabBitOff + ns.mm.nLeaf * ns.mm.hdrBits < totalBitsR)
    (htmp_bd : ns.ex.workTmpHdrOff < totalBitsW)
    (hfrR : ns.mm.streamBase + packedWords totalBitsR 1 w ≤ s.frontier)
    (hfrW : ns.mm.streamBase + packedWords totalBitsW 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (stageNodeLeafHdrGenProg (ns, u)) 10
      (Set.Ico ns.mm.streamBase (ns.mm.streamBase + packedWords totalBitsW 1 w)) fun _ t =>
      t = ns.stagedState u s := by
  subst hw_eq
  have hw_pos : 0 < ns.mm.w := pos_of_packedWords_le hwf hfrW
  dsimp only [stageNodeLeafHdrGenProg, NodeSubEnv.stagedState, NodeSubEnv.leafSpillHdrBitOff]
  rw [nodeLeafSubBitOffGenProg_eq_pure, pure_bind]
  change Memory.FramedTriple ns.mm.w s _ (2 + (2 + (2 + 4))) _ _
  refine readBitsAtGenProg_framedTriple_bind hw_pos _ _ _ hsub_bd hfrR ?_
  refine readBitsAtGenProg_framedTriple_bind hw_pos _ _ _ hsp_bd hfrR ?_
  refine readBitsAtGenProg_framedTriple_bind hw_pos _ _ _ htab_bd hfrR ?_
  exact (writeBitsAtGenProg_framedTriple_unit hhb_w htmp_bd hwf hfrW).mono le_rfl fun _ _ h => h.2

private def unpackQueryResult : ℕ × (ℕ × ℕ) → Memory.Prog MinimapQueryResult
  | (found, (q, v)) => pure ⟨found, q, v⟩

private theorem realizes_unpackQueryResult :
    Realizes .exact unpackQueryResult WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem unpackQueryResult_framedTriple {w Q V : ℕ} {s : Memory.State} {S : Set ℕ}
    {o : Option (Fin Q × Fin V)} {out : ℕ × (ℕ × ℕ)} {P : MinimapQueryResult → Memory.State → Prop}
    (hout : match o with | none => out = (0, (0, 0)) | some (q, v) => out = (1, (q.val, v.val)))
    (hP : P (nodeQueryResultOf o) s) :
    Memory.FramedTriple w s (unpackQueryResult out) 0 S P := by
  rcases o with _ | ⟨q, v⟩ <;> exact hout ▸ Memory.FramedTriple.pure hP

private theorem match_eq_nodeQueryResultOf {Q V : ℕ} {o : Option (Fin Q × Fin V)}
    {out : MinimapQueryResult}
    (h : match o with | none => out = ⟨0, 0, 0⟩ | some (q, v) => out = ⟨1, q.val, v.val⟩) :
    out = nodeQueryResultOf o := by
  rcases o with _ | ⟨q, v⟩ <;> exact h

/-- Uniform non-root (`2 ≤ ℓ ≤ depth`) single-node storage lookup
`⟨env, ℓ, u, k⟩ ↦ ⟨found, quot, val⟩` (`34`-word input, `cost ≤ 54`). -/
def nodeQuerySubGenProg (a : NodeQuerySubArgs) : Memory.Prog MinimapQueryResult :=
  if a.level < a.env.ex.depth then do
    let ie ← buildNodeInnerEnvGenProg ((a.env.innerParams, a.level), a.node)
    let res ← innerQueryGenProg (ie, a.key)
    unpackQueryResult res
  else do
    stageNodeLeafHdrGenProg (a.env, a.node)
    let slotsOff := a.env.ex.leafSlotsBaseOff + a.node * (a.env.mm.nLeaf * a.env.sp.memBits)
    minimapQueryGenProg (⟨a.env.mm, a.env.sp, ⟨a.env.ex.workTmpHdrOff, slotsOff⟩⟩, a.key)

/-- Safety domain for `nodeQuerySubGenProg`. -/
@[expose] def NodeQuerySubPre (w : ℕ) (a : NodeQuerySubArgs) (s : Memory.State) : Prop :=
  (a.level < a.env.ex.depth →
    BuildNodeInnerEnvPre w ((a.env.innerParams, a.level), a.node) s ∧
    InnerQueryPre w
      ((Memory.spec 0).clientResult s
        (buildNodeInnerEnvGenProg ((a.env.innerParams, a.level), a.node)), a.key) s) ∧
  (¬ a.level < a.env.ex.depth →
    StageNodeLeafHdrPre w a.env a.node s ∧
    Fits w (a.env.mm.nLeaf * a.env.sp.memBits) ∧
    Fits w (a.env.leafSlotsBitOff a.node) ∧
    MinimapQueryPre w
      (⟨a.env.mm, a.env.sp, ⟨a.env.ex.workTmpHdrOff, a.env.leafSlotsBitOff a.node⟩⟩, a.key)
      (a.env.stagedState a.node s))

/-- Uniform parameter-free `Realizes .exact` certificate for `nodeQuerySubGenProg`. -/
theorem realizes_nodeQuerySubGen :
    Realizes .exact nodeQuerySubGenProg WordEncoding.encode WordEncoding.encode
      NodeQuerySubPre (fun _ _ => 0) := by
  realize [realizes_buildNodeInnerEnvGen, realizes_innerQueryGen, realizes_unpackQueryResult,
    realizes_stageNodeLeafHdrGen, realizes_minimapQueryGen]
  all_goals
    obtain ⟨hr_in, hr_lf⟩ := h
    first
    | (obtain ⟨hbi, hiq⟩ := hr_in ‹_›
       try rw [(buildNodeInnerEnv_state_and_cost d.env.innerParams d.level d.node s).1]
       first | exact hbi | exact hiq)
    | (obtain ⟨hst, hfit_sl, hfit_off, hmq⟩ := hr_lf ‹_›
       dsimp only [NodeSubEnv.leafSlotsBitOff] at hfit_off hmq
       try rw [clientState_stageNodeLeafHdrGenProg]
       first | exact hst | exact hfit_sl | exact hfit_off | exact hmq)

/-! ## Section 3: Canonical `TreeMemRep` Specification (`nodeQuerySub_spec`) -/

private theorem canonical_workTmpHdr_lt_bounds {U V n R p_min q_min p_max q_max w streamBase : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    workTmpHdrOffOf P + leafHdrBits P < forestBitOffOf P ∧
    forestBitOffOf P < layoutTotalBits h ∧
    mmLookupEndOff (canonicalMinimapEnv P w streamBase) ≤ workTmpHdrOffOf P := by
  intro P
  have hrk_pos : 0 < P.numNodes 1 * (2 * descFieldBits P + 1) :=
    Nat.mul_pos (P.numNodes_pos 1) (Nat.succ_pos _)
  have h1 : workTmpHdrOffOf P + leafHdrBits P < forestBitOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
    omega
  have h2 : mmLookupEndOff (canonicalMinimapEnv P w streamBase) ≤ workTmpHdrOffOf P := by
    dsimp only [canonicalMinimapEnv, canonicalMinimapReplaceLayout, workTmpHdrOffOf,
      leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
      altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf, descBaseOffOf, mmBufOffOf,
      mmActOffOf, elemTabOffOf, chooseTabOffOf, mmTablesEndOff, mmRelocOff, mmTransMetaOff,
      mmLookupEndOff, mmSubTabOff, P]
    omega
  exact ⟨h1, forestBitOff_lt_layoutTotalBits h, h2⟩

private theorem nodeQuerySub_inner_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeQuerySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (CanonicalCoordPost h w base padCard scheme st s
        (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hlt.le u k))) := by
  intro P tl arg
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  obtain ⟨hbi_pre, hbi_st, hbi_vh, hbi_mc, hbi_res, hmbd, hpbd⟩ :=
    buildNodeInnerEnv_canonical_spec hU hV.le hfr hrep h2 hlt u
  obtain ⟨hwth_fbo, hfbo_tb, _⟩ := canonical_workTmpHdr_lt_bounds (w := w) (streamBase := 0) h
  set ie := nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val
  have hir := hrep.innerRep ℓ h2 hlt u
  have hmbd_tb : ie.metaBitOff < layoutTotalBits h := by omega
  have hiq_pre : InnerQueryPre w (ie, k.val) s :=
    ⟨layoutTotalBits h, (st.inner ℓ h2 hlt u).table.tableMeta, rfl, k.isLt, hir.metaRep,
      hir.quotBits_le_w, hir.valBits_le_w, hmbd_tb, hpbd, hrdy.hfit_tb, hrdy.hfr_st⟩
  have hbi_ft : Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val))
      48 ∅ fun ie' t => ie' = ie ∧ t = s :=
    framedTriple_iff_realization.mpr
      ⟨hbi_vh, hbi_mc.le, hbi_st.symm ▸ Memory.Modifies.refl ∅ s, ⟨hbi_res, hbi_st⟩⟩
  refine ⟨⟨fun _ => ⟨hbi_pre, hbi_res.symm ▸ hiq_pre⟩, fun hge => absurd hlt hge⟩, ?_⟩
  dsimp only [nodeQuerySubGenProg, arg]
  rw [ite_eq_left (show ℓ < (nodeSubEnvOf tl).ex.depth from hlt)]
  refine hbi_ft.call_eq (c₂ := 6) (Set.empty_subset _) ?_
  refine (innerQuery_framedTriple rfl hir hmbd_tb hpbd hrdy.hfr_st k).call (c₂ := 0)
    (Set.empty_subset _) fun out t ⟨ht, hout⟩ _ => ?_
  subst ht
  rw [TreeSchedule.TreeState.nodeQuery_inner scheme st (Nat.one_le_of_lt h2) h2 hlt hlt.le u k]
  exact unpackQueryResult_framedTriple hout ⟨rfl, rfl, hwf, hrep, rfl⟩

private theorem nodeQuerySub_leaf_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (k : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeQuerySubArgs := ⟨nodeSubEnvOf tl, P.depth, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (CanonicalCoordPost h w base padCard scheme st s
        (nodeQueryResultOf (st.nodeQuery scheme P.depth
          (Nat.one_le_of_lt P.two_le_depth) le_rfl u k))) := by
  intro P tl arg
  have hrdy := canonical_seedEvalReady h hU hV.le hfr hrep.clmulRep
  have hrdy_f := canonical_seedEvalReady_forest h hU hfr hrep.clmulRep
  obtain ⟨hwth_fbo, hfbo_tb, htab_wth⟩ :=
    canonical_workTmpHdr_lt_bounds (w := w) (streamBase := tl.mm.streamBase) h
  obtain ⟨hsl_pre, _, _, hsl_fr, hsl_wf, hrep₁, hleaf₁, hsl_pot, _⟩ :=
    stageLeaf_canonical_spec hU hfr hwf hrep u
  set s₁ := (Memory.spec 0).clientState s (stageLeafHdrGenProg (tl, u.val))
  have ⟨tb, _, _, _, hhb_w, _, hsub_bd, hsp_bd, htab_bd, htmp_bd, _, _, hfr_tb⟩ := hsl_pre
  have hsub_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsub_bd
  have hsp_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsp_bd
  have htab_lt : tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits < tb :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_bd
  have hs₁_eq : s₁ = (nodeSubEnvOf tl).stagedState u.val s :=
    (clientState_width w _ s).symm.trans (stageLeafHdrGenProg_framedTriple (totalBits := tb) rfl
      hwf hhb_w hsub_lt hsp_lt htab_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htmp_bd)
      hfr_tb).post
  have hst_ft : Memory.FramedTriple w s (stageNodeLeafHdrGenProg (nodeSubEnvOf tl, u.val)) 10
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => t = s₁ :=
    (stageNodeLeafHdr_framedTriple (totalBitsR := tb) (totalBitsW := forestBitOffOf P)
      (ns := nodeSubEnvOf tl) (u := u.val) rfl hwf
      hhb_w hsub_lt hsp_lt htab_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwth_fbo)
      hfr_tb hrdy_f.hfr_st).mono le_rfl fun _ _ ht => ht.trans hs₁_eq.symm
  have h11 : 11 ≤ w := by
    have hlog := h.mul_param_le_log (c := 3) (by decide)
    have hlw := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt h.two_le_n).ne').trans
        ((Nat.le_mul_of_pos_left n Nat.two_pos).trans (h.two_mul_n_le_univ.trans hU)))
    omega
  have hsl_bd : leafSlotsBitOff tl u.val + tl.mm.nLeaf * tl.sp.memBits ≤ layoutTotalBits h := by
    have hm := Nat.mul_le_mul_right (tl.mm.nLeaf * tl.sp.memBits) u.isLt
    rw [Nat.succ_mul] at hm
    dsimp only [leafSlotsBitOff, tl, canonicalTreeLayout, canonicalMinimapEnv, layoutTotalBits, P]
      at hm ⊢
    omega
  let ctx : MinimapLeafCtx := ⟨tl.mm, tl.sp, ⟨tl.wl.workTmpHdrOff, leafSlotsBitOff tl u.val⟩⟩
  have hc : LeafCtxValid w (layoutTotalBits h) (P.quotUniv P.depth) P.valBound ctx scheme
      (st.leaves u).toFixedEncoded s₁ :=
    ⟨rfl, rfl, h11, rfl, (canonicalSchedule_valBound h).symm ▸ hV, rfl,
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
        (two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl)).le.trans hU,
      (hwth_fbo.trans hfbo_tb).le, hsl_bd,
      (htab_wth.trans (Nat.le_add_right _ _)).trans (hwth_fbo.trans hfbo_tb).le,
      hsl_fr ▸ hrdy.hfr_st, hrep₁.mmTabRep, hleaf₁⟩
  refine ⟨⟨fun hlt => absurd hlt (lt_irrefl _), fun _ => ⟨hsl_pre,
    hrdy.hfit_tb.of_le ((Nat.le_add_left _ _).trans hsl_bd),
    hrdy.hfit_tb.of_le ((Nat.le_add_right _ _).trans hsl_bd),
    hs₁_eq ▸ ⟨layoutTotalBits h, P.quotUniv P.depth, scheme, (st.leaves u).toFixedEncoded,
      hc, rfl, rfl, k.isLt, hrdy.hfit_tb⟩⟩⟩, ?_⟩
  dsimp only [nodeQuerySubGenProg, arg]
  rw [ite_eq_right (show ¬ P.depth < (nodeSubEnvOf tl).ex.depth from lt_irrefl _)]
  refine (hst_ft.call (c₂ := 12) subset_rfl fun _ t ht _ => ht ▸
    ((minimapQuery_framedTriple hc rfl rfl k).frame_mono (Set.empty_subset _)).mono le_rfl
      fun out t' ⟨ht', hout⟩ => ?_).mono (by decide) fun _ _ hp => hp
  subst ht'
  rw [TreeSchedule.TreeState.nodeQuery_depth scheme st (Nat.one_le_of_lt P.two_le_depth) le_rfl u k]
  exact ⟨match_eq_nodeQueryResultOf hout, hsl_fr, hsl_wf, hrep₁, hsl_pot⟩

/-- Canonical `NodeQuerySubPre` and `Memory.FramedTriple` specification for `nodeQuerySubGenProg`
at every non-root level `2 ≤ ℓ ≤ depth` (`cost ≤ 54`, modifies confined to the pre-forest bitstream
slice `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`), preserving
`TreeMemRep` and `rootForestPot` and matching `TreeState.nodeQuery` under `U ≤ 2 ^ w` and
`V < 2 ^ w`. -/
theorem nodeQuerySub_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeQuerySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
    NodeQuerySubPre w arg s ∧
    Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (CanonicalCoordPost h w base padCard scheme st s
        (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hℓ u k))) := by
  by_cases hlt : ℓ < (canonicalSchedule h).depth
  · exact nodeQuerySub_inner_spec hU hV hfr hwf hrep h2 hlt u k
  · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
    exact nodeQuerySub_leaf_spec hU hV hfr hwf hrep u k

/-! ## Section 4: Closed Non-Vacuity Witness -/

/-- Closed non-vacuity witness exercising concrete `nodeQuerySubGenProg` execution on an all-zero
memory state (`NodeQuerySubPre` and `Memory.FramedTriple` returning `⟨0, 0, 0⟩` with `t = s₀`) and
instantiating `nodeQuerySub_spec` over a concrete `ValidRegime` with `U ≤ 2 ^ w` and `V < 2 ^ w`.
-/
private example :
    let s₀ : Memory.State := ⟨fun _ => 0, 100⟩
    let ns₀ : NodeSubEnv :=
      ⟨⟨16, 0, 1, 1, 1, 1, 1, 0, 0⟩, ⟨16, 1, 0, 0, 0⟩,
        ⟨1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    let arg₀ : NodeQuerySubArgs := ⟨ns₀, 0, 0, 0⟩
    NodeQuerySubPre 16 arg₀ s₀ ∧
    Memory.FramedTriple 16 s₀ (nodeQuerySubGenProg arg₀) 54 ∅
      (fun out t => out = ⟨0, 0, 0⟩ ∧ t = s₀) ∧
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V < 2 ^ w ∧ 2 ≤ (canonicalSchedule h).depth ∧
      ∀ scheme st padCard s,
        base + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w base scheme st padCard s.mem →
        let P := canonicalSchedule h
        let tl := canonicalTreeLayout h w base
        ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
          (k : Fin (2 ^ P.idBits ℓ)),
          let arg : NodeQuerySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
          NodeQuerySubPre w arg s ∧
          Memory.FramedTriple w s (nodeQuerySubGenProg arg) 54
            (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
            (CanonicalCoordPost h w base padCard scheme st s
              (nodeQueryResultOf (st.nodeQuery scheme ℓ (Nat.one_le_of_lt h2) hℓ u k))) := by
  intro s₀ ns₀ arg₀
  have hloc : LevelDescAccessPre 16 ⟨0, 0, 4, 16, 0⟩ s₀ :=
    ⟨300, rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hdesc0 : readLevelDescPure ⟨0, 0, 4, 16, 0⟩ s₀.mem =
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    have h0 (off : ℕ) : readBitsAt 0 off 4 16 (fun _ => 0) = 0 := readBitSlice_zero rfl rfl
    simp only [readLevelDescPure, s₀, h0]
  obtain ⟨_, _, hbi_res⟩ := buildNodeInnerEnv_state_and_cost ns₀.innerParams 0 0 s₀
  obtain ⟨_, _, hld_res⟩ := readLevelDesc_state_and_cost ⟨0, 0, 4, 16, 0⟩ s₀
  have hie_eq : (Memory.spec 0).clientResult s₀
      (buildNodeInnerEnvGenProg ((ns₀.innerParams, 0), 0)) = ⟨16, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [hbi_res]
    dsimp only [NodeSubEnv.innerParams, ns₀]
    rw [hld_res, hdesc0]
    rfl
  have hmeta : InnerTableMetaRep ⟨16, 0, 0, 0, 0, 0, 0, 0⟩
      (StorageTable.empty 0 0 le_rfl le_rfl).tableMeta s₀.mem :=
    ⟨by decide, by decide, by decide, fun i => i.elim0⟩
  have htbl : InnerTableRep ⟨16, 0, 0, 0, 0, 0, 0, 0⟩ 1 1
      (StorageTable.empty 0 0 le_rfl le_rfl) s₀.mem :=
    ⟨hmeta, by decide, by decide, by decide, by decide, Or.inl le_rfl,
      fun i => i.elim0, fun i => i.elim0⟩
  have hpre₀ : NodeQuerySubPre 16 arg₀ s₀ := by
    refine ⟨fun _ => ⟨⟨hloc, ?_⟩, ?_⟩, fun hge => absurd (by decide : 0 < 1) hge⟩
    · dsimp only [arg₀, NodeSubEnv.innerParams, ns₀]
      rw [hld_res, hdesc0]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · rw [hie_eq]
      exact ⟨300, (StorageTable.empty 0 0 le_rfl le_rfl).tableMeta, rfl, by decide, hmeta,
        by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hft₀ : Memory.FramedTriple 16 s₀ (nodeQuerySubGenProg arg₀) 54 ∅
      (fun out t => out = ⟨0, 0, 0⟩ ∧ t = s₀) := by
    dsimp only [nodeQuerySubGenProg, arg₀]
    rw [ite_eq_left (by decide : 0 < ns₀.ex.depth)]
    have hbi_ft := buildNodeInnerEnvGenProg_framedTriple (ip := ns₀.innerParams) (ℓ := 0) (u := 0)
      (totalBits := 300) (s := s₀) rfl (by decide) (by decide) (by decide) (by decide)
    dsimp only [NodeSubEnv.innerParams, ns₀] at hbi_ft
    rw [hdesc0] at hbi_ft
    refine hbi_ft.call_eq (c₂ := 6) subset_rfl ?_
    exact (innerQuery_framedTriple (totalBits := 300) rfl htbl (by decide) (by decide)
      (by decide) ⟨0, by decide⟩).call (c₂ := 0) subset_rfl fun _ _ ⟨ht, hout⟩ _ =>
      ht ▸ unpackQueryResult_framedTriple (o := (none : Option (Fin 1 × Fin 1)))
        (StorageTable.query_empty .. ▸ hout) ⟨rfl, rfl⟩
  let L := thresholdLogN 1 1
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L, pow_one]
  have hreg : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hU_le : 2 ^ (2 * L) ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  have hV_lt : 2 < 2 ^ (2 * L + 1) :=
    (pow_one 2).symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 1 < 2 * L + 1)
  exact ⟨hpre₀, hft₀, 2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L + 1, 0, hreg, hU_le, hV_lt,
    (canonicalSchedule hreg).two_le_depth, fun _ _ _ _ hfr hwf hrep _ h2 hℓ u k =>
      nodeQuerySub_spec hU_le hV_lt hfr hwf hrep h2 hℓ u k⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
