/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Tactic.StrideOmega

/-!
# Region-Preservation Framing and Canonical Leaf-Header Commit for `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3, 5.4, and 5.6). Provides tight canonical bit-offset bounds, shared `TreeMemRep`
region-preservation theorems for single-region mutations (prefix-preserving rebuilds, level-1 root
forest writes, inner-node payload writes, and waiting-list writes), and the canonical
`Memory.FramedTriple` specification for committing a staged leaf header back through
`Layout.commitLeafHdrGenProg`. Every theorem requires at most `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` bound).

## Main definitions

* `UpdateOps.CommitLeafPost`: postcondition of `commitLeaf_canonical_spec` bundling frontier
  equality, word well-formedness, the updated `TreeMemRep`, `rootForestPot` preservation, and
  bitstream preservation at and above `workTmpHdrOffOf`.

## Main results

* `UpdateOps.sub3RelOff_inner_le_depth`, `UpdateOps.innerPayload_bounds_canonical`,
  `UpdateOps.waitSlice_bounds_canonical`: tight canonical bit-offset bounds for inner-level DFS
  subtree slices, inner-node payload slices, and waiting-list slices.
* `UpdateOps.treeMemRep_of_preserved_prefix`: rebuilds `TreeMemRep` from `ClmulTabRep`, agreement
  on `[0, altSeedRegionOffOf P)`, equal seeds and sentinel count, and the five mutable region
  invariants.
* `UpdateOps.commitLeaf_canonical_spec`: `CommitLeafHdrPre` and cost-`12` `Memory.FramedTriple`
  specification committing a staged `LeafMinimapRep` at `workTmpHdrOff` into `TreeMemRep` for
  `st.updateLeaf u ln'`.
* `UpdateOps.treeMemRep_of_root_write`, `UpdateOps.treeMemRep_of_innerPayload_write`,
  `UpdateOps.treeMemRep_of_wait_write`: `TreeMemRep` (and, for inner-payload and waiting-list
  writes, `rootForestPot`) preservation across single-node writes confined to the root forest, one
  inner payload slice, or one waiting-list slice.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

open Cslib.WordRAM
open Cslib.DataStructure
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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.Tactic

/-! ## Section 1: Canonical Region Ordering and Tight Slice Bounds -/

private theorem sum_range_add_le (f : ℕ → ℕ) {ℓ N : ℕ} (h : ℓ < N) :
    (∑ j ∈ Finset.range ℓ, f j) + f ℓ ≤ ∑ j ∈ Finset.range N, f j := by
  rw [← Finset.sum_range_succ f ℓ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem level_slot_end_le (f : ℕ → ℕ) {b ℓ N u count s : ℕ}
    (hℓN : ℓ < N) (hu : u < count) (hf : f ℓ = count * s) :
    b + (∑ j ∈ Finset.range ℓ, f j) + u * s + s ≤ b + ∑ j ∈ Finset.range N, f j := by
  have hsum := sum_range_add_le f hℓN
  rw [hf] at hsum
  have hm := StrideOmega.mul_add_le_of_lt (s := s) hu
  omega

private theorem sub_slot_disj {b i j s o wd : ℕ} (hne : i ≠ j)
    (ha : b + i * s ≤ o) (hb : o + wd ≤ b + i * s + s) :
    o + wd ≤ b + j * s ∨ b + j * s + s ≤ o := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (by stride_omega)
  · exact Or.inr (by stride_omega)

private theorem level_slot_disj {baseOf strideOf : ℕ → ℕ} {j ℓ v u o wd : ℕ}
    (hlt : j < ℓ → baseOf j + v * strideOf j + strideOf j ≤ baseOf ℓ)
    (hgt : ℓ < j → baseOf ℓ + u * strideOf ℓ + strideOf ℓ ≤ baseOf j)
    (heq : j = ℓ → v ≠ u)
    (ha : baseOf j + v * strideOf j ≤ o)
    (hb : o + wd ≤ baseOf j + v * strideOf j + strideOf j) :
    o + wd ≤ baseOf ℓ + u * strideOf ℓ ∨ baseOf ℓ + u * strideOf ℓ + strideOf ℓ ≤ o := by
  rcases Nat.lt_trichotomy j ℓ with hjl | rfl | hℓj
  · exact Or.inl (hb.trans ((hlt hjl).trans (Nat.le_add_right _ _)))
  · exact sub_slot_disj (heq rfl) ha hb
  · exact Or.inr ((hgt hℓj).trans ((Nat.le_add_right _ _).trans ha))

private theorem mul_add_eq_iff {q r u s : ℕ} (hr : r < s) :
    q * s + r = u ↔ q = u / s ∧ r = u % s := by
  refine ⟨fun he => ?_, fun ⟨hq, hm⟩ => by rw [hq, hm, Nat.div_add_mod']⟩
  have hu : u = s * q + r := by rw [← he, Nat.mul_comm]
  have hs : 0 < s := by stride_omega
  exact ⟨by rw [hu, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, Nat.add_zero],
    by rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private structure RegionOrder {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  sc_alt : sentCountBitsOf (canonicalSchedule h) + 1 ≤ altSeedRegionOffOf (canonicalSchedule h)
  mm_alt : mmTabBitOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  lkp_alt : mmLookupEndOff (canonicalMinimapEnv (canonicalSchedule h) 0 0) ≤
    altSeedRegionOffOf (canonicalSchedule h)
  ch_alt : chooseTabOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  el_alt : elemTabOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  ds_alt : dfsScratchOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  sd_alt : seedRegionOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  alt_w : altSeedRegionOffOf (canonicalSchedule h) ≤ waitRegionOffOf (canonicalSchedule h)
  m_s3 : metaRegionOffOf (canonicalSchedule h) ≤ sub3BaseOffOf (canonicalSchedule h)
  alt_s3 : altSeedRegionOffOf (canonicalSchedule h) ≤ sub3BaseOffOf (canonicalSchedule h)
  s3_l2 : sub3BaseOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h)
  l2_lsh : leafSub2BaseOffOf (canonicalSchedule h) ≤ leafSpillHdrBaseOffOf (canonicalSchedule h)
  s3_lsh : sub3BaseOffOf (canonicalSchedule h) ≤ leafSpillHdrBaseOffOf (canonicalSchedule h)
  lsh_wth : leafSpillHdrBaseOffOf (canonicalSchedule h) ≤ workTmpHdrOffOf (canonicalSchedule h)
  lkp_wth : mmLookupEndOff (canonicalMinimapEnv (canonicalSchedule h) 0 0) ≤
    workTmpHdrOffOf (canonicalSchedule h)
  wth_fbo : workTmpHdrOffOf (canonicalSchedule h) + leafHdrBits (canonicalSchedule h) <
    forestBitOffOf (canonicalSchedule h)
  wth_le_fbo : workTmpHdrOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h)
  fbo_pay : forestBitOffOf (canonicalSchedule h) ≤ payloadBaseOffOf h
  pay_sl : payloadBaseOffOf h ≤ leafSlotsBaseOffOf h
  wth_sl : workTmpHdrOffOf (canonicalSchedule h) ≤ leafSlotsBaseOffOf h

private theorem region_order {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : RegionOrder h := by
  let P := canonicalSchedule h
  have hsd : seedRegionOffOf P ≤ altSeedRegionOffOf P := Nat.le_add_right _ _
  have hds : dfsScratchOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hsd)
  have hel : elemTabOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hds)))
  have hch : chooseTabOffOf P ≤ altSeedRegionOffOf P := (Nat.le_add_right _ _).trans hel
  have hlkp : mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hch))
  have hmm : mmTabBitOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlkp)
  have haw : altSeedRegionOffOf P ≤ waitRegionOffOf P := Nat.le_add_right _ _
  have hms : metaRegionOffOf P ≤ sub3BaseOffOf P := Nat.le_add_right _ _
  have has : altSeedRegionOffOf P ≤ sub3BaseOffOf P :=
    haw.trans ((Nat.le_add_right _ _).trans hms)
  have hs2 : sub3BaseOffOf P ≤ leafSub2BaseOffOf P := Nat.le_add_right _ _
  have h2l : leafSub2BaseOffOf P ≤ leafSpillHdrBaseOffOf P := Nat.le_add_right _ _
  have hlw : leafSpillHdrBaseOffOf P ≤ workTmpHdrOffOf P := Nat.le_add_right _ _
  have hwf : workTmpHdrOffOf P + leafHdrBits P < forestBitOffOf P :=
    (canonical_workTmpHdr_bounds h).1
  have hfp : forestBitOffOf P ≤ payloadBaseOffOf h := Nat.le_add_right _ _
  have hps : payloadBaseOffOf h ≤ leafSlotsBaseOffOf h :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hwsl := (Nat.le_add_right _ _).trans (hwf.le.trans (hfp.trans hps))
  exact ⟨(Nat.le_add_right _ _).trans hmm, hmm, hlkp, hch, hel, hds, hsd, haw, hms, has, hs2, h2l,
    hs2.trans h2l, hlw, hlkp.trans (has.trans ((hs2.trans h2l).trans hlw)), hwf,
    (Nat.le_add_right _ _).trans hwf.le, hfp, hps, hwsl⟩

/-- Every inner-level node entry `(j, v_rel)` with `3 ≤ j < P.depth` inside a level-3 DFS subtree
slice finishes at or before the leaf-level relative offset `sub3RelOff P leafSubBits P.depth`. -/
theorem sub3RelOff_inner_le_depth (P : TreeSchedule) (leafSubBits : ℕ)
    {j v_rel : ℕ} (h3j : 3 ≤ j) (hj_lt : j < P.depth)
    (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j) :
    sub3RelOff P leafSubBits j + (v_rel + 1) * sub3NodeBits P leafSubBits j ≤
      sub3RelOff P leafSubBits P.depth := by
  have hsum : sub3RelOff P leafSubBits j +
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P leafSubBits j ≤
      sub3RelOff P leafSubBits P.depth := by
    dsimp only [sub3RelOff]
    rw [← Finset.sum_Ico_succ_top h3j
      (fun m => (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m)]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hj_lt)
  rw [numNodes_div_eq_two_pow_cumBranchFrom P h3j] at hsum
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv_rel) _).trans hsum

private theorem innerPayload_end_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth) (hℓN : ℓ < N)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    ie.payloadBitOff + innerPayloadBits ie ≤
      payloadBaseOffOf h + cumPayloadQuotBitsOf P N +
        cumPayloadSlotsOf P N * Nat.clog 2 P.valBound := by
  intro P ie
  have hq : cumPayloadQuotBitsOf P ℓ +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) ≤ cumPayloadQuotBitsOf P N := by
    simpa only [cumPayloadQuotBitsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0) hℓN
  have hs0 : cumPayloadSlotsOf P ℓ + P.numNodes ℓ * P.tableCap ℓ ≤ cumPayloadSlotsOf P N := by
    simpa only [cumPayloadSlotsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j else 0) hℓN
  have hs : cumPayloadSlotsOf P ℓ * Nat.clog 2 P.valBound +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound ≤
      cumPayloadSlotsOf P N * Nat.clog 2 P.valBound :=
    (Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right (Nat.clog 2 P.valBound) hs0)
  have hu : u.val * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) +
      P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound) ≤
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
        P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound :=
    (StrideOmega.mul_add_le_of_lt u.isLt).trans_eq
      (by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc])
  dsimp only [ie, nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P] at hq hs hu ⊢
  omega

/-- Canonical inner-node payload slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) lies inside
`[payloadBaseOffOf h, leafSlotsBaseOffOf h)`. -/
theorem innerPayload_bounds_canonical {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    payloadBaseOffOf h ≤ ie.payloadBitOff ∧
    ie.payloadBitOff + innerPayloadBits ie ≤ leafSlotsBaseOffOf h :=
  ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    innerPayload_end_le h w streamBase h2 hlt hlt u⟩

private theorem waitSlice_end_le (P : TreeSchedule) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (hℓN : ℓ < N) (u : Fin (P.numNodes ℓ)) :
    (nodeWaitEnv P w streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w streamBase ℓ u.val) ≤ waitBaseOffOf P N :=
  level_slot_end_le (levelWaitSliceBits P) hℓN u.isLt (ite_eq_left ⟨h2, hℓ⟩)

/-- Canonical waiting-list slice for `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) lies inside
`[waitRegionOffOf P, metaRegionOffOf P)`. -/
theorem waitSlice_bounds_canonical (P : TreeSchedule) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    let we := nodeWaitEnv P w streamBase ℓ u.val
    waitRegionOffOf P ≤ we.waitBitOff ∧
    we.waitBitOff + waitSliceBits we ≤ metaRegionOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    waitSlice_end_le P w streamBase h2 hℓ (Nat.lt_succ_of_le hℓ) u⟩

private theorem innerMeta_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    metaRegionOffOf P ≤ ie.metaBitOff ∧
    ie.metaBitOff + innerMetaBits ie ≤ sub3BaseOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    level_slot_end_le (levelInnerMetaSliceBits (canonicalSchedule h)) hlt u.isLt
      (ite_eq_left ⟨h2, hlt⟩)⟩

private theorem sub3_slice_end_le (P : TreeSchedule) (h3 : 3 ≤ P.depth)
    (u₃ : Fin (P.numNodes 3)) :
    sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P) +
      sub3TotalBits P (leafSubBitsOf P) ≤ leafSub2BaseOffOf P := by
  have hu := StrideOmega.mul_add_le_of_lt (s := sub3TotalBits P (leafSubBitsOf P)) u₃.isLt
  have hreg : sub3RegionBitsOf P = P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) :=
    ite_eq_left h3
  dsimp only [leafSub2BaseOffOf]
  omega

private theorem sub3_node_rel_le (P : TreeSchedule) {j v_rel : ℕ}
    (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (hv : v_rel < 2 ^ cumBranchFrom P 3 j) :
    sub3RelOff P (leafSubBitsOf P) j + v_rel * sub3NodeBits P (leafSubBitsOf P) j +
      sub3NodeBits P (leafSubBitsOf P) j ≤ sub3TotalBits P (leafSubBitsOf P) := by
  have htot := sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3j hjd
  rw [numNodes_div_eq_two_pow_cumBranchFrom P h3j] at htot
  have hm := StrideOmega.mul_add_le_of_lt (s := sub3NodeBits P (leafSubBitsOf P) j) hv
  omega

private def sub3NodeOff (P : TreeSchedule) (u₃ j v_rel : ℕ) : ℕ :=
  sub3BaseOffOf P + u₃ * sub3TotalBits P (leafSubBitsOf P) +
    sub3RelOff P (leafSubBitsOf P) j + v_rel * sub3NodeBits P (leafSubBitsOf P) j

private theorem leafSub_eq_ge3 {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let cb := cumBranchFrom P 3 P.depth
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val =
      sub3NodeOff P (u.val / 2 ^ cb) P.depth (u.val % 2 ^ cb) + P.nodeHashSeedBits P.depth ∧
    sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P ∧
    u.val / 2 ^ cb < P.numNodes 3 := by
  intro P cb
  have hns : P.nodeHashSeedBits P.depth =
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h3)),
      ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
  have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P :=
    congrArg (P.nodeHashSeedBits P.depth + ·) (ite_eq_right (Nat.lt_irrefl _))
  refine ⟨?_, hsn, ?_⟩
  · dsimp only [leafSubBitOff, sub3NodeOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, cb, cumBranchFrom, P] at hns hsn ⊢
    rw [ite_eq_right (Nat.not_lt.mpr h3), ite_eq_left h3, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, hsn, hns]
  · refine Nat.div_lt_of_lt_mul ?_
    dsimp only [TreeSchedule.numNodes, cb, cumBranchFrom]
    rw [← Nat.pow_add, Nat.sub_add_cancel (P.cumBranchBits_mono h3)]
    exact u.isLt

private theorem leaf_hdr_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let ls := (canonicalTreeLayout h w base).leafStageEnv
    sub3BaseOffOf P ≤ leafSubBitOff ls u.val ∧
    leafSubBitOff ls u.val + leafSubBitsOf P ≤ leafSpillHdrBaseOffOf P ∧
    leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P := by
  intro P ls
  have r := region_order h
  have hsp : leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt u.isLt) _)
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨hsub_eq, hsn_d, hdiv⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
    have hrel := sub3_node_rel_le P h3 le_rfl
      (Nat.mod_lt u.val (Nat.two_pow_pos (cumBranchFrom P 3 P.depth)))
    have hsl := sub3_slice_end_le P h3 ⟨_, hdiv⟩
    have hl2 := r.l2_lsh
    dsimp only [sub3NodeOff, ls, P] at hsub_eq hsn_d hrel hsl ⊢
    exact ⟨by omega, by omega, hsp⟩
  · have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    have hs2 := r.s3_l2
    dsimp only [ls, leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, leafSpillHdrBaseOffOf,
      leafSub2BitsOf, P] at hm hsp ⊢
    simp only [ite_eq_left (Nat.lt_of_not_ge h3)] at hsp ⊢
    exact ⟨by omega, by omega, hsp⟩

private theorem sub3_node_disj_leafSub {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    {u₃ j v_rel off wd : ℕ} (h3j : 3 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hv : v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j)
    (hlo : sub3NodeOff (canonicalSchedule h) u₃ j v_rel ≤ off)
    (hhi : off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
      sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j)
    (hsame : u₃ = u.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth →
      j = (canonicalSchedule h).depth →
      v_rel = u.val % 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth →
      off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
        (canonicalSchedule h).nodeHashSeedBits j) :
    off + wd ≤ leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
        leafSubBitsOf (canonicalSchedule h) ≤ off := by
  let P := canonicalSchedule h
  obtain ⟨hsub_eq, hsn_d, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
  have hu_rel := sub3_node_rel_le P h3 le_rfl
    (Nat.mod_lt u.val (Nat.two_pow_pos (cumBranchFrom P 3 P.depth)))
  have hj_rel := sub3_node_rel_le P h3j hjd hv
  by_cases hu3 : u₃ = u.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth
  · subst hu3
    rcases lt_or_eq_of_le hjd with hj_lt | hjeq
    · have hin := sub3RelOff_inner_le_depth P (leafSubBitsOf P) h3j hj_lt hv
      rw [Nat.succ_mul] at hin
      dsimp only [sub3NodeOff, P] at hsub_eq hin hhi
      exact Or.inl (by omega)
    · subst hjeq
      by_cases hve :
          v_rel = u.val % 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth
      · subst hve
        exact Or.inl ((hsame rfl rfl rfl).trans_eq hsub_eq.symm)
      · have hd := sub_slot_disj (b := 0) (s := sub3NodeBits P (leafSubBitsOf P) P.depth)
          hve le_rfl le_rfl
        dsimp only [sub3NodeOff, P] at hsub_eq hsn_d hd hlo hhi
        omega
  · have hd := sub_slot_disj (b := sub3BaseOffOf P) (s := sub3TotalBits P (leafSubBitsOf P))
      hu3 le_rfl le_rfl
    dsimp only [sub3NodeOff, P] at hsub_eq hsn_d hu_rel hj_rel hd hlo hhi
    omega

private theorem leafSub_disj {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {v u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)} (hvu : v ≠ u) :
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val +
        leafSubBitsOf (canonicalSchedule h) ≤
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
        leafSubBitsOf (canonicalSchedule h) ≤
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val := by
  have hvn := Fin.val_ne_of_ne hvu
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨hveq, hvsn, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 v
    have hmod := Nat.mod_lt v.val (Nat.two_pow_pos
      (cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth))
    exact sub3_node_disj_leafSub h h3 u
      (u₃ := v.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth)
      h3 le_rfl hmod ((Nat.le_add_right _ _).trans_eq hveq.symm)
      (by rw [hveq, hvsn, Nat.add_assoc])
      fun hd _ hm => absurd ((Nat.div_add_mod' v.val (2 ^ _)).symm.trans
        ((mul_add_eq_iff hmod).mpr ⟨hd, hm⟩)) hvn
  · dsimp only [leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv]
    simp only [ite_eq_left (Nat.lt_of_not_ge h3)]
    exact sub_slot_disj hvn le_rfl le_rfl

/-! ## Section 2: Prefix and Shared Region Congruence -/

/-- Rebuild `TreeMemRep` for `st'` from `hrep0` when `ClmulTabRep` holds on `mem'`, every bitstream
slice in `[0, altSeedRegionOffOf P)` agrees with `mem₀`, `st'` keeps `seeds` and `sentCount`, and
the five mutable region invariants (`sub3Matches`, `rootRep`, `innerRep`, `waitRep`, `leavesRep`)
hold on `mem'`. -/
theorem treeMemRep_of_preserved_prefix
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hseeds : st'.seeds = st.seeds)
    (hsc : st'.sentCount = st.sentCount)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hpre : ∀ off width,
      off + width ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hsub3 : 3 ≤ (canonicalSchedule h).depth →
      ∀ u₃ : Fin ((canonicalSchedule h).numNodes 3),
        Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
          (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h))
          st' u₃
          (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
            ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
              u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
            (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem'))
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe
      (fun u₁ => (st'.roots u₁).table) mem')
    (hinner : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
      (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound
        (st'.inner ℓ h2 hlt u).table mem')
    (hwait : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
      (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        (st'.nodeWait ℓ h2 hℓ u) mem')
    (hleaves : ∀ u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
        (canonicalTreeLayout h w base).sp.memBits
        ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
        (canonicalSchedule h).valBound scheme u.val
        (st'.leaves u).toFixedEncoded mem') :
    TreeMemRep h w base scheme st' padCard mem' := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have r := region_order h
  have hrdy := canonical_seedEvalReady_forest (s := ⟨mem₀, base + totalSpaceWords h w⟩)
    h hU le_rfl hrep0.clmulRep
  have hcl_w : clmulChunkBits P.cap ≤ w :=
    (Nat.le_mul_of_pos_left _ Nat.two_pos).trans hrdy.h2bTri_lt.le
  have hseed (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
      (h0 : st.seeds.seed ℓ hℓ u = extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem₀) :
      st'.seeds.seed ℓ hℓ u = extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem' := by
    have hend : seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ + P.nodeHashSeedBits ℓ ≤
        altSeedRegionOffOf P :=
      level_slot_end_le (levelSeedSliceBits P) (Nat.lt_succ_of_le hℓ) u.isLt
        (levelSeedSliceBits_eq P hℓ)
    rw [hseeds, h0]
    refine (extractNodeSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hrdy.dt_charBits_lt_w (seedBitOff := 0) ?_ hdt).le,
        (hrdy.branchBits_lt hlt).le⟩)
      fun pos _ hhi => hpre pos 1 (Nat.le_trans hhi hend)).symm
    have hrt : P.routerSeedBits ℓ ≤ P.nodeHashSeedBits ℓ := by
      dsimp only [TreeSchedule.nodeHashSeedBits]
      split_ifs with hℓ0
      · exact hℓ0 ▸ le_rfl
      · exact Nat.le_add_right _ _
    exact (Nat.zero_add _).le.trans (hrt.trans ((Nat.le_add_left _ _).trans (hend.trans
      (r.alt_s3.trans (r.s3_lsh.trans (r.lsh_wth.trans r.wth_le_fbo))))))
  refine ⟨hclmul, ?_,
    hrep0.mmTabRep.congr fun _ _ _ hb => hpre _ _ (hb.trans r.lkp_alt),
    hrep0.mmTransRep.congr fun _ _ _ hb => hpre _ _ (hb.trans r.ch_alt),
    hrep0.chooseRep.congr fun _ _ _ hb => hpre _ _ (hb.trans r.el_alt),
    hrep0.descRep.congr fun _ _ hb => hpre _ _ (hb.trans r.ds_alt),
    fun h3 => hrep0.dfsTabRep.congr (fun _ _ hb => hpre _ _ (hb.trans
      ((Nat.add_le_add_left (ite_eq_left h3 : dfsTabBitsOf P = _).symm.le
        (dfsTabOffOf P)).trans r.sd_alt))) h3,
    ?_, fun ℓ h1 hℓ u => hseed ℓ hℓ u (hrep0.nodeSeedsRep ℓ h1 hℓ u),
    hsub3, hroot, hinner, hwait, hleaves,
    (hpre 0 _ ((Nat.zero_add _).le.trans ((Nat.le_succ _).trans r.sc_alt))).trans
      (hrep0.sentCount_eq.trans hsc.symm),
    ⟨hrep0.padCard_eq.1, (hpre _ 1 r.sc_alt).trans hrep0.padCard_eq.2⟩⟩
  · refine Eq.trans (funext fun a => extractPerm_congr fun k => ?_) hrep0.schemeExtracted
    have hk := StrideOmega.mul_add_le_of_lt (s := schemeElemBitsOf P) k.isLt
    have ha := StrideOmega.mul_add_le_of_lt
      (s := (leafU P + leafN P) * schemeElemBitsOf P) a.isLt
    exact hpre _ _ (((Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left hk _).trans
      ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left ha (schemeBitOffOf P))))).trans r.mm_alt)
  · simpa only [Nat.zero_mul, Nat.add_zero] using
      hseed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
        (by simpa only [Nat.zero_mul, Nat.add_zero] using hrep0.topSeedRep)

private theorem root_and_pot_congr {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem₀ mem' : ℕ → ℕ}
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem₀)
    (hread : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ payloadBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨h01, h12, h23, h34, h45, h5e, _, _, _, _, _⟩ := rootOff_le fe
  have h5 : rootPoolValOff fe ≤ payloadBaseOffOf h := (Nat.le_add_right _ _).trans_eq h5e
  exact ⟨hroot.congr hread, rootForestPot_eq_of_hdr_dir
    (fun _ _ ha hb => hread _ _ ha (hb.trans (h12.trans (h23.trans (h34.trans (h45.trans h5))))))
    (fun _ _ ha hb => hread _ _ ((h01.trans (h12.trans (h23.trans h34))).trans ha) (hb.trans h5))⟩

private theorem sub3Matches_of_node_reads {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hseeds : st'.seeds = st.seeds)
    (hmeta : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2 hlt v).table.tableMeta = (st.inner j h2 hlt v).table.tableMeta)
    (hnonleaf : 3 ≤ (canonicalSchedule h).depth → ∀ (u₃ j v_rel : ℕ),
      3 ≤ j → j ≤ (canonicalSchedule h).depth →
      v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j →
      ∀ off wd, sub3NodeOff (canonicalSchedule h) u₃ j v_rel ≤ off →
        off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
          sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j →
        off + wd ≤ leafSub2BaseOffOf (canonicalSchedule h) →
        (j = (canonicalSchedule h).depth →
          off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
            (canonicalSchedule h).nodeHashSeedBits j) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀)
    (hleaf : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w mem₀ =
        (Cslib.BitString.subsetEquiv (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
          ((canonicalSchedule h).nLow (canonicalSchedule h).depth)
          ⟨(st.leaves v).dom, (st.leaves v).card_dom⟩).val →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w mem' =
        (Cslib.BitString.subsetEquiv (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
          ((canonicalSchedule h).nLow (canonicalSchedule h).depth)
          ⟨(st'.leaves v).dom, (st'.leaves v).card_dom⟩).val)
    (h3 : 3 ≤ (canonicalSchedule h).depth) (u₃ : Fin ((canonicalSchedule h).numNodes 3)) :
    Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h)) st' u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem') := by
  let P := canonicalSchedule h
  let bOff := sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P)
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
  have hlen : sub3TotalBits P (leafSubBitsOf P) ≤ w :=
    ((Nat.le_add_right _ _).trans (canonical_sub3TotalBits_add_idBits3_le h h3)).trans
      ((Nat.div_le_self _ _).trans hL)
  have hu3_end := sub3_slice_end_le P h3 u₃
  refine sub3SubtreeMatches_of_slice (P := P) (leafSubBits := leafSubBitsOf P) (baseOff := bOff)
    hlen fun j h3j hjd v_rel hv_rel => ?_
  intro u_j nOff
  obtain ⟨hs0, hm0⟩ := (hrep0.sub3Matches h3 u₃).2 bOff mem₀ rfl j h3j hjd v_rel hv_rel
  have hj_rel := sub3_node_rel_le P h3j hjd hv_rel
  have hno_end : nOff + sub3NodeBits P (leafSubBitsOf P) j ≤ leafSub2BaseOffOf P := by
    dsimp only [nOff, bOff]
    omega
  have hns_le : P.nodeHashSeedBits j ≤ sub3NodeBits P (leafSubBitsOf P) j := Nat.le_add_right _ _
  have hns_hi := Nat.add_le_add_left hns_le nOff
  refine ⟨?_, ?_⟩
  · rw [hseeds]
    exact hs0.trans (by simpa only [Nat.add_zero] using
      (extractNodeSeed_congr_of_slice (relOff := 0)
        (hns_le.trans ((Nat.le_add_left _ _).trans (hj_rel.trans hlen))) (Nat.zero_add _).le
        (hnonleaf h3 u₃.val j v_rel h3j hjd hv_rel nOff _ le_rfl hns_hi
          (hns_hi.trans hno_end) fun _ => le_rfl)).symm)
  · by_cases hj_lt : j < P.depth
    · rw [dite_eq_left hj_lt]
      rw [dite_eq_left (show j < (canonicalSchedule h).depth from hj_lt)] at hm0
      have hme : nOff + P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) =
          nOff + sub3NodeBits P (leafSubBitsOf P) j :=
        (Nat.add_assoc _ _ _).trans
          (congrArg (nOff + ·) (congrArg (P.nodeHashSeedBits j + ·) (ite_eq_left hj_lt)).symm)
      rw [hmeta j (by omega) hj_lt]
      exact hm0.congr le_rfl rfl rfl (hnonleaf h3 u₃.val j v_rel h3j hjd hv_rel _ _
        (Nat.le_add_right _ _) hme.le (hme.le.trans hno_end)
        fun he => absurd he (Nat.ne_of_lt hj_lt))
    · rw [dite_eq_right hj_lt]
      rw [dite_eq_right (show ¬ j < (canonicalSchedule h).depth from hj_lt)] at hm0
      have hjeq : j = P.depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hj_lt)
      subst hjeq
      obtain ⟨hdeq, _, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u_j
      obtain ⟨hq, hr⟩ := (mul_add_eq_iff (u := u_j.val) hv_rel).mp
        (congrArg (· + v_rel) (Nat.shiftLeft_eq _ _).symm)
      have hoff : nOff + P.nodeHashSeedBits P.depth =
          leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u_j.val := by
        dsimp only [nOff, bOff, P] at hq hr ⊢
        rw [hdeq, ← hq, ← hr, sub3NodeOff]
      dsimp only
      rw [hoff]
      refine hleaf u_j ?_
      rw [← hoff]
      exact hm0

private theorem sub3Matches_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hseeds : st'.seeds = st.seeds)
    (hmeta : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2 hlt v).table.tableMeta = (st.inner j h2 hlt v).table.tableMeta)
    (hdom : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).dom = (st.leaves v).dom)
    (hread : ∀ off width,
      sub3BaseOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ leafSpillHdrBaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (h3 : 3 ≤ (canonicalSchedule h).depth) (u₃ : Fin ((canonicalSchedule h).numNodes 3)) :
    Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h)) st' u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem') :=
  sub3Matches_of_node_reads hU hrep0 hseeds hmeta
    (fun _ _ _ _ _ _ _ o wd hlo _ hend _ => hread o wd
      (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))).trans hlo) (hend.trans (region_order h).l2_lsh))
    (fun v hm0 =>
      let ⟨hlo, hhi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h v
      (hread _ _ hlo hhi).trans (hm0.trans
        (congrArg (fun S => (Cslib.BitString.subsetEquiv _ _ S).val) (Subtype.ext (hdom v).symm))))
    h3 u₃

private theorem innerRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (htbl : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2 hlt v).table = (st.inner j h2 hlt v).table)
    (hmeta_r : ∀ off width,
      metaRegionOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ sub3BaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hpay_r : ∀ off width,
      payloadBaseOffOf h ≤ off → off + width ≤ leafSlotsBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound
      (st'.inner j h2 hlt v).table mem' := by
  obtain ⟨hm_lo, hm_hi⟩ :=
    innerMeta_bounds h w (canonicalTreeLayout h w base).mm.streamBase h2 hlt v
  obtain ⟨hp_lo, hp_hi⟩ :=
    innerPayload_bounds_canonical h w (canonicalTreeLayout h w base).mm.streamBase j h2 hlt v
  rw [htbl j h2 hlt v]
  exact (hrep0.innerRep j h2 hlt v).congr (hmeta_r _ _ hm_lo hm_hi)
    fun _ _ ha hb => hpay_r _ _ (hp_lo.trans ha) (hb.trans hp_hi)

private theorem waitRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hwait_eq : ∀ (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      st'.nodeWait j h2 hj v = st.nodeWait j h2 hj v)
    (hread : ∀ off width,
      waitRegionOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ metaRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase j v.val)
      (st'.nodeWait j h2 hj v) mem' := by
  obtain ⟨hw_lo, hw_hi⟩ := waitSlice_bounds_canonical (canonicalSchedule h) w
    (canonicalTreeLayout h w base).mm.streamBase j h2 hj v
  rw [hwait_eq j h2 hj v]
  exact (hrep0.waitRep j h2 hj v).congr fun _ _ ha hb =>
    hread _ _ (hw_lo.trans ha) (hb.trans hw_hi)

private theorem splitLeaf_congr {ls : LeafStageEnv} {memBits Q V v : ℕ}
    {scheme : DynamicMatching.Scheme ls.mm.uLeaf ls.mm.nLeaf}
    {enc : Minimap.FixedEncoded ls.mm.uLeaf ls.mm.nLeaf (Q * V)} {mem₀ mem' : ℕ → ℕ}
    (hl : SplitLeafRep ls memBits Q V scheme v enc mem₀)
    (hsub : readBitsAt ls.mm.streamBase (leafSubBitOff ls v) ls.subBits ls.mm.w mem' =
      readBitsAt ls.mm.streamBase (leafSubBitOff ls v) ls.subBits ls.mm.w mem₀)
    (hsp : readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls v) ls.leafSpillHdrBits ls.mm.w mem' =
      readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls v) ls.leafSpillHdrBits ls.mm.w mem₀)
    (hsl : ∀ off width,
      leafSlotsBitOff ls memBits v ≤ off →
      off + width ≤ leafSlotsBitOff ls memBits v + ls.mm.nLeaf * memBits →
      readBitsAt ls.mm.streamBase off width ls.mm.w mem' =
        readBitsAt ls.mm.streamBase off width ls.mm.w mem₀) :
    SplitLeafRep ls memBits Q V scheme v enc mem' := by
  refine ⟨hl.wf, hsub.trans hl.sub_eq, hsp.trans hl.spill_eq, fun b => Eq.trans ?_ (hl.slots_eq b)⟩
  have hb := StrideOmega.mul_add_le_of_lt (s := memBits) b.isLt
  set sOff := leafSlotsBitOff ls memBits v + b.val * memBits
  have hlo : leafSlotsBitOff ls memBits v ≤ sOff := Nat.le_add_right _ _
  have hhi : sOff + memBits ≤ leafSlotsBitOff ls memBits v + ls.mm.nLeaf * memBits :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left hb _)
  dsimp only [readLeafSlotVal, readLeafSlot]
  split_ifs with hm0 hle
  · rfl
  · rw [hsl sOff memBits hlo hhi]
  · rw [hsl sOff ls.mm.w hlo (by omega), hsl (sOff + ls.mm.w) (memBits - ls.mm.w)
      (by omega) (by omega)]

private theorem leavesRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (henc : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).toFixedEncoded = (st.leaves v).toFixedEncoded)
    (hhdr_r : ∀ off width,
      sub3BaseOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hsl_r : ∀ off width, leafSlotsBaseOffOf h ≤ off →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
      (canonicalSchedule h).valBound scheme v.val (st'.leaves v).toFixedEncoded mem' := by
  have r := region_order h
  obtain ⟨hs_lo, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h v
  rw [henc v]
  exact splitLeaf_congr (hrep0.leavesRep v)
    (hhdr_r _ _ hs_lo (hs_hi.trans r.lsh_wth))
    (hhdr_r _ _ (r.s3_lsh.trans (Nat.le_add_right _ _)) hsp_hi)
    fun _ _ ha _ => hsl_r _ _ ((Nat.le_add_right _ _).trans ha)

/-! ## Section 3: Canonical Split-Leaf Header Commit -/

private theorem treeMemRep_of_leaf_write {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem₂ : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem₂)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (ln' : (canonicalSchedule h).LeafNode)
    (hseed_ln : ln'.leafMeta.seed = (st.leaves u).leafMeta.seed)
    (hwait_ln : ln'.leafMeta.wait = (st.leaves u).leafMeta.wait)
    (hsplit : SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
      (canonicalSchedule h).valBound scheme u.val ln'.toFixedEncoded mem₂)
    (hpre_r : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      (off + width ≤ leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSubBitsOf (canonicalSchedule h) ≤ off) →
      (off + width ≤ leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSpillHdrBitsOf (canonicalSchedule h) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₂ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hpost_r : ∀ off width, forestBitOffOf (canonicalSchedule h) ≤ off →
      (off + width ≤ leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val ∨
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val +
          (canonicalTreeLayout h w base).mm.nLeaf *
            (canonicalTreeLayout h w base).sp.memBits ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₂ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateLeaf u ln') padCard mem₂ ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem₂ =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let P := canonicalSchedule h
  have r := region_order h
  have hseeds := st.seeds_updateLeaf_of_seed_eq u ln' hseed_ln
  obtain ⟨hsub_lo, hsub_hi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  have hsub_r (o wd : ℕ) (hb : o + wd ≤ leafSpillHdrBaseOffOf P) hd :=
    hpre_r o wd (hb.trans r.lsh_wth) hd (Or.inl (hb.trans (Nat.le_add_right _ _)))
  have hpre_s3 (o wd : ℕ) (hb : o + wd ≤ sub3BaseOffOf P) :=
    hsub_r o wd (hb.trans r.s3_lsh) (Or.inl (hb.trans hsub_lo))
  have hmid (o wd : ℕ) (ha : forestBitOffOf P ≤ o) (hb : o + wd ≤ leafSlotsBaseOffOf h) :=
    hpost_r o wd ha (Or.inl (hb.trans (Nat.le_add_right _ _)))
  obtain ⟨hroot', hpot'⟩ := root_and_pot_congr hrep0.rootRep
    fun o wd ha hb => hmid o wd ha (hb.trans r.pay_sl)
  refine ⟨treeMemRep_of_preserved_prefix hU hrep0 hseeds rfl hclmul
    (fun o wd hb => hpre_s3 o wd (hb.trans r.alt_s3))
    (sub3Matches_of_node_reads hU hrep0 hseeds (fun _ _ _ _ => rfl)
      (fun h3 _ _ _ h3j hjd hv o wd hlo hhi hend hdep => hsub_r o wd (hend.trans r.l2_lsh)
        (sub3_node_disj_leafSub h h3 u h3j hjd hv hlo hhi fun _ hj _ => hdep hj))
      fun v hm0 => ?_) hroot'
    (innerRep_congr_all hrep0 (fun _ _ _ _ => rfl) (fun o wd _ hb => hpre_s3 o wd hb)
      fun o wd ha hb => hmid o wd (r.fbo_pay.trans ha) hb)
    (waitRep_congr_all hrep0 (fun j h2 hj v => ?_)
      fun o wd _ hb => hpre_s3 o wd (hb.trans r.m_s3)) (fun v => ?_), hpot'⟩
  · rcases eq_or_ne v u with rfl | hvu
    · simp only [TreeSchedule.TreeState.updateLeaf, Function.update_self]
      have hdiv := Minimap.val_eq_headerEquiv_symm ln'.toFixedEncoded.header
      have hK := hrep0.mmTabRep.spillRadix_pos
      refine hsplit.sub_eq.trans ?_
      dsimp only [TreeLayout.leafStageEnv, canonicalTreeLayout, canonicalMinimapEnv,
        leafSpillRadix, leafX, leafN] at hdiv hK ⊢
      rw [hdiv, Nat.add_mul_div_left _ _ (Nat.pow_pos hK),
        Nat.div_eq_of_lt (finFunctionFinEquiv _).isLt, Nat.zero_add]
      exact congrArg (fun S => (Cslib.BitString.subsetEquiv _ _ S).val)
        (Subtype.ext (Minimap.activeSet_eq_headerEquiv_symm ln'.toFixedEncoded).symm)
    · obtain ⟨_, hvs_hi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h v
      simp only [TreeSchedule.TreeState.updateLeaf, Function.update_of_ne hvu]
      exact (hsub_r _ _ hvs_hi (leafSub_disj h hvu)).trans hm0
  · by_cases hs : ∃ heq : j = (canonicalSchedule h).depth, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      simp only [TreeSchedule.TreeState.nodeWait_depth, TreeSchedule.TreeState.updateLeaf,
        Function.update_self, hwait_ln]
    · exact st.nodeWait_updateLeaf_other u ln' h2 hj v (not_exists.mp hs)
  · rcases eq_or_ne v u with rfl | hvu
    · simpa only [TreeSchedule.TreeState.updateLeaf, Function.update_self] using hsplit
    · obtain ⟨_, hvs_hi, hvsp⟩ := leaf_hdr_bounds (w := w) (base := base) h v
      have hvn := Fin.val_ne_of_ne hvu
      simp only [TreeSchedule.TreeState.updateLeaf, Function.update_of_ne hvu]
      exact splitLeaf_congr (hrep0.leavesRep v) (hsub_r _ _ hvs_hi (leafSub_disj h hvu))
        (hpre_r _ _ hvsp (Or.inr (hsub_hi.trans (Nat.le_add_right _ _)))
          (sub_slot_disj hvn le_rfl le_rfl))
        fun o wd ha hb => hpost_r o wd
          ((r.fbo_pay.trans r.pay_sl).trans ((Nat.le_add_right _ _).trans ha))
          (sub_slot_disj hvn ha hb)

/-- Postcondition of `commitLeaf_canonical_spec` after committing leaf `u`'s staged header from
`s₁` against the pre-update memory `mem₀`. -/
structure CommitLeafPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st' : (canonicalSchedule h).TreeState) (mem₀ : ℕ → ℕ) (s₁ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₁`. -/
  frontier_eq : t.frontier = s₁.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Canonical tree memory representation holds for the updated state `st'`. -/
  rep : TreeMemRep h w base scheme st' padCard t.mem
  /-- Root-forest potential matches the pre-update memory `mem₀`. -/
  pot_eq : rootForestPot (canonicalTreeLayout h w base).fe t.mem =
    rootForestPot (canonicalTreeLayout h w base).fe mem₀
  /-- Every bitstream slice starting at or above `workTmpHdrOffOf` (including `workPathOffOf`) is
  unchanged from `s₁.mem`. -/
  post_work : ∀ off width, workTmpHdrOffOf (canonicalSchedule h) ≤ off →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₁.mem

/-- Canonical specification for `Layout.commitLeafHdrGenProg (tl.leafStageEnv, u.val)`: commits the
staged header of `ln'.toFixedEncoded` from `workTmpHdrOff` back into `leafSubBitOff` and
`leafSpillHdrBitOff`, establishing `CommitLeafHdrPre` and a cost-`12` `Memory.FramedTriple`
confined to `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`. -/
theorem commitLeaf_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ : ℕ → ℕ} {s₁ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr1 : base + totalSpaceWords h w ≤ s₁.frontier)
    (hwf1 : Memory.WellFormed w s₁)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul1 : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₁.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (ln' : (canonicalSchedule h).LeafNode)
    (hseed_ln : ln'.leafMeta.seed = (st.leaves u).leafMeta.seed)
    (hwait_ln : ln'.leafMeta.wait = (st.leaves u).leafMeta.wait)
    (hleaf1 : LeafMinimapRep (canonicalTreeLayout h w base).mm
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth * (canonicalSchedule h).valBound)
      scheme
      ⟨(canonicalTreeLayout h w base).wl.workTmpHdrOff,
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val⟩
      ln'.toFixedEncoded s₁.mem)
    (hframe1 : ∀ off width,
      (off + width ≤ (canonicalTreeLayout h w base).wl.workTmpHdrOff ∨
        (canonicalTreeLayout h w base).wl.workTmpHdrOff +
          (canonicalTreeLayout h w base).mm.hdrBits ≤ off) →
      (off + width ≤ leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val ∨
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val +
          (canonicalTreeLayout h w base).mm.nLeaf *
            (canonicalTreeLayout h w base).sp.memBits ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    CommitLeafHdrPre w (tl.leafStageEnv, u.val) s₁ ∧
    Memory.FramedTriple w s₁ (commitLeafHdrGenProg (tl.leafStageEnv, u.val)) 12
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => CommitLeafPost h w base padCard scheme (st.updateLeaf u ln') mem₀ s₁ t := by
  intro P tl
  have r := region_order h
  obtain ⟨_, hsub_hi, hsp_u⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  have hwth_slu : workTmpHdrOffOf P ≤ leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val :=
    r.wth_sl.trans (Nat.le_add_right _ _)
  have hpre1 (o wd : ℕ) (hb : o + wd ≤ workTmpHdrOffOf P) :=
    hframe1 o wd (Or.inl hb) (Or.inl (hb.trans hwth_slu))
  have htab1 := hrep0.mmTabRep.congr fun _ _ _ hb => hpre1 _ _ (hb.trans r.lkp_wth)
  have hrdy := canonical_seedEvalReady_forest h hU hfr1 hclmul1
  have hsb_w := (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w
  obtain ⟨hsp_w, hsub_e, hsp_e, htab_e, hl_pre⟩ :=
    canonical_leaf_stage_bounds h hU hfr1 htab1 hclmul1 u
  refine ⟨⟨forestBitOffOf P, rfl, hsb_w, hsp_w, htab1.hdrBits_le_w, hl_pre, hsub_e, hsp_e, htab_e,
      r.wth_fbo, le_of_le_of_eq (Nat.pow_pos htab1.spillRadix_pos)
        (htab1.powK_eq _ le_rfl).symm, hrdy.hfit_tb, hrdy.hfr_st⟩, ?_⟩
  have hft := commitLeafHdrGenProg_minimapToSplit_framedTriple (w := w)
    (totalBits := forestBitOffOf P) (memBits := tl.sp.memBits) (Q := P.quotUniv P.depth)
    (V := P.valBound) (ls := tl.leafStageEnv) (u := u.val)
    rfl hwf1 htab1 hsb_w hsp_w ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _))
    ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right 1 _)))
    hleaf1 (Or.inl (hsub_hi.trans (Nat.le_add_right _ _)))
    (Or.inl (hsub_hi.trans (r.lsh_wth.trans hwth_slu))) (Or.inl (hsp_u.trans hwth_slu))
    ((Nat.le_add_right _ _).trans_lt hsub_e) ((Nat.le_add_right _ _).trans_lt hsp_e)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_e)
    ((Nat.le_add_right _ _).trans_lt r.wth_fbo) hrdy.hfr_st
  refine ((hft.wellFormed hwf1).frame_mem (D := Set.Ico tl.dfs.sc.clmulBase tl.mm.streamBase)
    (R := ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w) hclmul1
    (fun _ _ heq hc => hc.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt)
      fun a ha1 ha2 => (heq a ⟨ha1, ha2⟩).symm)
    (Set.disjoint_left.mpr fun _ hs hd => Nat.not_le.mpr hd.2 hs.1)
    (fun _ hd => hd.2.trans_le hrdy.hfr_cl)).mono le_rfl
    fun _ t ⟨⟨⟨hfr2, hsplit, hdisj2⟩, hwf2⟩, hcl2⟩ => ?_
  have hpost_w (o wd : ℕ) (ha : workTmpHdrOffOf P ≤ o) :=
    hdisj2 o wd (Or.inr (hsub_hi.trans (r.lsh_wth.trans ha))) (Or.inr (hsp_u.trans ha))
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_leaf_write hU hrep0 hcl2 u ln' hseed_ln hwait_ln hsplit
    (fun o wd hb d1 d2 => (hdisj2 o wd d1 d2).trans (hpre1 o wd hb))
    (fun o wd ha ds => (hpost_w o wd (r.wth_le_fbo.trans ha)).trans
      (hframe1 o wd (Or.inr (r.wth_fbo.le.trans ha)) ds))
  exact ⟨hfr2, hwf2, hrep', hpot', hpost_w⟩

/-! ## Section 4: Single-Region Write-Frame Theorems -/

/-- Preserve `TreeMemRep` across a single-root mutation at `u₁` confined to
`[tl.fe.forestBitOff, tl.fe.forestBitOff + rootForestBits tl.fe)` when `rn'` preserves `u₁`'s hash
seed and `ClmulTabRep` holds on `mem'`. -/
theorem treeMemRep_of_root_write
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (rn' : (canonicalSchedule h).RootNode)
    (hseed_rn : rn'.seed = (st.roots u₁).seed)
    (hroot' : RootStorageRep h (canonicalTreeLayout h w base).fe
      (Function.update (fun v => (st.roots v).table) u₁ rn'.table) mem')
    (hframe : ∀ off width,
      (off + width ≤ (canonicalTreeLayout h w base).fe.forestBitOff ∨
        (canonicalTreeLayout h w base).fe.forestBitOff +
          rootForestBits (canonicalTreeLayout h w base).fe ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateRoot u₁ rn') padCard mem' := by
  have r := region_order h
  have hs3_w := r.s3_lsh.trans r.lsh_wth
  have hpre (o wd : ℕ) (hb : o + wd ≤ workTmpHdrOffOf (canonicalSchedule h)) :=
    hframe o wd (Or.inl (hb.trans r.wth_le_fbo))
  have hpost (o wd : ℕ) (ha : payloadBaseOffOf h ≤ o) := hframe o wd (Or.inr ha)
  have hseeds := st.seeds_updateRoot_of_seed_eq u₁ rn' hseed_rn
  have hrt_eq : (fun v => ((st.updateRoot u₁ rn').roots v).table) =
      Function.update (fun v => (st.roots v).table) u₁ rn'.table :=
    funext fun v => by
      rcases eq_or_ne v u₁ with rfl | hv
      · simp only [TreeSchedule.TreeState.updateRoot, Function.update_self]
      · simp only [TreeSchedule.TreeState.updateRoot, Function.update_of_ne hv]
  exact treeMemRep_of_preserved_prefix hU hrep0 hseeds rfl hclmul
    (fun o wd hb => hpre o wd (hb.trans (r.alt_s3.trans hs3_w)))
    (sub3Matches_congr_all hU hrep0 hseeds (fun _ _ _ _ => rfl) (fun _ => rfl)
      fun o wd _ hb => hpre o wd (hb.trans r.lsh_wth))
    (by rwa [hrt_eq])
    (innerRep_congr_all hrep0 (fun _ _ _ _ => rfl) (fun o wd _ hb => hpre o wd (hb.trans hs3_w))
      fun o wd ha _ => hpost o wd ha)
    (waitRep_congr_all hrep0 (fun _ h2 hj v => st.nodeWait_updateRoot u₁ rn' h2 hj v)
      fun o wd _ hb => hpre o wd (hb.trans (r.m_s3.trans hs3_w)))
    (leavesRep_congr_all hrep0 (fun _ => rfl) (fun o wd _ hb => hpre o wd hb)
      fun o wd ha => hpost o wd (r.pay_sl.trans ha))

/-- Preserve `TreeMemRep` and `rootForestPot` across a payload-only mutation of inner node `(ℓ, u)`
(`2 ≤ ℓ < depth`) when `nd'` keeps `seed`, `wait`, and `table.tableMeta`, and `ClmulTabRep` holds
on `mem'`. -/
theorem treeMemRep_of_innerPayload_write
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (nd' : (canonicalSchedule h).InnerNode ℓ)
    (hseed_nd : nd'.seed = (st.inner ℓ h2 hlt u).seed)
    (hwait_nd : nd'.wait = (st.inner ℓ h2 hlt u).wait)
    (hmeta_nd : nd'.table.tableMeta = (st.inner ℓ h2 hlt u).table.tableMeta)
    (hinner_self : InnerTableRep
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound nd'.table mem')
    (hframe : ∀ off width,
      (off + width ≤
          (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).payloadBitOff ∨
        (nodeInnerTableEnv h w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).payloadBitOff +
          innerPayloadBits
            (nodeInnerTableEnv h w
              (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateInner ℓ h2 hlt u nd') padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  have r := region_order h
  have hw_p := r.wth_le_fbo.trans r.fbo_pay
  have hs3_p := r.s3_lsh.trans (r.lsh_wth.trans hw_p)
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w sb ℓ h2 hlt u
  have hpre (o wd : ℕ) (hb : o + wd ≤ payloadBaseOffOf h) :=
    hframe o wd (Or.inl (hb.trans hp_lo))
  have hseeds := st.seeds_updateInner_of_seed_eq h2 hlt u nd' hseed_nd
  obtain ⟨hroot', hpot'⟩ := root_and_pot_congr hrep0.rootRep fun o wd _ hb => hpre o wd hb
  refine ⟨treeMemRep_of_preserved_prefix hU hrep0 hseeds rfl hclmul
    (fun o wd hb => hpre o wd (hb.trans (r.alt_s3.trans hs3_p)))
    (sub3Matches_congr_all hU hrep0 hseeds (fun j h2j hltj v => ?_) (fun _ => rfl)
      fun o wd _ hb => hpre o wd (hb.trans (r.lsh_wth.trans hw_p)))
    hroot' (fun j h2j hltj v => ?_)
    (waitRep_congr_all hrep0 (fun j h2j hj v => ?_)
      fun o wd _ hb => hpre o wd (hb.trans (r.m_s3.trans hs3_p)))
    (leavesRep_congr_all hrep0 (fun _ => rfl) (fun o wd _ hb => hpre o wd (hb.trans hw_p))
      fun o wd ha => hframe o wd (Or.inr (hp_hi.trans ha))), hpot'⟩
  · by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      rw [st.inner_updateInner_self, hmeta_nd]
    · rw [st.inner_updateInner_of_ne h2 hlt u nd' h2j hltj v (not_exists.mp hs)]
  · by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      rwa [st.inner_updateInner_self]
    · have hne := not_exists.mp hs
      rw [st.inner_updateInner_of_ne h2 hlt u nd' h2j hltj v hne]
      exact (hrep0.innerRep j h2j hltj v).congr
        (hpre _ _ ((innerMeta_bounds h w sb h2j hltj v).2.trans hs3_p))
        fun o wd ha hb => hframe o wd (level_slot_disj
          (baseOf := fun m => payloadBaseOffOf h + cumPayloadQuotBitsOf P m +
            cumPayloadSlotsOf P m * Nat.clog 2 P.valBound)
          (strideOf := fun m => P.tableCap m * (Nat.clog 2 (P.quotUniv m) + Nat.clog 2 P.valBound))
          (j := j) (ℓ := ℓ) (v := v.val) (u := u.val)
          (fun hjl => innerPayload_end_le h w sb h2j hltj hjl v)
          (fun hℓj => innerPayload_end_le h w sb h2 hlt hℓj u)
          (fun heq => by
            subst heq
            exact Fin.val_ne_of_ne (hne rfl)) ha hb)
  · by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
    · obtain ⟨rfl, rfl⟩ := hs
      rw [TreeSchedule.TreeState.nodeWait_inner _ h2 hlt,
        TreeSchedule.TreeState.nodeWait_inner _ h2 hlt, st.inner_updateInner_self, hwait_nd]
    · exact st.nodeWait_updateInner_other h2 hlt u nd' h2j hj v (not_exists.mp hs)

/-- Preserve `TreeMemRep` and `rootForestPot` across a waiting-list mutation at node `(ℓ, u)`
(`2 ≤ ℓ ≤ depth`) when `st'` preserves `seeds`, `sentCount`, `roots`, inner `table`s, leaf
`toFixedEncoded`s, and all other `nodeWait`s, and `ClmulTabRep` holds on `mem'`. -/
theorem treeMemRep_of_wait_write
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hseeds : st'.seeds = st.seeds)
    (hsc : st'.sentCount = st.sentCount)
    (hroots : st'.roots = st.roots)
    (hinner_tbl : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2j hltj v).table = (st.inner j h2j hltj v).table)
    (hleaves_enc : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).toFixedEncoded = (st.leaves v).toFixedEncoded)
    (hwait_self : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      (st'.nodeWait ℓ h2 hℓ u) mem')
    (hwait_other : ∀ (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (∀ heq : j = ℓ, heq ▸ v ≠ u) →
      st'.nodeWait j h2j hj v = st.nodeWait j h2j hj v)
    (hframe : ∀ off width,
      (off + width ≤
          (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff ∨
        (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff +
          waitSliceBits
            (nodeWaitEnv (canonicalSchedule h) w
              (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme st' padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  have r := region_order h
  have hm_fbo := r.m_s3.trans (r.s3_lsh.trans (r.lsh_wth.trans r.wth_le_fbo))
  obtain ⟨hw_lo, hw_hi⟩ := waitSlice_bounds_canonical P w sb ℓ h2 hℓ u
  have hpost (o wd : ℕ) (ha : metaRegionOffOf P ≤ o) := hframe o wd (Or.inr (hw_hi.trans ha))
  obtain ⟨hroot', hpot'⟩ := root_and_pot_congr hrep0.rootRep
    fun o wd ha _ => hpost o wd (hm_fbo.trans ha)
  refine ⟨treeMemRep_of_preserved_prefix hU hrep0 hseeds hsc hclmul
    (fun o wd hb => hframe o wd (Or.inl ((hb.trans r.alt_w).trans hw_lo)))
    (sub3Matches_congr_all hU hrep0 hseeds
      (fun j h2j hltj v => congrArg StorageTable.tableMeta (hinner_tbl j h2j hltj v))
      (fun v => congrArg Minimap.activeSet (hleaves_enc v))
      fun o wd ha _ => hpost o wd (r.m_s3.trans ha))
    (by rwa [hroots])
    (innerRep_congr_all hrep0 hinner_tbl (fun o wd ha _ => hpost o wd ha)
      fun o wd ha _ => hpost o wd ((hm_fbo.trans r.fbo_pay).trans ha))
    (fun j h2j hj v => ?_)
    (leavesRep_congr_all hrep0 hleaves_enc (fun o wd ha _ => hpost o wd (r.m_s3.trans ha))
      fun o wd ha => hpost o wd ((hm_fbo.trans (r.fbo_pay.trans r.pay_sl)).trans ha)), hpot'⟩
  by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
  · obtain ⟨rfl, rfl⟩ := hs
    exact hwait_self
  · have hne := not_exists.mp hs
    rw [hwait_other j h2j hj v hne]
    exact (hrep0.waitRep j h2j hj v).congr fun o wd ha hb => hframe o wd (level_slot_disj
      (baseOf := waitBaseOffOf P) (strideOf := nodeWaitSliceBits P)
      (j := j) (ℓ := ℓ) (v := v.val) (u := u.val)
      (fun hjl => waitSlice_end_le P w sb h2j hj hjl v)
      (fun hℓj => waitSlice_end_le P w sb h2 hℓ hℓj u)
      (fun heq => by
        subst heq
        exact Fin.val_ne_of_ne (hne rfl)) ha hb)

/-! ## Section 5: Non-Vacuity Check -/

/-- Closed `ValidRegime` witness at `U = 2 ^ w` unconditionally instantiating
`waitSlice_bounds_canonical` at level `2`, plus a stage-then-commit instantiation of
`commitLeaf_canonical_spec` and identity-update instantiations of `treeMemRep_of_root_write` and
`treeMemRep_of_wait_write` conditional on `TreeMemRep` (whose initialization is deferred under
`#5349`). -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let we := nodeWaitEnv P w tl.mm.streamBase 2 0
      waitRegionOffOf P ≤ we.waitBitOff ∧
      we.waitBitOff + waitSliceBits we ≤ metaRegionOffOf P ∧
      (∀ scheme st padCard (s : Memory.State),
        0 + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w 0 scheme st padCard s.mem →
        let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
        let u : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
        let s₁ := (Memory.spec 0).clientState s (stageLeafHdrGenProg (tl.leafStageEnv, u.val))
        TreeMemRep h w 0 scheme (st.updateRoot u₁ (st.roots u₁)) padCard s.mem ∧
        (TreeMemRep h w 0 scheme st padCard s.mem ∧
          rootForestPot tl.fe s.mem = rootForestPot tl.fe s.mem) ∧
        CommitLeafHdrPre w (tl.leafStageEnv, u.val) s₁ ∧
        Memory.FramedTriple w s₁ (commitLeafHdrGenProg (tl.leafStageEnv, u.val)) 12
          (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
          fun _ t => CommitLeafPost h w 0 padCard scheme
            (st.updateLeaf u (st.leaves u)) s₁.mem s₁ t) := by
  let L := thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm]
  have hreg : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le,
      Nat.two_pow_pos L, le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two]
        exact Nat.le_mul_of_pos_right _
          (lt_of_lt_of_le (by decide) (ValidRegime.four_le_thresholdLogN 1 1))⟩
  let P := canonicalSchedule hreg
  let tl := canonicalTreeLayout hreg (2 * L) 0
  obtain ⟨hw_lo, hw_hi⟩ := waitSlice_bounds_canonical P (2 * L) tl.mm.streamBase 2 le_rfl
    P.two_le_depth ⟨0, P.numNodes_pos 2⟩
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, hreg, le_rfl, hw_lo, hw_hi,
    fun scheme st padCard s hfr hwf hrep => ?_⟩
  let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let u : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
  obtain ⟨_, _, _, hfr1, hwf1, hrep1, hleaf1, _, _⟩ :=
    stageLeaf_canonical_spec le_rfl hfr hwf hrep u
  exact ⟨treeMemRep_of_root_write le_rfl hrep hrep.clmulRep u₁ (st.roots u₁) rfl
      (by
        rw [Function.update_eq_self u₁ (fun v => (st.roots v).table)]
        exact hrep.rootRep) (fun _ _ _ => rfl),
    treeMemRep_of_wait_write le_rfl hrep hrep.clmulRep le_rfl P.two_le_depth
      ⟨0, P.numNodes_pos 2⟩ rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ => rfl)
      (hrep.waitRep 2 le_rfl P.two_le_depth ⟨0, P.numNodes_pos 2⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl),
    commitLeaf_canonical_spec le_rfl (hfr.trans_eq hfr1.symm) hwf1 hrep1 hrep1.clmulRep u
      (st.leaves u) rfl rfl hleaf1 (fun _ _ _ _ => rfl)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

end
