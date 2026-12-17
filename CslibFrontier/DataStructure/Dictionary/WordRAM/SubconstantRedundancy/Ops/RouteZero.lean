/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RouteZeroProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready

/-!
# Canonical Level `0 → 1` Routing Specifications on `TreeLayout` and `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.1 and Section 5.6). Connects the `Ops.RouteZeroProg` Word-RAM programs to the canonical
`TreeLayout` and `TreeMemRep` invariants (`Ops.Ready`, `Ops.Frame`):

1. **Canonical seed bounds (`canonical_seedBound`)**: proves that every per-node hash seed slice
   `[off, off + nodeHashSeedBits ℓ)` fits inside `workTmpHdrOffOf P` (`≤ layoutTotalBits h` and
   `< U`) across `ValidRegime`.
2. **Layout projections and canonical parameter builder (`descEnvOf`, `routeZeroEnvOf`,
   `buildPrimZeroOne_canonical_spec`)**: extracts `DescLookupEnv` and `RouteZeroEnv` from
   `TreeLayout` and proves `BuildZeroOneStepPre` and `Memory.FramedTriple` (`cost ≤ 96`, frame `∅`)
   recovering `mkPrimZeroOneParams` under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`.
3. **Top-level key routing (`routeKeyToCoordOne_spec`)**: proves `RouteKeyToCoordOnePre` and
   `Memory.FramedTriple` for `routeKeyToCoordOneGenProg` (`cost ≤ 96 + routerRoundCostBound P 0
   P.cap + idCompressorCostBound P 1 P.cap`), mapping `(tag, idx)` to `st.seeds.levelCoordEquiv 1`
   while preserving `TreeMemRep` and `rootForestPot`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.descEnvOf`,
  `routeZeroEnvOf`: projections from `TreeLayout` to `DescLookupEnv` and `RouteZeroEnv`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seedBound`:
  canonical per-node hash seed bounds inside `workTmpHdrOffOf`, `layoutTotalBits`, and `U`.
* `buildPrimZeroOne_canonical_spec`: canonical recovery of `mkPrimZeroOneParams` from `TreeMemRep`.
* `routeKeyToCoordOne_spec`: framed canonical refinement for `routeKeyToCoordOneGenProg`,
  preserving `TreeMemRep` and `rootForestPot`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

/-! ## Section 1: Canonical Seed Bounds and `TreeLayout` Projections -/

/-- Canonical per-node hash seed slice bound inside `workTmpHdrOffOf P` (`≤ layoutTotalBits h`
and `< U`). -/
theorem canonical_seedBound {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ : ℕ} (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let off := seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ
    off + P.nodeHashSeedBits ℓ ≤ workTmpHdrOffOf P ∧
    off + P.nodeHashSeedBits ℓ ≤ layoutTotalBits h ∧
    off + P.nodeHashSeedBits ℓ < U := by
  intro P off
  have h1 : seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P := by
    have hsub : ∑ j ∈ Finset.range (ℓ + 1), levelSeedSliceBits P j ≤
        ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hℓ 1))
    rw [Finset.sum_range_succ] at hsub
    dsimp only [seedBaseOffOf, altSeedRegionOffOf]
    omega
  have h2 : u.val * P.nodeHashSeedBits ℓ + P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ := by
    have hm := Nat.mul_le_mul_right (P.nodeHashSeedBits ℓ) u.isLt
    rw [Nat.succ_mul] at hm
    dsimp only [levelSeedSliceBits]
    by_cases h0 : ℓ = 0
    · subst h0
      have hu0 : u.val = 0 := by
        have hu_lt := u.isLt.trans_eq (TreeSchedule.numNodes_zero P)
        omega
      rw [hu0, Nat.zero_mul, Nat.zero_add, ite_eq_left rfl]
      exact le_rfl
    · rwa [ite_eq_right h0, ite_eq_left hℓ]
  have h3 : altSeedRegionOffOf P ≤ workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf]
    omega
  have hw_fbo : workTmpHdrOffOf P ≤ forestBitOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    omega
  have hfbo_tb : forestBitOffOf P ≤ layoutTotalBits h := by
    dsimp only [P, layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  have hfbo_lt := (forestBitOff_slack_and_lt h).2.2
  have hoff_wth : off + P.nodeHashSeedBits ℓ ≤ workTmpHdrOffOf P := by
    dsimp only [off]
    omega
  exact ⟨hoff_wth, (hoff_wth.trans hw_fbo).trans hfbo_tb,
    (hoff_wth.trans hw_fbo).trans_lt hfbo_lt⟩

/-- Project the `9`-word `DescLookupEnv` from `tl : TreeLayout`. -/
@[expose] def descEnvOf (tl : TreeLayout) : DescLookupEnv :=
  ⟨tl.dfs.sc, tl.dfs.descBaseOff, tl.dfs.descFieldBits⟩

/-- Project the `11`-word `RouteZeroEnv` from `tl : TreeLayout`. -/
@[expose] def routeZeroEnvOf (tl : TreeLayout) : RouteZeroEnv :=
  ⟨tl.dl.univ, tl.dl.branchBits0, descEnvOf tl⟩

/-! ## Section 2: Canonical Level-`0 ↔ 1` Recovery (`buildPrimZeroOne_canonical_spec`) -/

private theorem canonical_descBase_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ layoutTotalBits h := by
  dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf, forestBitOffOf,
    workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
    workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
    workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf, workTmpHdrOffOf,
    leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf,
    waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf]
  omega

/-- Canonical `buildPrimZeroOneGenProg` specification over `canonicalTreeLayout h w base`: proves
`BuildZeroOneStepPre` and `Memory.FramedTriple` (`cost ≤ 96`, frame `∅`) producing
`mkPrimZeroOneParams`, under `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, frontier fit, and `TreeMemRep`. -/
theorem buildPrimZeroOne_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let de := descEnvOf tl
    BuildZeroOneStepPre w de s ∧
    Memory.FramedTriple w s (buildPrimZeroOneGenProg de) 96 ∅ fun p0 t =>
      p0 = mkPrimZeroOneParams P w tl.mm.streamBase
        (seedBaseOffOf P 0) (seedBaseOffOf P 1) (P.nodeHashSeedBits 1)
        tl.dfs.sc.clmulBase base P.cap ∧
      t = s := by
  intro P tl de
  have hrdy := canonical_seedEvalReady h hU hV hfr hrep.clmulRep
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le (by decide) P.two_le_depth
  have hany_of : P.usesDoubleTabRouter 0 →
      ((Finset.range P.depth).filter fun ℓ => P.usesDoubleTabRouter ℓ).Nonempty := fun hdt =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0d, hdt⟩⟩
  have hfb_w : descFieldBits P ≤ w := by
    dsimp only [descFieldBits, P]
    exact (canonicalSchedule_univ h).symm ▸ Nat.clog_le_of_le_pow hU
  have hrd_pre : ∀ ℓ ≤ P.depth, LevelDescAccessPre w
      ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, ℓ⟩ s := fun ℓ hℓ =>
    have hbd_ℓ := (Nat.add_le_add_left (Nat.mul_le_mul_right (24 * descFieldBits P)
      (Nat.add_le_add_right hℓ 1)) (descBaseOffOf P)).trans (canonical_descBase_le h)
    ⟨_, rfl, hrep.descRep.fieldBits_pos, hfb_w, hbd_ℓ, hrdy.hfit_tb.of_le hbd_ℓ, hrdy.hfr_st⟩
  have h1w : 1 < w := by
    have := h.two_mul_n_le_univ
    have := h.two_le_n
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ((by omega : 2 ^ 1 < U).trans_le hU)
  have hsc_eq : de.sc = mkCanonicalScalars P w tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap :=
    rfl
  have hbs_pre : BuildStepCoordPre w
      ⟨de.sc, (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0).toStepParent,
        (mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 1).toStepChild,
        seedBaseOffOf P 0, P.nodeHashSeedBits 0, seedBaseOffOf P 1, P.nodeHashSeedBits 1⟩ s := by
    refine ⟨h1w, fun hu1 => ?_⟩
    rw [hsc_eq] at hu1 ⊢
    dsimp only [mkCanonicalScalars, mkCanonicalLevelDesc, LevelDesc.toStepParent] at hu1 ⊢
    by_cases hdt : P.usesDoubleTabRouter 0
    · obtain ⟨hc1, _, hcb_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
      have hnh := (canonical_seedBound h (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩).2.2
      dsimp only [TreeSchedule.nodeHashSeedBits] at hnh
      rw [ite_eq_left rfl] at hnh
      have hfit_rc : Fits w (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) :=
        (((((Nat.le_mul_of_pos_left _ hc1).trans (Nat.le_mul_of_pos_right _
          (Nat.two_pow_pos _))).trans hcb_le).trans (Nat.le_add_left _ _)).trans_lt hnh).trans_le hU
      simp only [hany_of hdt, ↓reduceIte]
      exact ⟨hfit_rc.of_le (Nat.le_mul_of_pos_right _ hc1), hfit_rc⟩
    · rw [decide_eq_false (fun h0 => hdt h0.2)] at hu1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one] at hu1
  have hd0 : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 0⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0 :=
    hrep.descRep 0 (Nat.zero_le _)
  have hd1 : readLevelDescPure ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 1⟩
      s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 1 :=
    hrep.descRep 1 (Nat.one_le_of_lt P.two_le_depth)
  have hpre : BuildZeroOneStepPre w de s :=
    ⟨hrd_pre 0 (Nat.zero_le _), hrd_pre 1 (Nat.one_le_of_lt P.two_le_depth), by
      rw [hd0, hd1]
      exact hbs_pre⟩
  refine ⟨hpre, (buildPrimZeroOne_framedTriple hpre).mono le_rfl fun p0 t ⟨hp0, ht⟩ => ⟨?_, ht⟩⟩
  rw [hp0, hd0, hd1, clientResult_buildStepCoordGenProg, hsc_eq]
  unfold mkPrimZeroOneParams mkRouterEvalParams mkIdTriParams setRouterBitOff
  dsimp only [mkCanonicalScalars, mkCanonicalLevelDesc, canonicalLayoutOffsets,
    LevelDesc.toStepParent, LevelDesc.toStepChild]
  by_cases hdt : P.usesDoubleTabRouter 0
  · simp only [h0d, hdt, and_self, decide_true, ↓reduceIte, hany_of hdt, Nat.le_refl]
  · simp only [h0d, hdt, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      zero_ne_one, Nat.le_refl]

/-! ## Section 3: Canonical Top-Level Routing (`routeKeyToCoordOne_spec`) -/

private theorem canonical_routeZero_inputs_ok
    {U V n R p_min q_min p_max q_max w base tag idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U)
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨
      (tag = 1 ∧ idx < n ∧ x.val = U + idx))
    {u₀ : Fin ((canonicalSchedule h).numNodes 0)}
    {lo₀ : Fin (2 ^ (canonicalSchedule h).branchBits 0)}
    {hi₀ : Fin ((canonicalSchedule h).routerRightUniv 0)}
    (hp0 : (canonicalSchedule h).paddedToPrimZeroEquiv x = (u₀, (lo₀, hi₀))) :
    let tl := canonicalTreeLayout h w base
    paddedSplitZero tl.dl.univ tl.dl.branchBits0 tag idx = (lo₀.val, hi₀.val) ∧
    (∀ s : Memory.State,
      PaddedSplitZeroPre w ((tl.dl.univ, tl.dl.branchBits0), (tag, idx)) s) ∧
    Fits w hi₀.val := by
  intro tl
  obtain ⟨hp0_1, hp0_2⟩ := (canonicalSchedule h).paddedToPrimZeroEquiv_snd x hp0
  have h2B_lt : 2 * 2 ^ (canonicalSchedule h).branchBits 0 ≤ 2 ^ w := by
    have h1d : 1 ≤ (canonicalSchedule h).depth :=
      Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
    have h1k : 1 ≤ treeDepth U (redundancyRatio n R) := (canonicalSchedule_depth h) ▸ h1d
    obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
    obtain ⟨hNT, _⟩ := numNodes_mul_targetSize_bounds (hT_pos 1 h1k) (hT_le 1 h1k)
    have hN1 : (canonicalSchedule h).numNodes 1 = 2 ^ (canonicalSchedule h).branchBits 0 := by
      rw [(canonicalSchedule h).numNodes_succ 0, (canonicalSchedule h).numNodes_zero, one_mul]
      rfl
    have hN1_eq := canonicalSchedule_numNodes_eq h h1d
    have hB_n : 2 ^ (canonicalSchedule h).branchBits 0 ≤ n := by
      rw [← hN1, hN1_eq]
      exact (Nat.le_mul_of_pos_right _ (hT_pos 1 h1k)).trans hNT
    have h2nU := h.two_mul_n_le_univ
    dsimp only [Fits] at hfitU
    omega
  have hR0_lt : (canonicalSchedule h).routerRightUniv 0 < U :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (two_mul_routerRightUniv_zero_lt_univ h)
  have hr_fit : Fits w hi₀.val := hi₀.isLt.trans (Nat.lt_of_lt_of_le hR0_lt hfitU.le)
  have hxy : paddedSplitZero tl.dl.univ tl.dl.branchBits0 tag idx = (lo₀.val, hi₀.val) := by
    dsimp only [tl, canonicalTreeLayout]
    rw [canonicalSchedule_univ h, hp0_1, hp0_2]
    rcases hx_key with ⟨rfl, _, hx_eq⟩ | ⟨rfl, _, hx_eq⟩
    · rw [hx_eq]
      exact paddedSplitZero_real_eq U _ idx
    · rw [hx_eq]
      exact paddedSplitZero_sentinel_eq U _ idx
  refine ⟨hxy, fun _ => ?_, hr_fit⟩
  dsimp only [PaddedSplitZeroPre, tl, canonicalTreeLayout]
  rw [canonicalSchedule_univ h]
  rcases hx_key with ⟨rfl, hidx, _⟩ | ⟨rfl, hidx, hx_eq⟩
  · exact ⟨hfitU, hfitU.of_le hidx.le, h2B_lt, fun hn => False.elim (hn rfl)⟩
  · have h2nU := h.two_mul_n_le_univ
    refine ⟨hfitU, hfitU.of_le (by omega), h2B_lt, fun _ => ?_⟩
    rw [← hx_eq, ← hp0_2]
    exact hr_fit

private theorem canonical_routeZero_mem_transport
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hw_pos : 0 < w) (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hst : ∀ a, (canonicalTreeLayout h w base).mm.streamBase ≤ a →
      a < (canonicalTreeLayout h w base).mm.streamBase +
        packedWords (layoutTotalBits h) 1 w →
      mem' a = mem a) :
    let tl := canonicalTreeLayout h w base
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot tl.fe mem' = rootForestPot tl.fe mem := by
  intro tl
  have hwth_lt : workTmpHdrOffOf (canonicalSchedule h) ≤ layoutTotalBits h := by
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf, forestBitOffOf,
      workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
      workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
      workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
    omega
  have hrba_all : ∀ off width, off + width ≤ layoutTotalBits h →
      readBitsAt tl.mm.streamBase off width w mem' =
        readBitsAt tl.mm.streamBase off width w mem := fun _ _ hle =>
    readBitsAt_congr_of_add_le hw_pos hle hst
  have hrep' := congrTreeMemRep_nonwork hU hrep hcl
    (fun off width hhi => hrba_all off width (hhi.trans hwth_lt)) (fun _ _ _ => hrba_all _ _)
  have hfbo_tb : tl.fe.forestBitOff + rootForestBits tl.fe ≤ layoutTotalBits h := by
    change forestBitOffOf (canonicalSchedule h) +
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) ≤
      layoutTotalBits h
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  have hrba_hdr : ∀ k < 2 * tl.fe.numRoots,
      readBitsAt tl.fe.streamBase (tl.fe.forestBitOff + k * tl.fe.ptrBits)
        tl.fe.ptrBits tl.fe.w mem' =
      readBitsAt tl.fe.streamBase (tl.fe.forestBitOff + k * tl.fe.ptrBits)
        tl.fe.ptrBits tl.fe.w mem := fun k hk =>
    hrba_all _ _ (by
      have hmul : (k + 1) * tl.fe.ptrBits ≤ 2 * tl.fe.numRoots * tl.fe.ptrBits :=
        Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at hmul
      dsimp only [rootForestBits, rootForestMetaBits, rootHdrBits] at hfbo_tb
      omega)
  have hcnt : rootCountsOf tl.fe mem' = rootCountsOf tl.fe mem := by
    funext u
    dsimp only [rootCountsOf]
    split_ifs with hu
    · exact hrba_hdr (2 * u) (by omega)
    · rfl
  have hpool : rootPoolPot (rootPoolEnv tl.fe) (rootCountsOf tl.fe mem') mem' =
      rootPoolPot (rootPoolEnv tl.fe) (rootCountsOf tl.fe mem) mem := by
    rw [hcnt]
    refine Finset.sum_congr rfl fun u hu => congrArg
      (rootSlabPot (rootPoolEnv tl.fe).slabSize (rootCountsOf tl.fe mem u)) ?_
    refine hrba_all (rootPoolOff tl.fe + (2 + u) * tl.fe.ptrBits) tl.fe.ptrBits ?_
    have hu_lt : u < tl.fe.numRoots := Finset.mem_range.mp hu
    have hsc_bd : (2 + u + 1) * tl.fe.ptrBits ≤ rootPoolDirFieldsOf tl.fe * tl.fe.ptrBits := by
      dsimp only [rootPoolDirFieldsOf]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul (2 + u) 1, one_mul] at hsc_bd
    dsimp only [rootForestBits, rootForestMetaBits, rootPoolOff, rootQuotArrOff,
      rootKeyArrOff, rootSlicesOff] at hfbo_tb ⊢
    omega
  have hins : (∑ u ∈ Finset.range tl.fe.numRoots, readRootInsCount tl.fe mem' u) =
      ∑ u ∈ Finset.range tl.fe.numRoots, readRootInsCount tl.fe mem u :=
    Finset.sum_congr rfl fun u hu => by
      have hu_lt := Finset.mem_range.mp hu
      exact hrba_hdr (2 * u + 1) (by omega)
  refine ⟨hrep', ?_⟩
  dsimp only [rootForestPot]
  rw [hpool, hins]

/-- Canonical `Memory.FramedTriple` specification for `routeKeyToCoordOneGenProg`: routes
`(tag, idx)` (`tag = 0` for real key `u : Fin U`, `tag = 1` for sentinel key `i : Fin n`) to
`st.seeds.levelCoordEquiv 1` in `cost ≤ 96 + routerRoundCostBound P 0 P.cap +
idCompressorCostBound P 1 P.cap`, modifying only scratch/workspace words (`base ≤ a` outside
`[tl.mm.streamBase, tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w)`) and preserving
`TreeMemRep` and `rootForestPot`. -/
theorem routeKeyToCoordOne_spec
    {U V n R p_min q_min p_max q_max w base padCard tag idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hfitU : Fits w U) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : (tag = 0 ∧ idx < U ∧ x.val = idx) ∨
      (tag = 1 ∧ idx < n ∧ x.val = U + idx)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := routeKeyToCoordOneGenProg (routeZeroEnvOf tl, (tag, idx))
    let c₁ := st.seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let S := {a | ¬(tl.mm.streamBase ≤ a ∧
      a < tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w) ∧ base ≤ a}
    RouteKeyToCoordOnePre w (routeZeroEnvOf tl, (tag, idx)) s ∧
    Memory.FramedTriple w s prog
      (96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap)) S
      fun res s' =>
        res = ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩ ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        TreeMemRep h w base scheme st padCard s'.mem ∧
        rootForestPot tl.fe s'.mem = rootForestPot tl.fe s.mem := by
  intro P tl prog c₁ S
  have hrdy := canonical_seedEvalReady h hfitU.le hV hfr hrep.clmulRep
  have hs0_bd : seedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ layoutTotalBits h := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      (canonical_seedBound h (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩).2.1
  have hs1_bd : ∀ u : Fin (P.numNodes 1),
      seedBaseOffOf P 1 + u.val * P.nodeHashSeedBits 1 + P.nodeHashSeedBits 1 ≤
        layoutTotalBits h := fun u =>
    (canonical_seedBound h (Nat.one_le_of_lt P.two_le_depth) u).2.1
  obtain ⟨hbp_pre, hbp_ft⟩ := buildPrimZeroOne_canonical_spec hfitU.le hV hfr hrep
  rcases hp0 : P.paddedToPrimZeroEquiv x with ⟨u₀, lo₀, hi₀⟩
  obtain ⟨hxy_eq, hps_pre, hr_fit⟩ :=
    canonical_routeZero_inputs_ok h hfitU (base := base) hx_key hp0
  obtain ⟨hpz_pre, hpz_ft⟩ := primZeroToCoordOneProg_spec hrdy hwf hs0_bd hs1_bd
    hrep.topSeedRep (fun u => hrep.nodeSeedsRep 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) u)
    lo₀ hi₀ hr_fit
  have hbp_res :=
    ((buildPrimZeroOne_state_res (descEnvOf tl) s).2.trans
      (buildPrimZeroOne_framedTriple hbp_pre).post.1.symm).trans hbp_ft.post.1
  have hc₁_eq : st.seeds.primOneToCoordOneEquiv (st.seeds.primZeroToOneEquiv
      (⟨0, P.numNodes_pos 0⟩, (lo₀, hi₀))) = c₁ := by
    dsimp only [c₁]
    rw [st.seeds.levelCoordEquiv_one, st.seeds.levelOneCoordEquiv_apply, hp0,
      Subsingleton.elim (⟨0, P.numNodes_pos 0⟩ : Fin (P.numNodes 0)) u₀]
  refine ⟨⟨hps_pre (s := s), hbp_pre, by
    dsimp only [routeZeroEnvOf]
    rw [hbp_res, hxy_eq]
    exact hpz_pre⟩, ?_⟩
  dsimp only [prog, routeZeroEnvOf]
  rw [routeKeyToCoordOneGenProg_eq]
  rw [← Nat.zero_add (96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap))]
  refine Memory.FramedTriple.bind_same
    (c₂ := 96 + (routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap))
    (((paddedSplitZero_framedTriple w _ _ tag idx s).frame_mono
      (Set.empty_subset S)).mono le_rfl fun xy t₁ hxy => ?_)
  rw [hxy.1, hxy.2, hxy_eq]
  refine Memory.FramedTriple.bind_same
    (c₂ := routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap)
    ((hbp_ft.frame_mono (Set.empty_subset S)).mono le_rfl fun p0 t₂ hp0 => ?_)
  rw [hp0.1, hp0.2]
  refine (hpz_ft.frame_mono ?_).mono le_rfl fun res s' hp => ?_
  · intro a ha
    dsimp only [S]
    rcases ha with haR | haI
    · have hdisj := routerScratch_disjoint_of_ready (seedBitOff := seedBaseOffOf P 0) hrdy
        (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
      exact ⟨fun hst => Set.disjoint_left.mp hdisj.1 haR hst, hdisj.2.2 a haR⟩
    · obtain ⟨_, _, _, hdisj_ss⟩ := hrdy.hid_tri_ready 1 le_rfl (Nat.one_le_of_lt P.two_le_depth)
      dsimp only [triScratchSet, mkPrimZeroOneParams, mkIdTriParams] at haI
      obtain ⟨ha1, ha2⟩ := Set.mem_Ico.mp haI
      refine ⟨fun ⟨h1, h2⟩ => ?_, ha1⟩
      dsimp only [tl, P] at h1 h2 ha2
      omega
  · obtain ⟨hr, hfr', hwf', hrdy', hst', _⟩ := hp
    obtain ⟨hrep', hpot'⟩ := canonical_routeZero_mem_transport
      (lt_of_le_of_lt (Nat.zero_le _) hrdy.h2bTri_lt) hfitU.le hrep hrdy'.htab hst'
    exact ⟨hc₁_eq ▸ hr, hfr', hwf', hrep', hpot'⟩

/-! ## Section 4: Unconditional Non-Vacuity Witness -/

private example :
    ∃ (U V n R : ℕ) (h : ValidRegime U V n R 1 1 2 1),
      seedBaseOffOf (canonicalSchedule h) 0 +
        (canonicalSchedule h).nodeHashSeedBits 0 < U ∧
      (∀ base, (routeZeroEnvOf (canonicalTreeLayout h U base)).univ = U) := by
  let L := thresholdLogN 1 2
  have h4 := ValidRegime.four_le_thresholdLogN 1 2
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have hU_up : (2 ^ (2 * L)) ^ 1 ≤ (2 ^ L) ^ (1 + 2) := by
    rw [pow_one, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hreg : ValidRegime (2 ^ (2 * L)) 1 (2 ^ L) (2 ^ L) 1 1 2 1 := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hU_eq.le, hU_up,
      Nat.two_pow_pos _, le_rfl, ?_⟩
    rw [Nat.log_pow Nat.one_lt_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hsb := (canonical_seedBound hreg (Nat.zero_le _)
    ⟨0, (canonicalSchedule hreg).numNodes_pos 0⟩).2.2
  rw [Nat.zero_mul, Nat.add_zero] at hsb
  exact ⟨_, _, _, _, hreg, hsb, fun _ => canonicalSchedule_univ hreg⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
