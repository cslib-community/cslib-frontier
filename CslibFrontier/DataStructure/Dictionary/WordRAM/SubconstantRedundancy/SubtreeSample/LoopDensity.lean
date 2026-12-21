/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.ForLoop
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Schedule
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Coordinate-Routing Recurrences, Value Slices, and Truncated PMF Density Bridges

Pure mathematical and probabilistic bridges for subtree seed resampling toward `#5349`
([LiLiangYuZhou2024], Section 5.5, Algorithm 4,
[arXiv:2310.20536v1](https://arxiv.org/html/2310.20536v1#S5)):

1. **Coordinate-routing recurrences (`§1`)**: proves `quotMergeEquiv_val`, `quotAt_succ_val_eq`,
   `routeStep_coord_vals`, and canonical width bounds `canonical_quot_and_xR_bounds`.
2. **Monotone value slices (`§2`)**: defines `sliceCut` and `spliceSlicePerm`, proving endpoint
   characterization `lt_sliceCut_iff`, monotonicity, and `bucketRankPerm_bkt_mono`.
3. **Good-seed envelope & partial subtree densities (`§3`)**: equates
   `PMF.uniformOfFinset (goodNodeSeeds P ℓ s)` with `evalWith (P.goodSeedLaw hcr) (queryGoodOrArb)`,
   defines `replaceSeedRow`, `partialSubtreeDensity`, and `subtreeSeedDensity`, and proves the
   base, support-goodness, and outer-step PMF identities.
4. **Idealized truncated distribution bridges (`§4`)**: connects `subtreeSeedDensity` and
   root-by-root `foldStepPMF` sweeps directly to `TreeSchedule.initIdealTrunc` and
   `TreeSchedule.stepIdealTrunc`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.sliceCut`,
  `spliceSlicePerm`: monotone array slice endpoints and local slice permutations.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.replaceSeedRow`,
  `primSetZero`, `partialSubtreeDensity`, `subtreeSeedDensity`: row-replacement operator, root
  primitive-ID set, and closed-form joint PMF densities over `P.InSubtree lvl0 u₀`.

## Main results

* `quotMergeEquiv_val`, `quotAt_succ_val_eq`, `routeStep_coord_vals`,
  `canonical_quot_and_xR_bounds`: routing coordinate recurrences and `ValidRegime` width bounds.
* `lt_sliceCut_iff`, `bucketRankPerm_bkt_mono`: monotone slice-partition and bucket-rank bounds.
* `uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb`, `partialSubtreeDensity_base`,
  `isGoodNodeSeed_of_partialSubtreeDensity_ne_zero`, `partialSubtreeDensity_step`:
  single-node and subtree density laws.
* `evalWith_initIdealTrunc_toFull_apply`, `stepIdealTrunc_toFull_eq_initIdealTrunc_of_root_bad`,
  `eq_evalWith_stepIdealTrunc_of_subtreeSeedDensity`, `foldRootSubtrees_eq_initIdealTrunc`:
  exact PMF equivalences to `TreeSchedule.initIdealTrunc` and `TreeSchedule.stepIdealTrunc`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: Coordinate-Routing Identities and Canonical Width Bounds -/

/-- Arithmetic form `(q, r) ↦ q * 2 ^ remBits m + r` of
`TreeSchedule.SeedAssignment.quotMergeEquiv`. -/
theorem quotMergeEquiv_val (P : TreeSchedule) {m : ℕ} (h1 : 1 ≤ m)
    (q : Fin (P.quotUniv m)) (r : Fin (2 ^ P.remBits m)) :
    (TreeSchedule.SeedAssignment.quotMergeEquiv (P := P) h1 (q, r)).val =
      q.val * 2 ^ P.remBits m + r.val := by
  rw [TreeSchedule.SeedAssignment.val_quotMergeEquiv, Nat.shiftLeft_eq]

/-- Quotient value recurrence at level `m + 1 ≤ depth`: `xR` at `m = 0`, and
`quotAt m * 2 ^ remBits m + xR` at `m ≥ 1`. -/
theorem quotAt_succ_val_eq (P : TreeSchedule) (seeds : P.SeedAssignment) {m : ℕ}
    (hm : m + 1 ≤ P.depth) (x : Fin P.paddedUniv) :
    let (_, _, xR) := seeds.primCoordAt (m + 1) hm x
    (seeds.quotAt (m + 1) (Nat.succ_pos m) hm x).val =
      if hpos : 0 < m then
        (seeds.quotAt m hpos (by omega) x).val * 2 ^ P.remBits m + xR.val
      else
        xR.val := by
  cases m with
  | zero =>
    rcases hpc : seeds.primCoordAt (0 + 1) hm x with ⟨_, _, xR⟩
    dsimp only
    rw [dite_eq_right (Nat.lt_irrefl 0)]
    dsimp only [TreeSchedule.SeedAssignment.quotAt]
    rw [seeds.levelCoordEquiv_one, seeds.levelOneCoordEquiv_apply,
      seeds.primOneToCoordOneEquiv_apply,
      ← seeds.primCoordAt_one (Nat.one_le_of_lt P.two_le_depth) x, hpc]
    rfl
  | succ k =>
    rcases hpc : seeds.primCoordAt (k + 1 + 1) hm x with ⟨u', id', xR⟩
    dsimp only
    rw [dite_eq_left (Nat.succ_pos k)]
    have hlt_k : k + 1 < P.depth := Nat.lt_of_succ_le hm
    dsimp only [TreeSchedule.SeedAssignment.quotAt]
    rw [seeds.levelCoordEquiv_succ (Nat.succ_pos k) hlt_k, Equiv.trans_apply,
      seeds.stepCoordEquiv_apply]
    dsimp only
    rw [quotMergeEquiv_val, ← seeds.primCoordAt_succ_succ hm x, hpc]
    congr 1
    exact (seeds.primSuccToIdRemEquiv_apply (Nat.succ_pos k) hlt_k (u', id', xR)).2.2

/-- Inner routing coordinate recurrence (`m + 1 < P.depth`), matching `routeNodeSlice_spec`. -/
theorem routeStep_coord_vals (P : TreeSchedule) (seeds : P.SeedAssignment)
    {m : ℕ} (hlt : m + 1 < P.depth) (u : Fin (P.numNodes (m + 1)))
    (x : Fin P.paddedUniv) (hnx : seeds.nodeAt (m + 1) hlt.le x = u) :
    let p := (seeds.primCoordAt (m + 1) hlt.le x).2
    let idS := P.idSeedOfNodeSeed (seeds.seed (m + 1) hlt.le u)
    let rS := P.routerSeedOfNodeSeed hlt (seeds.seed (m + 1) hlt.le u)
    let idVal :=
      (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) idS p).val
    let hiB := idVal / 2 ^ P.branchBits (m + 1)
    have hsL : P.branchBits (m + 1) ≤ P.idBits (m + 1) := by
      have := P.idBits_step_le (m + 1) (Nat.succ_pos m) hlt
      omega
    have hru : P.routerRightUniv (m + 1) = 2 ^ (P.idBits (m + 1) - P.branchBits (m + 1)) := by
      dsimp only [TreeSchedule.routerRightUniv]
      rw [ite_eq_right (Nat.succ_ne_zero m)]
    let z : Fin (P.routerRightUniv (m + 1)) := ⟨hiB, by
      rw [hru]
      have hlt2 := (FeistelPerm.idCompressorHead (P.idBits (m + 1))
        (P.idCompRightUniv (m + 1)) idS p).isLt
      exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_sub_of_le hsL])⟩
    let bktVal := (idVal % 2 ^ P.branchBits (m + 1)) ^^^ (P.routerRound (m + 1) rS z).val
    let (_, primL, primR) := seeds.primCoordAt (m + 2) hlt x
    (seeds.nodeAt (m + 2) hlt x).val = u.val * 2 ^ P.branchBits (m + 1) + bktVal ∧
    primL.val = hiB % 2 ^ P.idBits (m + 2) ∧
    primR.val = hiB / 2 ^ P.idBits (m + 2) := by
  intro p idS rS idVal hiB hsL hru z bktVal
  have h1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hc_fst := seeds.levelCoordEquiv_node h1 hlt.le x
  have hid_eq := seeds.idAt_succ_eq_idCompressorHead hlt.le x
  rw [hnx] at hc_fst hid_eq
  have hp_next : seeds.primCoordAt (m + 2) hlt x =
      seeds.routeIdToPrimEquiv h1 hlt (u, seeds.idAt (m + 1) h1 hlt.le x) := by
    rw [seeds.primCoordAt_succ_succ hlt x, hc_fst]
    rfl
  have hid_val : (seeds.idAt (m + 1) h1 hlt.le x).val = idVal := by rw [hid_eq]
  have hbd_fst : (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).1.val =
      idVal % 2 ^ P.branchBits (m + 1) := by
    dsimp only [FeistelPerm.bitDomainEquiv]
    simp only [Equiv.trans_apply, FeistelPerm.val_mixedDomainEquiv_fst,
      FeistelQuotient.keyLow, finCongr_apply, Fin.val_cast, hid_val]
  have hbd_snd : (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).2.val = hiB := by
    dsimp only [FeistelPerm.bitDomainEquiv]
    simp only [Equiv.trans_apply, FeistelPerm.val_mixedDomainEquiv_snd,
      FeistelQuotient.keyQuotient, finCongr_apply, Fin.val_cast, hid_val]
    rfl
  have hz_eq : finCongr hru.symm
      (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).2 = z :=
    Fin.ext hbd_snd
  obtain ⟨hpL, hpR⟩ :=
    hp_next ▸ seeds.routeIdToPrimEquiv_snd h1 hlt (u, seeds.idAt (m + 1) h1 hlt.le x)
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hid_val] at hpL hpR
  refine ⟨?_, hpL, hpR⟩
  dsimp only [TreeSchedule.SeedAssignment.nodeAt]
  rw [hp_next, seeds.routeIdToPrimEquiv_fst h1 hlt hsL hru.symm, P.val_childNodeEquiv,
    Nat.shiftLeft_eq, hz_eq, FeistelPerm.val_feistelHead, hbd_fst]

/-- Canonical width bounds for `quotAt` and `idCompRightUniv` across `1 ≤ j ≤ depth`. -/
theorem canonical_quot_and_xR_bounds {U V n R p_min q_min p_max q_max w j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    (∀ q : Fin (P.quotUniv j), q.val < 2 ^ descFieldBits P ∧ Fits w q.val) ∧
    (∀ r : Fin (P.idCompRightUniv j), r.val < 2 ^ descFieldBits P ∧ Fits w r.val) := by
  intro P
  obtain ⟨_, hfbw⟩ := canonical_descFieldBits_bounds h hU
  have hpow_fbw : 2 ^ descFieldBits P ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hfbw
  have hU_fb : U ≤ 2 ^ descFieldBits P := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ h]
    exact Nat.le_pow_clog Nat.one_lt_two U
  have hq2 : 2 * P.quotUniv j < U := by
    have hB0 : 2 ^ P.branchBits 0 ≤ P.numNodes j := by
      have hn1 : P.cumBranchBits 1 = P.branchBits 0 := Nat.zero_add _
      rw [TreeSchedule.numNodes, ← hn1]
      exact Nat.pow_le_pow_right Nat.two_pos (P.cumBranchBits_mono h1)
    have hmul : 2 ^ P.branchBits 0 * P.quotUniv j ≤
        2 ^ P.branchBits 0 * P.routerRightUniv 0 := by
      calc
        2 ^ P.branchBits 0 * P.quotUniv j
            ≤ (P.numNodes j * 2 ^ P.idBits j) * P.quotUniv j :=
          Nat.mul_le_mul_right _ (hB0.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
        _ = P.paddedUniv := P.numNodes_mul_idUniv_mul_quotUniv h1 hj
        _ = 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
          P.two_pow_branchBits_mul_routerRightUniv_zero.symm
    exact (Nat.mul_le_mul_left 2 (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _))).trans_lt
      (Ops.two_mul_routerRightUniv_zero_lt_univ h)
  have hq_bd : ∀ q : Fin (P.quotUniv j), q.val < 2 ^ descFieldBits P ∧ Fits w q.val := fun q => by
    have hq_lt : q.val < P.quotUniv j := q.isLt
    have hltU : q.val < U := by omega
    exact ⟨hltU.trans_le hU_fb, hltU.trans_le hU⟩
  refine ⟨hq_bd, fun r => ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
  · have hru1 : P.idCompRightUniv 1 = P.quotUniv 1 := by
      dsimp only [TreeSchedule.idCompRightUniv]
      rw [ite_eq_left le_rfl]
      rfl
    exact hq_bd (finCongr hru1 r)
  · have hrem := canonical_remBits_le_descFieldBits h (by omega : 1 ≤ j - 1) (by omega)
    have hru : P.idCompRightUniv j = 2 ^ P.remBits (j - 1) := by
      dsimp only [TreeSchedule.idCompRightUniv]
      rw [ite_eq_right (by omega)]
    have hr_lt : r.val < 2 ^ P.remBits (j - 1) := by
      have := r.isLt
      omega
    have hlt_fb : r.val < 2 ^ descFieldBits P :=
      hr_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hrem)
    exact ⟨hlt_fb, hlt_fb.trans_le hpow_fbw⟩

/-! ## Section 2: Monotone Value Slices, Bucket-Rank Monotonicity, and Slice Permutations -/

/-- Cutoff index `#{k : Fin len | f k < v}` partitioning a monotone array `f : Fin len → ℕ` into
contiguous value slices `[sliceCut f v, sliceCut f (v + 1))`. -/
@[expose] def sliceCut {len : ℕ} (f : Fin len → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin len => f k < v).card

/-- `sliceCut f v` is bounded above by the array length `len`. -/
theorem sliceCut_le_len {len : ℕ} (f : Fin len → ℕ) (v : ℕ) : sliceCut f v ≤ len :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin len)

/-- On a monotone array `f`, index `k` lies strictly below `sliceCut f v` iff `f k < v`. -/
theorem lt_sliceCut_iff {len : ℕ} {f : Fin len → ℕ}
    (hmono : ∀ i j : Fin len, i.val ≤ j.val → f i ≤ f j) (k : Fin len) (v : ℕ) :
    k.val < sliceCut f v ↔ f k < v := by
  constructor
  · intro hlt
    by_contra hge
    have hcard : sliceCut f v ≤ k.val := by
      have hc := Finset.card_le_card (s := Finset.univ.filter fun i : Fin len => f i < v)
        (t := Finset.univ.filter fun i : Fin len => i.val < k.val) fun i hi => by
          have hfi := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_contra hik
          exact absurd (hmono k i (by omega)) (by omega)
      have hcard_lt : (Finset.univ.filter fun i : Fin len => i.val < k.val).card = k.val :=
        (Finset.card_bij (fun i _ => i.val)
          (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_range.mp hx).trans k.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)).trans
          (Finset.card_range k.val)
      exact hc.trans_eq hcard_lt
    omega
  · intro hfk
    have hc := Finset.card_le_card (s := Finset.univ.filter fun i : Fin len => i.val ≤ k.val)
      (t := Finset.univ.filter fun i : Fin len => f i < v) fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (hmono i k (Finset.mem_filter.mp hi).2).trans_lt hfk⟩
    have hcard_le : (Finset.univ.filter fun i : Fin len => i.val ≤ k.val).card = k.val + 1 :=
      (Finset.card_bij (fun i _ => i.val)
        (fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩, rfl⟩)).trans
        (Finset.card_range (k.val + 1))
    dsimp only [sliceCut]
    omega

/-- `sliceCut f` is monotone in the cutoff threshold `v`. -/
theorem sliceCut_mono {len : ℕ} (f : Fin len → ℕ) {v₁ v₂ : ℕ} (h : v₁ ≤ v₂) :
    sliceCut f v₁ ≤ sliceCut f v₂ :=
  Finset.card_le_card fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le h⟩

/-- `sliceCut f v = 0` when all entries satisfy `v ≤ f k`. -/
theorem sliceCut_eq_zero_of_all_ge {len : ℕ} {f : Fin len → ℕ} {v : ℕ}
    (hge : ∀ k : Fin len, v ≤ f k) : sliceCut f v = 0 := by
  dsimp only [sliceCut]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  have := hge k
  omega

/-- `sliceCut f v = len` when all entries satisfy `f k < v`. -/
theorem sliceCut_eq_len_of_all_lt {len : ℕ} {f : Fin len → ℕ} {v : ℕ}
    (hlt : ∀ k : Fin len, f k < v) : sliceCut f v = len := by
  dsimp only [sliceCut]
  have heq : (Finset.univ.filter fun k : Fin len => f k < v) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ => hlt k
  rw [heq, Finset.card_fin]

/-- Ordering of target indices under `bucketRankPerm bkt` implies ordering of bucket labels. -/
theorem bucketRankPerm_bkt_mono {m numB : ℕ} (bkt : Fin m → Fin numB)
    {i₁ i₂ : Fin m} (hle : (bucketRankPerm bkt i₁).val ≤ (bucketRankPerm bkt i₂).val) :
    (bkt i₁).val ≤ (bkt i₂).val := by
  by_contra hgt
  have hlt : (bkt i₂).val < (bkt i₁).val := by omega
  have hp := bucketPrefix_add_count_le_prefix bkt hlt
  have hr := bucketRank_lt_count bkt i₂
  have hv1 : (bucketRankPerm bkt i₁).val = bucketPrefix bkt (bkt i₁) + bucketRank bkt i₁ := rfl
  have hv2 : (bucketRankPerm bkt i₂).val = bucketPrefix bkt (bkt i₂) + bucketRank bkt i₂ := rfl
  omega

/-- Extend a local slice permutation `π : Equiv.Perm (Fin lenR)` onto `[lo, lo + lenR)` inside
`Fin len`, fixing all indices outside `[lo, lo + lenR)`. -/
@[expose] def spliceSlicePerm {len : ℕ} (lo lenR : ℕ) (h : lo + lenR ≤ len)
    (π : Equiv.Perm (Fin lenR)) : Equiv.Perm (Fin len) where
  toFun k :=
    if hk : lo ≤ k.val ∧ k.val < lo + lenR then
      ⟨lo + (π ⟨k.val - lo, by omega⟩).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (π _).isLt _) h⟩
    else k
  invFun k :=
    if hk : lo ≤ k.val ∧ k.val < lo + lenR then
      ⟨lo + (π.symm ⟨k.val - lo, by omega⟩).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (π.symm _).isLt _) h⟩
    else k
  left_inv k := by
    dsimp only
    by_cases hk : lo ≤ k.val ∧ k.val < lo + lenR
    · rw [dite_eq_left hk,
        dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (π _).isLt _⟩]
      ext
      dsimp only
      rw [show (⟨lo + (π ⟨k.val - lo, by omega⟩).val - lo, by omega⟩ : Fin lenR) =
          π ⟨k.val - lo, by omega⟩ from Fin.ext (Nat.add_sub_cancel_left _ _),
        Equiv.symm_apply_apply]
      exact Nat.add_sub_cancel' hk.1
    · rw [dite_eq_right hk, dite_eq_right hk]
  right_inv k := by
    dsimp only
    by_cases hk : lo ≤ k.val ∧ k.val < lo + lenR
    · rw [dite_eq_left hk,
        dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (π.symm _).isLt _⟩]
      ext
      dsimp only
      rw [show (⟨lo + (π.symm ⟨k.val - lo, by omega⟩).val - lo, by omega⟩ : Fin lenR) =
          π.symm ⟨k.val - lo, by omega⟩ from Fin.ext (Nat.add_sub_cancel_left _ _),
        Equiv.apply_symm_apply]
      exact Nat.add_sub_cancel' hk.1
    · rw [dite_eq_right hk, dite_eq_right hk]

/-! ## Section 3: Good-Seed Envelope and Partial/Full Subtree Densities -/

open Classical in
/-- `PMF.uniformOfFinset (goodNodeSeeds P ℓ s)` is identically equal to
`OracleComp.evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb ℓ hℓ s)` whenever
`hb : P.validPrimBounds ℓ s`. -/
theorem uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb {P : TreeSchedule}
    (hcr : P.ConcentrationReady) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {s : Finset (P.PrimId ℓ)} (hb : P.validPrimBounds ℓ s)
    (hE : (goodNodeSeeds P ℓ s).Nonempty) :
    Cslib.Probability.PMF.uniformOfFinset (goodNodeSeeds P ℓ s) hE =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb ℓ hℓ s) := by
  have : Nonempty (P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩) :=
    ⟨⟨hE.choose, (Finset.mem_filter.mp hE.choose_spec).2⟩⟩
  ext a
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  dsimp only [TreeSchedule.queryGoodOrArb]
  rw [dite_eq_left hb, Cslib.OracleComp.evalWith_bind, PMF.bind_apply]
  by_cases ha : a ∈ goodNodeSeeds P ℓ s
  · have hg : P.IsGoodNodeSeed ℓ a s := (Finset.mem_filter.mp ha).2
    rw [ite_eq_left ha, tsum_eq_single (⟨a, hg⟩ : P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩)]
    · rw [Cslib.OracleComp.evalWith_query, Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
        ite_eq_left rfl, mul_one, P.goodSeedLaw_apply hcr]
      rfl
    · intro r hr
      have hne : a ≠ r.val := fun he => hr (Subtype.ext he.symm)
      simp only [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne, mul_zero]
  · rw [ite_eq_right ha]
    have hall0 : ∀ r : P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩,
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (Cslib.OracleComp.query (spec := P.goodSeedSpec) ⟨ℓ, hℓ, s, hb⟩) r *
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (pure r.val) a = 0 := fun r => by
      have hne : a ≠ r.val :=
        fun he => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, he ▸ r.property⟩)
      simp only [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne, mul_zero]
    simp only [hall0, tsum_zero]

/-- Replace level `j`'s entire seed row in `s : P.SeedAssignment`. -/
@[expose] def replaceSeedRow {P : TreeSchedule} (s : P.SeedAssignment) (j : ℕ)
    (row : Fin (P.numNodes j) → P.NodeSeed j) : P.SeedAssignment where
  seed i hi v := if he : i = j then he ▸ row (he ▸ v) else s.seed i hi v

/-- Reading `replaceSeedRow s j row` at level `j` returns `row`. -/
@[simp]
theorem replaceSeedRow_seed_self {P : TreeSchedule} (s : P.SeedAssignment)
    {j : ℕ} (hj : j ≤ P.depth) (row : Fin (P.numNodes j) → P.NodeSeed j)
    (v : Fin (P.numNodes j)) :
    (replaceSeedRow s j row).seed j hj v = row v := by
  dsimp only [replaceSeedRow]
  rw [dite_eq_left rfl]

/-- Reading `replaceSeedRow s j row` at any level `i ≠ j` leaves `s.seed i` unchanged. -/
theorem replaceSeedRow_seed_of_ne {P : TreeSchedule} (s : P.SeedAssignment)
    {i j : ℕ} (hi : i ≤ P.depth) (hne : i ≠ j)
    (row : Fin (P.numNodes j) → P.NodeSeed j) (v : Fin (P.numNodes i)) :
    (replaceSeedRow s j row).seed i hi v = s.seed i hi v := by
  dsimp only [replaceSeedRow]
  rw [dite_eq_right hne]

/-- Equivalence `g = replaceSeedRow s j row ↔ row = g.seed j hj` whenever `g` agrees with `s` off
level `j`. -/
theorem replaceSeedRow_ext_iff {P : TreeSchedule} {g s : P.SeedAssignment}
    {j : ℕ} (hj : j ≤ P.depth)
    (hoff : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)), i ≠ j →
      g.seed i hi v = s.seed i hi v)
    (row : Fin (P.numNodes j) → P.NodeSeed j) :
    g = replaceSeedRow s j row ↔ row = g.seed j hj := by
  constructor
  · intro he
    funext v
    have hv := congrArg (fun x : P.SeedAssignment => x.seed j hj v) he
    simpa only [replaceSeedRow_seed_self] using hv.symm
  · intro hr
    subst hr
    ext i hi v
    by_cases hij : i = j
    · subst hij
      rw [replaceSeedRow_seed_self]
    · rw [replaceSeedRow_seed_of_ne _ hi hij, hoff i hi v hij]

open Classical in
/-- Closed-form joint probability mass of a partial subtree resample covering levels
`lvl0 .. j_end - 1` inside `InSubtree lvl0 u₀` and freezing all other node seeds to `seeds₀`. -/
@[expose] noncomputable def partialSubtreeDensity (P : TreeSchedule)
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0)) (j_end : ℕ)
    (seeds₀ g : P.SeedAssignment) : ℝ≥0∞ :=
  if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v then
    ∏ j ∈ Finset.Ico lvl0 j_end,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree lvl0 u₀ j v),
        if hj : j ≤ P.depth then
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb j hj (g.primSetAt S j hj v)) (g.seed j hj v)
        else 1
  else 0

/-- Closed-form joint probability mass of resampling all nodes in `InSubtree lvl0 u₀` across
`lvl0 .. P.depth` from `goodSeedLaw hcr` while freezing off-subtree seeds to `seeds₀`. -/
@[expose] noncomputable def subtreeSeedDensity (P : TreeSchedule)
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0)) (seeds₀ g : P.SeedAssignment) : ℝ≥0∞ :=
  partialSubtreeDensity P hcr S lvl0 u₀ (P.depth + 1) seeds₀ g

/-- Base case `j_end = lvl0`: `partialSubtreeDensity` equals the point mass `PMF.pure seeds₀`. -/
theorem partialSubtreeDensity_base (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (seeds₀ g : P.SeedAssignment) :
    partialSubtreeDensity P hcr S lvl0 u₀ lvl0 seeds₀ g = PMF.pure seeds₀ g := by
  classical
  dsimp only [partialSubtreeDensity]
  rw [Finset.Ico_self, Finset.prod_empty, PMF.pure_apply]
  by_cases heq : g = seeds₀
  · subst heq
    simp only [implies_true, ite_true]
  · have hno : ¬ ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        ¬ (j < lvl0 ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v := by
      intro hall
      apply heq
      ext j hj v
      exact hall j hj v fun ⟨hlt, hle, _⟩ => by omega
    rw [ite_eq_right hno, ite_eq_right heq]

/-- Any `g` with nonzero `partialSubtreeDensity` agrees with `seeds₀` on all un-resampled nodes. -/
theorem partialSubtreeDensity_ne_zero_off {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {u₀ : Fin (P.numNodes lvl0)}
    {j_end : ℕ} {seeds₀ g : P.SeedAssignment}
    (hne : partialSubtreeDensity P hcr S lvl0 u₀ j_end seeds₀ g ≠ 0) :
    ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v := by
  classical
  by_contra hno
  dsimp only [partialSubtreeDensity] at hne
  rw [ite_eq_right hno] at hne
  exact hne rfl

/-- Every `g` with nonzero `partialSubtreeDensity` up to `j_end` satisfies `IsGoodNodeSeed` on all
resampled nodes `(i, v)` (`lvl0 ≤ i < j_end`, `P.InSubtree lvl0 u₀ i v`) whenever `seeds₀` is good
on strict ancestors `< lvl0` of `u₀`. -/
theorem isGoodNodeSeed_of_partialSubtreeDensity_ne_zero {P : TreeSchedule}
    (hcr : P.ConcentrationReady) {S : Finset (Fin P.paddedUniv)}
    (hS : P.nLow 0 ≤ S.card ∧ S.card ≤ P.nHigh 0)
    {lvl0 : ℕ} (hℓ₀ : lvl0 ≤ P.depth) {u₀ : Fin (P.numNodes lvl0)}
    {seeds₀ : P.SeedAssignment}
    (hanc₀ : ∀ (i : ℕ) (hi : i < lvl0),
      P.IsGoodNodeSeed i (seeds₀.seed i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀))
        (seeds₀.primSetAt S i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀)))
    {j_end : ℕ} {g : P.SeedAssignment}
    (hne : partialSubtreeDensity P hcr S lvl0 u₀ j_end seeds₀ g ≠ 0) :
    (∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v) ∧
    (∀ (i : ℕ) (hi : i ≤ P.depth), i < j_end → ∀ (v : Fin (P.numNodes i)),
      P.InSubtree lvl0 u₀ i v →
      P.IsGoodNodeSeed i (g.seed i hi v) (g.primSetAt S i hi v)) := by
  classical
  have hoff := partialSubtreeDensity_ne_zero_off hcr hne
  dsimp only [partialSubtreeDensity] at hne
  rw [ite_eq_left hoff] at hne
  refine ⟨hoff, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt v hsub
    have hfac_ne : Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb i hi (g.primSetAt S i hi v)) (g.seed i hi v) ≠ 0 := by
      intro hz
      apply hne
      refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hsub.1, hlt⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub⟩) ?_
      rw [dite_eq_left hi]
      exact hz
    have hanc_g : ∀ (m : ℕ) (hm : m < i),
        P.IsGoodNodeSeed m (g.seed m (hm.le.trans hi) (P.ancestorAt hm.le v))
          (g.primSetAt S m (hm.le.trans hi) (P.ancestorAt hm.le v)) := fun m hm => by
      by_cases hm0 : m < lvl0
      · have hanc_eq : P.ancestorAt hm.le v = P.ancestorAt hm0.le u₀ := by
          rw [← hsub.2, P.ancestorAt_trans hm0.le hsub.1 v]
        have hprim_eq : g.primSetAt S m (hm.le.trans hi) (P.ancestorAt hm0.le u₀) =
            seeds₀.primSetAt S m (hm0.le.trans hℓ₀) (P.ancestorAt hm0.le u₀) :=
          TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S (hm.le.trans hi) _ fun q hq =>
            hoff q (hq.le.trans (hm.le.trans hi)) _ fun ⟨_, hle, _⟩ => by omega
        have hs_eq : g.seed m (hm.le.trans hi) (P.ancestorAt hm0.le u₀) =
            seeds₀.seed m (hm0.le.trans hℓ₀) (P.ancestorAt hm0.le u₀) :=
          hoff m (hm.le.trans hi) _ fun ⟨_, hle, _⟩ => by omega
        rw [hanc_eq, hs_eq, hprim_eq]
        exact hanc₀ m hm0
      · refine ih m hm (hm.le.trans hi) (hm.trans hlt) (P.ancestorAt hm.le v)
          ⟨by omega, by
            rw [P.ancestorAt_trans (by omega) hm.le v]
            exact hsub.2⟩
    obtain ⟨hinj, hb_act, _⟩ := g.ancestorsGood_invariants hS i hi v hanc_g
    have hcard : (g.primSetAt S i hi v).card = (g.activeAt S i hi v).card :=
      Finset.card_image_of_injOn hinj
    have hb : P.validPrimBounds i (g.primSetAt S i hi v) := ⟨hcard ▸ hb_act.1, hcard ▸ hb_act.2⟩
    exact TreeSchedule.isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hi hb
      (Cslib.OracleComp.mem_support_of_mem_support_evalWith hfac_ne)

open Classical in
/-- Prefix product over `Finset.Ico lvl0 j` in `partialSubtreeDensity` is invariant under
replacing row `j`. -/
theorem partialSubtreeDensity_prefix_congr {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 j : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (g : P.SeedAssignment) (row : Fin (P.numNodes j) → P.NodeSeed j) :
    (∏ i ∈ Finset.Ico lvl0 j,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree lvl0 u₀ i v),
        if hi : i ≤ P.depth then
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi ((replaceSeedRow g j row).primSetAt S i hi v))
            ((replaceSeedRow g j row).seed i hi v)
        else 1) =
    ∏ i ∈ Finset.Ico lvl0 j,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree lvl0 u₀ i v),
        if hi : i ≤ P.depth then
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi (g.primSetAt S i hi v)) (g.seed i hi v)
        else 1 := by
  refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun v _ => ?_
  have hij : i < j := (Finset.mem_Ico.mp hi).2
  by_cases hid : i ≤ P.depth
  · rw [dite_eq_left hid, dite_eq_left hid,
      TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hid v fun m hm =>
        replaceSeedRow_seed_of_ne g (hm.le.trans hid) (by omega) row _,
      replaceSeedRow_seed_of_ne g hid hij.ne row v]
  · rw [dite_eq_right hid, dite_eq_right hid]

open Classical in
/-- Level-`j` subtree product bijection converting `∏ r : Fin (subtreeCount P lvl0 j)` into
`∏ v ∈ Finset.univ.filter (InSubtree lvl0 u₀ j)`. -/
theorem partialSubtreeDensity_row_prod_eq {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (g : P.SeedAssignment) :
    (∏ r : Fin (subtreeCount P lvl0 j),
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb j hjd (g.primSetAt S j hjd
          ⟨subtreeBase P lvl0 u₀.val j + r.val,
            by
              have := subtreeBase_add_count_le P h0j u₀
              omega⟩))
        (g.seed j hjd ⟨subtreeBase P lvl0 u₀.val j + r.val,
          by
            have := subtreeBase_add_count_le P h0j u₀
            omega⟩)) =
    ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree lvl0 u₀ j v),
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb j hjd (g.primSetAt S j hjd v)) (g.seed j hjd v) :=
  Finset.prod_bij
    (fun (r : Fin (subtreeCount P lvl0 j)) _ =>
      (⟨subtreeBase P lvl0 u₀.val j + r.val,
        by
          have := subtreeBase_add_count_le P h0j u₀
          omega⟩ : Fin (P.numNodes j)))
    (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (inSubtree_iff_range P u₀ _).mpr ⟨h0j, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩⟩)
    (fun r₁ _ r₂ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun v hv => by
      obtain ⟨_, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val - subtreeBase P lvl0 u₀.val j, by omega⟩, Finset.mem_univ _,
        Fin.ext (by
          dsimp only []
          omega)⟩)
    (fun _ _ => rfl)

open Classical in
private theorem partialSubtreeDensity_step_ne_cand {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 j : ℕ} (hjd : j ≤ P.depth) (u₀ : Fin (P.numNodes lvl0)) (seeds₀ g : P.SeedAssignment)
    {μ_prev : PMF P.SeedAssignment}
    (hprev : ∀ s, μ_prev s = partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s)
    (rowKernel : P.SeedAssignment → PMF P.SeedAssignment)
    (hkernel : ∀ s ∈ μ_prev.support,
      let p : Fin (P.numNodes j) → PMF (P.NodeSeed j) := fun v =>
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.queryGoodOrArb j hjd (s.primSetAt S j hjd v))
      let baseJ := subtreeBase P lvl0 u₀.val j
      let subCnt := subtreeCount P lvl0 j
      rowKernel s =
        (foldStepPMF (fun r (f : Fin (P.numNodes j) → P.NodeSeed j) =>
          if hr : baseJ + r < P.numNodes j then
            (p ⟨baseJ + r, hr⟩).map fun a => Function.update f ⟨baseJ + r, hr⟩ a
          else PMF.pure f) 0 subCnt (s.seed j hjd)).map (replaceSeedRow s j))
    (s : P.SeedAssignment) (hs_ne : s ≠ replaceSeedRow g j (seeds₀.seed j hjd)) :
    μ_prev s * rowKernel s g = 0 := by
  by_cases hmem : s ∈ μ_prev.support
  · rw [hkernel s hmem, PMF.map_apply]
    refine mul_eq_zero_of_right _
      (tsum_eq_zero_iff.mpr fun row => ite_eq_right fun heq => hs_ne ?_)
    ext i hi v
    by_cases hij : i = j
    · subst hij
      rw [replaceSeedRow_seed_self]
      exact (partialSubtreeDensity_ne_zero_off hcr
        (ne_of_eq_of_ne (hprev s).symm hmem)) i hjd v fun ⟨h, _⟩ => Nat.lt_irrefl i h
    · rw [replaceSeedRow_seed_of_ne g hi hij]
      exact (replaceSeedRow_seed_of_ne s hi hij row v).symm.trans
        (congrArg (fun x : P.SeedAssignment => x.seed i hi v) heq).symm
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]

open Classical in
private theorem partialSubtreeDensity_step_zero {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (seeds₀ g : P.SeedAssignment)
    {μ_prev : PMF P.SeedAssignment}
    (hprev : ∀ s, μ_prev s = partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s)
    (hp0 : μ_prev (replaceSeedRow g j (seeds₀.seed j hjd)) = 0) :
    0 = partialSubtreeDensity P hcr S lvl0 u₀ (j + 1) seeds₀ g := by
  let s_cand := replaceSeedRow g j (seeds₀.seed j hjd)
  symm
  dsimp only [partialSubtreeDensity]
  by_cases hoff_next : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)),
      ¬ (i < j + 1 ∧ P.InSubtree lvl0 u₀ i v) → g.seed i hi v = seeds₀.seed i hi v
  · rw [ite_eq_left hoff_next, Finset.prod_Ico_succ_top h0j]
    have hoff_cand : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ (i < j ∧ P.InSubtree lvl0 u₀ i v) → s_cand.seed i hi v = seeds₀.seed i hi v :=
      fun i hi v hnot => by
        by_cases hij : i = j
        · subst hij
          exact replaceSeedRow_seed_self g hi _ v
        · rw [replaceSeedRow_seed_of_ne g hi hij]
          exact hoff_next i hi v fun ⟨hlt, hsub⟩ => hnot ⟨by omega, hsub⟩
    have hcand_den : partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s_cand = 0 := by
      rw [← hprev s_cand]
      exact hp0
    dsimp only [partialSubtreeDensity] at hcand_den
    rw [ite_eq_left hoff_cand] at hcand_den
    rw [← partialSubtreeDensity_prefix_congr hcr S lvl0 j u₀ g (seeds₀.seed j hjd),
      hcand_den, zero_mul]
  · rw [ite_eq_right hoff_next]

open Classical in
/-- Single outer-level step (`j → j + 1`) for `partialSubtreeDensity`: binding `μ_prev` with a
row kernel updating `[subtreeBase P lvl0 u₀.val j, + subtreeCount P lvl0 j)` via `foldStepPMF`
of `queryGoodOrArb` advances `partialSubtreeDensity` from `j` to `j + 1`. -/
theorem partialSubtreeDensity_step {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (seeds₀ : P.SeedAssignment)
    {μ_prev : PMF P.SeedAssignment}
    (hprev : ∀ s, μ_prev s = partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s)
    (rowKernel : P.SeedAssignment → PMF P.SeedAssignment)
    (hkernel : ∀ s ∈ μ_prev.support,
      let p : Fin (P.numNodes j) → PMF (P.NodeSeed j) := fun v =>
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.queryGoodOrArb j hjd (s.primSetAt S j hjd v))
      let baseJ := subtreeBase P lvl0 u₀.val j
      let subCnt := subtreeCount P lvl0 j
      rowKernel s =
        (foldStepPMF (fun r (f : Fin (P.numNodes j) → P.NodeSeed j) =>
          if hr : baseJ + r < P.numNodes j then
            (p ⟨baseJ + r, hr⟩).map fun a => Function.update f ⟨baseJ + r, hr⟩ a
          else PMF.pure f) 0 subCnt (s.seed j hjd)).map (replaceSeedRow s j))
    (g : P.SeedAssignment) :
    (μ_prev.bind rowKernel) g = partialSubtreeDensity P hcr S lvl0 u₀ (j + 1) seeds₀ g := by
  let s_cand := replaceSeedRow g j (seeds₀.seed j hjd)
  rw [PMF.bind_apply, tsum_eq_single s_cand fun s hs_ne =>
    partialSubtreeDensity_step_ne_cand hcr S hjd u₀ seeds₀ g hprev rowKernel hkernel s hs_ne]
  by_cases hmem : s_cand ∈ μ_prev.support
  · have hne_prev : partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s_cand ≠ 0 :=
      hprev s_cand ▸ hmem
    have hoff_cand := partialSubtreeDensity_ne_zero_off hcr hne_prev
    have hrep_inj := fun row => replaceSeedRow_ext_iff (g := g) (s := s_cand) hjd
      (fun i hi v hij => (replaceSeedRow_seed_of_ne g hi hij (seeds₀.seed j hjd) v).symm) row
    rw [hprev s_cand, hkernel s_cand hmem]
    dsimp only [partialSubtreeDensity]
    rw [ite_eq_left hoff_cand, PMF.map_apply,
      tsum_eq_single (g.seed j hjd)
        (fun row hne => ite_eq_right fun he => hne ((hrep_inj row).mp he)),
      ite_eq_left ((hrep_inj _).mpr rfl),
      show s_cand.seed j hjd = seeds₀.seed j hjd from
        funext fun v => replaceSeedRow_seed_self g hjd _ v,
      foldStepPMF_updateRange_apply
        (fun v => Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.queryGoodOrArb j hjd (s_cand.primSetAt S j hjd v)))
        (subtreeBase P lvl0 u₀.val j) (subtreeCount P lvl0 j)
        (subtreeBase_add_count_le P h0j u₀)]
    by_cases hoff_next : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ (i < j + 1 ∧ P.InSubtree lvl0 u₀ i v) → g.seed i hi v = seeds₀.seed i hi v
    · have hout_j : ∀ v : Fin (P.numNodes j),
          (v.val < subtreeBase P lvl0 u₀.val j ∨
            subtreeBase P lvl0 u₀.val j + subtreeCount P lvl0 j ≤ v.val) →
            g.seed j hjd v = seeds₀.seed j hjd v := fun v hv =>
        hoff_next j hjd v fun ⟨_, hsub⟩ => by
          have := (inSubtree_iff_range P u₀ v).mp hsub
          omega
      rw [ite_eq_left hout_j, ite_eq_left hoff_next, Finset.prod_Ico_succ_top h0j,
        ← partialSubtreeDensity_prefix_congr hcr S lvl0 j u₀ g (seeds₀.seed j hjd)]
      congr 1
      rw [Finset.prod_congr rfl fun v _ => dite_eq_left hjd,
        ← partialSubtreeDensity_row_prod_eq hcr S h0j hjd u₀ g]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hjd
        ⟨subtreeBase P lvl0 u₀.val j + r.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (subtreeBase_add_count_le P h0j u₀)⟩
        fun i hi => replaceSeedRow_seed_of_ne g (hi.le.trans hjd) hi.ne (seeds₀.seed j hjd) _]
    · rw [ite_eq_right fun hout_j => hoff_next fun i hi v hnot => by
          by_cases hij : i = j
          · subst hij
            exact hout_j v (by
              by_contra hmid
              exact hnot
                ⟨Nat.lt_succ_self i, (inSubtree_iff_range P u₀ v).mpr ⟨h0j, by omega, by omega⟩⟩)
          · exact (replaceSeedRow_seed_of_ne g hi hij _ _).symm.trans
              (hoff_cand i hi v fun ⟨hlt, hsub⟩ => hnot ⟨by omega, hsub⟩),
        ite_eq_right hoff_next, mul_zero]
  · have hp0 : μ_prev s_cand = 0 := by rwa [← PMF.apply_eq_zero_iff] at hmem
    rw [hp0, zero_mul]
    exact partialSubtreeDensity_step_zero hcr S h0j hjd u₀ seeds₀ g hprev hp0

/-! ## Section 4: `initIdealTrunc` and `stepIdealTrunc` Probability Bridges -/

/-- Level-`0` seed-independent primitive-ID set at the root `(0, 0)`. -/
@[expose] noncomputable def primSetZero (P : TreeSchedule)
    (S : Finset (Fin P.paddedUniv)) : Finset (P.PrimId 0) :=
  S.image fun x => (P.paddedToPrimZeroEquiv x).2

/-- At level `0`, `seeds.primSetAt S 0 (Nat.zero_le _) u` equals `primSetZero P S`. -/
@[simp]
theorem primSetAt_zero (P : TreeSchedule) (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (u : Fin (P.numNodes 0)) :
    seeds.primSetAt S 0 (Nat.zero_le _) u = primSetZero P S := by
  dsimp only [TreeSchedule.SeedAssignment.primSetAt, primSetZero]
  rw [seeds.activeAt_zero]
  exact Finset.image_congr fun x _ => congrArg Prod.snd (seeds.primCoordAt_zero x)

/-- Reading `lastRow` of an extended truncated seed assignment recovers `row`. -/
theorem truncSeeds_lastRow_extend {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (anc : P.TruncSeeds ℓ) (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) :
    (anc.extend row).lastRow hℓ = row := by
  funext v
  exact anc.extend_seed_eq hℓ row v

/-- Extending `ts.restrict` by `ts.lastRow hℓ` recovers `ts`. -/
theorem truncSeeds_extend_restrict_lastRow {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (ts : P.TruncSeeds (ℓ + 1)) :
    ts.restrict.extend (ts.lastRow hℓ) = ts := by
  ext j hj hjd u
  by_cases hjℓ : j < ℓ
  · exact ts.restrict.extend_seed_lt (ts.lastRow hℓ) hjℓ hjd u
  · obtain rfl : j = ℓ := by omega
    exact ts.restrict.extend_seed_eq hjd (ts.lastRow hℓ) u

/-- Extending `anc` by `row` preserves `primSetAt` at every level `j ≤ ℓ`. -/
theorem truncSeeds_primSetAt_extend_eq {P : TreeSchedule} {ℓ j : ℕ} (anc : P.TruncSeeds ℓ)
    (row : Fin (P.numNodes ℓ) → P.NodeSeed ℓ) (S : Finset (Fin P.paddedUniv))
    (hjℓ : j ≤ ℓ) (hjd : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    (anc.extend row).toFull.primSetAt S j hjd u = anc.toFull.primSetAt S j hjd u := by
  refine TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hjd u fun i hi => ?_
  have hiℓ : i < ℓ := Nat.lt_of_lt_of_le hi hjℓ
  rw [(anc.extend row).toFull_seed (Nat.lt_succ_of_lt hiℓ), anc.toFull_seed hiℓ,
    anc.extend_seed_lt row hiℓ]

/-- Restricting `ts` preserves `primSetAt` at every level `j ≤ ℓ`. -/
theorem truncSeeds_primSetAt_restrict_eq {P : TreeSchedule} {ℓ j : ℕ}
    (ts : P.TruncSeeds (ℓ + 1)) (S : Finset (Fin P.paddedUniv))
    (hjℓ : j ≤ ℓ) (hjd : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    ts.restrict.toFull.primSetAt S j hjd u = ts.toFull.primSetAt S j hjd u := by
  refine TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hjd u fun i hi => ?_
  have hiℓ : i < ℓ := Nat.lt_of_lt_of_le hi hjℓ
  rw [ts.restrict.toFull_seed hiℓ, ts.toFull_seed (Nat.lt_succ_of_lt hiℓ)]
  rfl

/-- Full-depth projection `truncOfSeeds (P.depth + 1)` followed by `toFull` is the identity. -/
theorem toFull_truncOfSeeds {P : TreeSchedule} (g : P.SeedAssignment) :
    (P.truncOfSeeds (P.depth + 1) g).toFull = g := by
  ext j hj v
  exact (P.truncOfSeeds (P.depth + 1) g).toFull_seed (Nat.lt_succ_of_le hj) hj v

/-- Projecting `ts.toFull` onto `TruncSeeds (P.depth + 1)` recovers `ts`. -/
theorem truncOfSeeds_toFull {P : TreeSchedule} (ts : P.TruncSeeds (P.depth + 1)) :
    P.truncOfSeeds (P.depth + 1) ts.toFull = ts := by
  ext j hj hjd u
  exact ts.toFull_seed hj hjd u

/-- Pointwise evaluation formula for `OracleComp.pi` under any oracle law. -/
theorem evalWith_pi_apply {ι : Type} {spec : Cslib.OracleSpec ι}
    (law : (q : ι) → PMF (spec q)) {m : ℕ} {α : Type}
    (progs : Fin m → Cslib.OracleComp spec α) (g : Fin m → α) :
    Cslib.OracleComp.evalWith law (Cslib.OracleComp.pi progs) g =
      ∏ i : Fin m, Cslib.OracleComp.evalWith law (progs i) (g i) := by
  rw [Cslib.OracleComp.evalWith_pi_eq_piFin, Cslib.Probability.PMF.piFin_apply]

open Classical in
/-- Pointwise mass of mapping `anc.extend` over a row computation `OracleComp.pi progs`. -/
theorem evalWith_pi_map_extend_apply {P : TreeSchedule}
    (law : ∀ q, PMF (P.goodSeedSpec q))
    {m : ℕ} (hm : m ≤ P.depth) (anc : P.TruncSeeds m)
    (progs : Fin (P.numNodes m) → Cslib.OracleComp P.goodSeedSpec (P.NodeSeed m))
    (ts : P.TruncSeeds (m + 1)) :
    Cslib.OracleComp.evalWith law (anc.extend <$> Cslib.OracleComp.pi progs) ts =
      if ts.restrict = anc then
        ∏ v : Fin (P.numNodes m), Cslib.OracleComp.evalWith law (progs v) (ts.lastRow hm v)
      else 0 := by
  have heqv : ∀ row : Fin (P.numNodes m) → P.NodeSeed m,
      ts = anc.extend row ↔ ts.restrict = anc ∧ row = ts.lastRow hm := fun row => by
    constructor
    · rintro rfl
      exact ⟨anc.restrict_extend row, (truncSeeds_lastRow_extend hm anc row).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact (truncSeeds_extend_restrict_lastRow hm ts).symm
  rw [Cslib.OracleComp.evalWith_map, PMF.map_apply]
  by_cases hres : ts.restrict = anc
  · rw [ite_eq_left hres, tsum_eq_single (ts.lastRow hm) fun row hne =>
      ite_eq_right fun he => hne ((heqv row).mp he).2,
      ite_eq_left ((heqv _).mpr ⟨hres, rfl⟩), evalWith_pi_apply]
  · rw [ite_eq_right hres]
    exact tsum_eq_zero_iff.mpr fun row => ite_eq_right fun he => hres ((heqv row).mp he).1

/-- Exact density of `initIdealTrunc L hL S` under `goodSeedLaw hcr`. -/
private theorem evalWith_initIdealTrunc_apply {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (ts : P.TruncSeeds L),
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc L hL S) ts =
        ∏ j ∈ Finset.range L,
          ∏ v : Fin (P.numNodes j),
            if hj : j ≤ P.depth then
              Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb j hj (ts.toFull.primSetAt S j hj v))
                (ts.toFull.seed j hj v)
            else 1
  | 0, _, ts => by
    classical
    dsimp only [TreeSchedule.initIdealTrunc]
    rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, Finset.range_zero, Finset.prod_empty]
    exact ite_eq_left (TreeSchedule.TruncSeeds.ext
      (funext fun _ => funext fun h => absurd h (Nat.not_lt_zero _)))
  | m + 1, hL, ts => by
    classical
    have hm : m ≤ P.depth := Nat.le_of_succ_le_succ hL
    dsimp only [TreeSchedule.initIdealTrunc]
    rw [Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
      tsum_eq_single ts.restrict fun anc hne => by
        rw [evalWith_pi_map_extend_apply _ hm anc _ ts, ite_eq_right hne.symm, mul_zero],
      evalWith_initIdealTrunc_apply hcr S m (Nat.le_of_succ_le hL) ts.restrict,
      evalWith_pi_map_extend_apply _ hm ts.restrict _ ts, ite_eq_left rfl, Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun v _ => ?_
      have hjm : j ≤ m := (Finset.mem_range.mp hj).le
      by_cases hjd : j ≤ P.depth
      · rw [dite_eq_left hjd, dite_eq_left hjd, truncSeeds_primSetAt_restrict_eq ts S hjm hjd v,
          ts.restrict.toFull_seed (Finset.mem_range.mp hj) hjd v,
          ts.toFull_seed (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)) hjd v]
        rfl
      · rw [dite_eq_right hjd, dite_eq_right hjd]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [dite_eq_left hm, truncSeeds_primSetAt_restrict_eq ts S le_rfl hm v,
        ts.toFull_seed (Nat.lt_succ_self m) hm v]
      rfl

/-- Exact full-depth density of `initIdealTrunc (depth + 1) le_rfl S >>= pure ∘ toFull`. -/
theorem evalWith_initIdealTrunc_toFull_apply {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (g : P.SeedAssignment) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull) g =
      ∏ j ∈ Finset.range (P.depth + 1),
        ∏ v : Fin (P.numNodes j),
          if hj : j ≤ P.depth then
            Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
              (P.queryGoodOrArb j hj (g.primSetAt S j hj v)) (g.seed j hj v)
          else 1 := by
  classical
  rw [Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
    tsum_eq_single (P.truncOfSeeds (P.depth + 1) g) fun ts hne => by
      rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
        ite_eq_right (fun he => hne (by rw [he, truncOfSeeds_toFull])), mul_zero]]
  rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
    ite_eq_left (toFull_truncOfSeeds g).symm, mul_one,
    evalWith_initIdealTrunc_apply hcr S (P.depth + 1) le_rfl (P.truncOfSeeds (P.depth + 1) g)]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun v _ => ?_
  by_cases hj : j ≤ P.depth
  · rw [dite_eq_left hj, dite_eq_left hj, toFull_truncOfSeeds]
  · rw [dite_eq_right hj, dite_eq_right hj]

private theorem initIdealTrunc_succ {P : TreeSchedule} {ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ P.depth + 1)
    (S₀ : Finset (Fin P.paddedUniv)) :
    P.initIdealTrunc (ℓ + 1) hℓ1 S₀ =
      (P.initIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S₀ >>= fun anc =>
        anc.extend <$> Cslib.OracleComp.pi fun v =>
          P.queryGoodOrArb ℓ (Nat.le_of_succ_le_succ hℓ1)
            (anc.toFull.primSetAt S₀ ℓ (Nat.le_of_succ_le_succ hℓ1) v)) := rfl

open Classical in
private theorem stepIdealTrunc_succ {P : TreeSchedule} {ℓ : ℕ} (hℓ1 : ℓ + 1 ≤ P.depth + 1)
    (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds (ℓ + 1)) :
    let hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    P.stepIdealTrunc (ℓ + 1) hℓ1 S' ts =
      (P.stepIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S' ts.restrict >>= fun res =>
        (fun row => (⟨res.seeds.extend row, fun _ v => res.parentRehashed v ||
          !decide (P.IsGoodNodeSeed ℓ (ts.lastRow hℓ v)
            (res.seeds.toFull.primSetAt S' ℓ hℓ v))⟩ : P.StepTruncResult (ℓ + 1))) <$>
          Cslib.OracleComp.pi fun v =>
            if res.parentRehashed v ||
                !decide (P.IsGoodNodeSeed ℓ (ts.lastRow hℓ v)
                  (res.seeds.toFull.primSetAt S' ℓ hℓ v)) then
              P.queryGoodOrArb ℓ hℓ (res.seeds.toFull.primSetAt S' ℓ hℓ v)
            else pure (ts.lastRow hℓ v)) := rfl

open Classical in
private theorem evalWith_stepIdealTrunc_of_root_bad_succ_true {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S' : Finset (Fin P.paddedUniv))
    {k : ℕ} (hk1 : k + 1 ≤ P.depth) (t_cur ts : P.TruncSeeds (k + 2))
    (res : P.StepTruncResult (k + 1)) (hres : res.rehashed = fun _ _ => true) :
    let allTrue : Fin (P.numNodes (k + 1)) → Bool := fun _ => true
    let need (v : Fin (P.numNodes (k + 1))) : Bool :=
      res.parentRehashed v ||
        !decide (P.IsGoodNodeSeed (k + 1) (t_cur.lastRow hk1 v)
          (res.seeds.toFull.primSetAt S' (k + 1) hk1 v))
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        ((fun row => (⟨res.seeds.extend row, fun _ => need⟩ : P.StepTruncResult (k + 2))) <$>
          Cslib.OracleComp.pi fun v =>
            if need v then
              P.queryGoodOrArb (k + 1) hk1 (res.seeds.toFull.primSetAt S' (k + 1) hk1 v)
            else pure (t_cur.lastRow hk1 v)) ⟨ts, fun _ => allTrue⟩ =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (res.seeds.extend <$> Cslib.OracleComp.pi fun v =>
          P.queryGoodOrArb (k + 1) hk1 (res.seeds.toFull.primSetAt S' (k + 1) hk1 v)) ts := by
  intro allTrue need
  have hpar : ∀ v, res.parentRehashed v = true :=
    fun v => congrFun (congrFun hres (Nat.succ_pos k)) (P.parentNode k v)
  have hneed : ∀ v, need v = true := fun v => by simp only [need, hpar v, Bool.true_or]
  rw [Cslib.OracleComp.evalWith_map, Cslib.OracleComp.evalWith_map, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun row => ?_
  by_cases hts : ts = res.seeds.extend row
  · have he : (⟨ts, fun _ => allTrue⟩ : P.StepTruncResult (k + 2)) =
        ⟨res.seeds.extend row, fun _ => need⟩ :=
      TreeSchedule.StepTruncResult.ext hts (funext fun _ => (funext hneed).symm)
    rw [ite_eq_left he, ite_eq_left hts]
    simp only [hneed, ite_true]
  · rw [ite_eq_right (fun he => hts (congrArg TreeSchedule.StepTruncResult.seeds he)),
      ite_eq_right hts]

open Classical in
private theorem evalWith_stepIdealTrunc_of_root_bad_one {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hbad0 : ¬ P.IsGoodNodeSeed 0 (seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P st.postSet))
    (h1 : 1 ≤ P.depth + 1) (t_cur : P.TruncSeeds 1)
    (ht0 : t_cur.seed 0 (Nat.succ_pos 0) (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
    (ts : P.TruncSeeds 1) (mask : 0 < 1 → Fin (P.numNodes 0) → Bool) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.stepIdealTrunc 1 h1 st.postSet t_cur)
        ⟨ts, mask⟩ =
      if mask = fun _ _ => true then
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc 1 h1 st.postSet) ts
      else 0 := by
  have hemp : ∀ a : P.TruncSeeds 0, a = TreeSchedule.TruncSeeds.empty := fun _ =>
    TreeSchedule.TruncSeeds.ext (funext fun _ => funext fun h => absurd h (Nat.not_lt_zero _))
  dsimp only [TreeSchedule.stepIdealTrunc, TreeSchedule.initIdealTrunc]
  rw [Cslib.OracleComp.evalWith_bind, Cslib.OracleComp.evalWith_bind,
    Cslib.OracleComp.evalWith_pure, Cslib.OracleComp.evalWith_pure, PMF.bind_apply, PMF.bind_apply,
    tsum_eq_single TreeSchedule.TruncSeeds.empty fun a ha => by
      rw [PMF.pure_apply, ite_eq_right fun _ => ha (hemp a), zero_mul],
    tsum_eq_single ⟨TreeSchedule.TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩
      fun a ha => by
        rw [PMF.pure_apply, ite_eq_right fun _ => ha (TreeSchedule.StepTruncResult.ext (hemp _)
          (funext fun h => absurd h (Nat.not_lt_zero 0))), zero_mul],
    PMF.pure_apply, PMF.pure_apply, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  have hneed : ∀ v : Fin (P.numNodes 0),
      ((⟨TreeSchedule.TruncSeeds.empty, fun h => absurd h (Nat.not_lt_zero 0)⟩ :
        P.StepTruncResult 0).parentRehashed v ||
        !decide (P.IsGoodNodeSeed 0 (t_cur.lastRow (Nat.zero_le _) v)
          (TreeSchedule.TruncSeeds.empty.toFull.primSetAt st.postSet 0 (Nat.zero_le _) v))) =
      true := fun v => by
    have hv := Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩
    simp only [TreeSchedule.StepTruncResult.parentRehashed, Bool.false_or, hv, primSetAt_zero]
    rw [show t_cur.lastRow (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ = _ from ht0,
      decide_eq_false hbad0]
    rfl
  rw [Cslib.OracleComp.evalWith_map, Cslib.OracleComp.evalWith_map, PMF.map_apply, PMF.map_apply]
  by_cases hm : mask = fun _ _ => true
  · rw [ite_eq_left hm]
    refine tsum_congr fun row => ?_
    by_cases hts : ts = TreeSchedule.TruncSeeds.empty.extend row
    · rw [ite_eq_left hts]
      split_ifs with he'
      · simp only [hneed, ite_true]
      · exact False.elim (he' (TreeSchedule.StepTruncResult.ext hts
          (funext fun h => (congrFun hm h).trans (funext hneed).symm)))
    · rw [ite_eq_right fun he => hts (congrArg TreeSchedule.StepTruncResult.seeds he),
        ite_eq_right hts]
  · rw [ite_eq_right hm]
    exact tsum_eq_zero_iff.mpr fun r => ite_eq_right fun he =>
      hm (funext fun h => (congrFun (congrArg TreeSchedule.StepTruncResult.rehashed he) h).trans
        (funext hneed))

open Classical in
private theorem evalWith_stepIdealTrunc_of_root_bad_succ {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep)
    {k : ℕ} (hL : k + 2 ≤ P.depth + 1) (t_cur : P.TruncSeeds (k + 2))
    (ih : ∀ (ts' : P.TruncSeeds (k + 1))
        (mask' : 0 < k + 1 → Fin (P.numNodes (k + 1 - 1)) → Bool),
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.stepIdealTrunc (k + 1) (Nat.le_of_succ_le hL) st.postSet t_cur.restrict)
          ⟨ts', mask'⟩ =
        if mask' = fun _ _ => true then
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (P.initIdealTrunc (k + 1) (Nat.le_of_succ_le hL) st.postSet) ts'
        else 0)
    (ts : P.TruncSeeds (k + 2)) (mask : 0 < k + 2 → Fin (P.numNodes (k + 1)) → Bool) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc (k + 2) hL st.postSet t_cur) ⟨ts, mask⟩ =
      if mask = fun _ _ => true then
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc (k + 2) hL st.postSet) ts
      else 0 := by
  have hk1 : k + 1 ≤ P.depth := Nat.le_of_succ_le_succ hL
  rw [stepIdealTrunc_succ hL st.postSet t_cur, initIdealTrunc_succ hL st.postSet,
    Cslib.OracleComp.evalWith_bind, Cslib.OracleComp.evalWith_bind,
    PMF.bind_apply, PMF.bind_apply]
  by_cases hm : mask = fun _ _ => true
  · subst hm
    rw [ite_eq_left rfl]
    let allTrue : P.StepTruncResult (k + 1) := ⟨ts.restrict, fun _ _ => true⟩
    rw [tsum_eq_single allTrue fun res hne => by
      by_cases hmr : res.rehashed = fun _ _ => true
      · have hns : res.seeds ≠ ts.restrict :=
          fun hs => hne (TreeSchedule.StepTruncResult.ext hs hmr)
        rw [Cslib.OracleComp.evalWith_map, PMF.map_apply]
        exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun row => ite_eq_right fun he =>
          hns ((res.seeds.restrict_extend row).symm.trans
            (congrArg (·.restrict) (congrArg TreeSchedule.StepTruncResult.seeds he)).symm))
      · rw [ih res.seeds res.rehashed]
        split_ifs
        exact zero_mul _,
      tsum_eq_single ts.restrict fun anc hne => by
        rw [evalWith_pi_map_extend_apply _ hk1 anc _ ts, ite_eq_right hne.symm, mul_zero]]
    rw [show allTrue = ⟨ts.restrict, fun _ _ => true⟩ from rfl]
    erw [ih ts.restrict (fun _ _ => true)]
    rw [ite_eq_left rfl]
    refine congrArg (_ * ·) ?_
    exact evalWith_stepIdealTrunc_of_root_bad_succ_true hcr st.postSet hk1 t_cur ts
      ⟨ts.restrict, fun _ _ => true⟩ rfl
  · rw [ite_eq_right hm]
    refine tsum_eq_zero_iff.mpr fun res => ?_
    by_cases hmr : res.rehashed = fun _ _ => true
    · rw [Cslib.OracleComp.evalWith_map, PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun row => ite_eq_right fun he => hm ?_)
      have hre : mask = _ := congrArg TreeSchedule.StepTruncResult.rehashed he
      rw [hre]
      funext _ v
      simp only [TreeSchedule.StepTruncResult.parentRehashed, hmr, Bool.true_or]
    · rw [ih res.seeds res.rehashed]
      split_ifs
      exact zero_mul _

open Classical in
/-- Pointwise density equivalence between `stepIdealTrunc` and `initIdealTrunc` at any depth `L`
when the root seed is bad on `st.postSet`. -/
theorem evalWith_stepIdealTrunc_of_root_bad_apply {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hbad0 : ¬ P.IsGoodNodeSeed 0 (seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P st.postSet)) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (t_cur : P.TruncSeeds L),
      (∀ (hpos : 0 < L), t_cur.seed 0 hpos (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
        seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) →
      ∀ (ts : P.TruncSeeds L) (mask : 0 < L → Fin (P.numNodes (L - 1)) → Bool),
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.stepIdealTrunc L hL st.postSet t_cur)
            ⟨ts, mask⟩ =
          if mask = fun _ _ => true then
            Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc L hL st.postSet) ts
          else 0
  | 0, _, _, _, ts, mask => by
    dsimp only [TreeSchedule.stepIdealTrunc, TreeSchedule.initIdealTrunc]
    rw [Cslib.OracleComp.evalWith_pure, Cslib.OracleComp.evalWith_pure,
      PMF.pure_apply, PMF.pure_apply]
    have hts : ts = TreeSchedule.TruncSeeds.empty := TreeSchedule.TruncSeeds.ext
      (funext fun _ => funext fun h => absurd h (Nat.not_lt_zero _))
    rw [ite_eq_left (funext fun h => absurd h (Nat.not_lt_zero 0) : mask = fun _ _ => true),
      ite_eq_left hts, ite_eq_left (TreeSchedule.StepTruncResult.ext hts
        (funext fun h => absurd h (Nat.not_lt_zero 0)))]
  | 1, h1, t_cur, ht0, ts, mask =>
    evalWith_stepIdealTrunc_of_root_bad_one hcr st seeds₀ hbad0 h1 t_cur
      (ht0 (Nat.succ_pos 0)) ts mask
  | k + 2, hL, t_cur, ht0, ts, mask =>
    evalWith_stepIdealTrunc_of_root_bad_succ hcr st hL t_cur
      (evalWith_stepIdealTrunc_of_root_bad_apply hcr st seeds₀ hbad0 (k + 1)
        (Nat.le_of_succ_le hL) t_cur.restrict fun _ => ht0 (Nat.succ_pos (k + 1)))
      ts mask

open Classical in
/-- When root `(0, 0)` is bad on `st.postSet`, `stepIdealTrunc` resamples the entire forest
identically to `initIdealTrunc` on `st.postSet`. -/
theorem stepIdealTrunc_toFull_eq_initIdealTrunc_of_root_bad {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hbad0 : ¬ P.IsGoodNodeSeed 0 (seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P st.postSet)) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet (P.truncOfSeeds (P.depth + 1) seeds₀) >>=
          fun res => pure res.seeds.toFull) =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl st.postSet >>= fun ts => pure ts.toFull) := by
  ext g
  rw [Cslib.OracleComp.evalWith_bind, Cslib.OracleComp.evalWith_bind,
    PMF.bind_apply, PMF.bind_apply,
    tsum_eq_single ⟨P.truncOfSeeds (P.depth + 1) g, fun _ _ => true⟩ fun res hne => by
      by_cases hm : res.rehashed = fun _ _ => true
      · have hne1 : res.seeds.toFull ≠ g := fun he =>
          hne (TreeSchedule.StepTruncResult.ext (by rw [← he, truncOfSeeds_toFull]) hm)
        rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne1.symm, mul_zero]
      · rw [evalWith_stepIdealTrunc_of_root_bad_apply hcr st seeds₀ hbad0 (P.depth + 1) le_rfl
            (P.truncOfSeeds (P.depth + 1) seeds₀) (fun _ => rfl) res.seeds res.rehashed,
          ite_eq_right hm, zero_mul],
    tsum_eq_single (P.truncOfSeeds (P.depth + 1) g) fun ts hne => by
      have hne1 : ts.toFull ≠ g := fun he => hne (by rw [← he, truncOfSeeds_toFull])
      rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne1.symm, mul_zero]]
  rw [evalWith_stepIdealTrunc_of_root_bad_apply hcr st seeds₀ hbad0 (P.depth + 1) le_rfl
      (P.truncOfSeeds (P.depth + 1) seeds₀) (fun _ => rfl) _ _, ite_eq_left rfl]

/-- Every node outside `P.InSubtree ℓ₀ u₀` whose ancestors below `ℓ₀` are good remains good under
`st.postSet`. -/
theorem isGoodNodeSeed_off_subtree {P : TreeSchedule} (st : P.PaddedStep)
    (seeds₀ : P.SeedAssignment) (hpre : seeds₀.AllGoodSeeds st.preSet)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hu₀_eq : seeds₀.nodeAt ℓ₀ hℓ₀ st.key = u₀)
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀) (w : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) w)
        (seeds₀.primSetAt st.postSet j (hj.le.trans hℓ₀) w))
    {k : ℕ} (hk : k ≤ P.depth) (v : Fin (P.numNodes k)) (hnot : ¬ P.InSubtree ℓ₀ u₀ k v) :
    P.IsGoodNodeSeed k (seeds₀.seed k hk v) (seeds₀.primSetAt st.postSet k hk v) := by
  by_cases hlt : k < ℓ₀
  · exact hbelow k hlt v
  · have h0_le : ℓ₀ ≤ k := by omega
    have hanc_ne : P.ancestorAt h0_le v ≠ u₀ := fun he => hnot ⟨h0_le, he⟩
    have hact_eq : seeds₀.activeAt st.postSet k hk v = seeds₀.activeAt st.preSet k hk v := by
      ext y
      simp only [TreeSchedule.SeedAssignment.mem_activeAt_iff]
      rcases st.diff_key y with hiff | rfl
      · rw [hiff]
      · have hnv : seeds₀.nodeAt k hk st.key ≠ v := fun he =>
          hanc_ne (by rw [← he, seeds₀.ancestorAt_nodeAt h0_le hk, hu₀_eq])
        simp only [hnv, and_false]
    have hp_pre : seeds₀.primSetAt st.postSet k hk v = seeds₀.primSetAt st.preSet k hk v := by
      dsimp only [TreeSchedule.SeedAssignment.primSetAt]
      rw [hact_eq]
    rw [hp_pre]
    exact hpre.2 k hk v

open Classical in
/-- Exact agreement of the `stepIdealTrunc` level-`m` resampling mask `need` with
`InSubtree ℓ₀ u₀ m` when `(ℓ₀, u₀)` is the shallowest bad node on `st.postSet`. -/
theorem stepIdealTrunc_subtree_need_eq {P : TreeSchedule}
    (st : P.PaddedStep) (seeds₀ : P.SeedAssignment) (hpre : seeds₀.AllGoodSeeds st.preSet)
    {ℓ₀ : ℕ} (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (hu₀_eq : seeds₀.nodeAt ℓ₀ hℓ₀ st.key = u₀)
    (hu₀_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ u₀)
      (seeds₀.primSetAt st.postSet ℓ₀ hℓ₀ u₀))
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀) (w : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) w)
        (seeds₀.primSetAt st.postSet j (hj.le.trans hℓ₀) w))
    {m : ℕ} (hm : m ≤ P.depth) (ts : P.TruncSeeds (m + 1))
    (res_prev : P.StepTruncResult m) (hres_eq : res_prev.seeds = ts.restrict)
    (hmask_prev : res_prev.rehashed = fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w))
    (hoff_m : ∀ (i : ℕ) (hi : i < m) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
      ¬ P.InSubtree ℓ₀ u₀ i v → ts.restrict.seed i hi hid v = seeds₀.seed i hid v) :
    (fun v : Fin (P.numNodes m) =>
      res_prev.parentRehashed v ||
        !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
          (res_prev.seeds.toFull.primSetAt st.postSet m hm v))) =
      fun v => decide (P.InSubtree ℓ₀ u₀ m v) := by
  funext v
  cases m with
  | zero =>
    have hprim0 : res_prev.seeds.toFull.primSetAt st.postSet 0 hm v =
        seeds₀.primSetAt st.postSet 0 hm v :=
      TreeSchedule.SeedAssignment.primSetAt_congr_ancestors st.postSet hm v fun j hj =>
        absurd hj (Nat.not_lt_zero j)
    have hnot : ¬ P.InSubtree ℓ₀ u₀ 0 v := fun ⟨hle, _⟩ => by omega
    have hgv := hbelow 0 h1 v
    rw [← hprim0] at hgv
    have hgv' : P.IsGoodNodeSeed 0 ((P.truncOfSeeds (0 + 1) seeds₀).lastRow hm v)
        (res_prev.seeds.toFull.primSetAt st.postSet 0 hm v) := hgv
    simp only [TreeSchedule.StepTruncResult.parentRehashed, Bool.false_or]
    rw [decide_eq_false hnot, decide_eq_true hgv']
    rfl
  | succ k =>
    have hprim_eq : ¬ P.InSubtree ℓ₀ u₀ k (P.parentNode k v) →
        res_prev.seeds.toFull.primSetAt st.postSet (k + 1) hm v =
          seeds₀.primSetAt st.postSet (k + 1) hm v := fun hp_not =>
      TreeSchedule.SeedAssignment.primSetAt_congr_ancestors st.postSet hm v fun j hj => by
        rw [hres_eq, ts.restrict.toFull_seed hj (hj.le.trans hm)]
        exact hoff_m j hj (hj.le.trans hm) _ fun ⟨h0j, ha⟩ => by
          have hjk : j ≤ k := Nat.le_of_lt_succ hj
          rw [P.ancestorAt_succ hjk v] at ha
          rw [P.ancestorAt_trans h0j hjk (P.parentNode k v)] at ha
          exact hp_not ⟨h0j.trans hjk, ha⟩
    have hpar_eq : res_prev.parentRehashed v = decide (P.InSubtree ℓ₀ u₀ k (P.parentNode k v)) := by
      dsimp only [TreeSchedule.StepTruncResult.parentRehashed]
      rw [hmask_prev]
      rfl
    rw [hpar_eq]
    by_cases hsub : P.InSubtree ℓ₀ u₀ (k + 1) v
    · by_cases h0k : ℓ₀ ≤ k
      · have hp_in : P.InSubtree ℓ₀ u₀ k (P.parentNode k v) :=
          ⟨h0k, by
            rw [← P.ancestorAt_succ h0k v]
            exact hsub.2⟩
        simp only [hp_in, decide_true, Bool.true_or, hsub]
      · have heq : ℓ₀ = k + 1 := by
          have := hsub.1
          omega
        subst heq
        obtain ⟨_, hanc⟩ := hsub
        have hv_u0 : v = u₀ := by rwa [P.ancestorAt_refl] at hanc
        have hp_not : ¬ P.InSubtree (k + 1) u₀ k (P.parentNode k v) := fun ⟨hle, _⟩ => by omega
        have hbad_v : ¬ P.IsGoodNodeSeed (k + 1) ((P.truncOfSeeds (k + 2) seeds₀).lastRow hm v)
            (res_prev.seeds.toFull.primSetAt st.postSet (k + 1) hm v) := by
          rw [hprim_eq hp_not]
          exact hv_u0 ▸ hu₀_bad
        have hsub' : P.InSubtree (k + 1) u₀ (k + 1) v := ⟨le_rfl, hanc⟩
        simp only [hp_not, decide_false, Bool.false_or, hbad_v, decide_true, Bool.not_false, hsub']
    · have hp_not : ¬ P.InSubtree ℓ₀ u₀ k (P.parentNode k v) := fun ⟨h0k, ha⟩ =>
        hsub ⟨Nat.le_succ_of_le h0k, by rwa [P.ancestorAt_succ h0k]⟩
      have hgv : P.IsGoodNodeSeed (k + 1) ((P.truncOfSeeds (k + 2) seeds₀).lastRow hm v)
          (res_prev.seeds.toFull.primSetAt st.postSet (k + 1) hm v) := by
        rw [hprim_eq hp_not]
        exact isGoodNodeSeed_off_subtree st seeds₀ hpre hℓ₀ u₀ hu₀_eq hbelow hm v hsub
      simp only [hp_not, decide_false, Bool.false_or, hgv, decide_true, Bool.not_true, hsub]

open Classical in
private theorem evalWith_stepIdealTrunc_subtree_succ_pos {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    {m : ℕ} (hm : m ≤ P.depth) (ts : P.TruncSeeds (m + 1))
    (ih_val : Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc m (Nat.le_of_succ_le (Nat.succ_le_succ hm)) st.postSet
          (P.truncOfSeeds m seeds₀))
        ⟨ts.restrict, fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)⟩ =
      ∏ i ∈ Finset.range m,
        ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v),
          if hi : i ≤ P.depth then
            Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
              (P.queryGoodOrArb i hi (ts.restrict.toFull.primSetAt st.postSet i hi v))
              (ts.restrict.toFull.seed i hi v)
          else 1)
    (hoff_m1 : ∀ (i : ℕ) (hi : i < m + 1) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
      ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc m (Nat.le_of_succ_le (Nat.succ_le_succ hm)) st.postSet
          (P.truncOfSeeds m seeds₀))
        ⟨ts.restrict, fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)⟩ *
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        ((fun row => (⟨ts.restrict.extend row,
            fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩ : P.StepTruncResult (m + 1))) <$>
          Cslib.OracleComp.pi fun v =>
            if P.InSubtree ℓ₀ u₀ m v then
              P.queryGoodOrArb m hm (ts.restrict.toFull.primSetAt st.postSet m hm v)
            else pure (seeds₀.seed m hm v))
        ⟨ts, fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩ =
      ∏ i ∈ Finset.range (m + 1),
        ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v),
          if hi : i ≤ P.depth then
            Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
              (P.queryGoodOrArb i hi (ts.toFull.primSetAt st.postSet i hi v))
              (ts.toFull.seed i hi v)
          else 1 := by
  rw [ih_val, Cslib.OracleComp.evalWith_map, PMF.map_apply,
    tsum_eq_single (ts.lastRow hm) fun row hne => by
      refine ite_eq_right fun he => hne ?_
      have h1 : ts = ts.restrict.extend row := congrArg TreeSchedule.StepTruncResult.seeds he
      rw [← truncSeeds_lastRow_extend hm ts.restrict row, ← h1],
    ite_eq_left (TreeSchedule.StepTruncResult.ext
        (truncSeeds_extend_restrict_lastRow hm ts).symm rfl :
      (⟨ts, fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩ : P.StepTruncResult (m + 1)) =
        ⟨ts.restrict.extend (ts.lastRow hm), _⟩),
    evalWith_pi_apply, Finset.prod_range_succ]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun v _ => ?_)
    ?_
  · have him : i ≤ m := (Finset.mem_range.mp hi).le
    rw [dite_eq_left (him.trans hm), dite_eq_left (him.trans hm),
      truncSeeds_primSetAt_restrict_eq ts st.postSet him (him.trans hm) v,
      ts.restrict.toFull_seed (Finset.mem_range.mp hi) (him.trans hm) v,
      ts.toFull_seed (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)) (him.trans hm) v]
    rfl
  · simp only [hm, ↓reduceDIte]
    rw [← Finset.prod_subset (Finset.filter_subset
        (fun v : Fin (P.numNodes m) => P.InSubtree ℓ₀ u₀ m v) Finset.univ)]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hsub : P.InSubtree ℓ₀ u₀ m v := (Finset.mem_filter.mp hv).2
      rw [ite_eq_left hsub, truncSeeds_primSetAt_restrict_eq ts st.postSet le_rfl hm v,
        ts.toFull_seed (Nat.lt_succ_self m) hm v]
      rfl
    · intro v _ hnv
      have hnot : ¬ P.InSubtree ℓ₀ u₀ m v :=
        fun hs => hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩)
      have hlast : ts.lastRow hm v = seeds₀.seed m hm v :=
        hoff_m1 m (Nat.lt_succ_self m) hm v hnot
      rw [ite_eq_right hnot, Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_left hlast]

open Classical in
private theorem evalWith_stepIdealTrunc_subtree_succ_neg {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀)) {m : ℕ} (hm : m ≤ P.depth) (ts : P.TruncSeeds (m + 1))
    (mask : 0 < m + 1 → Fin (P.numNodes m) → Bool)
    (hoff_m : ∀ (i : ℕ) (hi : i < m) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
      ¬ P.InSubtree ℓ₀ u₀ i v → ts.restrict.seed i hi hid v = seeds₀.seed i hid v)
    (hcm1 : ¬ (mask = (fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)) ∧
      ∀ (i : ℕ) (hi : i < m + 1) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v)) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        ((fun row => (⟨ts.restrict.extend row,
            fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩ : P.StepTruncResult (m + 1))) <$>
          Cslib.OracleComp.pi fun v =>
            if P.InSubtree ℓ₀ u₀ m v then
              P.queryGoodOrArb m hm (ts.restrict.toFull.primSetAt st.postSet m hm v)
            else pure (seeds₀.seed m hm v))
        ⟨ts, mask⟩ = 0 := by
  rw [Cslib.OracleComp.evalWith_map, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun row => ?_
  by_cases he : (⟨ts, mask⟩ : P.StepTruncResult (m + 1)) =
      ⟨ts.restrict.extend row, fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩
  · rw [ite_eq_left he]
    have hrow : row = ts.lastRow hm := (truncSeeds_lastRow_extend hm ts.restrict row).symm.trans
      (congrArg (·.lastRow hm) (congrArg TreeSchedule.StepTruncResult.seeds he).symm)
    subst hrow
    by_contra hnz
    refine hcm1 ⟨congrArg TreeSchedule.StepTruncResult.rehashed he, fun i hi hid v hnot => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
    · exact hoff_m i him hid v hnot
    · by_contra hne
      have hne' : ts.lastRow hm v ≠ seeds₀.seed i hm v := hne
      apply hnz
      rw [evalWith_pi_apply, Finset.prod_eq_zero (Finset.mem_univ v)]
      rw [ite_eq_right hnot, Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne']
  · exact ite_eq_right he

open Classical in
private theorem evalWith_stepIdealTrunc_subtree_succ_ne {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀)) {m : ℕ} (hm : m ≤ P.depth)
    (ts : P.TruncSeeds (m + 1)) (mask : 0 < m + 1 → Fin (P.numNodes m) → Bool)
    (res : P.StepTruncResult m)
    (ih_res : Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc m (Nat.le_of_succ_le (Nat.succ_le_succ hm)) st.postSet
          (P.truncOfSeeds m seeds₀)) res =
      if res.rehashed = (fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)) ∧
          ∀ (i : ℕ) (hi : i < m) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
            ¬ P.InSubtree ℓ₀ u₀ i v → res.seeds.seed i hi hid v = seeds₀.seed i hid v then
        ∏ i ∈ Finset.range m,
          ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v),
            if hi : i ≤ P.depth then
              Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb i hi (res.seeds.toFull.primSetAt st.postSet i hi v))
                (res.seeds.toFull.seed i hi v)
            else 1
      else 0)
    (hne : res ≠ ⟨ts.restrict, fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)⟩) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc m (Nat.le_of_succ_le (Nat.succ_le_succ hm)) st.postSet
          (P.truncOfSeeds m seeds₀)) res *
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        ((fun row => (⟨res.seeds.extend row, fun _ v => res.parentRehashed v ||
            !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
              (res.seeds.toFull.primSetAt st.postSet m hm v))⟩ :
            P.StepTruncResult (m + 1))) <$>
          Cslib.OracleComp.pi fun v =>
            if res.parentRehashed v ||
                !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
                  (res.seeds.toFull.primSetAt st.postSet m hm v)) then
              P.queryGoodOrArb m hm (res.seeds.toFull.primSetAt st.postSet m hm v)
            else pure ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v))
        ⟨ts, mask⟩ = 0 := by
  by_cases hcm : res.rehashed = (fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)) ∧
      ∀ (i : ℕ) (hi : i < m) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ P.InSubtree ℓ₀ u₀ i v → res.seeds.seed i hi hid v = seeds₀.seed i hid v
  · have hns : res.seeds ≠ ts.restrict := fun hs => hne (TreeSchedule.StepTruncResult.ext hs hcm.1)
    rw [Cslib.OracleComp.evalWith_map, PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun row =>
      ite_eq_right fun he => hns ?_)
    have h1 : ts = res.seeds.extend row := congrArg TreeSchedule.StepTruncResult.seeds he
    rw [← res.seeds.restrict_extend row, ← h1]
  · rw [ih_res, ite_eq_right hcm, zero_mul]

open Classical in
private theorem evalWith_stepIdealTrunc_subtree_step_eq {P : TreeSchedule}
    (st : P.PaddedStep) (seeds₀ : P.SeedAssignment) {ℓ₀ : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    {m : ℕ} (hm : m ≤ P.depth) (ts : P.TruncSeeds (m + 1))
    (res₀ : P.StepTruncResult m) (hres_eq : res₀.seeds = ts.restrict)
    (hneed : (fun v : Fin (P.numNodes m) => res₀.parentRehashed v ||
        !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
          (res₀.seeds.toFull.primSetAt st.postSet m hm v))) =
      fun v => decide (P.InSubtree ℓ₀ u₀ m v)) :
    ((fun row => (⟨res₀.seeds.extend row, fun _ v => res₀.parentRehashed v ||
        !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
          (res₀.seeds.toFull.primSetAt st.postSet m hm v))⟩ : P.StepTruncResult (m + 1))) <$>
      Cslib.OracleComp.pi fun v =>
        if res₀.parentRehashed v ||
            !decide (P.IsGoodNodeSeed m ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)
              (res₀.seeds.toFull.primSetAt st.postSet m hm v)) then
          P.queryGoodOrArb m hm (res₀.seeds.toFull.primSetAt st.postSet m hm v)
        else pure ((P.truncOfSeeds (m + 1) seeds₀).lastRow hm v)) =
    ((fun row => (⟨ts.restrict.extend row, fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)⟩ :
        P.StepTruncResult (m + 1))) <$>
      Cslib.OracleComp.pi fun v =>
        if P.InSubtree ℓ₀ u₀ m v then
          P.queryGoodOrArb m hm (ts.restrict.toFull.primSetAt st.postSet m hm v)
        else pure (seeds₀.seed m hm v)) := by
  refine congrArg₂ (· <$> ·)
    (funext fun row => TreeSchedule.StepTruncResult.ext (congrArg (·.extend row) hres_eq)
      (funext fun _ => hneed))
    (congrArg Cslib.OracleComp.pi (funext fun v => by
      rw [congrFun hneed v, hres_eq]
      by_cases hsub : P.InSubtree ℓ₀ u₀ m v
      · simp only [hsub, decide_true, ite_true]
      · simp only [hsub, decide_false, Bool.false_eq_true, ite_false]
        rfl))

open Classical in
/-- Exact prefix density of `stepIdealTrunc L hL st.postSet (truncOfSeeds L seeds₀)` when
`seeds₀` is good on `st.preSet`, `(ℓ₀, u₀)` (`1 ≤ ℓ₀ ≤ depth`) is bad on `st.postSet`, and all
strictly shallower levels `< ℓ₀` are good on `st.postSet`. -/
theorem evalWith_stepIdealTrunc_subtree_apply {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hpre : seeds₀.AllGoodSeeds st.preSet)
    {ℓ₀ : ℕ} (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (hu₀_eq : seeds₀.nodeAt ℓ₀ hℓ₀ st.key = u₀)
    (hu₀_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ u₀)
      (seeds₀.primSetAt st.postSet ℓ₀ hℓ₀ u₀))
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀) (w : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) w)
        (seeds₀.primSetAt st.postSet j (hj.le.trans hℓ₀) w)) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (ts : P.TruncSeeds L)
      (mask : 0 < L → Fin (P.numNodes (L - 1)) → Bool),
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.stepIdealTrunc L hL st.postSet (P.truncOfSeeds L seeds₀)) ⟨ts, mask⟩ =
        if mask = (fun _ v => decide (P.InSubtree ℓ₀ u₀ (L - 1) v)) ∧
            ∀ (i : ℕ) (hi : i < L) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
              ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v then
          ∏ i ∈ Finset.range L,
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v),
              if hi : i ≤ P.depth then
                Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                  (P.queryGoodOrArb i hi (ts.toFull.primSetAt st.postSet i hi v))
                  (ts.toFull.seed i hi v)
              else 1
        else 0
  | 0, _, ts, mask => by
    dsimp only [TreeSchedule.stepIdealTrunc]
    rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, Finset.range_zero, Finset.prod_empty,
      ite_eq_left (TreeSchedule.StepTruncResult.ext
        (TreeSchedule.TruncSeeds.ext (funext fun _ => funext fun h => absurd h (Nat.not_lt_zero _)))
        (funext fun h => absurd h (Nat.not_lt_zero 0))),
      ite_eq_left (⟨funext fun h => absurd h (Nat.not_lt_zero 0),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩ :
        mask = (fun _ v => decide (P.InSubtree ℓ₀ u₀ (0 - 1) v)) ∧
          ∀ (i : ℕ) (hi : i < 0) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
            ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v)]
  | m + 1, hL, ts, mask => by
    have hm : m ≤ P.depth := Nat.le_of_succ_le_succ hL
    let reh_m : 0 < m → Fin (P.numNodes (m - 1)) → Bool :=
      fun _ w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)
    let res₀ : P.StepTruncResult m := ⟨ts.restrict, reh_m⟩
    have htr_res : (P.truncOfSeeds (m + 1) seeds₀).restrict = P.truncOfSeeds m seeds₀ := rfl
    rw [stepIdealTrunc_succ hL st.postSet (P.truncOfSeeds (m + 1) seeds₀), htr_res,
      Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
      tsum_eq_single res₀ fun res hne =>
        evalWith_stepIdealTrunc_subtree_succ_ne hcr st seeds₀ u₀ hm ts mask res
          (evalWith_stepIdealTrunc_subtree_apply hcr st seeds₀ hpre h1 hℓ₀ u₀ hu₀_eq
            hu₀_bad hbelow m (Nat.le_of_succ_le hL) res.seeds res.rehashed) hne,
      evalWith_stepIdealTrunc_subtree_apply hcr st seeds₀ hpre h1 hℓ₀ u₀ hu₀_eq
        hu₀_bad hbelow m (Nat.le_of_succ_le hL) ts.restrict reh_m]
    by_cases hoff_m : ∀ (i : ℕ) (hi : i < m) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ P.InSubtree ℓ₀ u₀ i v → ts.restrict.seed i hi hid v = seeds₀.seed i hid v
    · have hneed := stepIdealTrunc_subtree_need_eq st seeds₀ hpre h1 hℓ₀ u₀ hu₀_eq hu₀_bad
        hbelow hm ts res₀ rfl rfl hoff_m
      rw [ite_eq_left ⟨rfl, hoff_m⟩,
        evalWith_stepIdealTrunc_subtree_step_eq st seeds₀ u₀ hm ts res₀ rfl hneed]
      by_cases hcm1 : mask = (fun _ v => decide (P.InSubtree ℓ₀ u₀ (m + 1 - 1) v)) ∧
          ∀ (i : ℕ) (hi : i < m + 1) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
            ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v
      · rw [ite_eq_left hcm1]
        have hprev := evalWith_stepIdealTrunc_subtree_apply hcr st seeds₀ hpre h1 hℓ₀ u₀ hu₀_eq
          hu₀_bad hbelow m (Nat.le_of_succ_le hL) ts.restrict reh_m
        rw [ite_eq_left ⟨rfl, hoff_m⟩] at hprev
        rw [← hprev, show mask = fun _ v => decide (P.InSubtree ℓ₀ u₀ m v) from hcm1.1]
        exact evalWith_stepIdealTrunc_subtree_succ_pos hcr st seeds₀ u₀ hm ts hprev hcm1.2
      · rw [ite_eq_right hcm1,
          evalWith_stepIdealTrunc_subtree_succ_neg hcr st seeds₀ u₀ hm ts mask hoff_m hcm1,
          mul_zero]
    · rw [ite_eq_right (fun hc => hoff_m hc.2), zero_mul, ite_eq_right]
      rintro ⟨_, hall⟩
      exact hoff_m fun i hi hid v hnot => hall i (Nat.lt_succ_of_lt hi) hid v hnot

open Classical in
/-- **Localized subtree-resample distribution identity (`1 ≤ ℓ₀ ≤ depth`)**: when `seeds₀` is good
on `st.preSet`, `(ℓ₀, u₀)` (`u₀ = seeds₀.nodeAt ℓ₀ hℓ₀ st.key`) is the first bad node on
`st.postSet`, and `μ` has density `subtreeSeedDensity P hcr st.postSet ℓ₀ u₀ seeds₀`, `μ` equals
`evalWith (P.goodSeedLaw hcr) (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet
(P.truncOfSeeds (P.depth + 1) seeds₀) >>= fun res => pure res.seeds.toFull)`. -/
theorem eq_evalWith_stepIdealTrunc_of_subtreeSeedDensity {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hpre : seeds₀.AllGoodSeeds st.preSet)
    {ℓ₀ : ℕ} (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (hu₀_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key))
      (seeds₀.primSetAt st.postSet ℓ₀ hℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key)))
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀) (w : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) w)
        (seeds₀.primSetAt st.postSet j (hj.le.trans hℓ₀) w))
    {μ : PMF P.SeedAssignment}
    (hμ : ∀ g,
      μ g = subtreeSeedDensity P hcr st.postSet ℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key) seeds₀ g) :
    μ = Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet (P.truncOfSeeds (P.depth + 1) seeds₀) >>=
        fun res => pure res.seeds.toFull) := by
  set u₀ := seeds₀.nodeAt ℓ₀ hℓ₀ st.key with hu₀_def
  have hgen := evalWith_stepIdealTrunc_subtree_apply hcr st seeds₀ hpre h1 hℓ₀ u₀ hu₀_def.symm
    hu₀_bad hbelow (P.depth + 1) le_rfl
  ext g
  rw [hμ g, Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
    tsum_eq_single ⟨P.truncOfSeeds (P.depth + 1) g, fun _ v => decide (P.InSubtree ℓ₀ u₀ P.depth v)⟩
      fun res hne => by
        by_cases hm : res.rehashed = fun _ v => decide (P.InSubtree ℓ₀ u₀ P.depth v)
        · have hne1 : res.seeds.toFull ≠ g := fun he =>
            hne (TreeSchedule.StepTruncResult.ext (by rw [← he, truncOfSeeds_toFull]) hm)
          rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne1.symm, mul_zero]
        · rw [hgen res.seeds res.rehashed, ite_eq_right (fun hc => hm hc.1), zero_mul]]
  rw [hgen _ _, Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
    ite_eq_left (toFull_truncOfSeeds g).symm, mul_one]
  dsimp only [subtreeSeedDensity, partialSubtreeDensity]
  by_cases hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < P.depth + 1 ∧ P.InSubtree ℓ₀ u₀ j v) → g.seed j hj v = seeds₀.seed j hj v
  · have hoff' : ∀ (i : ℕ) (hi : i < P.depth + 1) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
        ¬ P.InSubtree ℓ₀ u₀ i v →
          (P.truncOfSeeds (P.depth + 1) g).seed i hi hid v = seeds₀.seed i hid v :=
      fun i _ hid v hnot => hoff i hid v fun ⟨_, hs⟩ => hnot hs
    rw [ite_eq_left hoff, ite_eq_left ⟨rfl, hoff'⟩]
    rw [← Finset.prod_subset (Finset.subset_iff.mpr fun i hi =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
      by_cases hi : i ≤ P.depth
      · rw [dite_eq_left hi, dite_eq_left hi, toFull_truncOfSeeds]
      · rw [dite_eq_right hi, dite_eq_right hi]
    · intro i hi hni
      have hlt : i < ℓ₀ := by
        have := Finset.mem_range.mp hi
        by_contra hge
        exact hni (Finset.mem_Ico.mpr ⟨by omega, this⟩)
      have hemp : (Finset.univ.filter fun v : Fin (P.numNodes i) =>
          P.InSubtree ℓ₀ u₀ i v) = ∅ := Finset.filter_eq_empty_iff.mpr fun v _ ⟨hle, _⟩ => by omega
      rw [hemp, Finset.prod_empty]
  · rw [ite_eq_right hoff]
    split_ifs with hc
    · exact False.elim (hoff fun j hj v hnot => hc.2 j (Nat.lt_succ_of_le hj) hj v fun hs =>
        hnot ⟨Nat.lt_succ_of_le hj, hs⟩)
    · rfl

/-- Right-associative unrolling `foldStepPMF stepKernel i (m + 1) s₀` peeling off iteration
`i + m`. -/
theorem foldStepPMF_succ_right {α : Type} (stepKernel : ℕ → α → PMF α)
    (i m : ℕ) (s₀ : α) :
    foldStepPMF stepKernel i (m + 1) s₀ =
      (foldStepPMF stepKernel i m s₀).bind (stepKernel (i + m)) := by
  induction m generalizing i s₀ with
  | zero => simp only [foldStepPMF, PMF.bind_pure, PMF.pure_bind, Nat.add_zero]
  | succ m ihm =>
    rw [foldStepPMF_succ, foldStepPMF_succ, PMF.bind_bind]
    exact congrArg _ (funext fun s₁ => by
      rw [ihm (i + 1) s₁, show i + 1 + m = i + (m + 1) by omega])

open Classical in
/-- Partitioning a level-`j` (`1 ≤ j`) node product across level-`1` subtrees. -/
theorem prod_filter_inSubtree_one {P : TreeSchedule} {j : ℕ} (hj1 : 1 ≤ j)
    (f : Fin (P.numNodes j) → ℝ≥0∞) :
    (∏ u : Fin (P.numNodes 1),
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 u j v), f v) =
    ∏ v : Fin (P.numNodes j), f v := by
  rw [← Finset.prod_biUnion]
  · have hunion : Finset.univ.biUnion (fun u : Fin (P.numNodes 1) =>
        Finset.univ.filter fun v : Fin (P.numNodes j) => P.InSubtree 1 u j v) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨P.ancestorAt hj1 v, hj1, rfl⟩
    rw [hunion]
  · intro u₁ _ u₂ _ hne _ hs₁ hs₂ v hv
    let ⟨_, h1⟩ := (Finset.mem_filter.mp (hs₁ hv)).2
    let ⟨_, h2⟩ := (Finset.mem_filter.mp (hs₂ hv)).2
    exact (hne (h1.symm.trans h2)).elim

open Classical in
private noncomputable def rootSubtreePref {P : TreeSchedule} (seeds_init : P.SeedAssignment)
    (W0 : P.NodeSeed 0 → ℝ≥0∞)
    (W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞)
    (k : ℕ) (x : P.SeedAssignment) : ℝ≥0∞ :=
  if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
      k ≤ (P.ancestorAt hj1 v).val → x.seed j hj v = seeds_init.seed j hj v then
    W0 (x.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) *
      ∏ u ∈ Finset.range k,
        if hu : u < P.numNodes 1 then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u, hu⟩ j v),
              if hj : j ≤ P.depth then W j hj x v else 1
        else 1
  else 0

open Classical in
private theorem foldRootSubtrees_pref_succ_ne {P : TreeSchedule} (seeds_init : P.SeedAssignment)
    (W0 : P.NodeSeed 0 → ℝ≥0∞)
    (W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞)
    (μ₀ : PMF P.SeedAssignment) (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
            ¬ (j < P.depth + 1 ∧ P.InSubtree 1 ⟨u₁, hu₁⟩ j v) → g.seed j hj v = s.seed j hj v then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u₁, hu₁⟩ j v),
              if hj : j ≤ P.depth then W j hj g v else 1
        else 0)
    {k : ℕ} (hk_lt : k < P.numNodes 1) (x s : P.SeedAssignment)
    (ih : (μ₀.bind (foldStepPMF stepKernel 0 k)) s = rootSubtreePref seeds_init W0 W k s)
    (hs_ne : s ≠ { seed := fun j hj v =>
      if P.InSubtree 1 ⟨k, hk_lt⟩ j v then seeds_init.seed j hj v else x.seed j hj v }) :
    (μ₀.bind (foldStepPMF stepKernel 0 k)) s * stepKernel k s x = 0 := by
  rw [ih, hkern k hk_lt s x]
  dsimp only [rootSubtreePref]
  split_ifs with h1 h2
  · exfalso
    refine hs_ne (TreeSchedule.SeedAssignment.ext (funext fun j => funext fun hj =>
      funext fun v => ?_))
    dsimp only
    by_cases hsub : P.InSubtree 1 ⟨k, hk_lt⟩ j v
    · rw [ite_eq_left hsub]
      exact h1 j hj v hsub.1 (by rw [congrArg Fin.val hsub.2])
    · rw [ite_eq_right hsub]
      exact (h2 j hj v fun ⟨_, hs⟩ => hsub hs).symm
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

open Classical in
private theorem foldRootSubtrees_pref_succ {P : TreeSchedule} (seeds_init : P.SeedAssignment)
    (W0 : P.NodeSeed 0 → ℝ≥0∞)
    (W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞)
    (hW_anc : ∀ (j : ℕ) (hj : j ≤ P.depth) (s₁ s₂ : P.SeedAssignment) (v : Fin (P.numNodes j)),
      s₁.seed j hj v = s₂.seed j hj v →
      (∀ (m : ℕ) (hm : m < j),
        s₁.seed m (hm.le.trans hj) (P.ancestorAt hm.le v) =
          s₂.seed m (hm.le.trans hj) (P.ancestorAt hm.le v)) →
      W j hj s₁ v = W j hj s₂ v)
    (μ₀ : PMF P.SeedAssignment) (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
            ¬ (j < P.depth + 1 ∧ P.InSubtree 1 ⟨u₁, hu₁⟩ j v) → g.seed j hj v = s.seed j hj v then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u₁, hu₁⟩ j v),
              if hj : j ≤ P.depth then W j hj g v else 1
        else 0)
    {k : ℕ} (hk_lt : k < P.numNodes 1)
    (ih : ∀ x : P.SeedAssignment,
      (μ₀.bind (foldStepPMF stepKernel 0 k)) x = rootSubtreePref seeds_init W0 W k x)
    (x : P.SeedAssignment) :
    (μ₀.bind (foldStepPMF stepKernel 0 (k + 1))) x =
      rootSubtreePref seeds_init W0 W (k + 1) x := by
  let u_k : Fin (P.numNodes 1) := ⟨k, hk_lt⟩
  let s_cand : P.SeedAssignment :=
    { seed := fun j hj v =>
        if P.InSubtree 1 u_k j v then seeds_init.seed j hj v else x.seed j hj v }
  rw [show foldStepPMF stepKernel 0 (k + 1) =
        fun s₀ => (foldStepPMF stepKernel 0 k s₀).bind (stepKernel k) from
      funext fun s₀ => by simpa only [zero_add] using foldStepPMF_succ_right stepKernel 0 k s₀,
    ← PMF.bind_bind, PMF.bind_apply, tsum_eq_single s_cand fun s hs_ne =>
      foldRootSubtrees_pref_succ_ne seeds_init W0 W μ₀ stepKernel hkern hk_lt x s (ih s) hs_ne,
    ih s_cand, hkern k hk_lt s_cand x]
  dsimp only [rootSubtreePref]
  have hs0_eq : s_cand.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      x.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ := by
    dsimp only [s_cand]
    exact ite_eq_right fun ⟨hle, _⟩ => by omega
  by_cases hoff_next : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
      k + 1 ≤ (P.ancestorAt hj1 v).val → x.seed j hj v = seeds_init.seed j hj v
  · have hoff_cand : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
        k ≤ (P.ancestorAt hj1 v).val → s_cand.seed j hj v = seeds_init.seed j hj v :=
      fun j hj v hj1 hge => by
        by_cases hsub : P.InSubtree 1 u_k j v
        · exact ite_eq_left hsub
        · exact (ite_eq_right hsub).trans (hoff_next j hj v hj1 (by
            have hne_k : (P.ancestorAt hj1 v).val ≠ k := fun he => hsub ⟨hj1, Fin.ext he⟩
            omega))
    rw [ite_eq_left hoff_cand,
      ite_eq_left fun j hj v hnot =>
        (ite_eq_right fun hs => hnot ⟨Nat.lt_succ_of_le hj, hs⟩ : s_cand.seed j hj v = _).symm,
      ite_eq_left hoff_next, hs0_eq, Finset.prod_range_succ, dite_eq_left hk_lt, mul_assoc]
    refine congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun u hu => ?_))
    have hu_lt : u < P.numNodes 1 := (Finset.mem_range.mp hu).trans hk_lt
    rw [dite_eq_left hu_lt, dite_eq_left hu_lt]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun v hv => ?_
    by_cases hj : j ≤ P.depth
    · rw [dite_eq_left hj, dite_eq_left hj]
      have hsub_u := (Finset.mem_filter.mp hv).2
      have hanc_u : (P.ancestorAt hsub_u.1 v).val = u := (congrArg Fin.val hsub_u.2).trans rfl
      have hne_anc : (P.ancestorAt hsub_u.1 v).val ≠ k := by
        have := Finset.mem_range.mp hu
        omega
      exact hW_anc j hj s_cand x v (ite_eq_right fun ⟨_, heq⟩ => hne_anc (congrArg Fin.val heq))
        fun m hm => ite_eq_right fun ⟨h1m, ha⟩ => hne_anc (congrArg Fin.val
          ((P.ancestorAt_trans h1m hm.le v).symm.trans ha))
    · rw [dite_eq_right hj, dite_eq_right hj]
  · rw [ite_eq_right hoff_next]
    by_cases hoff_cand : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
        k ≤ (P.ancestorAt hj1 v).val → s_cand.seed j hj v = seeds_init.seed j hj v
    · have hnot_step : ¬ ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
          ¬ (j < P.depth + 1 ∧ P.InSubtree 1 u_k j v) → x.seed j hj v = s_cand.seed j hj v :=
        fun hst => hoff_next fun j hj v hj1 hge => by
          have hnsub : ¬ P.InSubtree 1 u_k j v := fun ⟨_, heq⟩ => by
            have hanc_k : (P.ancestorAt hj1 v).val = k := (congrArg Fin.val heq).trans rfl
            omega
          rw [hst j hj v fun ⟨_, hs⟩ => hnsub hs]
          exact hoff_cand j hj v hj1 (by omega)
      rw [ite_eq_left hoff_cand, ite_eq_right hnot_step, mul_zero]
    · rw [ite_eq_right hoff_cand, zero_mul]

open Classical in
private theorem foldRootSubtrees_pref_eq {P : TreeSchedule} (seeds_init : P.SeedAssignment)
    (W0 : P.NodeSeed 0 → ℝ≥0∞)
    (W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞)
    (hW_anc : ∀ (j : ℕ) (hj : j ≤ P.depth) (s₁ s₂ : P.SeedAssignment) (v : Fin (P.numNodes j)),
      s₁.seed j hj v = s₂.seed j hj v →
      (∀ (m : ℕ) (hm : m < j),
        s₁.seed m (hm.le.trans hj) (P.ancestorAt hm.le v) =
          s₂.seed m (hm.le.trans hj) (P.ancestorAt hm.le v)) →
      W j hj s₁ v = W j hj s₂ v)
    {μ₀ : PMF P.SeedAssignment}
    (hμ₀ : ∀ g : P.SeedAssignment,
      μ₀ g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)), 1 ≤ j →
            g.seed j hj v = seeds_init.seed j hj v then
          W0 (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
        else 0)
    (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
            ¬ (j < P.depth + 1 ∧ P.InSubtree 1 ⟨u₁, hu₁⟩ j v) → g.seed j hj v = s.seed j hj v then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u₁, hu₁⟩ j v),
              if hj : j ≤ P.depth then W j hj g v else 1
        else 0) :
    ∀ k ≤ P.numNodes 1, ∀ x : P.SeedAssignment,
      (μ₀.bind (foldStepPMF stepKernel 0 k)) x = rootSubtreePref seeds_init W0 W k x
  | 0, _, x => by
    have h0 : foldStepPMF stepKernel 0 0 = PMF.pure := by
      funext s
      rfl
    rw [h0, PMF.bind_pure, hμ₀ x]
    dsimp only [rootSubtreePref]
    rw [Finset.range_zero, Finset.prod_empty, mul_one]
    by_cases hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)), 1 ≤ j →
        x.seed j hj v = seeds_init.seed j hj v
    · rw [ite_eq_left hoff, ite_eq_left (fun j hj v hj1 _ => hoff j hj v hj1)]
    · rw [ite_eq_right hoff, ite_eq_right (fun h => hoff fun j hj v hj1 =>
        h j hj v hj1 (Nat.zero_le _))]
  | k + 1, hk1, x =>
    foldRootSubtrees_pref_succ seeds_init W0 W hW_anc μ₀ stepKernel hkern hk1
      (foldRootSubtrees_pref_eq seeds_init W0 W hW_anc hμ₀ stepKernel hkern k
        (Nat.le_of_succ_le hk1))
      x

open Classical in
/-- Abstract product-folding identity over a per-node weight `W` depending only on strict
ancestor seeds, keeping `evalWith`/`primSetAt` abstract. -/
theorem foldRootSubtrees_abstract {P : TreeSchedule} (seeds_init : P.SeedAssignment)
    (W0 : P.NodeSeed 0 → ℝ≥0∞)
    (W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞)
    (hW_anc : ∀ (j : ℕ) (hj : j ≤ P.depth) (s₁ s₂ : P.SeedAssignment) (v : Fin (P.numNodes j)),
      s₁.seed j hj v = s₂.seed j hj v →
      (∀ (m : ℕ) (hm : m < j),
        s₁.seed m (hm.le.trans hj) (P.ancestorAt hm.le v) =
          s₂.seed m (hm.le.trans hj) (P.ancestorAt hm.le v)) →
      W j hj s₁ v = W j hj s₂ v)
    {μ₀ : PMF P.SeedAssignment}
    (hμ₀ : ∀ g : P.SeedAssignment,
      μ₀ g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)), 1 ≤ j →
            g.seed j hj v = seeds_init.seed j hj v then
          W0 (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
        else 0)
    (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
            ¬ (j < P.depth + 1 ∧ P.InSubtree 1 ⟨u₁, hu₁⟩ j v) → g.seed j hj v = s.seed j hj v then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u₁, hu₁⟩ j v),
              if hj : j ≤ P.depth then W j hj g v else 1
        else 0)
    (g : P.SeedAssignment) :
    (μ₀.bind (foldStepPMF stepKernel 0 (P.numNodes 1))) g =
      W0 (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) *
        ∏ j ∈ Finset.Ico 1 (P.depth + 1),
          ∏ v : Fin (P.numNodes j), if hj : j ≤ P.depth then W j hj g v else 1 := by
  rw [foldRootSubtrees_pref_eq seeds_init W0 W hW_anc hμ₀ stepKernel hkern (P.numNodes 1) le_rfl g]
  dsimp only [rootSubtreePref]
  have hoff_vac : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
      P.numNodes 1 ≤ (P.ancestorAt hj1 v).val → g.seed j hj v = seeds_init.seed j hj v :=
    fun _ _ v hj1 hge => absurd hge (not_le.mpr (P.ancestorAt hj1 v).isLt)
  rw [ite_eq_left hoff_vac]
  congr 1
  have hcomm :
      (∏ u ∈ Finset.range (P.numNodes 1),
        if hu : u < P.numNodes 1 then
          ∏ j ∈ Finset.Ico 1 (P.depth + 1),
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u, hu⟩ j v),
              if hj : j ≤ P.depth then W j hj g v else 1
        else 1) =
      ∏ u : Fin (P.numNodes 1),
        ∏ j ∈ Finset.Ico 1 (P.depth + 1),
          ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 u j v),
            if hj : j ≤ P.depth then W j hj g v else 1 := by
    rw [← Fin.prod_univ_eq_prod_range fun u =>
      if hu : u < P.numNodes 1 then
        ∏ j ∈ Finset.Ico 1 (P.depth + 1),
          ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 ⟨u, hu⟩ j v),
            if hj : j ≤ P.depth then W j hj g v else 1
      else 1]
    exact Finset.prod_congr rfl fun u _ => dite_eq_left u.isLt
  rw [hcomm, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j hj_mem =>
    prod_filter_inSubtree_one (Finset.mem_Ico.mp hj_mem).1 _

open Classical in
/-- **Full-forest root-by-root folding identity (`InitOps` and `GlobalRehash`)**: sampling `seed 0`
from `queryGoodOrArb 0 _ (primSetZero P S)` and sequentially resampling each level-`1` root subtree
`u₁ = 0 .. P.numNodes 1 - 1` via `subtreeSeedDensity P hcr S 1 ⟨u₁, _⟩` yields the exact joint
distribution `evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc (depth + 1) le_rfl S >>=
pure ∘ toFull)`. -/
theorem foldRootSubtrees_eq_initIdealTrunc {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (seeds_init : P.SeedAssignment)
    {μ₀ : PMF P.SeedAssignment}
    (hμ₀ : μ₀ = (Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))).map
      fun g0 => replaceSeedRow seeds_init 0 fun _ => g0)
    (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g = subtreeSeedDensity P hcr S 1 ⟨u₁, hu₁⟩ s g) :
    μ₀.bind (foldStepPMF stepKernel 0 (P.numNodes 1)) =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull) := by
  let W0 : P.NodeSeed 0 → ℝ≥0∞ :=
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))
  let W : ∀ (j : ℕ), j ≤ P.depth → P.SeedAssignment → Fin (P.numNodes j) → ℝ≥0∞ :=
    fun j hj s v =>
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb j hj (s.primSetAt S j hj v)) (s.seed j hj v)
  have hμ₀_app : ∀ g : P.SeedAssignment,
      μ₀ g =
        if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)), 1 ≤ j →
            g.seed j hj v = seeds_init.seed j hj v then
          W0 (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
        else 0 := fun g => by
    rw [hμ₀, PMF.map_apply]
    let g0 := g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
    by_cases hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)), 1 ≤ j →
        g.seed j hj v = seeds_init.seed j hj v
    · rw [ite_eq_left hoff, tsum_eq_single g0 fun a hne => ite_eq_right fun he => hne (by
        simpa only [replaceSeedRow_seed_self] using (congrArg
          (fun x : P.SeedAssignment => x.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) he).symm)]
      have hg_eq : g = replaceSeedRow seeds_init 0 fun _ => g0 := by
        ext j hj v
        by_cases hj0 : j = 0
        · subst hj0
          rw [replaceSeedRow_seed_self, Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩]
        · rw [replaceSeedRow_seed_of_ne _ hj hj0]
          exact hoff j hj v (by omega)
      rw [ite_eq_left hg_eq]
    · rw [ite_eq_right hoff]
      exact tsum_eq_zero_iff.mpr fun a => ite_eq_right fun he => hoff fun j hj v hj1 => by
        rw [he, replaceSeedRow_seed_of_ne _ hj (by omega)]
  ext g
  rw [foldRootSubtrees_abstract seeds_init W0 W
    (fun j hj s₁ s₂ v hself hanc => by
      dsimp only [W]
      rw [hself, TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hj v hanc])
    hμ₀_app stepKernel
    (fun u₁ hu₁ s g => by
      rw [hkern u₁ hu₁ s g]
      dsimp only [subtreeSeedDensity, partialSubtreeDensity, W])
    g,
    evalWith_initIdealTrunc_toFull_apply hcr S g]
  have hsplit : Finset.range (P.depth + 1) = {0} ∪ Finset.Ico 1 (P.depth + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_singleton_left.mpr (by
      simp only [Finset.mem_Ico]
      omega)),
    Finset.prod_singleton]
  have huniv0 : (Finset.univ : Finset (Fin (P.numNodes 0))) = {⟨0, P.numNodes_pos 0⟩} := by
    ext v
    rw [Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩]
    simp only [Finset.mem_univ, Finset.mem_singleton]
  rw [huniv0, Finset.prod_singleton, dite_eq_left (Nat.zero_le _), primSetAt_zero]

/-! ## Section 5: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1)
      (hcr : (canonicalSchedule h).ConcentrationReady)
      (seeds₀ : (canonicalSchedule h).SeedAssignment),
      let P := canonicalSchedule h
      U ≤ 2 ^ w ∧
      (∀ q : Fin (P.quotUniv 1), q.val < 2 ^ descFieldBits P ∧ Fits w q.val) ∧
      sliceCut (fun _ : Fin 2 => 0) 1 = 2 ∧
      partialSubtreeDensity P hcr ∅ 1 ⟨0, P.numNodes_pos 1⟩ 1 seeds₀ seeds₀ = 1 ∧
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.initIdealTrunc (P.depth + 1) le_rfl ∅ >>= fun ts => pure ts.toFull) seeds₀ =
        ∏ j ∈ Finset.range (P.depth + 1),
          ∏ v : Fin (P.numNodes j),
            if hj : j ≤ P.depth then
              Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb j hj (seeds₀.primSetAt ∅ j hj v)) (seeds₀.seed j hj v)
            else 1 := by
  let L := thresholdLogN 1 1
  let w := 2 * L + 1
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans
      ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one (2 ^ (2 * L))).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let seeds₀ : P.SeedAssignment := TreeSchedule.TruncSeeds.empty.toFull
  have hfit : Fits w (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self (2 * L))
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, hcr, seeds₀, Nat.le_of_lt hfit,
    (canonical_quot_and_xR_bounds h (Nat.le_of_lt hfit) le_rfl (Nat.one_le_of_lt P.two_le_depth)).1,
    sliceCut_eq_len_of_all_lt fun _ => Nat.zero_lt_one, ?_,
    evalWith_initIdealTrunc_toFull_apply hcr ∅ seeds₀⟩
  rw [partialSubtreeDensity_base, PMF.pure_apply, ite_eq_left rfl]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
