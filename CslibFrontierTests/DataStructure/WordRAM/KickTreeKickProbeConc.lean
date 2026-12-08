/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.EpochTraj
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.KickProbeConc
import CslibFrontierTests.DataStructure.WordRAM.KickTreeConcTestSupport

/-!
# Concrete Unit Tests for `KickTree.KickProbeConc`

Plain `import` test exercising both `toOuterMeasure_cubbyBinExpSum_gt_le` and
`toOuterMeasure_cubbyProbeSum_gt_le` in the large-universe cutoff regime
(`FeistelQuotient.keyBits U` meeting `bWhp n_max + cubbyExp n_max + 3 * logLogFactor n_max + 1`)
on the multi-cubby, multi-operation history `multiHistoryOps`, using the shared `zeroKickSeed`
routing witness from `CslibFrontierTests.DataStructure.WordRAM.KickTreeConcTestSupport`,
`BallsToSlots.KickTree.validOpSeq_map_insert`, and `BallsToSlots.KickTree.epochPreSet_spec`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeConcTestSupport
open Finset
open scoped BigOperators ENNReal

private def multiHistoryOps (U : ℕ) [NeZero U] (u₀ u₁ u₂ : Fin U)
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0))) :
    List (BallsToSlots.Op (Fin U)) :=
  (([u₀, u₁, u₂] : List (Fin U)).filter fun u =>
    decide (cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u = (fc.1.val, fc.2.val))).map
    BallsToSlots.Op.insert

private theorem multiHistoryOps_len_le {U : ℕ} [NeZero U] (u₀ u₁ u₂ : Fin U)
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0))) :
    (([u₀, u₁, u₂] : List (Fin U)).filter fun u =>
      decide (cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u =
        (fc.1.val, fc.2.val))).length ≤ cubbySize (kickThreshold 0) := by
  have hcs64 : 64 ≤ cubbySize (kickThreshold 0) := by
    unfold cubbySize cubbyExp
    have h1 := Dynamic.one_le_logLogFactor (kickThreshold 0)
    exact (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hlen : (([u₀, u₁, u₂] : List (Fin U)).filter fun u =>
      decide (cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u =
        (fc.1.val, fc.2.val))).length ≤ 3 :=
    (List.length_filter_le _ _).trans (show ([u₀, u₁, u₂] : List (Fin U)).length ≤ 3 from le_rfl)
  exact hlen.trans ((by decide : 3 ≤ 64).trans hcs64)

private theorem multiHistoryOps_valid {U : ℕ} [NeZero U] (u₀ u₁ u₂ : Fin U)
    (hnd : ([u₀, u₁, u₂] : List (Fin U)).Nodup) s0 s1 fc :
    BallsToSlots.ValidOpSeq (cubbySize (kickThreshold 0))
      (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc) :=
  (BallsToSlots.KickTree.validOpSeq_map_insert (hnd.filter _)
    (multiHistoryOps_len_le u₀ u₁ u₂ s0 s1 fc)).1

private theorem multiHistoryOps_opsBalls {U : ℕ} [NeZero U] (u₀ u₁ u₂ : Fin U)
    (hnd : ([u₀, u₁, u₂] : List (Fin U)).Nodup) s0 s1 fc :
    BallsToSlots.opsBalls (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc) =
      (([u₀, u₁, u₂] : List (Fin U)).filter fun u =>
        decide (cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u =
          (fc.1.val, fc.2.val))).toFinset :=
  (BallsToSlots.KickTree.validOpSeq_map_insert (hnd.filter _)
    (multiHistoryOps_len_le u₀ u₁ u₂ s0 s1 fc)).2.2

private theorem multiHistoryOps_cubby {U : ℕ} [NeZero U] (u₀ u₁ u₂ : Fin U)
    (hnd : ([u₀, u₁, u₂] : List (Fin U)).Nodup) :
    ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc),
      ∀ θ : KickSeedPrefix 0 U (kickThreshold 0) 32, θ 0 = s0 → θ 1 = s1 →
        (encodeKey 0 U (kickThreshold 0) θ u).fac = fc.1.val ∧
          (encodeKey 0 U (kickThreshold 0) θ u).cLocal = fc.2.val := by
  intro s0 s1 fc u hu θ h0 h1
  rw [multiHistoryOps_opsBalls u₀ u₁ u₂ hnd, List.mem_toFinset, List.mem_filter] at hu
  have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
    (n_max := kickThreshold 0) le_rfl (bkt_hs5 (c := 0) le_rfl) θ u
  rw [h0, h1, of_decide_eq_true hu.2] at heq
  exact Prod.mk.inj heq

private theorem multiHistoryOps_snap_sum_le {U : ℕ} [NeZero U] (u₀ u₁ u₂ : Fin U)
    (hnd : ([u₀, u₁, u₂] : List (Fin U)).Nodup)
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0)) :
    #(Finset.univ.biUnion fun fc =>
        (BallsToSlots.activeSet (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc)).biUnion fun x =>
          insert x (BallsToSlots.KickTree.epochPreSet ∅
            (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc) x)) ≤
      8 * kickThreshold 0 := by
  have hsub :
      (Finset.univ.biUnion fun fc =>
        (BallsToSlots.activeSet (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc)).biUnion fun x =>
          insert x (BallsToSlots.KickTree.epochPreSet ∅
            (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc) x)) ⊆ ({u₀, u₁, u₂} : Finset (Fin U)) := by
    refine Finset.biUnion_subset.mpr fun fc _ => Finset.biUnion_subset.mpr fun x hx => ?_
    have hx_b := BallsToSlots.activeSet_subset_opsBalls _ hx
    have hsub_ep := (BallsToSlots.KickTree.epochPreSet_spec (M := cubbySize (kickThreshold 0))
      (A₀ := ∅) (by simp) (multiHistoryOps_valid u₀ u₁ u₂ hnd s0 s1 fc) hx).2.2
    rw [Finset.empty_union] at hsub_ep
    have hballs : BallsToSlots.opsBalls (multiHistoryOps U u₀ u₁ u₂ s0 s1 fc) ⊆
        ({u₀, u₁, u₂} : Finset (Fin U)) := by
      intro w hw
      rw [multiHistoryOps_opsBalls u₀ u₁ u₂ hnd, List.mem_toFinset, List.mem_filter] at hw
      simpa [List.mem_cons] using hw.1
    exact Finset.insert_subset_iff.mpr ⟨hballs hx_b, hsub_ep.trans hballs⟩
  have h3 : ({u₀, u₁, u₂} : Finset (Fin U)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have hn64 : 64 ≤ kickThreshold 0 := by
    have hbm := le_bMinKick 0
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick 0)).trans le_rfl)
  exact (Finset.card_le_card hsub).trans (h3.trans (by omega))

/-- Large-universe multi-cubby history check of `toOuterMeasure_cubbyBinExpSum_gt_le` and
`toOuterMeasure_cubbyProbeSum_gt_le`: at `U = 2 ^ (bWhp n_max + cubbyExp n_max +
3 * logLogFactor n_max + 1)` (meeting the `FeistelQuotient.keyBits U` cutoff), for three distinct
keys `([u₀, u₁, u₂] : List (Fin U)).Nodup`, `multiHistoryOps` populates two distinct cubbies
`fc0 ≠ fc2` with `[.insert u₀, .insert u₁]` in `fc0` and `[.insert u₂]` in `fc2` at
`zeroKickSeed`. -/
private theorem test_toOuterMeasure_cubbySums_gt_le_multiCubby :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    let U := 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1)
    letI : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
    SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
        FeistelQuotient.keyBits U ∧
      ∃ (u₀ u₁ u₂ : Fin U),
        ([u₀, u₁, u₂] : List (Fin U)).Nodup ∧
        (∃ fc0 fc2, fc0 ≠ fc2 ∧
          multiHistoryOps U u₀ u₁ u₂ zeroKickSeed zeroKickSeed fc0 =
            [BallsToSlots.Op.insert u₀, BallsToSlots.Op.insert u₁] ∧
          multiHistoryOps U u₀ u₁ u₂ zeroKickSeed zeroKickSeed fc2 =
            [BallsToSlots.Op.insert u₂]) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                let ops := multiHistoryOps U u₀ u₁ u₂ (θ 0) (θ 1) fc
                BallsToSlots.KickTree.slotBinExpSum (cubbyKickParams k n_max)
                  ((cubbyKickParams k n_max).run h ops)} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                let ops := multiHistoryOps U u₀ u₁ u₂ (θ 0) (θ 1) fc
                BallsToSlots.totalProbeComplexity ((cubbyKickParams k n_max).probeSeq h)
                  ((cubbyKickParams k n_max).run h ops).assignment} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max U
  have : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
  have hcut : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U := by
    rw [FeistelQuotient.keyBits, show U = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1) from rfl, Nat.clog_pow _ _ Nat.one_lt_two]
  have hlog := log_ge_of_kickThreshold (c := 0) (n_max := n_max) le_rfl
  have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := n_max) le_rfl
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hb_ge1 : 1 ≤ SuccinctWhp.bWhp n_max := by
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
    omega
  let u₀ : Fin U := 0
  let u₁ : Fin U := ⟨2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max), by
    refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
    have := Dynamic.one_le_logLogFactor n_max
    omega⟩
  let u₂ : Fin U := ⟨1, Nat.one_lt_pow (by omega) Nat.one_lt_two⟩
  have hu0_val : u₀.val = 0 := Fin.val_zero _
  have hu1_val : u₁.val = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max) := rfl
  have hu2_val : u₂.val = 1 := rfl
  have hu1_ge2 : 2 ≤ u₁.val := by
    rw [hu1_val]
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hnd : ([u₀, u₁, u₂] : List (Fin U)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact (by omega : u₀.val ≠ u₁.val) (congrArg Fin.val h)
      · exact (by omega : u₀.val ≠ u₂.val) (congrArg Fin.val h)
    · simp only [List.mem_singleton]
      intro h
      exact (by omega : u₁.val ≠ u₂.val) (congrArg Fin.val h)
  have hs5 := bkt_hs5 (c := 0) le_rfl
  have hcf_pos : 0 < cubbiesPerFac n_max :=
    Nat.zero_lt_of_lt (cubbiesPerFac_bounds (c := 0) (n_max := n_max) le_rfl)
  have hnum_ge2 : 2 ≤ SuccinctWhp.numBucketsWhp n_max := by
    unfold SuccinctWhp.numBucketsWhp
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hb_ge1)
  let fc0 : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) :=
    (⟨0, by omega⟩, ⟨0, hcf_pos⟩)
  let fc2 : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) :=
    (⟨1, by omega⟩, ⟨0, hcf_pos⟩)
  have hfc_ne : fc0 ≠ fc2 := fun h => by
    have hv := congrArg (fun p => p.1.val) h
    simp [fc0, fc2] at hv
  obtain ⟨hp0, hp1, hp2⟩ := cubbyPair_zeroKickSeed_three_keys U hs5 hb_ge1 u₀ u₁ u₂ rfl rfl rfl
  refine ⟨hcut, u₀, u₁, u₂, hnd, ⟨fc0, fc2, hfc_ne, ?_, ?_⟩,
    toOuterMeasure_cubbyBinExpSum_gt_le (c := c) (U := U) (k := k) le_rfl
      (multiHistoryOps U u₀ u₁ u₂) (multiHistoryOps_valid u₀ u₁ u₂ hnd)
      (multiHistoryOps_cubby u₀ u₁ u₂ hnd) (multiHistoryOps_snap_sum_le u₀ u₁ u₂ hnd),
    toOuterMeasure_cubbyProbeSum_gt_le (c := c) (U := U) (k := k) le_rfl
      (multiHistoryOps U u₀ u₁ u₂) (multiHistoryOps_valid u₀ u₁ u₂ hnd)
      (multiHistoryOps_cubby u₀ u₁ u₂ hnd) (multiHistoryOps_snap_sum_le u₀ u₁ u₂ hnd)⟩
  · dsimp only [multiHistoryOps]
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil, hp0, hp1, hp2]
    simp [fc0]
  · dsimp only [multiHistoryOps]
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil, hp0, hp1, hp2]
    simp [fc2]

end CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc
