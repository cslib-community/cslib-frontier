/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.EpochTraj
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.KickProbeConc

/-!
# Concrete Unit Tests for `KickTree.KickProbeConc`

Plain `public import` tests covering:
1. Small-universe (`U = 2 < kickThreshold 0`, `keyBits 2` below the concentration cutoff)
   routed single-key (`0 : Fin 2`) check of `toOuterMeasure_snapshotProbeSum_gt_le` with an
   explicitly non-empty routed cubby witnessed via `valid_encodeKey`.
2. Nontrivial large-universe (`FeistelQuotient.keyBits U` meeting the concentration cutoff)
   single-key (`0 : Fin U`) routed `singleKeyOps` check using `cubbyPairOfSeeds01`,
   `encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`, and `valid_encodeKey` on
   `toOuterMeasure_cubbyBinExpSum_gt_le` and `toOuterMeasure_cubbyProbeSum_gt_le`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

private def singleKeyOps (U : ℕ) [NeZero U] (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0))) :
    List (BallsToSlots.Op (Fin U)) :=
  if cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 0 = (fc.1.val, fc.2.val) then
    [.insert 0]
  else []

private theorem validOpSeq_singleKeyOps {U : ℕ} [NeZero U] s0 s1 fc :
    BallsToSlots.ValidOpSeq (cubbySize (kickThreshold 0)) (singleKeyOps U s0 s1 fc) := by
  dsimp only [singleKeyOps]
  split_ifs
  · exact ⟨Or.inl (Nat.two_pow_pos (cubbyExp (kickThreshold 0))), trivial⟩
  · trivial

private theorem singleKeyOps_selected {U : ℕ} [NeZero U]
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0)) :
    ∃ fc, singleKeyOps U s0 s1 fc = [.insert 0] := by
  let θ : KickSeedPrefix 0 U (kickThreshold 0) 32 := fun i => if i.val = 0 then s0 else s1
  have hv := valid_encodeKey (c := 0) (U := U) (n_max := kickThreshold 0) le_rfl θ 0
  let fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0)) :=
    (⟨(encodeKey 0 U (kickThreshold 0) θ 0).fac, hv.1⟩,
     ⟨(encodeKey 0 U (kickThreshold 0) θ 0).cLocal, hv.2.1⟩)
  refine ⟨fc, ?_⟩
  have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
    (n_max := kickThreshold 0) le_rfl (bkt_hs5 (c := 0) le_rfl) θ 0
  have h0 : θ 0 = s0 := rfl
  have h1 : θ 1 = s1 := rfl
  rw [h0, h1] at heq
  dsimp only [singleKeyOps]
  exact ite_eq_left_iff.mpr fun hne => False.elim (hne heq.symm)

private theorem singleKeyOps_snap_sum_le {U : ℕ} [NeZero U]
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0)) :
    #(Finset.univ.biUnion fun fc =>
        (BallsToSlots.activeSet (singleKeyOps U s0 s1 fc)).biUnion fun x =>
          insert x (BallsToSlots.KickTree.epochPreSet ∅ (singleKeyOps U s0 s1 fc) x)) ≤
      8 * kickThreshold 0 := by
  let p := cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 (0 : Fin U)
  have hsub :
      (Finset.univ.biUnion fun fc =>
        (BallsToSlots.activeSet (singleKeyOps U s0 s1 fc)).biUnion fun x =>
          insert x (BallsToSlots.KickTree.epochPreSet ∅ (singleKeyOps U s0 s1 fc) x)) ⊆
      ({0} : Finset (Fin U)) := by
    refine Finset.biUnion_subset.mpr fun fc _ => Finset.biUnion_subset.mpr fun x hx => ?_
    have hx_b := BallsToSlots.activeSet_subset_opsBalls _ hx
    have hsub_ep : BallsToSlots.KickTree.epochPreSet ∅ (singleKeyOps U s0 s1 fc) x ⊆
        BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc) := by
      have hsp := (BallsToSlots.KickTree.slotBinExpSum_run_append_le
        (cubbyKickParams 2 (kickThreshold 0)) (fun _ => ⟨0, Nat.two_pow_pos _⟩)
        (A₀ := ∅) (epochOps := singleKeyOps U s0 s1 fc) (by simp)
        (validOpSeq_singleKeyOps s0 s1 fc)).1 x hx
      simpa only [Finset.empty_union] using hsp.2.2
    have hballs : BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc) ⊆ ({0} : Finset (Fin U)) := by
      dsimp only [singleKeyOps]
      split_ifs <;> simp [opsBalls]
    exact Finset.insert_subset_iff.mpr ⟨hballs hx_b, hsub_ep.trans hballs⟩
  have h64 : 64 ≤ kickThreshold 0 := by
    have hbm := le_bMinKick 0
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick 0)).trans le_rfl)
  exact (Finset.card_le_card hsub).trans ((Finset.card_singleton (0 : Fin U)).le.trans (by omega))

private theorem singleKeyOps_cubby {U : ℕ} [NeZero U] :
    ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc),
      ∀ θ : KickSeedPrefix 0 U (kickThreshold 0) 32, θ 0 = s0 → θ 1 = s1 →
        (encodeKey 0 U (kickThreshold 0) θ u).fac = fc.1.val ∧
          (encodeKey 0 U (kickThreshold 0) θ u).cLocal = fc.2.val := by
  intro s0 s1 fc u hu θ h0 h1
  dsimp only [singleKeyOps] at hu
  split_ifs at hu with hpair
  · have hu0 : u = 0 := by simpa [opsBalls] using hu
    subst hu0
    have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
      (n_max := kickThreshold 0) le_rfl (bkt_hs5 (c := 0) le_rfl) θ 0
    rw [h0, h1, hpair] at heq
    exact Prod.mk.inj heq
  · simp [opsBalls] at hu

/-- Small-universe (`U = 2 < kickThreshold 0`) routed single-key (`0 : Fin 2`) check of
`toOuterMeasure_snapshotProbeSum_gt_le` with an explicitly non-empty selected cubby. -/
theorem test_toOuterMeasure_snapshotProbeSum_gt_le_small :
    let c := 0
    let U := 2
    let k := 2
    let n_max := kickThreshold c
    U < n_max ∧
      FeistelQuotient.keyBits U <
        SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ∧
      ∃ opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
          Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
          List (BallsToSlots.Op (Fin U)),
        (∀ s0 s1, ∃ fc, opsOf s0 s1 fc = [.insert 0]) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                ∑ x ∈ (BallsToSlots.activeSet (opsOf (θ 0) (θ 1) fc)).attach,
                  (cubbyKickParams k n_max).snapshotProbeBound h ∅ x.val} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c U k n_max
  have hn64 : 64 ≤ n_max := by
    have hbm := le_bMinKick c
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick c)).trans le_rfl)
  have hlt_cut : FeistelQuotient.keyBits U <
      SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 := by
    have hlog := log_ge_big_of_kickThreshold (c := c) (n_max := n_max) le_rfl
    have h1 : 2 ^ 64 < Nat.log 2 n_max :=
      lt_of_lt_of_le (by norm_num : 2 ^ 64 < 64000000000000000000) hlog
    have h2 : 2 ^ 64 < Nat.clog 2 (max n_max 4) :=
      h1.trans_le ((Nat.log_mono_right ((le_max_left n_max 4).trans
        (Nat.le_pow_clog Nat.one_lt_two _))).trans_eq (Nat.log_pow Nat.one_lt_two _))
    have hll : 65 ≤ Dynamic.logLogFactor n_max :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr h2
    have hkey : FeistelQuotient.keyBits U = 1 := by decide
    omega
  refine ⟨by omega, hlt_cut, singleKeyOps U, singleKeyOps_selected, ?_⟩
  exact toOuterMeasure_snapshotProbeSum_gt_le (c := c) (U := U) (k := k) le_rfl
    (fun s0 s1 fc => BallsToSlots.activeSet (singleKeyOps U s0 s1 fc))
    (fun _ _ _ _ => ∅)
    (fun s0 s1 fc => BallsToSlots.card_activeSet_le (validOpSeq_singleKeyOps s0 s1 fc))
    (fun _ _ _ x => ⟨Finset.notMem_empty x.val, by simp [cubbySize]⟩)
    (fun s0 s1 fc x u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu0
      · exact singleKeyOps_cubby s0 s1 fc x.val
          (BallsToSlots.activeSet_subset_opsBalls _ x.property)
      · exact False.elim (Finset.notMem_empty _ hu0))
    fun s0 s1 => by
      have hsub :
          (Finset.univ.biUnion fun fc =>
            (BallsToSlots.activeSet (singleKeyOps U s0 s1 fc)).attach.biUnion fun x =>
              insert x.val (∅ : Finset (Fin U))) ⊆
          ({0} : Finset (Fin U)) := by
        refine Finset.biUnion_subset.mpr fun fc _ => Finset.biUnion_subset.mpr fun x _ => ?_
        have hx_b := BallsToSlots.activeSet_subset_opsBalls _ x.property
        have hballs : BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc) ⊆ ({0} : Finset (Fin U)) := by
          dsimp only [singleKeyOps]
          split_ifs <;> simp [opsBalls]
        simpa using hballs hx_b
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_singleton (0 : Fin U)).le.trans (by omega))

/-- Nontrivial single-key (`0 : Fin U`) routed `singleKeyOps` check of
`toOuterMeasure_cubbyBinExpSum_gt_le` and `toOuterMeasure_cubbyProbeSum_gt_le` at
`c = 0`, `k = 2`, `n_max = kickThreshold 0`, and `U = 2 ^ (bWhp n_max + cubbyExp n_max +
3 * logLogFactor n_max + 1)` explicitly satisfying the concentration `keyBits U` cutoff. -/
theorem test_toOuterMeasure_cubbySums_gt_le_routed :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    let U := 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1)
    letI : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
    SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
        FeistelQuotient.keyBits U ∧
      ∃ opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
          Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
          List (BallsToSlots.Op (Fin U)),
        (∀ s0 s1, ∃ fc, opsOf s0 s1 fc = [.insert 0]) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                let ops := opsOf (θ 0) (θ 1) fc
                BallsToSlots.KickTree.slotBinExpSum (cubbyKickParams k n_max)
                  ((cubbyKickParams k n_max).run h ops)} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                let ops := opsOf (θ 0) (θ 1) fc
                BallsToSlots.totalProbeComplexity ((cubbyKickParams k n_max).probeSeq h)
                  ((cubbyKickParams k n_max).run h ops).assignment} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max U
  have : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
  have hcut : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U := by
    rw [FeistelQuotient.keyBits, show U = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1) from rfl, Nat.clog_pow _ _ Nat.one_lt_two]
  exact ⟨hcut, singleKeyOps U, singleKeyOps_selected,
    toOuterMeasure_cubbyBinExpSum_gt_le (c := c) (U := U) (k := k) le_rfl (singleKeyOps U)
      validOpSeq_singleKeyOps singleKeyOps_cubby singleKeyOps_snap_sum_le,
    toOuterMeasure_cubbyProbeSum_gt_le (c := c) (U := U) (k := k) le_rfl (singleKeyOps U)
      validOpSeq_singleKeyOps singleKeyOps_cubby singleKeyOps_snap_sum_le⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc

end
