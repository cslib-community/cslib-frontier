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
1. Small-universe (`U = 2 < kickThreshold 0`) empty-family check of
   `toOuterMeasure_snapshotProbeSum_gt_le`.
2. Nontrivial large-universe (`FeistelQuotient.keyBits U` meeting the concentration cutoff)
   single-key (`0 : Fin U`) routed `singleKeyOps` check using `cubbyPairOfSeeds01` and
   `encodeKey_cubbyPair_eq_cubbyPairOfSeeds01` on `toOuterMeasure_cubbyBinExpSum_gt_le` and
   `toOuterMeasure_cubbyProbeSum_gt_le`.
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

/-- Small-universe (`U = 2 < kickThreshold 0`) empty-family check of
`toOuterMeasure_snapshotProbeSum_gt_le`. -/
theorem test_toOuterMeasure_snapshotProbeSum_gt_le_empty :
    let c := 0
    let U := 2
    let k := 2
    let n_max := kickThreshold c
    U < n_max ∧
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ : KickSeedPrefix c U n_max 32 |
          1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
            ∑ _fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
              let h := cubbyKickHash c U k n_max θ
              ∑ x ∈ (∅ : Finset (Fin U)).attach,
                (cubbyKickParams k n_max).snapshotProbeBound h ∅ x.val} ≤
        1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c U k n_max
  refine ⟨(by decide : 2 < 64).trans_le (by
    have hbm := le_bMinKick c
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick c)).trans le_rfl)), ?_⟩
  exact toOuterMeasure_snapshotProbeSum_gt_le (c := c) (U := U) (k := k) le_rfl
    (fun _ _ _ => ∅) (fun _ _ _ _ => ∅)
    (fun _ _ _ => by simp)
    (fun _ _ _ x => (notMem_empty _ x.property).elim)
    (fun _ _ _ x _ _ => (notMem_empty _ x.property).elim)
    (fun _ _ => by simp)
    (fun _ _ => Finset.card_biUnion_le.trans (by simp))

/-- Single-key operation list placing key `0 : Fin U` in the cubby selected by `(s0, s1)`. -/
@[expose] def singleKeyOps (U : ℕ) [NeZero U] (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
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

private theorem singleKeyOps_sum_le {U : ℕ} [NeZero U]
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0)) :
    (∑ fc, #(BallsToSlots.activeSet (singleKeyOps U s0 s1 fc))) ≤ kickThreshold 0 ∧
      (∑ fc, #(BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc))) ≤ 4 * kickThreshold 0 := by
  let p := cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 (0 : Fin U)
  have ha : ∀ fc, #(BallsToSlots.activeSet (singleKeyOps U s0 s1 fc)) ≤
      if p = (fc.1.val, fc.2.val) then 1 else 0 := fun fc => by
    dsimp only [singleKeyOps, p]
    split_ifs <;> simp [activeSet, activeSetFrom, stepSet]
  have hb : ∀ fc, #(BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc)) ≤
      if p = (fc.1.val, fc.2.val) then 1 else 0 := fun fc => by
    dsimp only [singleKeyOps, p]
    split_ifs <;> simp [opsBalls]
  have hite : (∑ fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
        Fin (cubbiesPerFac (kickThreshold 0)),
      if p = (fc.1.val, fc.2.val) then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 := ha.symm.trans hb
    exact Prod.ext (Fin.ext (Prod.mk.inj h1).1) (Fin.ext (Prod.mk.inj h1).2)
  have h64 : 64 ≤ kickThreshold 0 := by
    have hbm := le_bMinKick 0
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick 0)).trans le_rfl)
  exact ⟨((Finset.sum_le_sum fun fc _ => ha fc).trans hite).trans (by omega),
    ((Finset.sum_le_sum fun fc _ => hb fc).trans hite).trans (by omega)⟩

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
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ : KickSeedPrefix c U n_max 32 |
          1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
            ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
              let h := cubbyKickHash c U k n_max θ
              let ops := singleKeyOps U (θ 0) (θ 1) fc
              BallsToSlots.KickTree.slotBinExpSum (cubbyKickParams k n_max)
                ((cubbyKickParams k n_max).run h ops)} ≤
        1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) ∧
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ : KickSeedPrefix c U n_max 32 |
          1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
            ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
              let h := cubbyKickHash c U k n_max θ
              let ops := singleKeyOps U (θ 0) (θ 1) fc
              BallsToSlots.totalProbeComplexity ((cubbyKickParams k n_max).probeSeq h)
                ((cubbyKickParams k n_max).run h ops).assignment} ≤
        1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max U
  have : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
  have hcut : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U := by
    rw [FeistelQuotient.keyBits, show U = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1) from rfl, Nat.clog_pow _ _ Nat.one_lt_two]
  have hcubby : ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc),
      ∀ θ : KickSeedPrefix c U n_max 32, θ 0 = s0 → θ 1 = s1 →
        (encodeKey c U n_max θ u).fac = fc.1.val ∧
          (encodeKey c U n_max θ u).cLocal = fc.2.val := by
    intro s0 s1 fc u hu θ h0 h1
    dsimp only [singleKeyOps] at hu
    split_ifs at hu with hpair
    · have hu0 : u = 0 := by simpa [opsBalls] using hu
      subst hu0
      have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := c) (U := U)
        (n_max := n_max) le_rfl (bkt_hs5 (c := c) le_rfl) θ 0
      rw [h0, h1, hpair] at heq
      exact Prod.mk.inj heq
    · simp [opsBalls] at hu
  exact ⟨hcut,
    toOuterMeasure_cubbyBinExpSum_gt_le (c := c) (U := U) (k := k) le_rfl (singleKeyOps U)
      validOpSeq_singleKeyOps hcubby
      (fun s0 s1 => (singleKeyOps_sum_le s0 s1).1) (fun s0 s1 => (singleKeyOps_sum_le s0 s1).2),
    toOuterMeasure_cubbyProbeSum_gt_le (c := c) (U := U) (k := k) le_rfl (singleKeyOps U)
      validOpSeq_singleKeyOps hcubby
      (fun s0 s1 => (singleKeyOps_sum_le s0 s1).1) (fun s0 s1 => (singleKeyOps_sum_le s0 s1).2)⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc

end
