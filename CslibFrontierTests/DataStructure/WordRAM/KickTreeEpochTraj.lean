/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.EpochTraj

/-!
# Concrete Unit Tests for `BallsToSlots.KickTree`, `QuotientCode`, `SeedConc`, and `EpochTraj`

Plain `public import` tests covering:
1. Concrete `slotBinExpSum` and `totalProbeComplexity_le_slotBinExpSum` evaluation.
2. `preferredSlot_cubbyKickHash`, `capHash_cubbyKickHash`, and `max_iterLog_cubbySize_le_seven_mul`
   in the `U = 2 < kickThreshold 0` small-universe regime.
3. `toOuterMeasure_cubbyLoad_gt_six_le` at `c = 0`, `n_max = kickThreshold 0`, `U = 2 < n_max`,
   and `encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`.
4. Concrete `runShardedTraj` and `runShardedTraj_props` check exercising `query`, primary `insert`,
   present-key overwrite, overflow spill, primary `delete` with LIFO refill, overflow `delete`,
   absent `delete`, and cross-shard isolation.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeEpochTraj

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.BallsToSlots.KickTree
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open Finset
open scoped ENNReal

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- All-zero 32-seed bundle at `c = 0`, `U = 2 < testN`, `n_max = testN`. -/
@[expose] def zeroThetaSmall : KickSeedPrefix 0 2 testN 32 := fun _ =>
  (⟨0, Nat.two_pow_pos _⟩,
    (fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩))

/-- Concrete `slotBinExpSum` evaluation and `totalProbeComplexity_le_slotBinExpSum` check. -/
theorem test_slotBinExpSum_and_probe :
    let P := standardParams 1 1
    let f : Fin 2 → Fin (2 ^ P.hashBits) := fun _ => ⟨0, Nat.two_pow_pos _⟩
    let st := P.run f [.insert 0, .insert 1]
    slotBinExpSum P st = 4 ∧
      totalProbeComplexity (P.probeSeq f) st.assignment ≤ slotBinExpSum P st := by
  intro P f st
  have hval : P.ValidState f st := Params.ValidState.run P f [.insert 0, .insert 1]
  refine ⟨?_, totalProbeComplexity_le_slotBinExpSum hval⟩
  decide

/-- Concrete `preferredSlot_cubbyKickHash`, `capHash_cubbyKickHash`, and
`max_iterLog_cubbySize_le_seven_mul` checks at `c = 0`, `U = 2 < testN`. -/
theorem test_cubbyKickHash_and_iterLog :
    2 < testN ∧
    (cubbyKickParams 2 testN).preferredSlot (cubbyKickHash 0 2 2 testN zeroThetaSmall 1) =
      ⟨(encodeKey 0 2 testN zeroThetaSmall 1).sPref % cubbySize testN,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ ∧
    (cubbyKickParams 2 testN).capHash (cubbyKickHash 0 2 2 testN zeroThetaSmall 1) =
      ⟨(evalAuxKey 0 2 2 testN zeroThetaSmall 1).capHash,
        Nat.and_two_pow_sub_one_lt _ (cubbyCapBits 2 testN)⟩ ∧
    max (Nat.iterLog (cubbyKickDepth 2 + 1) (cubbySize testN)) 1 ≤
      7 * max (Nat.iterLog (2 + 1) testN) 1 := by
  have hm := le_bMinKick 0
  have h2 : 2 < testN := by
    unfold testN kickThreshold
    exact (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨h2, preferredSlot_cubbyKickHash 0 2 2 testN zeroThetaSmall 1,
    capHash_cubbyKickHash 0 2 2 testN zeroThetaSmall 1,
    max_iterLog_cubbySize_le_seven_mul (c := 0) (n_max := testN) le_rfl 2⟩

/-- Concrete `toOuterMeasure_cubbyLoad_gt_six_le` bound at `U = 2 < testN`, together with the
`(Seed 0, Seed 1)` coordinate bridge `encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`. -/
theorem test_cubbyLoad_small_universe_and_bridge :
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad 0 2 testN θ Finset.univ f cl ≤ 6 * cubbySize testN} ≤
      1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    ((encodeKey 0 2 testN zeroThetaSmall 1).fac,
      (encodeKey 0 2 testN zeroThetaSmall 1).cLocal) =
      cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) (zeroThetaSmall 0) (zeroThetaSmall 1) 1 := by
  have hm := le_bMinKick 0
  have h1 : 1 ≤ testN := by
    unfold testN kickThreshold
    exact Nat.two_pow_pos _
  have hZ : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨toOuterMeasure_cubbyLoad_gt_six_le (c := 0) (U := 2) (n_max := testN)
      le_rfl Finset.univ hZ,
    encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := 2) (n_max := testN)
      le_rfl (bkt_hs5 (c := 0) le_rfl) zeroThetaSmall 1⟩

/-- Concrete 2-shard operation sequence exercising `query`, primary `insert`, overwrite,
cross-shard isolation, overflow spill, primary `delete` with LIFO refill, overflow `delete`, and
absent `delete`. -/
@[expose] def testTrajOps : List (Dynamic.Op 5) :=
  [ .query 0,
    .insert 0 10,
    .insert 1 20,
    .insert 0 11,
    .insert 4 40,
    .insert 2 30,
    .insert 3 50,
    .delete 0,
    .delete 2,
    .delete 0 ]

/-- Concrete shard map placing keys `0..3` on shard `0` (`cap = 2`) and key `4` on shard `1`. -/
@[expose] def testShardOf (u : Fin 5) : Fin 2 :=
  if u.val < 4 then 0 else 1

/-- Exact trajectory execution and `runShardedTraj_props` check on `testTrajOps`. -/
theorem test_runShardedTraj_all_cases :
    let st := runShardedTraj 2 testShardOf (fun _ => ∅) (fun _ => [])
      (Dictionary.empty 5) testTrajOps
    let M := ((Dynamic.spec 5 0 0).run (Dictionary.empty 5) testTrajOps).1
    st.primaryOps 0 = [.insert 0, .insert 1, .delete 0, .insert 3] ∧
    st.overflowQueue 0 = [] ∧
    st.primaryOps 1 = [.insert 4] ∧
    M 0 = none ∧ M 1 = some 20 ∧ M 2 = none ∧ M 3 = some 50 ∧ M 4 = some 40 ∧
    ValidOpSeqFrom 2 ∅ (st.primaryOps 0) ∧
    (activeSetFrom ∅ (st.primaryOps 0) ∪ (st.overflowQueue 0).toFinset =
      (Dictionary.dom M).filter fun y => testShardOf y = 0) := by
  have hprops := runShardedTraj_props (V := 0) (n_max := 0)
    (shardedInitSpec_empty (ι := Fin 2) (U := 5) 2 (fun _ => True) testShardOf)
    testTrajOps (i := 0) trivial
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hprops.1, hprops.2.2.2.2.1⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeEpochTraj

end
