/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.EpochTraj
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Shared Zero-Seed Cubby-Routing Test Fixture for `KickTree` Concentration Tests

Provides the explicit zero double-tabulation seed `zeroKickSeed`, its exact zero-evaluation
lemmas (`evalSalted_zeroKickSeed`, `facOfSeed0_zeroKickSeed`, `cLoc01Seed_zeroKickSeed`), and
the concrete three-key routing witness `cubbyPair_zeroKickSeed_three_keys` shared by
`CslibFrontierTests.DataStructure.WordRAM.KickTreeSnapshotProbeConc` and
`CslibFrontierTests.DataStructure.WordRAM.KickTreeKickProbeConc`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeConcTestSupport

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree

/-- Explicit all-zero `SingleKickSeed 0 U (kickThreshold 0)` witness for deterministic cubby
routing checks. -/
@[expose] def zeroKickSeed {U : ℕ} : SingleKickSeed 0 U (kickThreshold 0) :=
  (⟨0, Nat.two_pow_pos _⟩, fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩)

/-- Every `evalSalted` query under `zeroKickSeed` evaluates to `0`. -/
theorem evalSalted_zeroKickSeed {U : ℕ}
    (p : Fin (2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) × Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation.evalSalted
      (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 (kickThreshold 0)) (cTabKick 0) (dTabKick 0)
      (SuccinctWhp.bCharWhp (kickThreshold 0)) (SuccinctWhp.bCharWhp (kickThreshold 0))
      (2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) zeroKickSeed p).val = 0 := by
  let M := SuccinctWhp.bCharWhp (kickThreshold 0)
  have h0 : Cslib.BitString.equivFin M (0 : Cslib.BitString M) = ⟨0, Nat.two_pow_pos M⟩ :=
    Fin.ext (Cslib.BitString.val_equivFin_false M)
  have hsymm : (Cslib.BitString.equivFin M).symm ⟨0, Nat.two_pow_pos M⟩ = 0 := by
    rw [← h0, Equiv.symm_apply_apply]
  change (Cslib.BitString.equivFin M (∑ _ : Fin (dTabKick 0),
    (Cslib.BitString.equivFin M).symm ⟨0, Nat.two_pow_pos M⟩)).val = 0
  rw [Finset.sum_congr rfl (fun _ _ => hsymm), Finset.sum_const_zero]
  exact Cslib.BitString.val_equivFin_false M

/-- Under `zeroKickSeed`, `facOfSeed0` reduces to the low `SuccinctWhp.bWhp (kickThreshold 0)` bits
of the key. -/
theorem facOfSeed0_zeroKickSeed {U : ℕ} [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) (u : Fin U) :
    facOfSeed0 hs5 (zeroKickSeed (U := U)) u =
      u.val &&& (2 ^ SuccinctWhp.bWhp (kickThreshold 0) - 1) := by
  have hb : 0 < SuccinctWhp.bCharWhp (kickThreshold 0) := by
    by_contra hle
    have hb0 : SuccinctWhp.bCharWhp (kickThreshold 0) = 0 := by omega
    rw [hb0, pow_zero] at hs5
    omega
  have hev : (Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.evalMultiLimb
      (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 (kickThreshold 0)) (cTabKick 0) (dTabKick 0)
      (SuccinctWhp.bCharWhp (kickThreshold 0)) 0 5 (SuccinctWhp.bWhp (kickThreshold 0))
      (by simpa only [Nat.zero_add] using hs5) zeroKickSeed
      ⟨u.val >>> SuccinctWhp.bWhp (kickThreshold 0) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val = 0 := by
    refine Nat.eq_of_testBit_eq fun idx => ?_
    rw [Nat.zero_testBit]
    by_cases hidx : idx < SuccinctWhp.bWhp (kickThreshold 0)
    · rw [Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hidx]
      split_ifs
      · rw [evalSalted_zeroKickSeed]
        exact Nat.zero_testBit _
      · rfl
    · exact Nat.testBit_eq_false_of_lt
        ((Fin.isLt _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hidx)))
  unfold facOfSeed0
  rw [hev, Nat.xor_zero]

/-- Under `(zeroKickSeed, zeroKickSeed)`, `cLoc01Seed` reduces to the unmasked `uCub` slice modulo
`cubbiesPerFac (kickThreshold 0)`. -/
theorem cLoc01Seed_zeroKickSeed {U : ℕ} [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) (u : Fin U) :
    cLoc01Seed hs5 (zeroKickSeed (U := U)) zeroKickSeed u =
      ((u.val >>> SuccinctWhp.bWhp (kickThreshold 0)) &&& (cubbySize (kickThreshold 0) - 1)) %
        cubbiesPerFac (kickThreshold 0) := by
  unfold cLoc01Seed
  dsimp only
  rw [evalSalted_zeroKickSeed, Nat.zero_mod, Nat.add_zero]

/-- Under `(zeroKickSeed, zeroKickSeed)`, `u₀ = 0` and
`u₁ = 2 ^ (bWhp (kickThreshold 0) + cubbyExp (kickThreshold 0))` route to cubby `(0, 0)` while
`u₂ = 1` routes to cubby `(1, 0)`. -/
theorem cubbyPair_zeroKickSeed_three_keys (U : ℕ) [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0))
    (hb_ge1 : 1 ≤ SuccinctWhp.bWhp (kickThreshold 0))
    (u₀ u₁ u₂ : Fin U) (hu0 : u₀ = 0)
    (hu1 : u₁.val = 2 ^ (SuccinctWhp.bWhp (kickThreshold 0) + cubbyExp (kickThreshold 0)))
    (hu2 : u₂.val = 1) :
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₀ = (0, 0) ∧
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₁ = (0, 0) ∧
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₂ = (1, 0) := by
  let n_max := kickThreshold 0
  have hp0 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₀ = (0, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu0]
    simp
  have hp1 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₁ = (0, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu1]
    have hfac1 : 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max) &&&
        (2 ^ SuccinctWhp.bWhp n_max - 1) = 0 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_add, Nat.mul_mod_right]
    have hcl1 : ((2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max) >>> SuccinctWhp.bWhp n_max) &&&
        (cubbySize n_max - 1)) % cubbiesPerFac n_max = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      change (2 ^ cubbyExp n_max &&& (2 ^ cubbyExp n_max - 1)) % cubbiesPerFac n_max = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self, Nat.zero_mod]
    rw [hfac1, hcl1]
  have hp2 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₂ = (1, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu2]
    have h1lt : 1 < 2 ^ SuccinctWhp.bWhp n_max :=
      (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hb_ge1)
    have hfac2 : 1 &&& (2 ^ SuccinctWhp.bWhp n_max - 1) = 1 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1lt]
    have hcl2 : ((1 >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) %
        cubbiesPerFac n_max = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1lt]
      simp
    rw [hfac2, hcl2]
  exact ⟨hp0, hp1, hp2⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeConcTestSupport
