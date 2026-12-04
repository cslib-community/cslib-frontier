/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc
import Mathlib.Tactic.Ring

/-!
# Concrete Sizing, Coordinate-Map, Overflow, and Concentration Tests for `KickTree/BucketConc`

Plain-import (`public import`, no `import all`) tests exercising
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc`, reusing `testN`, `testU`,
`zeroSeed`, `zeroTheta`, `one_lt_testU`, and `cubbiesPerFac_testN_pos` from `KickTreeSeedConc`:
1. Concrete evaluations of `bktCapKick`, `bktTableExp`, `bktTableCells` across `m ∈ {0, 1, 2, 3, 5}`
   (including the tight `m = 1` boundary equality `bktTableCells 1 = 32 * 1 ^ 3` and `m = 0`
   failure `¬ (bktTableCells 0 ≤ 32 * 0 ^ 3)`) and capacities `n_max ∈ {16, 256}`.
2. Concrete evaluations of `facOfSeed0`, `cLoc01Seed`, `inPre01Seed`, `sPrefLoad`, `bktCubeSum`, and
   `facBktOverflowCount` under all-zero seeds in both zero/passing and strictly positive/failing
   regimes:
   - Single-item buckets (`S1 = {0, 1}`): `sPrefLoad = 1`, `bktCubeSum = 0`,
     `facBktOverflowCount = 0`.
   - Colliding 2-item bucket (`S2 = {0, testN}`): `facOfSeed0 = 0`, `cLoc01Seed = 0`, distinct
     `inPre01Seed` (`0 < inPre01Seed uQ1`), `sPrefLoad = 2`, `bktCubeSum = 32 > 0`, and
     `facBktOverflowCount = 0`.
   - Overflowing `(bktCapKick testN + 1)`-item bucket: `sPrefLoad = bktCapKick testN + 1`,
     `facBktOverflowCount = bktCapKick testN + 1 > 0`, and
     `bktCubeSum = bktTableCells (bktCapKick testN + 1) > 0`.
3. Concrete large-regime cross-facility `inPre01Seed` disjointness (`u0` vs `u1`) and nontrivial
   (`< 1`) tail bounds for `toOuterMeasure_bktCubeSum_gt_le` and
   `toOuterMeasure_facBktOverflow_gt_le`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeBucketConc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc
open Finset
open scoped BigOperators ENNReal

/-- Concrete overflowing universe `(bktCapKick testN + 1) * testN` for non-zero overflow checks. -/
@[expose] def testUOvf : ℕ :=
  (bktCapKick testN + 1) * testN

/-- All-zero single seed at `c = 0`, capacity `testN`, and arbitrary universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  (⟨0, Nat.two_pow_pos _⟩,
    (fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩))

/-- All-zero 32-seed prefix bundle at `c = 0`, capacity `testN`, and arbitrary universe `U`. -/
@[expose] def zeroThetaAt (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Limb-count admissibility `5 ≤ 2 ^ SuccinctWhp.bCharWhp testN` at `testN = kickThreshold 0`. -/
theorem testN_hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp testN := by
  have hbm := le_bMinKick 0
  have hb : SuccinctWhp.bCharWhp testN = bMinKick 0 / 4 := by
    unfold SuccinctWhp.bCharWhp testN kickThreshold
    rw [Nat.log_pow Nat.one_lt_two]
  exact (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))

/-- Capacity ordering `testN ≤ testU`. -/
theorem testN_le_testU : testN ≤ testU := by
  unfold testU
  omega

/-- Universe bound `q * testN < testU` for `q < 4`. -/
theorem mul_lt_testU {q : ℕ} (hq : q < 4) : q * testN < testU := by
  unfold testU
  have hpos : 0 < testN := Nat.two_pow_pos _
  nlinarith

private theorem two_le_bktCapKick_testN : 2 ≤ bktCapKick testN := by
  unfold bktCapKick
  omega

private theorem testN_bits_split :
    SuccinctWhp.bWhp testN + cubbyExp testN + cubbyExp testN = bMinKick 0 ∧
      1 ≤ SuccinctWhp.bWhp testN := by
  have hbm := le_bMinKick 0
  have hlog : Nat.log 2 testN = bMinKick 0 := by
    unfold testN kickThreshold
    exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
  have h640 := mul_logLogFactor_le_bCharWhp (c := 0) (n_max := testN) le_rfl
  unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp cubbyExp at *
  omega

private theorem evalSalted_zeroSeedAt (U : ℕ) (salt : Fin (2 ^ SuccinctWhp.bCharWhp testN))
    (x : Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN) (zeroSeedAt U)
      (salt, x)).val = 0 := by
  have h0 : (Cslib.BitString.equivFin (SuccinctWhp.bCharWhp testN)).symm
      ⟨0, Nat.two_pow_pos _⟩ = 0 :=
    (Cslib.BitString.equivFin _).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false _).symm)
  unfold BitPackedDoubleTabulation.evalSalted Cslib.Probability.simpleTabEval
  rw [Finset.sum_eq_zero]
  · exact Cslib.BitString.val_equivFin_false _
  · intro _ _
    exact h0

private theorem evalMultiLimb_zeroSeedAt (U : ℕ) (x : Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      0 5 (SuccinctWhp.bWhp testN) (by simpa only [Nat.zero_add] using testN_hs5)
      (zeroSeedAt U) x).val = 0 := by
  have hb_pos : 0 < SuccinctWhp.bCharWhp testN := by
    have hbm := le_bMinKick 0
    have hb : SuccinctWhp.bCharWhp testN = bMinKick 0 / 4 := by
      unfold SuccinctWhp.bCharWhp testN kickThreshold
      rw [Nat.log_pow Nat.one_lt_two]
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_cases hk : k < SuccinctWhp.bWhp testN
  · rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb hb_pos _ _ hk]
    split_ifs
    · rw [evalSalted_zeroSeedAt, Nat.zero_testBit]
    · rfl
  · exact Nat.testBit_lt_two_pow
      ((MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ _ _ _ _ _ _).isLt.trans_le
        (Nat.pow_le_pow_right two_pos (not_lt.mp hk)))

private theorem evalFacSeed_zeroThetaAt (U xWord : ℕ) :
    evalFacSeed 0 U testN (zeroThetaAt U) xWord = 0 := by
  unfold evalFacSeed
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true testN_hs5)]
  exact evalMultiLimb_zeroSeedAt U _

private theorem evalSingleSeed_zeroThetaAt (U : ℕ) (idx : Fin 32) (salt xWord sOut : ℕ) :
    evalSingleSeed 0 U testN idx (zeroThetaAt U) salt xWord sOut = 0 := by
  unfold evalSingleSeed
  dsimp only [zeroThetaAt]
  rw [evalSalted_zeroSeedAt, Nat.zero_and]

private theorem mul_testN_shifts (q : ℕ) :
    ((q * testN) &&& (2 ^ SuccinctWhp.bWhp testN - 1)) = 0 ∧
    (((q * testN) >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1)) = 0 ∧
    ((((q * testN) >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&& (cubbySize testN - 1)) = 0 ∧
    ((((q * testN) >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) >>> cubbyExp testN) = q := by
  set bF := SuccinctWhp.bWhp testN
  set six := cubbyExp testN
  have htestN : testN = 2 ^ bF * (2 ^ six * 2 ^ six) := by
    have hsum := testN_bits_split.1
    unfold testN kickThreshold
    rw [← hsum, Nat.pow_add, Nat.pow_add, mul_assoc]
  have h1 : (q * testN) &&& (2 ^ bF - 1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, htestN,
      show q * (2 ^ bF * (2 ^ six * 2 ^ six)) = (q * (2 ^ six * 2 ^ six)) * 2 ^ bF by ring,
      Nat.mul_mod_left]
  have hr1 : (q * testN) >>> bF = q * (2 ^ six * 2 ^ six) := by
    rw [Nat.shiftRight_eq_div_pow, htestN,
      show q * (2 ^ bF * (2 ^ six * 2 ^ six)) = (q * (2 ^ six * 2 ^ six)) * 2 ^ bF by ring,
      Nat.mul_div_cancel _ (Nat.two_pow_pos bF)]
  have h2 : ((q * testN) >>> bF) &&& (cubbySize testN - 1) = 0 := by
    rw [hr1, show cubbySize testN = 2 ^ six from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show q * (2 ^ six * 2 ^ six) = (q * 2 ^ six) * 2 ^ six by ring, Nat.mul_mod_left]
  have hr2 : ((q * testN) >>> bF) >>> six = q * 2 ^ six := by
    rw [hr1, Nat.shiftRight_eq_div_pow,
      show q * (2 ^ six * 2 ^ six) = (q * 2 ^ six) * 2 ^ six by ring,
      Nat.mul_div_cancel _ (Nat.two_pow_pos six)]
  have h3 : (((q * testN) >>> bF) >>> six) &&& (cubbySize testN - 1) = 0 := by
    rw [hr2, show cubbySize testN = 2 ^ six from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_mod_left]
  have hr3 : (((q * testN) >>> bF) >>> six) >>> six = q := by
    rw [hr2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos six)]
  exact ⟨h1, h2, h3, hr3⟩

private theorem coords_mul_testN {U q : ℕ} (hq : q * testN < U) :
    let u : Fin U := ⟨q * testN, hq⟩
    facOfSeed0 testN_hs5 (zeroSeedAt U) u = 0 ∧
    cLoc01Seed testN_hs5 (zeroSeedAt U) (zeroSeedAt U) u = 0 ∧
    inPre01Seed testN_hs5 (zeroSeedAt U) (zeroSeedAt U) u =
      q <<< (SuccinctWhp.bWhp testN + cubbyExp testN + 2) ∧
    (encodeKey 0 U testN (zeroThetaAt U) u).fac = 0 ∧
    (encodeKey 0 U testN (zeroThetaAt U) u).cLocal = 0 ∧
    (encodeKey 0 U testN (zeroThetaAt U) u).sPref =
      (intraNREquiv 0 U testN (zeroThetaAt U) 0 ⟨0, Nat.two_pow_pos _⟩).val := by
  intro u
  have ⟨h1, h2, h3, hr3⟩ := mul_testN_shifts q
  have hfac0 : facOfSeed0 testN_hs5 (zeroSeedAt U) u = 0 := by
    unfold facOfSeed0
    dsimp only [u]
    rw [h1, evalMultiLimb_zeroSeedAt, Nat.xor_zero]
  have hcLoc0 : cLoc01Seed testN_hs5 (zeroSeedAt U) (zeroSeedAt U) u = 0 := by
    unfold cLoc01Seed
    dsimp only
    rw [h2, evalSalted_zeroSeedAt, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
  have hinPre : inPre01Seed testN_hs5 (zeroSeedAt U) (zeroSeedAt U) u =
      q <<< (SuccinctWhp.bWhp testN + cubbyExp testN + 2) := by
    unfold inPre01Seed
    rw [hfac0, hcLoc0]
    dsimp only [u]
    rw [h2, hr3]
    simp only [Nat.zero_div, Nat.zero_shiftLeft, Nat.zero_or]
  have henc_fac : (encodeKey 0 U testN (zeroThetaAt U) u).fac = 0 := by
    unfold encodeKey
    dsimp only
    rw [h1, evalFacSeed_zeroThetaAt, Nat.xor_zero]
  have henc_cl : (encodeKey 0 U testN (zeroThetaAt U) u).cLocal = 0 := by
    unfold encodeKey
    dsimp only
    rw [h2, evalSingleSeed_zeroThetaAt, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
  have henc_sp : (encodeKey 0 U testN (zeroThetaAt U) u).sPref =
      (intraNREquiv 0 U testN (zeroThetaAt U) 0 ⟨0, Nat.two_pow_pos _⟩).val := by
    unfold encodeKey
    dsimp only
    dsimp only [u]
    simp only [h1, h2, h3, evalFacSeed_zeroThetaAt, evalSingleSeed_zeroThetaAt, Nat.xor_zero,
      Nat.zero_mod, Nat.add_zero, Nat.zero_shiftLeft, Nat.zero_or]
  exact ⟨hfac0, hcLoc0, hinPre, henc_fac, henc_cl, henc_sp⟩

private theorem ite_triple_eq_val {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (a0 : α) (b0 : β) (c0 : γ) (v : ℕ) :
    (if a0 = a0 ∧ b0 = b0 ∧ c0 = c0 then v else 0) = v := by
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ h

private theorem ite_triple_eq_zero_of_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {a a0 : α} {b b0 : β} {c c0 : γ} {v : ℕ}
    (hne : a ≠ a0 ∨ b ≠ b0 ∨ c ≠ c0) :
    (if a = a0 ∧ b = b0 ∧ c = c0 then v else 0) = 0 := by
  split_ifs with h
  · exact False.elim (hne.elim (fun ha => ha h.1)
      (fun h' => h'.elim (fun hb => hb h.2.1) (fun hc => hc h.2.2)))
  · rfl

private theorem sum_pair_eq_at {α β : Type*} [Fintype α] [Fintype β]
    (a0 : α) (b0 : β) (g : α → β → ℕ) (hzero : ∀ a b, (a ≠ a0 ∨ b ≠ b0) → g a b = 0) :
    ∑ a : α, ∑ b : β, g a b = g a0 b0 := by
  rw [Finset.sum_eq_single a0]
  · exact Finset.sum_eq_single b0 (fun b _ hb => hzero a0 b (Or.inr hb))
      (fun h => absurd (Finset.mem_univ b0) h)
  · exact fun a _ ha => Finset.sum_eq_zero fun b _ => hzero a b (Or.inl ha)
  · exact fun h => absurd (Finset.mem_univ a0) h

private theorem sum_triple_eq_at {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (a0 : α) (b0 : β) (c0 : γ) (g : α → β → γ → ℕ)
    (hzero : ∀ a b c, (a ≠ a0 ∨ b ≠ b0 ∨ c ≠ c0) → g a b c = 0) :
    ∑ a : α, ∑ b : β, ∑ c : γ, g a b c = g a0 b0 c0 := by
  rw [Finset.sum_eq_single a0]
  · exact sum_pair_eq_at b0 c0 (g a0) fun b c h => hzero a0 b c (Or.inr h)
  · exact fun a _ ha => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => hzero a b c (Or.inl ha)
  · exact fun h => absurd (Finset.mem_univ a0) h

/-- Concrete evaluations of `bktCapKick`, `bktTableExp`, and `bktTableCells` on small concrete
arguments (including the tight `m = 1` equality `bktTableCells 1 = 32 * 1 ^ 3` and `m = 0`
upper-bound failure). -/
theorem test_bktCap_and_bktTableCells_concrete :
    bktCapKick 16 = 12 ∧
    bktCapKick 256 = 16 ∧
    bktTableExp 0 = 5 ∧ bktTableCells 0 = 32 ∧ ¬ (bktTableCells 0 ≤ 32 * 0 ^ 3) ∧
    bktTableExp 1 = 5 ∧ bktTableCells 1 = 32 * 1 ^ 3 ∧
    bktTableExp 2 = 5 ∧ bktTableCells 2 = 32 ∧
    bktTableExp 3 = 8 ∧ bktTableCells 3 = 256 ∧
    bktTableExp 5 = 11 ∧ bktTableCells 5 = 2048 := by
  decide

/-- Concrete evaluations of `facOfSeed0`, `cLoc01Seed`, `inPre01Seed`, `sPrefLoad`,
`bktCubeSum`, and `facBktOverflowCount` on both single-item (zero cube-sum / zero overflow) and
colliding 2-item (`bktCubeSum = 32 > 0`) key sets under `zeroTheta`. -/
theorem test_seed01_and_bktCubeSum_concrete :
    let u0 : Fin testU := ⟨0 * testN, mul_lt_testU (by decide)⟩
    let u1 : Fin testU := ⟨1, one_lt_testU⟩
    let uQ1 : Fin testU := ⟨1 * testN, mul_lt_testU (by decide)⟩
    let S1 : Finset (Fin testU) := {u0, u1}
    let S2 : Finset (Fin testU) := {u0, uQ1}
    let f0 : Fin (SuccinctWhp.numBucketsWhp testN) := ⟨0, Nat.two_pow_pos _⟩
    let cl0 : Fin (cubbiesPerFac testN) := ⟨0, cubbiesPerFac_testN_pos⟩
    let r0 : Fin (cubbySize testN) :=
      intraNREquiv 0 testU testN zeroTheta 0 ⟨0, Nat.two_pow_pos _⟩
    facOfSeed0 testN_hs5 zeroSeed u0 = 0 ∧
    facOfSeed0 testN_hs5 zeroSeed u1 = 1 ∧
    facOfSeed0 testN_hs5 zeroSeed uQ1 = 0 ∧
    cLoc01Seed testN_hs5 zeroSeed zeroSeed u0 = 0 ∧
    cLoc01Seed testN_hs5 zeroSeed zeroSeed uQ1 = 0 ∧
    inPre01Seed testN_hs5 zeroSeed zeroSeed u0 = 0 ∧
    0 < inPre01Seed testN_hs5 zeroSeed zeroSeed uQ1 ∧
    sPrefLoad 0 testU testN zeroTheta S1 f0 cl0 r0 = 1 ∧
    bktCubeSum 0 testU testN zeroTheta S1 = 0 ∧
    facBktOverflowCount 0 testU testN zeroTheta S1 f0 = 0 ∧
    sPrefLoad 0 testU testN zeroTheta S2 f0 cl0 r0 = 2 ∧
    bktCubeSum 0 testU testN zeroTheta S2 = 32 ∧
    facBktOverflowCount 0 testU testN zeroTheta S2 f0 = 0 := by
  intro u0 u1 uQ1 S1 S2 f0 cl0 r0
  have htestN_pos : 0 < testN := Nat.two_pow_pos _
  have hc0 := coords_mul_testN (U := testU) (q := 0) (mul_lt_testU (by decide))
  have hcQ1 := coords_mul_testN (U := testU) (q := 1) (mul_lt_testU (by decide))
  have hfac1 : facOfSeed0 testN_hs5 zeroSeed u1 = 1 := by
    unfold facOfSeed0
    dsimp only [u1]
    rw [show zeroSeed = zeroSeedAt testU from rfl, evalMultiLimb_zeroSeedAt, Nat.xor_zero,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le
        (Nat.pow_le_pow_right two_pos testN_bits_split.2))]
  have henc_fac1 : (encodeKey 0 testU testN zeroTheta u1).fac = 1 := by
    unfold encodeKey
    dsimp only
    rw [show zeroTheta = zeroThetaAt testU from rfl, evalFacSeed_zeroThetaAt, Nat.xor_zero,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le
        (Nat.pow_le_pow_right two_pos testN_bits_split.2))]
  have hS1_load (f : Fin (SuccinctWhp.numBucketsWhp testN)) (cl : Fin (cubbiesPerFac testN))
      (r : Fin (cubbySize testN)) :
      sPrefLoad 0 testU testN zeroTheta S1 f cl r ≤ 1 := by
    unfold sPrefLoad
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨haS, haf, _, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbf, _, _⟩ := Finset.mem_filter.mp hb
    rcases Finset.mem_insert.mp haS with rfl | ha1 <;>
      rcases Finset.mem_insert.mp hbS with rfl | hb1
    · rfl
    · rw [Finset.mem_singleton.mp hb1, henc_fac1] at hbf
      rw [show zeroTheta = zeroThetaAt testU from rfl, hc0.2.2.2.1] at haf
      omega
    · rw [Finset.mem_singleton.mp ha1, henc_fac1] at haf
      rw [show zeroTheta = zeroThetaAt testU from rfl, hc0.2.2.2.1] at hbf
      omega
    · rw [Finset.mem_singleton.mp ha1, Finset.mem_singleton.mp hb1]
  have hS1_0 : sPrefLoad 0 testU testN zeroTheta S1 f0 cl0 r0 = 1 := by
    unfold sPrefLoad
    have hfilt : {u ∈ S1 | (encodeKey 0 testU testN zeroTheta u).fac = f0.val ∧
        (encodeKey 0 testU testN zeroTheta u).cLocal = cl0.val ∧
        (encodeKey 0 testU testN zeroTheta u).sPref = r0.val} = {u0} := by
      ext u
      simp only [S1, f0, cl0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hf, _, _⟩
        · rfl
        · rw [henc_fac1] at hf
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, hc0.2.2.2.1, hc0.2.2.2.2.1, hc0.2.2.2.2.2⟩
    rw [hfilt, Finset.card_singleton]
  have hS2_eq (f : Fin (SuccinctWhp.numBucketsWhp testN)) (cl : Fin (cubbiesPerFac testN))
      (r : Fin (cubbySize testN)) :
      sPrefLoad 0 testU testN zeroTheta S2 f cl r =
        if f = f0 ∧ cl = cl0 ∧ r = r0 then 2 else 0 := by
    have hne : u0 ≠ uQ1 := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [u0, uQ1] at hv
      omega
    unfold sPrefLoad
    split_ifs with hmatch
    · obtain ⟨rfl, rfl, rfl⟩ := hmatch
      have hfilt : {u ∈ S2 | (encodeKey 0 testU testN zeroTheta u).fac = f0.val ∧
          (encodeKey 0 testU testN zeroTheta u).cLocal = cl0.val ∧
          (encodeKey 0 testU testN zeroTheta u).sPref = r0.val} = S2 :=
        Finset.filter_true_of_mem fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · exact ⟨hc0.2.2.2.1, hc0.2.2.2.2.1, hc0.2.2.2.2.2⟩
          · rw [Finset.mem_singleton.mp hu1]
            exact ⟨hcQ1.2.2.2.1, hcQ1.2.2.2.2.1, hcQ1.2.2.2.2.2⟩
      rw [hfilt, Finset.card_pair hne]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu ⟨hf, hcl, hsp⟩
      apply hmatch
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact ⟨Fin.ext (hc0.2.2.2.1.symm.trans hf).symm,
          Fin.ext (hc0.2.2.2.2.1.symm.trans hcl).symm,
          Fin.ext (hc0.2.2.2.2.2.symm.trans hsp).symm⟩
      · rw [Finset.mem_singleton.mp hu1] at hf hcl hsp
        exact ⟨Fin.ext (hcQ1.2.2.2.1.symm.trans hf).symm,
          Fin.ext (hcQ1.2.2.2.2.1.symm.trans hcl).symm,
          Fin.ext (hcQ1.2.2.2.2.2.symm.trans hsp).symm⟩
  have hcap2 : 2 ≤ bktCapKick testN := two_le_bktCapKick_testN
  have hS2_0 : sPrefLoad 0 testU testN zeroTheta S2 f0 cl0 r0 = 2 :=
    (hS2_eq f0 cl0 r0).trans (ite_triple_eq_val f0 cl0 r0 2)
  have hS2_ne (f : Fin (SuccinctWhp.numBucketsWhp testN)) (cl : Fin (cubbiesPerFac testN))
      (r : Fin (cubbySize testN)) (hne : f ≠ f0 ∨ cl ≠ cl0 ∨ r ≠ r0) :
      sPrefLoad 0 testU testN zeroTheta S2 f cl r = 0 :=
    (hS2_eq f cl r).trans (ite_triple_eq_zero_of_ne hne)
  refine ⟨hc0.1, hfac1, hcQ1.1, hc0.2.1, hcQ1.2.1, ?_, ?_, hS1_0, ?_, ?_, hS2_0, ?_, ?_⟩
  · rw [show zeroSeed = zeroSeedAt testU from rfl, hc0.2.2.1, Nat.zero_shiftLeft]
  · rw [show zeroSeed = zeroSeedAt testU from rfl, hcQ1.2.2.1, Nat.shiftLeft_eq, one_mul]
    exact Nat.two_pow_pos _
  · unfold bktCubeSum
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun cl _ =>
      Finset.sum_eq_zero fun r _ => ?_
    have hle := hS1_load f cl r
    split_ifs <;> omega
  · unfold facBktOverflowCount
    refine Finset.sum_eq_zero fun cl _ => Finset.sum_eq_zero fun r _ => ?_
    have hle := hS1_load f0 cl r
    split_ifs <;> omega
  · unfold bktCubeSum
    rw [sum_triple_eq_at f0 cl0 r0 _ fun f cl r hne => by
      rw [hS2_ne f cl r hne]
      decide]
    rw [hS2_0]
    decide
  · unfold facBktOverflowCount
    refine Finset.sum_eq_zero fun cl _ => Finset.sum_eq_zero fun r _ => ?_
    rw [hS2_eq]
    split_ifs <;> omega

/-- Non-vacuous strictly positive `facBktOverflowCount` and `bktCubeSum` witness: placing
`bktCapKick testN + 1` distinct keys into bucket `(0, 0, r0)` yields
`facBktOverflowCount = bktCapKick testN + 1 > 0` and
`bktCubeSum = bktTableCells (bktCapKick testN + 1) > 0`. -/
theorem test_facBktOverflow_nonzero_witness :
    let m := bktCapKick testN + 1
    let toKey (i : Fin m) : Fin testUOvf :=
      ⟨i.val * testN, Nat.mul_lt_mul_of_pos_right i.isLt (Nat.two_pow_pos _)⟩
    let Sovf : Finset (Fin testUOvf) := Finset.univ.image toKey
    let f0 : Fin (SuccinctWhp.numBucketsWhp testN) := ⟨0, Nat.two_pow_pos _⟩
    let cl0 : Fin (cubbiesPerFac testN) := ⟨0, cubbiesPerFac_testN_pos⟩
    let r0 : Fin (cubbySize testN) :=
      intraNREquiv 0 testUOvf testN (zeroThetaAt testUOvf) 0 ⟨0, Nat.two_pow_pos _⟩
    0 < m ∧
    sPrefLoad 0 testUOvf testN (zeroThetaAt testUOvf) Sovf f0 cl0 r0 = m ∧
    facBktOverflowCount 0 testUOvf testN (zeroThetaAt testUOvf) Sovf f0 = m ∧
    bktCubeSum 0 testUOvf testN (zeroThetaAt testUOvf) Sovf = bktTableCells m := by
  intro m toKey Sovf f0 cl0 r0
  have htestN_pos : 0 < testN := Nat.two_pow_pos _
  have hcard : #Sovf = m := by
    rw [Finset.card_image_of_injective _ fun i j hij => Fin.ext (by
      have hv := congrArg Fin.val hij
      dsimp only [toKey] at hv
      exact Nat.eq_of_mul_eq_mul_right htestN_pos hv), Finset.card_univ, Fintype.card_fin]
  have hall (u : Fin testUOvf) (hu : u ∈ Sovf) :
      (encodeKey 0 testUOvf testN (zeroThetaAt testUOvf) u).fac = f0.val ∧
      (encodeKey 0 testUOvf testN (zeroThetaAt testUOvf) u).cLocal = cl0.val ∧
      (encodeKey 0 testUOvf testN (zeroThetaAt testUOvf) u).sPref = r0.val := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hc := coords_mul_testN (U := testUOvf) (q := i.val)
      (Nat.mul_lt_mul_of_pos_right i.isLt htestN_pos)
    exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  have hload (f : Fin (SuccinctWhp.numBucketsWhp testN)) (cl : Fin (cubbiesPerFac testN))
      (r : Fin (cubbySize testN)) :
      sPrefLoad 0 testUOvf testN (zeroThetaAt testUOvf) Sovf f cl r =
        if f = f0 ∧ cl = cl0 ∧ r = r0 then m else 0 := by
    unfold sPrefLoad
    split_ifs with hmatch
    · obtain ⟨rfl, rfl, rfl⟩ := hmatch
      rw [Finset.filter_true_of_mem hall, hcard]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu ⟨hf, hcl, hsp⟩
      obtain ⟨hf0, hcl0, hsp0⟩ := hall u hu
      exact hmatch ⟨Fin.ext (hf0.symm.trans hf).symm, Fin.ext (hcl0.symm.trans hcl).symm,
        Fin.ext (hsp0.symm.trans hsp).symm⟩
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    exact two_le_bktCapKick_testN.trans (Nat.le_succ _)
  have hlt_m : bktCapKick testN < m := by omega
  have hload_0 : sPrefLoad 0 testUOvf testN (zeroThetaAt testUOvf) Sovf f0 cl0 r0 = m :=
    (hload f0 cl0 r0).trans (ite_triple_eq_val f0 cl0 r0 m)
  have hload_ne (f : Fin (SuccinctWhp.numBucketsWhp testN)) (cl : Fin (cubbiesPerFac testN))
      (r : Fin (cubbySize testN)) (hne : f ≠ f0 ∨ cl ≠ cl0 ∨ r ≠ r0) :
      sPrefLoad 0 testUOvf testN (zeroThetaAt testUOvf) Sovf f cl r = 0 :=
    (hload f cl r).trans (ite_triple_eq_zero_of_ne hne)
  refine ⟨by omega, hload_0, ?_, ?_⟩
  · unfold facBktOverflowCount
    rw [sum_pair_eq_at cl0 r0 _ fun cl r hne => by
      rw [hload_ne f0 cl r (Or.inr hne)]
      split_ifs <;> omega]
    rw [hload_0]
    split_ifs
    rfl
  · unfold bktCubeSum
    rw [sum_triple_eq_at f0 cl0 r0 _ fun f cl r hne => by
      rw [hload_ne f cl r hne]
      decide]
    rw [hload_0]
    split_ifs
    rfl

/-- Concrete large-regime cross-facility `inPre01Seed` disjointness (`u0` vs `u1`) and nontrivial
(`< 1`) concentration tail bounds for `toOuterMeasure_bktCubeSum_gt_le` and
`toOuterMeasure_facBktOverflow_gt_le` on `{0, testN}`. -/
theorem test_large_regime_and_tail_bounds :
    let u0 : Fin testU := ⟨0 * testN, mul_lt_testU (by decide)⟩
    let u1 : Fin testU := ⟨1, one_lt_testU⟩
    let uQ1 : Fin testU := ⟨1 * testN, mul_lt_testU (by decide)⟩
    let S : Finset (Fin testU) := {u0, uQ1}
    ((⟨inPre01Seed testN_hs5 zeroSeed zeroSeed u0,
        inPre01Seed_lt (c := 0) le_rfl testN_le_testU testN_hs5 zeroSeed
          zeroSeed u0⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp testU)) ≠
      ⟨inPre01Seed testN_hs5 zeroSeed zeroSeed u1,
        inPre01Seed_lt (c := 0) le_rfl testN_le_testU testN_hs5 zeroSeed
          zeroSeed u1⟩) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad 0 testU testN θ S f cl ≤ cubbySize testN) ∧
        256 * testN < bktCubeSum 0 testU testN θ S} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad 0 testU testN θ S f cl ≤ 6 * cubbySize testN) ∧
        ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          facBktOverflowCount 0 testU testN θ S f ≤ (slabScale testN) ^ 10} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro u0 u1 uQ1 S
  have hnU : testN ≤ testU := testN_le_testU
  have hS : #S ≤ 2 * testN := by
    have hcard : #S ≤ 2 := Finset.card_le_two
    have hpos : 0 < testN := Nat.two_pow_pos _
    omega
  have hdisjInj := inPre01Seed_disj_and_inj (c := 0) le_rfl hnU testN_hs5 zeroSeed zeroSeed
  have hfac_ne : facOfSeed0 testN_hs5 zeroSeed u0 ≠ facOfSeed0 testN_hs5 zeroSeed u1 := by
    have h0 : facOfSeed0 testN_hs5 zeroSeed u0 = 0 := test_seed01_and_bktCubeSum_concrete.1
    have h1 : facOfSeed0 testN_hs5 zeroSeed u1 = 1 := test_seed01_and_bktCubeSum_concrete.2.1
    rw [h0, h1]
    decide
  have hlt1 : 1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
    have hbm := le_bMinKick 0
    have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ bMinKick 0))
    have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
      have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
      omega
    rw [one_div, ENNReal.inv_lt_one]
    exact_mod_cast h1
  exact ⟨hdisjInj.1 u0 u1 (Or.inl hfac_ne),
    toOuterMeasure_bktCubeSum_gt_le (c := 0) le_rfl hnU (fun _ _ => S) (fun _ _ => hS),
    toOuterMeasure_facBktOverflow_gt_le (c := 0) le_rfl hnU S hS, hlt1⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeBucketConc
