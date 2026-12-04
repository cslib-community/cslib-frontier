/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Round-Trip, Non-Degenerate Regime, Framed Spec, and Realization Tests

Plain-import (`public import`, no `import all`) end-to-end tests on concrete valid non-degenerate
large-regime parameters (`c = 0`, `n_max = kickThreshold 0`, `U = 4 * n_max > n_max` so
`fullQuotBits U n_max = 2 > 0`, `k = 2` so `0 < cubbyCapBits 2 n_max`, `w = bMinKick 0 + 66`,
`base = 10`) with non-zero hash-table memory (`testMem` placing `1` at the first bottom-table word
of each seed `0..31`, yielding `evalSingleSeed = 1` and `evalFacSeed ≠ 0`) exercising:
1. Pure deterministic left-invertibility and injectivity (`valid_encodeKey`, `decodeKey_encodeKey`,
   `encodeKey_injective`) on distinct keys including a wrap-boundary key `uWrap` hitting
   `fac ≠ 0`, `cLocal = 1`, `bWrap = 1`, `sPref = 1`, `quot = 1`, plus non-zero `evalAuxKey`
   outputs (`capHash = auxSub = bTag = z2Hash = 1`) with `0 < cubbyCapBits 2 testN` and
   `fullQuotBits testU testN = 2`.
2. Concrete `QuotientWitness` / `QuotientEnv` construction from `SeedPrefixRep`, `fits_encQEnv`,
   `evalAuxKeyProg_spec`, `encodeKeyProg_spec`, `decodeKeyProg_spec`, and exact `memoryCost`
   formulas (`4 * singleEvalCost 0`, `28 * singleEvalCost 0`, `28 * singleEvalCost 0`).
3. Uniform width-free (`¬ReadsWidth`) end-to-end Word-RAM execution (`ExecWithin`) via
   `KickTreeTestSupport.exists_emitted_not_readsWidth`, checking read-only state preservation,
   decoded non-zero output registers, and `y ≠ x` (`[.halt]` rejection) for all three compiled
   routines (`realizes_evalAuxKeyGen`, `realizes_encodeKeyGen`, `realizes_decodeKeyGen`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete key universe `U = 4 * testN > testN`, giving `fullQuotBits testU testN = 2 > 0`. -/
@[expose] def testU : ℕ := 4 * testN

/-- Concrete word width `w = bMinKick 0 + 66` accommodating `testU` and the 32-seed window. -/
@[expose] def testW : ℕ := bMinKick 0 + 66

/-- Word offset of bottom table `T₂` inside each concrete seed at `testW`, `testN`. -/
@[expose] def testOffBot : ℕ :=
  BitPackedDoubleTabulation.offBot testW (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)

/-- Concrete non-zero memory storing `1` at the first `T₂` word of every seed `0..31` and `0`
elsewhere, ensuring every `evalSingleSeed` call returns `1`. -/
@[expose] def testMem : ℕ → ℕ := fun a =>
  if (List.range 32).any (fun idx => a == seedBase 0 testW testN 10 idx + testOffBot)
  then 1 else 0

/-- Concrete 32-seed prefix extracted from non-zero `testMem` at `base = 10`. -/
@[expose] def testTheta : KickSeedPrefix 0 testU testN 32 :=
  extractSeedPrefix 10 0 testU testW testN 32 testMem

/-- Concrete memory state at `base = 10` with frontier covering the active 32-seed window. -/
@[expose] def testState : Memory.State where
  mem := testMem
  frontier := 10 + headerWords + 32 * seedSpace 0 testW testN

/-- Concrete wrap-boundary key placing `uCub = cubbiesPerFac testN`, `uSlot = 1`, `quot = 1`. -/
@[expose] def testWrapKeyVal : ℕ :=
  2 ^ SuccinctWhp.bWhp testN *
    (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN))

private theorem testW_pos : 0 < testW := by
  unfold testW
  omega

private theorem testN_lt_pow : testN < 2 ^ testW :=
  Nat.pow_lt_pow_right Nat.one_lt_two (by unfold testW; omega)

private theorem testU_eq_pow : testU = 2 ^ (bMinKick 0 + 2) := by
  unfold testU testN kickThreshold
  rw [Nat.pow_add, Nat.mul_comm]

private theorem testU_lt_pow : testU < 2 ^ testW := by
  rw [testU_eq_pow]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by unfold testW; omega)

private theorem testN_le_testU : testN ≤ testU := by
  unfold testU
  omega

private theorem test_four_le_U : 4 ≤ testU := by
  have hbm := le_bMinKick 0
  have h4 : 4 ≤ testN := (by decide : 4 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ bMinKick 0))
  unfold testU
  omega

private theorem test_bChar_bounds :
    16 ≤ SuccinctWhp.bCharWhp testN ∧ SuccinctWhp.bCharWhp testN < testW ∧
    testW < 2 ^ SuccinctWhp.bCharWhp testN := by
  have hbm := le_bMinKick 0
  have hb : SuccinctWhp.bCharWhp testN = bMinKick 0 / 4 := by
    unfold SuccinctWhp.bCharWhp testN kickThreshold
    rw [Nat.log_pow Nat.one_lt_two]
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp testN := by omega
  have hb_lt : SuccinctWhp.bCharWhp testN < testW := by
    unfold testW
    omega
  have hpow : testW < 2 ^ SuccinctWhp.bCharWhp testN := by
    set b := SuccinctWhp.bCharWhp testN
    have hlt : b - 3 < 2 ^ (b - 3) := Nat.lt_two_pow_self
    have h8 : 2 ^ b = 8 * 2 ^ (b - 3) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 3 ≤ b), Nat.pow_add, Nat.mul_comm]
    unfold testW
    omega
  exact ⟨hb_ge, hb_lt, hpow⟩

private theorem test_logN : Nat.log 2 testN = bMinKick 0 := by
  unfold testN kickThreshold
  exact Nat.log_pow Nat.one_lt_two (bMinKick 0)

private theorem test_ll_bounds :
    6 ≤ Dynamic.logLogFactor testN ∧
    12 * Dynamic.logLogFactor testN < bMinKick 0 := by
  have hbm := le_bMinKick 0
  have hlog : Nat.clog 2 (max testN 4) = bMinKick 0 := by
    have h4 : 4 ≤ testN := (by decide : 4 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ bMinKick 0))
    rw [max_eq_left h4]
    unfold testN kickThreshold
    exact Nat.clog_pow 2 (bMinKick 0) Nat.one_lt_two
  have hlo : 6 ≤ Dynamic.logLogFactor testN := by
    unfold Dynamic.logLogFactor
    rw [hlog]
    exact (Nat.clog_pow 2 6 Nat.one_lt_two).symm.le.trans
      (Nat.clog_mono_right 2 (by omega : 2 ^ 6 ≤ bMinKick 0))
  have hiter : Nat.iterLog 2 testN = Nat.log 2 (bMinKick 0) := by
    simp only [Nat.iterLog_succ, Nat.iterLog_zero, testN, kickThreshold,
      Nat.log_pow Nat.one_lt_two]
  have hlogm : 1 ≤ Nat.log 2 (bMinKick 0) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ bMinKick 0)
  have hell : Dynamic.logLogFactor testN ≤ 2 * Nat.log 2 (bMinKick 0) := by
    have h := BallsToSlots.logLogFactor_le_two_mul_max_iterLog_two testN
    rw [hiter, max_eq_left hlogm] at h
    exact h
  have hsq : 48 * Nat.log 2 (bMinKick 0) ≤ bMinKick 0 + 48 * 48 :=
    Nat.mul_log_le_add_sq Nat.one_lt_two 48 (bMinKick 0)
  exact ⟨hlo, by omega⟩

private theorem test_fullQuotBits : fullQuotBits testU testN = 2 := by
  unfold fullQuotBits FeistelQuotient.keyBits bucketIndexBits
  rw [testU_eq_pow, Nat.clog_pow 2 _ Nat.one_lt_two]
  unfold testN kickThreshold
  rw [Nat.log_pow Nat.one_lt_two]
  omega

private theorem test_cubbyCapBits_pos : 0 < cubbyCapBits 2 testN := by
  have h36 : 36 ≤ cubbyExp testN := by
    have := test_ll_bounds.1
    unfold cubbyExp
    omega
  have hfl : 4 ≤ Nat.floorLogStar (2 ^ cubbyExp testN) :=
    Nat.four_le_floorLogStar_two_pow (by omega)
  have heff : BallsToSlots.KickTree.effectiveDepth (cubbyExp testN) (2 - 1) = 1 := by
    unfold BallsToSlots.KickTree.effectiveDepth
    simp only [show ¬(cubbyExp testN < 32) by omega, ↓reduceIte]
    omega
  unfold cubbyCapBits BallsToSlots.KickTree.standardParams
  dsimp only
  rw [heff]
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  have hiter : Nat.iterLog 2 (2 ^ cubbyExp testN) = Nat.log 2 (cubbyExp testN) := by
    simp only [Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two]
  rw [hiter]
  have h1 : 1 ≤ Nat.log 2 (cubbyExp testN) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ cubbyExp testN)
  omega

private theorem test_cubbiesPerFac_bounds :
    2 ≤ cubbiesPerFac testN ∧ cubbiesPerFac testN < cubbySize testN := by
  have ⟨hll_lo, hll_hi⟩ := test_ll_bounds
  set L := FeistelQuotient.slabScale testN
  have hadd : SuccinctWhp.bWhp testN + 12 * Dynamic.logLogFactor testN = bMinKick 0 := by
    unfold SuccinctWhp.bWhp
    rw [test_logN]
    omega
  have hF_mul : SuccinctWhp.numBucketsWhp testN * L ^ 12 = testN := by
    change 2 ^ SuccinctWhp.bWhp testN * (2 ^ Dynamic.logLogFactor testN) ^ 12 = 2 ^ bMinKick 0
    rw [← Nat.pow_mul, Nat.mul_comm _ 12, ← Nat.pow_add, hadd]
  have hK_sq : L ^ 12 = cubbySize testN * cubbySize testN := by
    change (2 ^ Dynamic.logLogFactor testN) ^ 12 = 2 ^ cubbyExp testN * 2 ^ cubbyExp testN
    unfold cubbyExp
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have hdivF : testN / SuccinctWhp.numBucketsWhp testN = cubbySize testN * cubbySize testN := by
    conv_lhs =>
      arg 1
      rw [← hF_mul]
    rw [hK_sq, Nat.mul_div_cancel_left _ hF_pos]
  have hL_ge : 64 ≤ L :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hll_lo)
  have hK_ge : 64 ^ 6 ≤ cubbySize testN := by
    have h6 : cubbySize testN = L ^ 6 := by
      change 2 ^ cubbyExp testN = (2 ^ Dynamic.logLogFactor testN) ^ 6
      unfold cubbyExp
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h6]
    exact Nat.pow_le_pow_left hL_ge 6
  have hdelta_eq :
      testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)) = L ^ 12 / (8 * L ^ 2) := by
    conv_lhs =>
      arg 1
      rw [← hF_mul]
    exact Nat.mul_div_mul_left _ _ hF_pos
  have hdelta_pos : 0 < L ^ 12 / (8 * L ^ 2) := by
    have h8L2 : 0 < 8 * L ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega : 0 < L) 2)
    have h8le : 8 * L ^ 2 ≤ L ^ 12 := by
      have : 8 ≤ L ^ 10 := (by decide : 8 ≤ 64 ^ 10).trans (Nat.pow_le_pow_left hL_ge 10)
      calc 8 * L ^ 2 ≤ L ^ 10 * L ^ 2 := Nat.mul_le_mul_right _ this
        _ = L ^ 12 := by rw [← Nat.pow_add]
    exact (Nat.le_div_iff_mul_le h8L2).mpr (by omega)
  have hdelta_le : 4 * (L ^ 12 / (8 * L ^ 2)) ≤ L ^ 12 / 2 := by
    have hdiv : L ^ 12 / (8 * L ^ 2) ≤ L ^ 12 / 8 :=
      Nat.div_le_div_left (by nlinarith) (by decide)
    omega
  unfold cubbiesPerFac
  dsimp only
  change 2 ≤ (testN / SuccinctWhp.numBucketsWhp testN -
      4 * (testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)))) / cubbySize testN ∧
    (testN / SuccinctWhp.numBucketsWhp testN -
      4 * (testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)))) / cubbySize testN <
      cubbySize testN
  rw [hdivF, hdelta_eq]
  have hK_pos : 0 < cubbySize testN := Nat.two_pow_pos _
  have hKsq_pos : 0 < cubbySize testN * cubbySize testN := Nat.mul_pos hK_pos hK_pos
  refine ⟨?_, ?_⟩
  · have hge : 2 * cubbySize testN ≤
        cubbySize testN * cubbySize testN - 4 * (L ^ 12 / (8 * L ^ 2)) := by
      rw [hK_sq] at hdelta_le ⊢
      have h4K : 4 * cubbySize testN ≤ cubbySize testN * cubbySize testN := by
        have : 4 ≤ cubbySize testN := by omega
        nlinarith
      omega
    exact (Nat.le_div_iff_mul_le hK_pos).mpr hge
  · exact Nat.div_lt_of_lt_mul (by omega)

/-- The concrete wrap-boundary key `testWrapKeyVal` lies strictly below `testU`. -/
theorem testWrapKey_lt_U : testWrapKeyVal < testU := by
  have hcf := test_cubbiesPerFac_bounds.2
  have hll_hi := test_ll_bounds.2
  have hadd : SuccinctWhp.bWhp testN + 2 * cubbyExp testN = bMinKick 0 := by
    unfold SuccinctWhp.bWhp cubbyExp
    rw [test_logN]
    omega
  have hprod : 2 ^ SuccinctWhp.bWhp testN * (cubbySize testN * cubbySize testN) = testN := by
    unfold cubbySize
    rw [← Nat.pow_add, ← Nat.pow_add,
      show SuccinctWhp.bWhp testN + (cubbyExp testN + cubbyExp testN) = bMinKick 0 by omega]
    rfl
  have hinner : cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN) <
      2 * (cubbySize testN * cubbySize testN) := by
    have h2 : 2 ≤ cubbySize testN := by
      have := test_cubbiesPerFac_bounds.1
      omega
    nlinarith
  have hlt : testWrapKeyVal < 2 * testN := by
    unfold testWrapKeyVal
    calc 2 ^ SuccinctWhp.bWhp testN *
          (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN))
        < 2 ^ SuccinctWhp.bWhp testN * (2 * (cubbySize testN * cubbySize testN)) :=
          Nat.mul_lt_mul_of_pos_left hinner (Nat.two_pow_pos _)
      _ = 2 * (2 ^ SuccinctWhp.bWhp testN * (cubbySize testN * cubbySize testN)) := by ring
      _ = 2 * testN := by rw [hprod]
  unfold testU
  omega

private theorem testWrapKeyVal_ge_two : 2 ≤ testWrapKeyVal := by
  have hcf_ge := test_cubbiesPerFac_bounds.1
  have hpow : 1 ≤ 2 ^ SuccinctWhp.bWhp testN := Nat.two_pow_pos _
  calc 2 ≤ 1 * (cubbiesPerFac testN + 0) := by omega
    _ ≤ 2 ^ SuccinctWhp.bWhp testN *
          (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) :=
      Nat.mul_le_mul hpow (Nat.add_le_add_left (Nat.zero_le _) _)

private theorem test_fit32 : Fits testW (10 + headerWords + 32 * seedSpace 0 testW testN) := by
  have h32 : 32 ≤ numHashSeeds 0 := (by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 0)
  have hmul := mul_seedSpace_le (c := 0) (w := testW) (n_max := testN) le_rfl h32
  have hdiv : testN / testW ≤ testN := Nat.div_le_self _ _
  have hpow : 2 ^ testW = testN * 2 ^ 66 := by
    unfold testW testN kickThreshold
    exact Nat.pow_add 2 (bMinKick 0) 66
  have hn_pos : 1 ≤ testN := Nat.two_pow_pos _
  have hhdr : headerWords = 64 := rfl
  have h66 : (2 ^ 66 : ℕ) = 73786976294838206464 := by decide
  change 10 + headerWords + 32 * seedSpace 0 testW testN < 2 ^ testW
  rw [hpow, hhdr, h66]
  omega

private theorem testOffBot_bounds :
    1 ≤ testOffBot ∧ testOffBot + 1 < seedSpace 0 testW testN := by
  have hpos : 0 < BitPackedDoubleTabulation.botEntries (dTabKick 0) (SuccinctWhp.bCharWhp testN) *
      SuccinctWhp.bCharWhp testN := by
    have ⟨hb_ge, _, _⟩ := test_bChar_bounds
    unfold BitPackedDoubleTabulation.botEntries
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < dTabKick 0) (Nat.two_pow_pos _)) (by omega)
  have hdiv : 1 ≤ (BitPackedDoubleTabulation.botEntries (dTabKick 0) (SuccinctWhp.bCharWhp testN) *
      SuccinctWhp.bCharWhp testN + testW - 1) / testW :=
    (Nat.le_div_iff_mul_le testW_pos).mpr (by omega)
  unfold seedSpace BitPackedDoubleTabulation.space testOffBot BitPackedDoubleTabulation.offBot
    BitPackedDoubleTabulation.botWords packedWords
  omega

private theorem testMem_eq_zero_of_ne {idx a : ℕ}
    (hlo : seedBase 0 testW testN 10 idx ≤ a)
    (hhi : a < seedBase 0 testW testN 10 idx + seedSpace 0 testW testN)
    (hne : a ≠ seedBase 0 testW testN 10 idx + testOffBot) :
    testMem a = 0 := by
  unfold testMem
  refine ite_eq_right fun h => ?_
  obtain ⟨idx', _, ha⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at ha
  have ⟨hob1, hob2⟩ := testOffBot_bounds
  unfold seedBase at hlo hhi hne ha
  rcases lt_trichotomy idx' idx with hlt | rfl | hgt
  · have : (idx' + 1) * seedSpace 0 testW testN ≤ idx * seedSpace 0 testW testN :=
      Nat.mul_le_mul_right _ hlt
    linarith
  · exact hne ha
  · have : (idx + 1) * seedSpace 0 testW testN ≤ idx' * seedSpace 0 testW testN :=
      Nat.mul_le_mul_right _ hgt
    linarith

private theorem testMem_offBot {idx : ℕ} (hidx : idx < 32) :
    testMem (seedBase 0 testW testN 10 idx + testOffBot) = 1 := by
  unfold testMem
  have h : ((List.range 32).any fun idx' =>
      seedBase 0 testW testN 10 idx + testOffBot ==
        seedBase 0 testW testN 10 idx' + testOffBot) = true :=
    List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hidx, beq_self_eq_true _⟩
  exact ite_eq_left h

private theorem testMem_fits (a : ℕ) : Fits testW (testMem a) := by
  unfold testMem
  split_ifs
  · exact Nat.one_lt_two_pow testW_pos.ne'
  · exact Nat.two_pow_pos testW

private theorem test_seedRep : SeedPrefixRep 10 0 testU testW testN 32 testTheta testState.mem := by
  intro idx
  refine BitPackedDoubleTabulation.seedRep_extractSeed ?_
  have h0 : testMem (seedBase 0 testW testN 10 idx.val) = 0 :=
    testMem_eq_zero_of_ne le_rfl (by have := testOffBot_bounds; omega)
      (by have := testOffBot_bounds; omega)
  change testMem (seedBase 0 testW testN 10 idx.val) < 2 ^ (SuccinctWhp.w0Whp testU - 1)
  rw [h0]
  exact Nat.two_pow_pos _

private theorem test_witness :
    QuotientWitness testW 0 testU 2 testN 10 (mkQEnv 0 testU testW 2 testN 10) testState :=
  quotientWitness_of_seedPrefixRep le_rfl testN_lt_pow testN_le_testU testU_lt_pow.le
    test_fit32 test_seedRep

private theorem testTheta_top_zero (idx : Fin 32)
    (i : Fin (cTabKick 0 + 1)) (j : Fin (dTabKick 0)) (ch : Fin (2 ^ SuccinctWhp.bCharWhp testN)) :
    (testTheta idx).top i j ch = ⟨0, Nat.two_pow_pos _⟩ := by
  have hrep := test_seedRep idx
  apply Fin.ext
  rw [← hrep.2.1 i j ch]
  dsimp only [testState]
  have hflat_lt :
      (j.val * (cTabKick 0 + 1) + i.val) * 2 ^ SuccinctWhp.bCharWhp testN + ch.val <
        BitPackedDoubleTabulation.topEntries (cTabKick 0) (dTabKick 0)
          (SuccinctWhp.bCharWhp testN) := by
    have h1 : j.val * (cTabKick 0 + 1) + i.val < (cTabKick 0 + 1) * dTabKick 0 := by
      nlinarith [j.isLt, i.isLt]
    have h2 : (j.val * (cTabKick 0 + 1) + i.val + 1) * 2 ^ SuccinctWhp.bCharWhp testN ≤
        (cTabKick 0 + 1) * dTabKick 0 * 2 ^ SuccinctWhp.bCharWhp testN :=
      Nat.mul_le_mul_right _ h1
    have hch := ch.isLt
    unfold BitPackedDoubleTabulation.topEntries
    nlinarith
  have hwlt := wordOffset_add_one_lt_packedWords
    (k := SuccinctWhp.bCharWhp testN) testW_pos hflat_lt
  have hob := testOffBot_bounds
  have htop_eq : testOffBot = 1 + packedWords
      (BitPackedDoubleTabulation.topEntries (cTabKick 0) (dTabKick 0)
        (SuccinctWhp.bCharWhp testN)) (SuccinctWhp.bCharWhp testN) testW := rfl
  exact readPacked_zero
    (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))
    (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))

private theorem testTheta_bot_at_zero (idx : Fin 32) (j : Fin (dTabKick 0)) :
    ((testTheta idx).bot j ⟨0, Nat.two_pow_pos _⟩).val = if j.val = 0 then 1 else 0 := by
  have ⟨hb_ge, hb_lt, hb_pow⟩ := test_bChar_bounds
  have hrep := test_seedRep idx
  rw [← hrep.2.2 j ⟨0, Nat.two_pow_pos _⟩]
  change readPacked (seedBase 0 testW testN 10 idx.val + testOffBot) (SuccinctWhp.bCharWhp testN)
    testW testMem (j.val * 2 ^ SuccinctWhp.bCharWhp testN + 0) = if j.val = 0 then 1 else 0
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, hj, Nat.zero_mul, Nat.add_zero]
    unfold readPacked readBitSlice wordOffset bitOffset
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
      min_eq_left hb_lt.le, Nat.sub_self, pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
      Nat.xor_zero, Nat.shiftRight_zero, testMem_offBot idx.isLt, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  · rw [ite_eq_right hj]
    have hflat_lt : j.val * 2 ^ SuccinctWhp.bCharWhp testN + 0 <
        BitPackedDoubleTabulation.botEntries (dTabKick 0) (SuccinctWhp.bCharWhp testN) := by
      rw [Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_right j.isLt (Nat.two_pow_pos _)
    have hwlt := wordOffset_add_one_lt_packedWords
      (k := SuccinctWhp.bCharWhp testN) testW_pos hflat_lt
    have hwge : 1 ≤ wordOffset (SuccinctWhp.bCharWhp testN) testW
        (j.val * 2 ^ SuccinctWhp.bCharWhp testN + 0) := by
      rw [wordOffset_eq_mul_div testW_pos, Nat.add_zero]
      have h1 : 2 ^ SuccinctWhp.bCharWhp testN ≤ j.val * 2 ^ SuccinctWhp.bCharWhp testN :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : j.val * 2 ^ SuccinctWhp.bCharWhp testN ≤
          j.val * 2 ^ SuccinctWhp.bCharWhp testN * SuccinctWhp.bCharWhp testN :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact (Nat.le_div_iff_mul_le testW_pos).mpr (by omega)
    have hsp_eq : seedSpace 0 testW testN = testOffBot +
        packedWords (BitPackedDoubleTabulation.botEntries (dTabKick 0)
          (SuccinctWhp.bCharWhp testN)) (SuccinctWhp.bCharWhp testN) testW := by
      unfold seedSpace BitPackedDoubleTabulation.space testOffBot BitPackedDoubleTabulation.offBot
        BitPackedDoubleTabulation.botWords
      omega
    exact readPacked_zero
      (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))
      (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))

private theorem test_evalSalted_val (idx : Fin 32)
    (p : Fin (2 ^ SuccinctWhp.bCharWhp testN) × Fin (2 ^ SuccinctWhp.w0Whp testU)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp testU) (SuccinctWhp.w0Whp testU)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN) (testTheta idx) p).val =
      1 := by
  set b := SuccinctWhp.bCharWhp testN
  have h0symm : (Cslib.BitString.equivFin b).symm ⟨0, Nat.two_pow_pos b⟩ = 0 :=
    (Cslib.BitString.equivFin b).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false b).symm)
  have htup : ∀ cs, Cslib.Probability.simpleTabTuple (testTheta idx).top cs =
      fun _ => ⟨0, Nat.two_pow_pos b⟩ := fun cs => by
    funext j
    unfold Cslib.Probability.simpleTabTuple Cslib.Probability.simpleTabEval
    have hsum : (∑ i : Fin (cTabKick 0 + 1),
        (Cslib.BitString.equivFin b).symm ((testTheta idx).top i j (cs i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [testTheta_top_zero, h0symm]
    rw [hsum]
    exact Fin.ext (Cslib.BitString.val_equivFin_false b)
  unfold BitPackedDoubleTabulation.evalSalted
  rw [htup]
  unfold Cslib.Probability.simpleTabEval
  let j0 : Fin (dTabKick 0) := ⟨0, by decide⟩
  have hsum : (∑ j : Fin (dTabKick 0),
      (Cslib.BitString.equivFin b).symm ((testTheta idx).bot j ⟨0, Nat.two_pow_pos b⟩)) =
      (Cslib.BitString.equivFin b).symm ((testTheta idx).bot j0 ⟨0, Nat.two_pow_pos b⟩) := by
    refine Finset.sum_eq_single j0 (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
    have hj0 : (testTheta idx).bot j ⟨0, Nat.two_pow_pos b⟩ = ⟨0, Nat.two_pow_pos b⟩ :=
      Fin.ext (by rw [testTheta_bot_at_zero, ite_eq_right (fun hv => hne (Fin.ext hv))])
    rw [hj0, h0symm]
  rw [hsum, Equiv.apply_symm_apply, testTheta_bot_at_zero]
  rfl

private theorem test_evalSingleSeed (idx : Fin 32) (salt xWord sOut : ℕ) (hs : 1 ≤ sOut) :
    evalSingleSeed 0 testU testN idx testTheta salt xWord sOut = 1 := by
  unfold evalSingleSeed
  dsimp only
  rw [test_evalSalted_val, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

private theorem test_evalFacSeed_ne_zero (xWord : ℕ) :
    evalFacSeed 0 testU testN testTheta xWord ≠ 0 := by
  have ⟨hb_ge, _, _⟩ := test_bChar_bounds
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp testN :=
    (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hbF_pos : 0 < SuccinctWhp.bWhp testN := by
    have hll := test_ll_bounds.2
    unfold SuccinctWhp.bWhp
    rw [test_logN]
    omega
  intro hzero
  have hbit := congrArg (fun n => n.testBit 0) hzero
  unfold evalFacSeed at hbit
  rw [dite_eq_left hs5] at hbit
  dsimp only at hbit
  rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb (by omega) _ _ hbF_pos] at hbit
  simp only [Nat.zero_div, show (0 : ℕ) < 5 by decide, ↓reduceDIte, Nat.zero_mod,
    test_evalSalted_val] at hbit
  exact Bool.noConfusion hbit

private theorem test_keyLe {u : ℕ} (hu : u < testU) :
    u ≤ (BitPackedDoubleTabulation.hpMaskM (mkQEnv 0 testU testW 2 testN 10).hp <<< 1) + 1 := by
  have hw0 : SuccinctWhp.w0Whp testU = bMinKick 0 + 2 := by
    unfold SuccinctWhp.w0Whp FeistelQuotient.keyBits
    rw [testU_eq_pow, Nat.clog_pow 2 _ Nat.one_lt_two]
    have := le_bMinKick 0
    omega
  have hsub : bMinKick 0 + 2 - 1 = bMinKick 0 + 1 := by omega
  dsimp only [mkQEnv]
  rw [BitPackedDoubleTabulation.hpMaskM_mk, hw0, hsub, Nat.shiftLeft_eq, pow_one]
  have hpow : testU = 2 ^ (bMinKick 0 + 1) * 2 := by
    rw [testU_eq_pow, Nat.pow_succ]
  have h1 : 1 ≤ 2 ^ (bMinKick 0 + 1) := Nat.two_pow_pos _
  omega

private theorem test_intraNREquiv_zero (pfx : ℕ) :
    (intraNREquiv 0 testU testN testTheta pfx ⟨0, Nat.two_pow_pos _⟩).val = 1 := by
  have hK_ge2 : 2 ≤ 2 ^ cubbyExp testN := by
    have ⟨hcf_ge, hcf_lt⟩ := test_cubbiesPerFac_bounds
    change 2 ≤ cubbySize testN
    omega
  have hhalf_pos : 1 ≤ nrHalfLow (cubbyExp testN) := by
    have := test_ll_bounds.1
    unfold nrHalfLow cubbyExp
    omega
  have h2low : 1 < 2 ^ nrHalfLow (cubbyExp testN) := Nat.one_lt_two_pow (by omega)
  have h3ll : 1 ≤ 3 * Dynamic.logLogFactor testN := by
    have := test_ll_bounds.1
    omega
  have hxor : ∀ (x y : Fin (2 ^ nrHalfHigh (cubbyExp testN))),
      (x ^^^ y).val = x.val ^^^ y.val :=
    fun x y => Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)
  have hblk_step : ∀ (r : Fin 7) (b : ℕ) (hb : b < 2),
      (nrBlockEquiv (cubbyExp testN) (intraNRBlocks 0 testU testN testTheta pfx r)
        ⟨b, hb.trans_le hK_ge2⟩).val = 1 - b := by
    intro r b hb
    have hsp : nrSplitEquiv (cubbyExp testN) ⟨b, hb.trans_le hK_ge2⟩ =
        (⟨b, hb.trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) := by
      apply Prod.ext <;> apply Fin.ext
      · change FeistelQuotient.keyLow _ b = b
        rw [FeistelQuotient.keyLow, Nat.mod_eq_of_lt (hb.trans_le h2low)]
      · change FeistelQuotient.keyQuotient _ b = 0
        rw [FeistelQuotient.keyQuotient, Nat.div_eq_of_lt (hb.trans_le h2low)]
    have hpair : nrPairBlock (intraNRBlocks 0 testU testN testTheta pfx r)
        (⟨b, hb.trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) =
        (⟨1 - b, (by omega : 1 - b < 2).trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) := by
      unfold nrPairBlock
      simp only [Equiv.trans_apply, FeistelPerm.feistelRightEquiv_apply,
        FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair]
      have hf0 : ((intraNRBlocks 0 testU testN testTheta pfx r).f₀
          ⟨b, hb.trans_le h2low⟩).val = 1 := test_evalSingleSeed _ _ _ _ h3ll
      have hf1 : ∀ y, ((intraNRBlocks 0 testU testN testTheta pfx r).f₁ y).val = 1 :=
        fun _ => test_evalSingleSeed _ _ _ _ h3ll
      have hf2 : ∀ x, ((intraNRBlocks 0 testU testN testTheta pfx r).f₂ x).val = 1 :=
        fun _ => test_evalSingleSeed _ _ _ _ h3ll
      apply Prod.ext <;> apply Fin.ext
      · simp only [FeistelPerm.val_feistelHead, hf1]
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · rw [hxor, hxor, hf0, hf2]
        dsimp only
        decide
    unfold nrBlockEquiv
    simp only [Equiv.permCongr_def, Equiv.trans_apply, Equiv.symm_symm, hsp, hpair]
    change 1 - b + 2 ^ nrHalfLow (cubbyExp testN) * 0 = 1 - b
    omega
  have h2K_pos : 0 < 2 ^ cubbyExp testN := Nat.two_pow_pos _
  have hiter : ∀ (t : ℕ) (ht : t ≤ 7),
      (nrComposedEquiv (cubbyExp testN) t
        (fun i => intraNRBlocks 0 testU testN testTheta pfx ⟨i.val, i.isLt.trans_le ht⟩)
        ⟨0, h2K_pos⟩).val = t % 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [nrComposedEquiv_zero, Equiv.refl_apply, Nat.zero_mod]
    | succ t ih =>
      intro ht
      rw [nrComposedEquiv_succ, Equiv.trans_apply]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hprev := ih (Nat.le_of_succ_le ht)
      have hfin : nrComposedEquiv (cubbyExp testN) t
          (fun i => intraNRBlocks 0 testU testN testTheta pfx
            ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩)
          ⟨0, h2K_pos⟩ = ⟨t % 2, (Nat.mod_lt t (by decide)).trans_le hK_ge2⟩ :=
        Fin.ext hprev
      rw [hfin, hblk_step ⟨t, ht⟩ (t % 2) (Nat.mod_lt t (by decide))]
      omega
  exact hiter 7 le_rfl

private theorem test_encode_wrap_coords :
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ek := encodeKey 0 testU testN testTheta uWrap
    ek.fac ≠ 0 ∧ ek.cLocal = 1 ∧ ek.bWrap = 1 ∧ ek.sPref = 1 ∧ ek.quot = 1 := by
  intro uWrap ek
  have ⟨hcf_ge, hcf_lt⟩ := test_cubbiesPerFac_bounds
  have hcf_pos : 0 < cubbiesPerFac testN := by omega
  have hK_pos : 0 < cubbySize testN := Nat.two_pow_pos _
  have h1ltK : 1 < cubbySize testN := by omega
  have hdiv_f : testWrapKeyVal >>> SuccinctWhp.bWhp testN =
      cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN) := by
    unfold testWrapKeyVal
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hmod_f : testWrapKeyVal &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 := by
    unfold testWrapKeyVal
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_right]
  have huCub : (testWrapKeyVal >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1) =
      cubbiesPerFac testN := by
    rw [hdiv_f]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) &&&
      (2 ^ cubbyExp testN - 1) = cubbiesPerFac testN
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) % cubbySize testN = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcf_lt]
  have huRest2 : (testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN =
      1 + cubbySize testN := by
    rw [hdiv_f, Nat.shiftRight_eq_div_pow]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) / cubbySize testN = _
    rw [Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hcf_lt, Nat.zero_add]
  have huSlot : ((testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&&
      (cubbySize testN - 1) = 1 := by
    rw [huRest2]
    change (1 + cubbySize testN) &&& (2 ^ cubbyExp testN - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (1 + cubbySize testN) % cubbySize testN = 1
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1ltK]
  have hquot : ((testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) >>>
      cubbyExp testN = 1 := by
    rw [huRest2, Nat.shiftRight_eq_div_pow]
    change (1 + cubbySize testN) / cubbySize testN = 1
    rw [Nat.add_div_right 1 hK_pos, Nat.div_eq_of_lt h1ltK]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ek, encodeKey, uWrap]
    rw [hmod_f, Nat.zero_xor]
    exact test_evalFacSeed_ne_zero _
  · dsimp only [ek, encodeKey, uWrap]
    rw [huCub, test_evalSingleSeed 1 0 _ _ (by have := test_bChar_bounds.1; omega),
      max_eq_right hcf_pos, Nat.mod_eq_of_lt (by omega : 1 < cubbiesPerFac testN),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [ek, encodeKey, uWrap]
    rw [huCub, max_eq_right hcf_pos, Nat.div_self hcf_pos]
  · dsimp only [ek, encodeKey, uWrap]
    refine (congrArg (fun x => (intraNREquiv 0 testU testN testTheta _ x).val) ?_).trans
      (test_intraNREquiv_zero _)
    apply Fin.ext
    dsimp only
    rw [huSlot, test_evalSingleSeed 2 0 _ (cubbyExp testN)
      (by have := test_ll_bounds.1; unfold cubbyExp; omega), Nat.xor_self, Nat.zero_mod]
  · dsimp only [ek, encodeKey, uWrap]
    exact hquot

/-- Concrete left-invertibility (`decodeKey_encodeKey`), injectivity (`encodeKey_injective`),
range validity (`valid_encodeKey`), non-degenerate coordinates (`fullQuotBits = 2 > 0`,
`0 < cubbyCapBits`, `fac ≠ 0`, `cLocal = 1`, `bWrap = 1`, `sPref = 1`, `quot = 1`), and non-zero
`evalAuxKey` outputs (`capHash = auxSub = bTag = z2Hash = 1`) on distinct keys. -/
theorem test_pure_roundtrip_and_aux :
    let u0 : Fin testU := ⟨0, by have := test_four_le_U; omega⟩
    let u1 : Fin testU := ⟨1, by have := test_four_le_U; omega⟩
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ekWrap := encodeKey 0 testU testN testTheta uWrap
    let auxWrap := evalAuxKey 0 testU 2 testN testTheta uWrap
    fullQuotBits testU testN = 2 ∧
    0 < cubbyCapBits 2 testN ∧
    (encodeKey 0 testU testN testTheta u0).Valid testU testN ∧
    (encodeKey 0 testU testN testTheta u1).Valid testU testN ∧
    ekWrap.Valid testU testN ∧
    ekWrap.fac ≠ 0 ∧ ekWrap.cLocal = 1 ∧ ekWrap.bWrap = 1 ∧ ekWrap.sPref = 1 ∧ ekWrap.quot = 1 ∧
    decodeKey 0 testU testN testTheta (encodeKey 0 testU testN testTheta u0) = 0 ∧
    decodeKey 0 testU testN testTheta (encodeKey 0 testU testN testTheta u1) = 1 ∧
    decodeKey 0 testU testN testTheta ekWrap = uWrap.val ∧
    encodeKey 0 testU testN testTheta u0 ≠ encodeKey 0 testU testN testTheta u1 ∧
    encodeKey 0 testU testN testTheta u1 ≠ ekWrap ∧
    encodeKey 0 testU testN testTheta u0 ≠ ekWrap ∧
    auxWrap = ⟨1, 1, 1, 1⟩ := by
  intro u0 u1 uWrap ekWrap auxWrap
  have hinj := encodeKey_injective 0 testU testN testTheta
  have hwrap_ge := testWrapKeyVal_ge_two
  have hcoords := test_encode_wrap_coords
  have haux : auxWrap = ⟨1, 1, 1, 1⟩ := by
    dsimp only [auxWrap, evalAuxKey]
    have hcap := test_cubbyCapBits_pos
    have hcub : 1 ≤ cubbyExp testN := by
      have := test_ll_bounds.1
      unfold cubbyExp
      omega
    have htag : 1 ≤ bChunk testN := by
      unfold bChunk
      omega
    have hbch : 1 ≤ SuccinctWhp.bCharWhp testN := by
      have := test_bChar_bounds.1
      omega
    rw [test_evalSingleSeed 24 _ _ _ hcap, test_evalSingleSeed 24 _ _ _ hcub,
      test_evalSingleSeed 24 _ _ _ htag, test_evalSingleSeed 24 _ _ _ hbch]
  refine ⟨test_fullQuotBits, test_cubbyCapBits_pos,
    valid_encodeKey le_rfl testN_le_testU testTheta u0,
    valid_encodeKey le_rfl testN_le_testU testTheta u1,
    valid_encodeKey le_rfl testN_le_testU testTheta uWrap,
    hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2.1, hcoords.2.2.2.2,
    decodeKey_encodeKey 0 testU testN testTheta u0,
    decodeKey_encodeKey 0 testU testN testTheta u1,
    decodeKey_encodeKey 0 testU testN testTheta uWrap,
    fun h => absurd (congrArg Fin.val (hinj h)) (by decide),
    fun h => by
      have hv := congrArg Fin.val (hinj h)
      dsimp only [u1, uWrap] at hv
      omega,
    fun h => by
      have hv := congrArg Fin.val (hinj h)
      dsimp only [u0, uWrap] at hv
      omega,
    haux⟩

/-- Concrete `Memory.FramedTriple` specifications, `fits_encQEnv`, and exact `O_c(1)` memory
charges on the non-degenerate `U > n_max`, `k = 2`, non-zero hash-table wrap-boundary key. -/
theorem test_prog_specs_and_costs :
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ekWrap := encodeKey 0 testU testN testTheta uWrap
    (∀ j, Fits testW (encQEnv (mkQEnv 0 testU testW 2 testN 10) j)) ∧
    Memory.FramedTriple testW testState (evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val)
      (4 * singleEvalCost 0) ∅ (fun r t => r = ⟨1, 1, 1, 1⟩ ∧ t = testState) ∧
    Memory.FramedTriple testW testState (encodeKeyProg 0 testU testW 2 testN 10 uWrap.val)
      (28 * singleEvalCost 0) ∅ (fun r t => r = ekWrap ∧ t = testState) ∧
    Memory.FramedTriple testW testState (decodeKeyProg 0 testU testW 2 testN 10 ekWrap)
      (28 * singleEvalCost 0) ∅ (fun r t => r = uWrap.val ∧ t = testState) ∧
    memoryCost (evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val) testState =
      4 * singleEvalCost 0 ∧
    memoryCost (encodeKeyProg 0 testU testW 2 testN 10 uWrap.val) testState =
      28 * singleEvalCost 0 ∧
    memoryCost (decodeKeyProg 0 testU testW 2 testN 10 ekWrap) testState =
      28 * singleEvalCost 0 ∧
    0 < singleEvalCost 0 := by
  intro uWrap ekWrap
  have hauxEq : evalAuxKey 0 testU 2 testN testTheta uWrap = ⟨1, 1, 1, 1⟩ :=
    test_pure_roundtrip_and_aux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have haux := evalAuxKeyProg_spec test_witness test_seedRep le_rfl uWrap
  have hdec := decodeKeyProg_spec test_witness test_seedRep le_rfl
    (valid_encodeKey le_rfl testN_le_testU testTheta uWrap)
  have hrt : decodeKey 0 testU testN testTheta ekWrap = uWrap.val :=
    decodeKey_encodeKey 0 testU testN testTheta uWrap
  refine ⟨fits_encQEnv le_rfl testN_lt_pow testN_le_testU testU_lt_pow.le test_fit32,
    haux.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hauxEq, ht⟩,
    encodeKeyProg_spec test_witness test_seedRep le_rfl uWrap,
    hdec.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hrt, ht⟩,
    memoryCost_evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val testState,
    memoryCost_encodeKeyProg 0 testU testW 2 testN 10 uWrap.val testState,
    memoryCost_decodeKeyProg 0 testU testW 2 testN 10 ekWrap testState,
    by unfold singleEvalCost; omega⟩

private theorem test_encEncodedKey_fits {ek : EncodedKey} (hval : ek.Valid testU testN) :
    ∀ j, Fits testW (encEncodedKey ek j) := by
  obtain ⟨hfac, hcLoc, hbW, hsP, hq⟩ := hval
  have h2Fit : Fits testW 2 := (by decide : 2 < 2 ^ 66).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (by unfold testW; have := le_bMinKick 0; omega))
  have h4Fit : Fits testW 4 := (by decide : 4 < 2 ^ 66).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (by unfold testW; have := le_bMinKick 0; omega))
  have hfacW : Fits testW ek.fac := by
    have hle : SuccinctWhp.bWhp testN ≤ Nat.log 2 testN := by
      unfold SuccinctWhp.bWhp
      omega
    exact hfac.trans_le ((Nat.pow_le_pow_right two_pos hle).trans
      ((Nat.pow_log_le_self 2 (Nat.two_pow_pos _).ne').trans testN_lt_pow.le))
  have hcfW : Fits testW ek.cLocal := by
    have hle : cubbiesPerFac testN ≤ testN := by
      unfold cubbiesPerFac
      exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
    exact (hcLoc.trans_le hle).trans testN_lt_pow
  have hsPW : Fits testW ek.sPref := by
    have h6 : cubbyExp testN < testW := by
      have := test_ll_bounds.2
      unfold cubbyExp testW
      omega
    exact hsP.trans (Nat.pow_lt_pow_right Nat.one_lt_two h6)
  have hqW : Fits testW ek.quot := by
    rw [test_fullQuotBits] at hq
    exact hq.trans h4Fit
  exact encEncodedKey_fits hfacW hcfW (hbW.trans h2Fit) hsPW hqW

private theorem runEmittedNonZero {α β : Type} {f : α → Memory.Prog β} {inN outN : ℕ}
    {encIn : α ↪ (Fin inN → ℕ)} {encOut : β ↪ (Fin outN → ℕ)}
    {P : ℕ → α → Memory.State → Prop}
    (cert : Realizes .exact f encIn encOut P (fun _ _ => 0))
    (dArg : α) (cost : ℕ) (resVal : β) (outIdx : Fin outN)
    (hEncFit : ∀ j, Fits testW (encIn dArg j))
    (hpre : P testW dArg testState)
    (hft : Memory.FramedTriple testW testState (f dArg) cost ∅
      fun r t => r = resVal ∧ t = testState)
    (hcost : memoryCost (f dArg) testState = cost)
    (hneOut : encOut resVal outIdx ≠ 0) :
    ∃ (r C : ℕ) (frontier : Fin r) (outReg : Fin outN → Fin r)
      (code : Code .exact r) (x y : Data r),
      ¬code.ReadsWidth ∧
      ExecWithin testW code x y (C * (cost + 1)) ∧
      memoryState frontier y = testState ∧
      (∀ j : Fin outN, y.regs (outReg j) = encOut resVal j) ∧
      y ≠ x := by
  obtain ⟨r, C, frontier, src, res, code, hnw, hkl, hsrc, hres, hrun⟩ :=
    exists_emitted_not_readsWidth cert
  let x : Data r :=
    { regs := fun i =>
        if h : i.val < inN then encIn dArg ⟨i.val, h⟩
        else if i = frontier then testState.frontier
        else 0
      mem := testState.mem }
  have hxf : x.regs frontier = testState.frontier := by
    dsimp only [x]
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  have hstX : memoryState frontier x = testState := Memory.State.ext rfl hxf
  have hxBdd : x.Bounded testW := by
    refine ⟨fun i => ?_, testMem_fits⟩
    dsimp only [x]
    split_ifs with hIn hFr
    · exact hEncFit ⟨i.val, hIn⟩
    · exact test_fit32
    · exact Nat.two_pow_pos testW
  have hsrcEq : x.regs ∘ src = encIn dArg := by
    funext i
    dsimp only [Function.comp_apply, x]
    rw [dite_eq_left (by rw [hsrc i]; exact i.isLt)]
    exact congrArg (encIn dArg) (Fin.ext (hsrc i))
  obtain ⟨y, hex, hst, hout⟩ := hrun testW dArg x hxBdd hsrcEq
    (hstX.symm ▸ hpre) (hstX.symm ▸ hft.validHistory)
  have hpost := hft.post
  have houtEq : ∀ j : Fin outN, y.regs (res j) = encOut resVal j := fun j => by
    have hj := hout j
    rw [hstX, hpost.1] at hj
    exact hj
  have hne : y ≠ x := by
    intro heq
    have hxOut : x.regs (res outIdx) = 0 := by
      dsimp only [x]
      have h1 : ¬((res outIdx).val < inN) := by rw [hres outIdx]; omega
      have h2 : res outIdx ≠ frontier := fun hf => by
        have := congrArg Fin.val hf
        rw [hres outIdx] at this
        have := outIdx.isLt
        omega
      rw [dite_eq_right h1, ite_eq_right h2]
    exact hneOut ((houtEq outIdx).symm.trans (by rw [heq, hxOut]))
  refine ⟨r, C, frontier, res, code, x, y, hnw, ?_, ?_, houtEq, hne⟩
  · rw [hstX, hcost, Nat.add_zero] at hex
    exact hex
  · rw [hst, hstX]
    exact hpost.2

/-- End-to-end width-free Word-RAM realization check via
`KickTreeTestSupport.exists_emitted_not_readsWidth` for `evalAuxKeyGenProg`, `encodeKeyGenProg`,
and `decodeKeyGenProg` on the non-degenerate `U > n_max`, `k = 2`, non-zero hash-table
wrap-boundary witness (`bWrap = 1`, `cLocal = 1`, `sPref = 1`, `quot = 1`, `capHash = 1`),
verifying `¬ReadsWidth`, read-only state preservation, decoded outputs, and `y ≠ x`. -/
theorem test_realizes_endToEnd :
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ekWrap := encodeKey 0 testU testN testTheta uWrap
    (∃ (r C : ℕ) (frontier : Fin r) (outReg : Fin 4 → Fin r)
      (code : Code .exact r) (x y : Data r),
      ¬code.ReadsWidth ∧
      ExecWithin testW code x y (C * (4 * singleEvalCost 0 + 1)) ∧
      memoryState frontier y = testState ∧
      (∀ j, y.regs (outReg j) = encAuxKeyHashes ⟨1, 1, 1, 1⟩ j) ∧
      y ≠ x) ∧
    (∃ (r C : ℕ) (frontier : Fin r) (outReg : Fin 5 → Fin r)
      (code : Code .exact r) (x y : Data r),
      ¬code.ReadsWidth ∧
      ExecWithin testW code x y (C * (28 * singleEvalCost 0 + 1)) ∧
      memoryState frontier y = testState ∧
      (∀ j, y.regs (outReg j) = encEncodedKey ekWrap j) ∧
      y ≠ x) ∧
    (∃ (r C : ℕ) (frontier : Fin r) (outReg : Fin 1 → Fin r)
      (code : Code .exact r) (x y : Data r),
      ¬code.ReadsWidth ∧
      ExecWithin testW code x y (C * (28 * singleEvalCost 0 + 1)) ∧
      memoryState frontier y = testState ∧
      (∀ j, y.regs (outReg j) = wordWords uWrap.val j) ∧
      y ≠ x) := by
  intro uWrap ekWrap
  let qenv := mkQEnv 0 testU testW 2 testN 10
  have hqEnv : QuotientEnv testW qenv testState :=
    quotientEnv_of_seedPrefixRep le_rfl testN_lt_pow testN_le_testU testU_lt_pow.le
      test_fit32 test_seedRep
  have hqFit := fits_encQEnv (k := 2) le_rfl testN_lt_pow testN_le_testU testU_lt_pow.le test_fit32
  have huWrapFit : Fits testW uWrap.val := uWrap.isLt.trans testU_lt_pow
  have hEncWrapFit : ∀ j, Fits testW (appendWords encQEnv wordWords (qenv, uWrap.val) j) :=
    fits_appendWords encQEnv wordWords hqFit (fun _ => huWrapFit)
  have hValWrap := valid_encodeKey le_rfl testN_le_testU testTheta uWrap
  have hEkWrapFit : ∀ j, Fits testW (appendWords encQEnv encEncodedKey (qenv, ekWrap) j) :=
    fits_appendWords encQEnv encEncodedKey hqFit (test_encEncodedKey_fits hValWrap)
  have hSpecs := test_prog_specs_and_costs
  have hCoords := test_encode_wrap_coords
  have hAuxRun := runEmittedNonZero realizes_evalAuxKeyGen (qenv, uWrap.val)
    (4 * singleEvalCost 0) ⟨1, 1, 1, 1⟩ (0 : Fin 4) hEncWrapFit
    ⟨hqEnv, test_keyLe uWrap.isLt⟩ hSpecs.2.1
    (memoryCost_evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val testState)
    (by rw [encAuxKeyHashes_coord_0]; decide)
  have hEncRun := runEmittedNonZero realizes_encodeKeyGen (qenv, uWrap.val)
    (28 * singleEvalCost 0) ekWrap (2 : Fin 5) hEncWrapFit
    ⟨hqEnv, test_keyLe uWrap.isLt⟩ hSpecs.2.2.1
    (memoryCost_encodeKeyProg 0 testU testW 2 testN 10 uWrap.val testState)
    (by rw [encEncodedKey_coord_2]; dsimp only [ekWrap]; rw [hCoords.2.2.1]; decide)
  have huWrapPos : uWrap.val ≠ 0 := by
    have := testWrapKeyVal_ge_two
    change testWrapKeyVal ≠ 0
    omega
  have hDecRun := runEmittedNonZero realizes_decodeKeyGen (qenv, ekWrap)
    (28 * singleEvalCost 0) uWrap.val (0 : Fin 1) hEkWrapFit
    ⟨0, testU, 2, testN, 10, test_witness, hValWrap⟩ hSpecs.2.2.2.1
    (memoryCost_decodeKeyProg 0 testU testW 2 testN 10 ekWrap testState)
    huWrapPos
  exact ⟨hAuxRun, hEncRun, hDecRun⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode

end
