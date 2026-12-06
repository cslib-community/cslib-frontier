/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode
import CslibFrontier.DataStructure.BallsToSlots.KickTree
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.Linarith

/-!
# Framed Spec, Auxiliary Hash, and Native Word-RAM Realization Tests for `QuotientCodeProg`

Plain-import (`public import`, no `import all`) tests reusing the concrete large-regime constants
and `testTheta` / `testWrapKeyVal` wrap-boundary key from `KickTreeQuotientCode` to exercise:
1. Auxiliary hash evaluation (`evalAuxKey = ⟨1, 1, 1, 1⟩` with `0 < cubbyCapBits 2 testN`).
2. Uniform width-free (`¬ReadsWidth`) end-to-end Word-RAM execution (`ExecWithin`) over
   `QuotientWitness`, `SeedPrefixRep`, and `Memory.FramedTriple`, checking read-only state
   preservation, decoded non-zero output registers, and `y ≠ x` (`[.halt]` rejection) for all
   three compiled routines (`realizes_evalAuxKeyGen`, `realizes_encodeKeyGen`,
   `realizes_decodeKeyGen`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCodeProg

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
open CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode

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

/-- Concrete memory state at `base = 10` with frontier covering the active 32-seed window. -/
@[expose] def testState : Memory.State where
  mem := testMem
  frontier := 10 + headerWords + 32 * seedSpace 0 testW testN

private theorem testW_pos : 0 < testW := by
  unfold testW
  omega

private theorem testN_lt_pow : testN < 2 ^ testW :=
  Nat.pow_lt_pow_right Nat.one_lt_two (by
    unfold testW
    omega)

private theorem testU_eq_pow : testU = 2 ^ (bMinKick 0 + 2) := by
  unfold testU testN kickThreshold
  rw [Nat.pow_add, Nat.mul_comm]

private theorem testU_lt_pow : testU < 2 ^ testW := by
  rw [testU_eq_pow]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by
    unfold testW
    omega)

private theorem testN_le_testU : testN ≤ testU := by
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

private theorem test_fullQuotBits : fullQuotBits testU testN = 2 :=
  test_encode_wrap_coords.1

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

private theorem testWrapKeyVal_ge_two : 2 ≤ testWrapKeyVal := by
  have h1 : 1 ≤ 2 ^ SuccinctWhp.bWhp testN := Nat.two_pow_pos _
  have h2 : 1 ≤ cubbySize testN := Nat.two_pow_pos _
  have h3 : 2 ≤ cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN) := by nlinarith
  unfold testWrapKeyVal
  exact h3.trans (Nat.le_mul_of_pos_left _ h1)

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

private def testThetaMem : KickSeedPrefix 0 testU testN 32 :=
  extractSeedPrefix 10 0 testU testW testN 32 testMem

private theorem test_seedRepMem :
    SeedPrefixRep 10 0 testU testW testN 32 testThetaMem testState.mem := by
  intro idx
  refine BitPackedDoubleTabulation.seedRep_extractSeed ?_
  have hob := testOffBot_bounds
  have h0 : testMem (seedBase 0 testW testN 10 idx.val) = 0 :=
    testMem_eq_zero_of_ne le_rfl (by omega) (by omega)
  change testMem (seedBase 0 testW testN 10 idx.val) < 2 ^ (SuccinctWhp.w0Whp testU - 1)
  rw [h0]
  exact Nat.two_pow_pos _

private theorem testThetaMem_top_zero (idx : Fin 32)
    (i : Fin (cTabKick 0 + 1)) (j : Fin (dTabKick 0)) (ch : Fin (2 ^ SuccinctWhp.bCharWhp testN)) :
    (testThetaMem idx).top i j ch = ⟨0, Nat.two_pow_pos _⟩ := by
  have hrep := test_seedRepMem idx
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

private theorem testThetaMem_bot_eq (idx : Fin 32)
    (j : Fin (dTabKick 0)) (ch : Fin (2 ^ SuccinctWhp.bCharWhp testN)) :
    (testThetaMem idx).bot j ch = (testTheta idx).bot j ch := by
  have ⟨hb_ge, hb_lt, _⟩ := test_bChar_bounds
  have hrep := test_seedRepMem idx
  apply Fin.ext
  rw [← hrep.2.2 j ch]
  change readPacked (seedBase 0 testW testN 10 idx.val + testOffBot) (SuccinctWhp.bCharWhp testN)
    testW testMem (j.val * 2 ^ SuccinctWhp.bCharWhp testN + ch.val) =
    if j.val = 0 ∧ ch.val = 0 then 1 % 2 ^ SuccinctWhp.bCharWhp testN else 0
  have hflat_lt : j.val * 2 ^ SuccinctWhp.bCharWhp testN + ch.val <
      BitPackedDoubleTabulation.botEntries (dTabKick 0) (SuccinctWhp.bCharWhp testN) := by
    have h1 : j.val * 2 ^ SuccinctWhp.bCharWhp testN + 2 ^ SuccinctWhp.bCharWhp testN ≤
        dTabKick 0 * 2 ^ SuccinctWhp.bCharWhp testN := by
      have hj := j.isLt
      nlinarith
    have hch := ch.isLt
    unfold BitPackedDoubleTabulation.botEntries
    omega
  have hwlt := wordOffset_add_one_lt_packedWords
    (k := SuccinctWhp.bCharWhp testN) testW_pos hflat_lt
  have hsp_eq : seedSpace 0 testW testN = testOffBot +
      packedWords (BitPackedDoubleTabulation.botEntries (dTabKick 0)
        (SuccinctWhp.bCharWhp testN)) (SuccinctWhp.bCharWhp testN) testW := by
    unfold seedSpace BitPackedDoubleTabulation.space testOffBot BitPackedDoubleTabulation.offBot
      BitPackedDoubleTabulation.botWords
    omega
  by_cases hjc : j.val = 0 ∧ ch.val = 0
  · rw [ite_eq_left hjc, hjc.1, hjc.2, Nat.zero_mul, Nat.add_zero]
    unfold readPacked readBitSlice wordOffset bitOffset
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
      min_eq_left hb_lt.le, Nat.sub_self, pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
      Nat.xor_zero, Nat.shiftRight_zero, testMem_offBot idx.isLt, Nat.and_two_pow_sub_one_eq_mod]
  · rw [ite_eq_right hjc]
    set m := j.val * 2 ^ SuccinctWhp.bCharWhp testN + ch.val
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hchpos : 0 < ch.val := Nat.pos_of_ne_zero fun h => hjc ⟨hj0, h⟩
        dsimp only [m]
        omega
      · have h2p : 0 < 2 ^ SuccinctWhp.bCharWhp testN := Nat.two_pow_pos _
        dsimp only [m]
        nlinarith
    rcases Nat.eq_zero_or_pos (wordOffset (SuccinctWhp.bCharWhp testN) testW m) with hwo0 | hwo1
    · have hmb_lt : m * SuccinctWhp.bCharWhp testN < testW := by
        have hdiv : (m * SuccinctWhp.bCharWhp testN) / testW = 0 := by
          rw [← wordOffset_eq_mul_div testW_pos]
          exact hwo0
        exact Nat.lt_of_div_eq_zero testW_pos hdiv
      have hbo_ge :
          SuccinctWhp.bCharWhp testN ≤ bitOffset (SuccinctWhp.bCharWhp testN) testW m := by
        rw [bitOffset_eq_mul_mod, Nat.mod_eq_of_lt hmb_lt]
        exact Nat.le_mul_of_pos_left _ hm_pos
      have hm1 : testMem (seedBase 0 testW testN 10 idx.val + testOffBot + 1) = 0 :=
        testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega)
      unfold readPacked readBitSlice
      rw [hwo0, Nat.add_zero, testMem_offBot idx.isLt, hm1]
      have hsr : 1 >>> bitOffset (SuccinctWhp.bCharWhp testN) testW m = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp only [hsr, Nat.zero_and, Nat.zero_shiftRight, Nat.zero_shiftLeft, Nat.xor_zero]
    · exact readPacked_zero
        (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))
        (testMem_eq_zero_of_ne (idx := idx.val) (by omega) (by omega) (by omega))

private theorem testTheta_eq : testThetaMem = testTheta := by
  funext idx
  have hrep := test_seedRepMem idx
  have h0 : testMem (seedBase 0 testW testN 10 idx.val) = 0 := by
    have hob := testOffBot_bounds
    exact testMem_eq_zero_of_ne le_rfl (by omega) (by omega)
  apply Prod.ext
  · apply Fin.ext
    dsimp only [testState] at hrep
    rw [← hrep.1, h0]
    rfl
  · apply Prod.ext
    · funext i j ch
      exact testThetaMem_top_zero idx i j ch
    · funext j ch
      exact testThetaMem_bot_eq idx j ch

private theorem test_seedRep : SeedPrefixRep 10 0 testU testW testN 32 testTheta testState.mem :=
  testTheta_eq ▸ test_seedRepMem

private theorem test_witness :
    QuotientWitness testW 0 testU 2 testN 10 (mkQEnv 0 testU testW 2 testN 10) testState :=
  quotientWitness_of_seedPrefixRep le_rfl testN_lt_pow testN_le_testU testU_lt_pow.le
    test_fit32 test_seedRep

private theorem testTheta_top_zero (idx : Fin 32)
    (i : Fin (cTabKick 0 + 1)) (j : Fin (dTabKick 0)) (ch : Fin (2 ^ SuccinctWhp.bCharWhp testN)) :
    (testTheta idx).top i j ch = ⟨0, Nat.two_pow_pos _⟩ :=
  testTheta_eq ▸ testThetaMem_top_zero idx i j ch

private theorem testTheta_bot_at_zero (idx : Fin 32) (j : Fin (dTabKick 0)) :
    ((testTheta idx).bot j ⟨0, Nat.two_pow_pos _⟩).val = if j.val = 0 then 1 else 0 := by
  rw [← testTheta_eq, testThetaMem_bot_eq]
  have ⟨hb_ge, _, _⟩ := test_bChar_bounds
  have hmod : 1 % 2 ^ SuccinctWhp.bCharWhp testN = 1 :=
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  dsimp only [testTheta]
  by_cases hj : j.val = 0
  · simp [hj, hmod]
  · simp [hj]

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

/-- Concrete non-zero auxiliary hash outputs (`capHash = auxSub = bTag = z2Hash = 1`) and
`0 < cubbyCapBits 2 testN` on the wrap-boundary key `testWrapKeyVal`. -/
theorem test_evalAuxKey_and_caps :
    0 < cubbyCapBits 2 testN ∧
    evalAuxKey 0 testU 2 testN testTheta ⟨testWrapKeyVal, testWrapKey_lt_U⟩ = ⟨1, 1, 1, 1⟩ := by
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
  refine ⟨hcap, ?_⟩
  unfold evalAuxKey
  rw [test_evalSingleSeed 24 _ _ _ hcap, test_evalSingleSeed 24 _ _ _ hcub,
    test_evalSingleSeed 24 _ _ _ htag, test_evalSingleSeed 24 _ _ _ hbch]

private theorem test_prog_specs :
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ekWrap := encodeKey 0 testU testN testTheta uWrap
    Memory.FramedTriple testW testState (evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val)
      (4 * singleEvalCost 0) ∅ (fun r t => r = ⟨1, 1, 1, 1⟩ ∧ t = testState) ∧
    Memory.FramedTriple testW testState (encodeKeyProg 0 testU testW 2 testN 10 uWrap.val)
      (28 * singleEvalCost 0) ∅ (fun r t => r = ekWrap ∧ t = testState) ∧
    Memory.FramedTriple testW testState (decodeKeyProg 0 testU testW 2 testN 10 ekWrap)
      (28 * singleEvalCost 0) ∅ (fun r t => r = uWrap.val ∧ t = testState) := by
  intro uWrap ekWrap
  have hauxEq : evalAuxKey 0 testU 2 testN testTheta uWrap = ⟨1, 1, 1, 1⟩ :=
    test_evalAuxKey_and_caps.2
  have haux := evalAuxKeyProg_spec test_witness test_seedRep le_rfl uWrap
  have hdec := decodeKeyProg_spec test_witness test_seedRep le_rfl
    (valid_encodeKey le_rfl testTheta uWrap)
  have hrt : decodeKey 0 testU testN testTheta ekWrap = uWrap.val :=
    decodeKey_encodeKey 0 testU testN testTheta uWrap
  exact ⟨haux.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hauxEq, ht⟩,
    encodeKeyProg_spec test_witness test_seedRep le_rfl uWrap,
    hdec.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans hrt, ht⟩⟩

private theorem test_encEncodedKey_fits {ek : EncodedKey} (hval : ek.Valid testU testN) :
    ∀ j, Fits testW (encEncodedKey ek j) := by
  obtain ⟨hfac, hcLoc, hbW, hsP, hq⟩ := hval
  have hbm := le_bMinKick 0
  have h2Fit : Fits testW 2 := (by decide : 2 < 2 ^ 66).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (by
      unfold testW
      omega))
  have h4Fit : Fits testW 4 := (by decide : 4 < 2 ^ 66).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (by
      unfold testW
      omega))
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
  obtain ⟨n, C, emit, hspec⟩ := cert
  let r := inN + (outN + n + 1) + 1
  let frontier : Fin r := ⟨inN + (outN + n + 1), by omega⟩
  let src : Fin inN → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (outN + n + 1) → Fin r := fun j => ⟨inN + j.val, by omega⟩
  let res : Fin outN → Fin r := fun j => tmp (Fin.castAdd (n + 1) j)
  let code := emit frontier src tmp
  have hinj : Function.Injective tmp := fun j₁ j₂ heq =>
    Fin.ext (by
      have h := congrArg Fin.val heq
      dsimp only [tmp] at h
      omega)
  have hdisj : ∀ i j, src i ≠ tmp j := fun i j heq => by
    have h := congrArg Fin.val heq
    dsimp only [src, tmp] at h
    omega
  have htf : ∀ j, tmp j ≠ frontier := fun j heq => by
    have h := congrArg Fin.val heq
    dsimp only [tmp, frontier] at h
    omega
  have hsf : ∀ i, src i ≠ frontier := fun i heq => by
    have h := congrArg Fin.val heq
    dsimp only [src, frontier] at h
    omega
  obtain ⟨hnw, hrun⟩ := hspec frontier src tmp hinj hdisj htf hsf
  let x := mkTestData frontier testState.frontier (encIn dArg) testState.mem
  have hxf : x.regs frontier = testState.frontier := by
    dsimp only [x, mkTestData, frontier]
    rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), ite_eq_left rfl]
  have hstX : memoryState frontier x = testState := Memory.State.ext rfl hxf
  have hxBdd : x.Bounded testW := by
    refine ⟨fun i => ?_, testMem_fits⟩
    dsimp only [x, mkTestData]
    split_ifs with hIn hFr
    · exact hEncFit ⟨i.val, hIn⟩
    · exact test_fit32
    · exact Nat.two_pow_pos testW
  have hsrcEq : x.regs ∘ src = encIn dArg := by
    funext i
    dsimp only [Function.comp_apply, x, mkTestData, src]
    rw [dite_eq_left i.isLt]
  obtain ⟨y, hex, hst, hout, _⟩ := hrun testW dArg x hxBdd hsrcEq
    (hstX.symm ▸ hpre) (hstX.symm ▸ hft.validHistory)
  have hpost := hft.post
  have houtEq : ∀ j : Fin outN, y.regs (res j) = encOut resVal j := fun j => by
    have hj := hout j
    rw [hstX, hpost.1] at hj
    exact hj
  have hne : y ≠ x := by
    intro heq
    have hxOut : x.regs (res outIdx) = 0 := by
      have hout_lt := outIdx.isLt
      dsimp only [x, mkTestData, res, tmp, frontier]
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_right (Fin.ne_of_val_ne (show inN + outIdx.val ≠ inN + (outN + n + 1) by omega))]
    exact hneOut ((houtEq outIdx).symm.trans (by rw [heq, hxOut]))
  refine ⟨r, C, frontier, res, code, x, y, hnw, ?_, ?_, houtEq, hne⟩
  · rw [hstX, hcost, Nat.add_zero] at hex
    exact hex
  · rw [hst, hstX]
    exact hpost.2

/-- End-to-end width-free Word-RAM realization check for `evalAuxKeyGenProg`, `encodeKeyGenProg`,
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
  have hValWrap := valid_encodeKey le_rfl testTheta uWrap
  have hEkWrapFit : ∀ j, Fits testW (appendWords encQEnv encEncodedKey (qenv, ekWrap) j) :=
    fits_appendWords encQEnv encEncodedKey hqFit (test_encEncodedKey_fits hValWrap)
  have hSpecs := test_prog_specs
  have hCoords := test_encode_wrap_coords
  have hAuxRun := runEmittedNonZero realizes_evalAuxKeyGen (qenv, uWrap.val)
    (4 * singleEvalCost 0) ⟨1, 1, 1, 1⟩ (0 : Fin 4) hEncWrapFit
    ⟨hqEnv, test_keyLe uWrap.isLt⟩ hSpecs.1
    (memoryCost_evalAuxKeyProg 0 testU testW 2 testN 10 uWrap.val testState)
    (by
      rw [encAuxKeyHashes_coord_0]
      decide)
  have hEncRun := runEmittedNonZero realizes_encodeKeyGen (qenv, uWrap.val)
    (28 * singleEvalCost 0) ekWrap (2 : Fin 5) hEncWrapFit
    ⟨hqEnv, test_keyLe uWrap.isLt⟩ hSpecs.2.1
    (memoryCost_encodeKeyProg 0 testU testW 2 testN 10 uWrap.val testState)
    (by
      rw [encEncodedKey_coord_2]
      dsimp only [ekWrap]
      rw [hCoords.2.2.2.2.1]
      decide)
  have huWrapPos : uWrap.val ≠ 0 := by
    have := testWrapKeyVal_ge_two
    change testWrapKeyVal ≠ 0
    omega
  have hDecRun := runEmittedNonZero realizes_decodeKeyGen (qenv, ekWrap)
    (28 * singleEvalCost 0) uWrap.val (0 : Fin 1) hEkWrapFit
    ⟨0, testU, 2, testN, 10, test_witness, hValWrap⟩ hSpecs.2.2
    (memoryCost_decodeKeyProg 0 testU testW 2 testN 10 ekWrap testState)
    huWrapPos
  exact ⟨hAuxRun, hEncRun, hDecRun⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCodeProg

end
