/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedBundleProg

/-!
# Concrete Boundary and Uniform Resampling Tests for `KickTree/Params` and `SeedBundleProg`

Exercises:
1. Non-vacuous regime boundary separation of `activeParams` (`n_max = kickThreshold 0 - 1` vs
   `n_max = kickThreshold 0`) and `totalSpace_activeParams_le_kickTreeWords`, together with a joint
   large-regime non-vacuity witness at `c = 0`, `n_max = U = kickThreshold 0`, `V = 64`, `k = 1`,
   `w = bMinKick 0 + spaceConst 0 + 64`, `base = 10` proving
   `Fits w (base + totalSpace (largeParams ...))`,
   `Fits w (base + headerWords + hashTotalWords ...)`, `two_mul_doubleTabCodeBound_kick_le`, and
   instantiating `resampleWindowCode_execRand`, `resampleWindow_cost_le`, and `mul_seedSpace_le` at
   both `k = numHashSeeds 0` and `k = 32`.
2. Plain-import width-independence (`¬ReadsWidth`, `¬(code.program out).ReadsWidth`), constant
   positive structured size (`size = 25`), and non-`[.halt]` compilation checks for
   `resampleWindowCode` at `k = numHashSeeds 0`, `k = 32`, and an independent parameter tuple.
3. Concrete 64-bit uniform seed-resampling checks (`c = 0`, `U = 256`, `w = 64`, `n_max = 16`,
   `base = 10`, verifying `SuccinctWhp.w0Whp 256 = 8` and `SuccinctWhp.bCharWhp 16 = 1`) for
   `resampleWindowCode` at both `k = numHashSeeds 0` and `k = 32` with boundary memory sentinels,
   seed-32 preservation, and `SeedPrefixRep.congr_mem`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedBundle

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability

/-- Initial `Data 15` state at `base = 10` with sentinel words `777`, `888`, `555`, and `999`. -/
@[expose] def testInitData : Data 15 where
  regs := fun r => if r = 0 then 10 else 0
  mem := fun a =>
    if a = 0 then 777
    else if a = 10 + headerWords - 1 then 888
    else if a = seedBase 0 64 16 10 32 then 555
    else if a = 10 + headerWords + hashTotalWords 0 64 16 then 999
    else 0

private theorem test_header_lt :
    0 < 10 + headerWords ∧ 10 + headerWords - 1 < 10 + headerWords := by
  unfold headerWords
  decide

private theorem testInitData_bounded : testInitData.Bounded 64 := by
  refine ⟨fun r => ?_, fun a => ?_⟩
  · dsimp only [testInitData]
    split_ifs <;> decide
  · dsimp only [testInitData]
    split_ifs <;> decide

private theorem test_bCharWhp_16 : SuccinctWhp.bCharWhp 16 = 1 := by
  unfold SuccinctWhp.bCharWhp
  have h16 : (16 : ℕ) = 2 ^ 4 := by decide
  rw [h16, Nat.log_pow Nat.one_lt_two]

private theorem test_fit_allSeeds : Fits 64 (10 + headerWords + hashTotalWords 0 64 16) := by
  have hsp_le : seedSpace 0 64 16 ≤ 4000000 := by
    unfold seedSpace
    rw [test_bCharWhp_16]
    have hle := BitPackedDoubleTabulation.space_le 64 (cTabKick 0) (dTabKick 0) 1 1
    have hnum : (BitPackedDoubleTabulation.topEntries (cTabKick 0) (dTabKick 0) 1 * 1 +
        BitPackedDoubleTabulation.botEntries (dTabKick 0) 1 * 1 + 64 - 1) / 64 + 6 ≤
        4000000 := by
      decide
    exact hle.trans hnum
  have hnum_seeds : numHashSeeds 0 = 3244 := by decide
  change 10 + headerWords + numHashSeeds 0 * seedSpace 0 64 16 < 2 ^ 64
  rw [hnum_seeds]
  unfold headerWords
  have hmul : 3244 * seedSpace 0 64 16 ≤ 3244 * 4000000 := Nat.mul_le_mul_left 3244 hsp_le
  have hpow : 10 + 64 + 3244 * 4000000 < 2 ^ 64 := by decide
  omega

private theorem test_fit_first32 : Fits 64 (10 + headerWords + 32 * seedSpace 0 64 16) :=
  test_fit_allSeeds.of_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 0))) _)

private theorem thirtyTwo_mul_seedSpace_lt_hashTotalWords :
    32 * seedSpace 0 64 16 < hashTotalWords 0 64 16 := by
  have hsp_pos : 0 < seedSpace 0 64 16 := BitPackedDoubleTabulation.space_pos _ _ _ _ _
  have h64 := sixtyFour_le_numHashSeeds 0
  unfold hashTotalWords
  exact Nat.mul_lt_mul_of_pos_right (by omega) hsp_pos

private theorem testInitData_sentinels :
    testInitData.mem 0 = 777 ∧
      testInitData.mem (10 + headerWords - 1) = 888 ∧
      testInitData.mem (seedBase 0 64 16 10 32) = 555 ∧
      testInitData.mem (10 + headerWords + hashTotalWords 0 64 16) = 999 := by
  have hht := thirtyTwo_mul_seedSpace_lt_hashTotalWords
  have hne1 : 10 + headerWords - 1 ≠ 0 := by
    unfold headerWords
    decide
  have hne2a : seedBase 0 64 16 10 32 ≠ 0 := by
    unfold seedBase headerWords
    omega
  have hne2b : seedBase 0 64 16 10 32 ≠ 10 + headerWords - 1 := by
    unfold seedBase headerWords
    omega
  have hne3a : 10 + headerWords + hashTotalWords 0 64 16 ≠ 0 := by
    unfold headerWords
    omega
  have hne3b : 10 + headerWords + hashTotalWords 0 64 16 ≠ 10 + headerWords - 1 := by
    unfold headerWords
    omega
  have hne3c : 10 + headerWords + hashTotalWords 0 64 16 ≠ seedBase 0 64 16 10 32 := by
    unfold seedBase
    omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · dsimp only [testInitData]
    rw [ite_eq_right hne1, ite_eq_left rfl]
  · dsimp only [testInitData]
    rw [ite_eq_right hne2a, ite_eq_right hne2b, ite_eq_left rfl]
  · dsimp only [testInitData]
    rw [ite_eq_right hne3a, ite_eq_right hne3b, ite_eq_right hne3c, ite_eq_left rfl]

private theorem test_large_fit_totalSpace :
    let n := kickThreshold 0
    let w := bMinKick 0 + spaceConst 0 + 64
    Fits w (10 + totalSpace (largeParams 0 n 64 w 1 n)) := by
  intro n w
  have hsp := totalSpace_largeParams_le_kickTreeWords (c := 0) (U := n) (V := 64) (w := w)
    (k := 1) (n_max := n) le_rfl
  have hw_pos : 0 < w := by
    dsimp only [w]
    omega
  have hn_pos : 0 < n := Nat.two_pow_pos _
  have hopt : Dynamic.optBits n 64 n = 6 * n := by
    unfold Dynamic.optBits
    rw [Nat.choose_self]
    have hc1 : Nat.clog 2 1 = 0 := Nat.clog_one_right 2
    have h64 : (64 : ℕ) = 2 ^ 6 := by decide
    have hc64 : Nat.clog 2 64 = 6 := by
      rw [h64, Nat.clog_pow 2 6 Nat.one_lt_two]
    rw [hc1, hc64, Nat.zero_add, Nat.mul_comm]
  have hiter_le : max (Nat.iterLog 2 n) 1 ≤ w := by
    have hlog1 : Nat.log 2 n = bMinKick 0 := Nat.log_pow Nat.one_lt_two (bMinKick 0)
    have hiter : Nat.iterLog 2 n = Nat.log 2 (bMinKick 0) := by
      simp only [Nat.iterLog_succ, Nat.iterLog_zero, hlog1]
    have hlog2 : Nat.log 2 (bMinKick 0) ≤ bMinKick 0 := by
      rcases Nat.eq_zero_or_pos (bMinKick 0) with h0 | hp
      · simp [h0]
      · exact (Nat.log_lt_of_lt_pow hp.ne' Nat.lt_two_pow_self).le
    rw [hiter]
    dsimp only [w]
    omega
  have hdiv_le :
      (Dynamic.optBits n 64 n + (metaMult + 8 + numAuxRegions) * n *
          max (Nat.iterLog 2 n) 1 + w - 1) / w ≤ 65582 * n := by
    have hlt_mul :
        Dynamic.optBits n 64 n + (metaMult + 8 + numAuxRegions) * n *
          max (Nat.iterLog 2 n) 1 + w - 1 < (65582 * n + 1) * w := by
      rw [hopt]
      have h1 : 6 * n ≤ 6 * n * w := Nat.le_mul_of_pos_right _ hw_pos
      have h2 : (metaMult + 8 + numAuxRegions) * n * max (Nat.iterLog 2 n) 1 ≤
          65576 * n * w := by
        have hcoef : metaMult + 8 + numAuxRegions = 65576 := by decide
        rw [hcoef]
        exact Nat.mul_le_mul_left (65576 * n) hiter_le
      have h3 : 6 * n * w + 65576 * n * w + w = (65582 * n + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_mul, show 6 * n + 65576 * n = 65582 * n by omega]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm w _ ▸ hlt_mul))
  have htot_le : 10 + totalSpace (largeParams 0 n 64 w 1 n) ≤
      10 + 65582 * n + spaceConst 0 := by
    change totalSpace (largeParams 0 n 64 w 1 n) ≤
      (Dynamic.optBits n 64 n + (metaMult + 8 + numAuxRegions) * n *
        max (Nat.iterLog 2 n) 1 + w - 1) / w + spaceConst 0 at hsp
    omega
  have hsc_le : spaceConst 0 ≤ 2 ^ spaceConst 0 := Nat.lt_two_pow_self.le
  have hpow_ge : 1 ≤ 2 ^ spaceConst 0 := Nat.one_le_two_pow
  have hbound : 10 + 65582 * n + spaceConst 0 < 2 ^ w := by
    have h1 : 10 + 65582 * n + spaceConst 0 ≤ 65593 * (2 ^ spaceConst 0 * n) := by
      have ha : 10 ≤ 10 * (2 ^ spaceConst 0 * n) :=
        Nat.le_mul_of_pos_right 10 (Nat.mul_pos hpow_ge hn_pos)
      have hb : 65582 * n ≤ 65582 * (2 ^ spaceConst 0 * n) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right 65582 hpow_ge)
      have hc : spaceConst 0 ≤ 1 * (2 ^ spaceConst 0 * n) := by
        rw [Nat.one_mul]
        exact hsc_le.trans (Nat.le_mul_of_pos_right _ hn_pos)
      omega
    have h2 : 65593 * (2 ^ spaceConst 0 * n) < 2 ^ 64 * (2 ^ spaceConst 0 * n) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hpow_ge hn_pos)
    have h3 : 2 ^ 64 * (2 ^ spaceConst 0 * n) = 2 ^ w := by
      change 2 ^ 64 * (2 ^ spaceConst 0 * 2 ^ bMinKick 0) = 2 ^ (bMinKick 0 + spaceConst 0 + 64)
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    omega
  exact lt_of_le_of_lt htot_le hbound

theorem test_activeParams_threshold_and_large_fits :
    let n := kickThreshold 0
    let w := bMinKick 0 + spaceConst 0 + 64
    let xL : Data 15 := ⟨fun r => if r = 0 then 10 else 0, fun _ => 0⟩
    activeParams 0 n 64 w 1 (n - 1) = smallParams n 64 w 1 (n - 1) ∧
      (activeParams 0 n 64 w 1 (n - 1)).quotiented = false ∧
      activeParams 0 n 64 w 1 n = largeParams 0 n 64 w 1 n ∧
      (activeParams 0 n 64 w 1 n).quotiented = true ∧
      totalSpace (activeParams 0 n 64 w 1 (n - 1)) ≤
        kickTreeWords (spaceFactor 0) (spaceConst 0) n 64 w 1 (n - 1) ∧
      totalSpace (activeParams 0 n 64 w 1 n) ≤
        kickTreeWords (spaceFactor 0) (spaceConst 0) n 64 w 1 n ∧
      2 * doubleTabCodeBound (cTabKick 0 + 4) (dTabKick 0) (qTabKick 0)
          ((FeistelQuotient.slabScale n) ^ 28) ≤ 2 ^ SuccinctWhp.bCharWhp n ∧
      Fits w (10 + totalSpace (largeParams 0 n 64 w 1 n)) ∧
      Fits w (10 + headerWords + hashTotalWords 0 w n) ∧
      ExecRandLaw w (resampleWindowCode 0 n w n (numHashSeeds 0)) xL
        (fun y =>
          y.regs 0 = 10 ∧
          y.Bounded w ∧
          SeedPrefixRep 10 0 n w n (numHashSeeds 0)
            (extractSeedPrefix 10 0 n w n (numHashSeeds 0) y.mem) y.mem ∧
          ∀ a, (a < 10 + headerWords ∨
              10 + headerWords + hashTotalWords 0 w n ≤ a) → y.mem a = 0)
        (resampleWindowSteps 0 w n (numHashSeeds 0))
        (hashTotalWords 0 w n)
        (fun y => extractSeedPrefix 10 0 n w n (numHashSeeds 0) y.mem)
        (PMF.uniformOfFintype (KickSeedPrefix 0 n n (numHashSeeds 0))) ∧
      ExecRandLaw w (resampleWindowCode 0 n w n 32) xL
        (fun y =>
          y.regs 0 = 10 ∧
          y.Bounded w ∧
          SeedPrefixRep 10 0 n w n 32 (extractSeedPrefix 10 0 n w n 32 y.mem) y.mem ∧
          ∀ a, (a < 10 + headerWords ∨
              10 + headerWords + 32 * seedSpace 0 w n ≤ a) → y.mem a = 0)
        (resampleWindowSteps 0 w n 32)
        (32 * seedSpace 0 w n)
        (fun y => extractSeedPrefix 10 0 n w n 32 y.mem)
        (PMF.uniformOfFintype (KickSeedPrefix 0 n n 32)) ∧
      resampleWindowSteps 0 w n (numHashSeeds 0) ≤ 5 * (n / w) + 43 * numHashSeeds 0 + 9 ∧
      hashTotalWords 0 w n ≤ n / w + 7 * numHashSeeds 0 ∧
      resampleWindowSteps 0 w n 32 ≤ 5 * (n / w) + 1385 ∧
      32 * seedSpace 0 w n ≤ n / w + 224 := by
  intro n w xL
  have hlt_sub : n - 1 < kickThreshold 0 := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have heq_sm : activeParams 0 n 64 w 1 (n - 1) = smallParams n 64 w 1 (n - 1) := by
    unfold activeParams
    rw [ite_eq_left hlt_sub]
  have heq_lg : activeParams 0 n 64 w 1 n = largeParams 0 n 64 w 1 n := by
    unfold activeParams
    rw [ite_eq_right (Nat.not_lt_of_ge le_rfl)]
  have hn_lt_pow : n < 2 ^ w := by
    have hlt : bMinKick 0 < w := by
      dsimp only [w]
      omega
    exact Nat.pow_lt_pow_right Nat.one_lt_two hlt
  have hfit_tot : Fits w (10 + totalSpace (largeParams 0 n 64 w 1 n)) := test_large_fit_totalSpace
  have hfit_hash : Fits w (10 + headerWords + hashTotalWords 0 w n) := by
    refine hfit_tot.of_le ?_
    rw [totalSpace_eq]
    dsimp only [largeParams, mkKickTreeParams]
    omega
  have h32_le : 32 ≤ numHashSeeds 0 := (by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 0)
  have h1_le : 1 ≤ numHashSeeds 0 := (by decide : 1 ≤ 64).trans (sixtyFour_le_numHashSeeds 0)
  have hfit_32 : Fits w (10 + headerWords + 32 * seedSpace 0 w n) :=
    hfit_hash.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ h32_le) _)
  have hxL_bdd : xL.Bounded w := by
    have h64_le : 64 ≤ w := by
      dsimp only [w]
      omega
    have h10 : 10 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 10 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) h64_le)
    refine ⟨fun r => ?_, fun _ => Nat.two_pow_pos w⟩
    dsimp only [xL]
    split_ifs
    · exact h10
    · exact Nat.two_pow_pos w
  have hsAll := resampleWindow_cost_le (c := 0) (w := w) le_rfl le_rfl
  have hrAll : hashTotalWords 0 w n ≤ n / w + 7 * numHashSeeds 0 :=
    mul_seedSpace_le (c := 0) (w := w) le_rfl le_rfl
  have hs32 := resampleWindow_cost_le (c := 0) (w := w) le_rfl h32_le
  have hr32 : 32 * seedSpace 0 w n ≤ n / w + 7 * 32 :=
    mul_seedSpace_le (c := 0) (w := w) le_rfl h32_le
  refine ⟨heq_sm, ?_, heq_lg, ?_,
    totalSpace_activeParams_le_kickTreeWords 0 n 64 w 1 (n - 1),
    totalSpace_activeParams_le_kickTreeWords 0 n 64 w 1 n,
    two_mul_doubleTabCodeBound_kick_le le_rfl,
    hfit_tot, hfit_hash,
    resampleWindowCode_execRand hn_lt_pow.le h1_le hfit_hash hxL_bdd rfl,
    resampleWindowCode_execRand hn_lt_pow.le (by decide) hfit_32 hxL_bdd rfl,
    hsAll, hrAll, by omega, by omega⟩
  · rw [heq_sm]
    rfl
  · rw [heq_lg]
    rfl

theorem test_resampleWindowCode_not_readsWidth_and_non_halt :
    ¬(resampleWindowCode 0 256 64 16 (numHashSeeds 0)).ReadsWidth ∧
      (∀ out, ¬((resampleWindowCode 0 256 64 16 (numHashSeeds 0)).program out).ReadsWidth) ∧
      0 < (resampleWindowCode 0 256 64 16 (numHashSeeds 0)).size ∧
      (resampleWindowCode 0 256 64 16 (numHashSeeds 0)).size = 25 ∧
      (∀ out r, (resampleWindowCode 0 256 64 16 (numHashSeeds 0)).program out ≠ [.halt r]) ∧
      ¬(resampleWindowCode 0 256 64 16 32).ReadsWidth ∧
      (∀ out, ¬((resampleWindowCode 0 256 64 16 32).program out).ReadsWidth) ∧
      0 < (resampleWindowCode 0 256 64 16 32).size ∧
      (resampleWindowCode 0 256 64 16 32).size = 25 ∧
      (resampleWindowCode 3 1024 128 4096 17).size = 25 ∧
      (∀ out r, (resampleWindowCode 0 256 64 16 32).program out ≠ [.halt r]) := by
  have hall_sz := size_resampleWindowCode 0 256 64 16 (numHashSeeds 0)
  have h32_sz := size_resampleWindowCode 0 256 64 16 32
  refine ⟨not_readsWidth_resampleWindowCode 0 256 64 16 (numHashSeeds 0),
    fun out =>
      Code.not_readsWidth_program (not_readsWidth_resampleWindowCode 0 256 64 16 (numHashSeeds 0))
        out,
    by omega, hall_sz,
    fun out r heq => ?_,
    not_readsWidth_resampleWindowCode 0 256 64 16 32,
    fun out =>
      Code.not_readsWidth_program (not_readsWidth_resampleWindowCode 0 256 64 16 32) out,
    by omega, h32_sz, size_resampleWindowCode 3 1024 128 4096 17,
    fun out r heq => ?_⟩
  · have hlen := congrArg List.length heq
    simp [Code.program, hall_sz] at hlen
  · have hlen := congrArg List.length heq
    simp [Code.program, h32_sz] at hlen

theorem test_resampleWindow_allSeeds_execRand :
    SuccinctWhp.w0Whp 256 = 8 ∧
      SuccinctWhp.bCharWhp 16 = 1 ∧
      ExecRandLaw 64 (resampleWindowCode 0 256 64 16 (numHashSeeds 0)) testInitData
        (fun y =>
          y.regs 0 = 10 ∧
          y.Bounded 64 ∧
          SeedPrefixRep 10 0 256 64 16 (numHashSeeds 0)
            (extractSeedPrefix 10 0 256 64 16 (numHashSeeds 0) y.mem) y.mem ∧
          SeedPrefixRep 10 0 256 64 16 32
            (extractSeedPrefix 10 0 256 64 16 32 y.mem) y.mem ∧
          y.mem 0 = 777 ∧
          y.mem (10 + headerWords - 1) = 888 ∧
          y.mem (10 + headerWords + hashTotalWords 0 64 16) = 999)
        (resampleWindowSteps 0 64 16 (numHashSeeds 0))
        (hashTotalWords 0 64 16)
        (fun y => extractSeedPrefix 10 0 256 64 16 (numHashSeeds 0) y.mem)
        (PMF.uniformOfFintype (KickSeedPrefix 0 256 16 (numHashSeeds 0))) := by
  have hw0 : SuccinctWhp.w0Whp 256 = 8 := by
    unfold SuccinctWhp.w0Whp FeistelQuotient.keyBits
    have h256 : (256 : ℕ) = 2 ^ 8 := by decide
    rw [h256, Nat.clog_pow 2 8 Nat.one_lt_two]
    omega
  have h1 : 1 ≤ numHashSeeds 0 := (by decide : 1 ≤ 64).trans (sixtyFour_le_numHashSeeds 0)
  have hlaw := resampleWindowCode_execRand (c := 0) (U := 256) (w := 64) (n_max := 16)
    (base := 10) (k := numHashSeeds 0) (by decide) h1 test_fit_allSeeds testInitData_bounded rfl
  obtain ⟨hm0, hm1, _, hm3⟩ := testInitData_sentinels
  obtain ⟨hlt0, hlt1⟩ := test_header_lt
  have h32 : 32 ≤ numHashSeeds 0 := (by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 0)
  refine ⟨hw0, test_bCharWhp_16, hlaw.mono ?_ le_rfl le_rfl⟩
  rintro y ⟨h0, hbdd, hrep, hframe⟩
  exact ⟨h0, hbdd, hrep, fun i => hrep ⟨i.val, i.isLt.trans_le h32⟩,
    (hframe 0 (Or.inl hlt0)).trans hm0,
    (hframe (10 + headerWords - 1) (Or.inl hlt1)).trans hm1,
    (hframe (10 + headerWords + hashTotalWords 0 64 16) (Or.inr le_rfl)).trans hm3⟩

theorem test_resampleWindow_first32_execRand :
    ExecRandLaw 64 (resampleWindowCode 0 256 64 16 32) testInitData
      (fun y =>
        y.regs 0 = 10 ∧
        y.Bounded 64 ∧
        SeedPrefixRep 10 0 256 64 16 32
          (extractSeedPrefix 10 0 256 64 16 32 y.mem) y.mem ∧
        SeedPrefixRep 10 0 256 64 16 32
          (extractSeedPrefix 10 0 256 64 16 32 y.mem)
          (Function.update y.mem (seedBase 0 64 16 10 32) 1234) ∧
        y.mem 0 = 777 ∧
        y.mem (10 + headerWords - 1) = 888 ∧
        y.mem (seedBase 0 64 16 10 32) = 555 ∧
        (∀ a, seedBase 0 64 16 10 32 ≤ a → y.mem a = testInitData.mem a) ∧
        y.mem (10 + headerWords + hashTotalWords 0 64 16) = 999)
      (resampleWindowSteps 0 64 16 32)
      (32 * seedSpace 0 64 16)
      (fun y => extractSeedPrefix 10 0 256 64 16 32 y.mem)
      (PMF.uniformOfFintype (KickSeedPrefix 0 256 16 32)) := by
  have hlaw := resampleWindowCode_execRand (c := 0) (U := 256) (w := 64) (n_max := 16)
    (base := 10) (k := 32) (by decide) (by decide) test_fit_first32 testInitData_bounded rfl
  obtain ⟨hm0, hm1, hm2, hm3⟩ := testInitData_sentinels
  have hht := thirtyTwo_mul_seedSpace_lt_hashTotalWords
  obtain ⟨hlt0, hlt1⟩ := test_header_lt
  refine hlaw.mono ?_ le_rfl le_rfl
  rintro y ⟨h0, hbdd, hrep, hframe⟩
  have hcongr : SeedPrefixRep 10 0 256 64 16 32
      (extractSeedPrefix 10 0 256 64 16 32 y.mem)
      (Function.update y.mem (seedBase 0 64 16 10 32) 1234) := by
    refine hrep.congr_mem (by decide) fun a _ ha2 => ?_
    have hne : a ≠ seedBase 0 64 16 10 32 := by
      unfold seedBase
      omega
    exact Function.update_of_ne hne 1234 y.mem
  refine ⟨h0, hbdd, hrep, hcongr,
    (hframe 0 (Or.inl hlt0)).trans hm0,
    (hframe (10 + headerWords - 1) (Or.inl hlt1)).trans hm1,
    (hframe (seedBase 0 64 16 10 32) (Or.inr le_rfl)).trans hm2,
    fun a ha => hframe a (Or.inr ha),
    (hframe (10 + headerWords + hashTotalWords 0 64 16) (Or.inr (by omega))).trans hm3⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedBundle
