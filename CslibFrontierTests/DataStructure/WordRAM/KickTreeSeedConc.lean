/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedConc
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Boundary, Concentration, and Spillover Tests for `KickTree/SeedConc`

Plain-import (`public import`, no `import all`) tests exercising
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedConc`:
1. Non-vacuity and restrictiveness of `FacConc` and `CubbyConc` at `c = 0`,
   `n_max = kickThreshold 0`, `U = 4 * n_max`: explicit balanced witnesses satisfying `FacConc`
   and `CubbyConc` alongside explicit overloaded witnesses proving `¬ FacConc` and `¬ CubbyConc`.
2. Concrete evaluations of `facLoad`, `cubbyLoad`, `sum_facLoad`, and `sum_cubbyLoad` on a 2-key
   set under an all-zero `KickSeedPrefix 0 testU testN 32`.
3. Positive-spillover witness in the lower-load (`¬ hcase3`) branch of
   `sum_cubbySpillover_le_zone2Slots` (`loadC f cl = cubbySize testN + 1`, total spillover
   `SuccinctWhp.numBucketsWhp testN * cubbiesPerFac testN > 0`).
4. Saturation-regime (`hcase3`) witness at `n = testN` exercising the high-load branch of
   `sum_cubbySpillover_le_zone2Slots` and attaining exact total-spillover equality
   `∑ f, ∑ cl, (loadC f cl - cubbySize testN) = zone2Slots testN > 0`.
5. Concrete large-regime tail bounds instantiating `toOuterMeasure_not_facConc_le` and
   `toOuterMeasure_facConc_and_not_cubbyConc_le` (the joint event `FacConc ∧ ¬ CubbyConc`) on the
   concrete 2-key set `{0, 1}`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete key universe `U = 4 * testN > testN`. -/
@[expose] def testU : ℕ := 4 * testN

/-- Concrete all-zero single double-tabulation seed at `c = 0`, `testU`, `testN`. -/
@[expose] def zeroSeed : SingleKickSeed 0 testU testN :=
  (⟨0, Nat.two_pow_pos _⟩,
    (fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩))

/-- Concrete all-zero 32-seed prefix bundle at `c = 0`, `testU`, `testN`. -/
@[expose] def zeroTheta : KickSeedPrefix 0 testU testN 32 :=
  fun _ => zeroSeed

private theorem testN_le_testU : testN ≤ testU := by
  unfold testU
  omega

/-- The concrete universe `testU` contains at least two keys (`0` and `1`). -/
theorem one_lt_testU : 1 < testU := by
  have hbm := le_bMinKick 0
  have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ bMinKick 0))
  unfold testU
  omega

/-- At `testN = kickThreshold 0`, every facility allocates at least one Zone-1 cubby. -/
theorem cubbiesPerFac_testN_pos : 0 < cubbiesPerFac testN :=
  Nat.zero_lt_of_lt (cubbiesPerFac_bounds (c := 0) (n_max := testN) le_rfl)

private theorem slabScale_pow6_le_deltaFac_testN :
    (slabScale testN) ^ 6 ≤ deltaFac testN := by
  have hFL12 := numFac_mul_scale_pow12_le (c := 0) (n_max := testN) le_rfl
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have hL_pos : 0 < slabScale testN := slabScale_pos testN
  have hL : 26224640 ≤ slabScale testN :=
    (log_ge_of_kickThreshold (c := 0) le_rfl).trans (SuccinctWhp.log_le_scaleWhp testN)
  have h8 : 8 ≤ (slabScale testN) ^ 4 :=
    (by omega : 8 ≤ slabScale testN).trans (Nat.le_self_pow (by decide) _)
  unfold deltaFac
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc (slabScale testN) ^ 6 * (SuccinctWhp.numBucketsWhp testN * (8 * (slabScale testN) ^ 2))
      = SuccinctWhp.numBucketsWhp testN * ((slabScale testN) ^ 8 * 8) := by ring
    _ ≤ SuccinctWhp.numBucketsWhp testN * ((slabScale testN) ^ 8 * (slabScale testN) ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8)
    _ = SuccinctWhp.numBucketsWhp testN * (slabScale testN) ^ 12 := by ring
    _ ≤ testN := hFL12

private theorem four_mul_deltaFac_testN_le :
    4 * deltaFac testN ≤ testN / SuccinctWhp.numBucketsWhp testN := by
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have h1 : SuccinctWhp.numBucketsWhp testN * (8 * (slabScale testN) ^ 2) * deltaFac testN ≤
      testN := Nat.mul_div_le testN _
  have hL2 : 1 ≤ (slabScale testN) ^ 2 := one_le_pow₀ (slabScale_pos testN)
  exact (Nat.le_div_iff_mul_le hF_pos).mpr (by nlinarith)

/-- Non-vacuity and restrictiveness of `FacConc` and `CubbyConc`: balanced loads satisfy both
predicates while overloaded functions falsify them. -/
theorem test_facConc_and_cubbyConc_nonvacuous :
    let F := SuccinctWhp.numBucketsWhp testN
    let C_f := cubbiesPerFac testN
    let K := cubbySize testN
    FacConc testN (F * (C_f * (K + 1))) (fun _ => C_f * (K + 1)) ∧
    ¬ FacConc testN 0 (fun _ => deltaFac testN + 2) ∧
    CubbyConc testN (fun _ => C_f * (K + 1)) (fun _ _ => K + 1) ∧
    ¬ CubbyConc testN (fun _ => 0) (fun _ _ => deltaCub testN + 2) := by
  intro F C_f K
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hcf_pos : 0 < C_f := cubbiesPerFac_testN_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    dsimp only
    rw [Nat.mul_div_cancel_left _ hF_pos]
    omega
  · intro hbad
    have h0 := (hbad ⟨0, hF_pos⟩).1
    dsimp only at h0
    rw [Nat.zero_div] at h0
    omega
  · intro f cl
    dsimp only
    rw [Nat.mul_div_cancel_left _ hcf_pos]
    omega
  · intro hbad
    have h0 := (hbad ⟨0, hF_pos⟩ ⟨0, hcf_pos⟩).1
    dsimp only at h0
    rw [Nat.zero_div] at h0
    omega

private theorem evalSalted_zeroSeed (salt : Fin (2 ^ SuccinctWhp.bCharWhp testN))
    (x : Fin (2 ^ SuccinctWhp.w0Whp testU)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp testU) (SuccinctWhp.w0Whp testU)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN) zeroSeed
      (salt, x)).val = 0 := by
  have h0symm : (Cslib.BitString.equivFin (SuccinctWhp.bCharWhp testN)).symm
      ⟨0, Nat.two_pow_pos _⟩ = 0 :=
    (Cslib.BitString.equivFin _).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false _).symm)
  unfold BitPackedDoubleTabulation.evalSalted Cslib.Probability.simpleTabEval
  rw [Finset.sum_eq_zero]
  · exact Cslib.BitString.val_equivFin_false _
  · intro _ _
    exact h0symm

private theorem evalFacSeed_zeroTheta (xWord : ℕ) :
    evalFacSeed 0 testU testN zeroTheta xWord = 0 := by
  have hb_pos : 0 < SuccinctWhp.bCharWhp testN := by
    have hbm := le_bMinKick 0
    have hb : SuccinctWhp.bCharWhp testN = bMinKick 0 / 4 := by
      unfold SuccinctWhp.bCharWhp testN kickThreshold
      rw [Nat.log_pow Nat.one_lt_two]
    omega
  unfold evalFacSeed
  dsimp only
  split_ifs with hs
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < SuccinctWhp.bWhp testN
    · rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb hb_pos _ _ hk]
      split_ifs
      · dsimp only [zeroTheta]
        rw [evalSalted_zeroSeed, Nat.zero_testBit]
      · rfl
    · exact Nat.testBit_lt_two_pow
        ((MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ _ _ _ _ _ _).isLt.trans_le
          (Nat.pow_le_pow_right two_pos (not_lt.mp hk)))
  · rfl

/-- Concrete evaluations of `facLoad`, `cubbyLoad`, `sum_facLoad`, and `sum_cubbyLoad` on `{0, 1}`
under `zeroTheta`. -/
theorem test_facLoad_and_cubbyLoad_concrete :
    let u0 : Fin testU := ⟨0, lt_trans Nat.zero_lt_one one_lt_testU⟩
    let u1 : Fin testU := ⟨1, one_lt_testU⟩
    let S : Finset (Fin testU) := {u0, u1}
    let f0 : Fin (SuccinctWhp.numBucketsWhp testN) := ⟨0, Nat.two_pow_pos _⟩
    let cl0 : Fin (cubbiesPerFac testN) := ⟨0, cubbiesPerFac_testN_pos⟩
    facLoad 0 testU testN zeroTheta S f0 = 1 ∧
    cubbyLoad 0 testU testN zeroTheta S f0 cl0 = 1 ∧
    ∑ f, facLoad 0 testU testN zeroTheta S f = 2 ∧
    ∑ cl, cubbyLoad 0 testU testN zeroTheta S f0 cl = 1 := by
  intro u0 u1 S f0 cl0
  have hne : u0 ≠ u1 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [u0, u1] at hv
    omega
  have hb_pos : 1 ≤ SuccinctWhp.bWhp testN := by
    have h640 := mul_logLogFactor_le_bCharWhp (c := 0) (n_max := testN) le_rfl
    have hbm := le_bMinKick 0
    have hlogN : Nat.log 2 testN = bMinKick 0 := by
      unfold testN kickThreshold
      exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
    omega
  have hfac0 : (encodeKey 0 testU testN zeroTheta u0).fac = 0 := by
    unfold encodeKey
    dsimp only [u0]
    rw [evalFacSeed_zeroTheta, Nat.zero_and, Nat.xor_zero]
  have hfac1 : (encodeKey 0 testU testN zeroTheta u1).fac = 1 := by
    unfold encodeKey
    dsimp only [u1]
    rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hb_pos))]
  have hcl0 : (encodeKey 0 testU testN zeroTheta u0).cLocal = 0 := by
    unfold encodeKey evalSingleSeed
    dsimp only [u0, zeroTheta]
    rw [evalSalted_zeroSeed, Nat.zero_and, Nat.zero_mod, Nat.zero_shiftRight, Nat.zero_and,
      Nat.add_zero, Nat.zero_mod]
  have hcardS : #S = 2 := Finset.card_pair hne
  have hfacLoad0 : facLoad 0 testU testN zeroTheta S f0 = 1 := by
    unfold facLoad
    have hfilt : {u ∈ S | (encodeKey 0 testU testN zeroTheta u).fac = f0.val} = {u0} := by
      ext u
      simp only [S, f0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hf⟩
        · rfl
        · rw [hfac1] at hf
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, hfac0⟩
    rw [hfilt, Finset.card_singleton]
  have hcubLoad0 : cubbyLoad 0 testU testN zeroTheta S f0 cl0 = 1 := by
    unfold cubbyLoad
    have hfilt : {u ∈ S | (encodeKey 0 testU testN zeroTheta u).fac = f0.val ∧
        (encodeKey 0 testU testN zeroTheta u).cLocal = cl0.val} = {u0} := by
      ext u
      simp only [S, f0, cl0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hf, _⟩
        · rfl
        · rw [hfac1] at hf
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, hfac0, hcl0⟩
    rw [hfilt, Finset.card_singleton]
  refine ⟨hfacLoad0, hcubLoad0, ?_, ?_⟩
  · rw [sum_facLoad, hcardS]
  · rw [sum_cubbyLoad cubbiesPerFac_testN_pos, hfacLoad0]

/-- Lower-load (`¬ hcase3`) positive-spillover witness exercising
`sum_cubbySpillover_le_zone2Slots` with `loadC f cl = cubbySize testN + 1`. -/
theorem test_sum_cubbySpillover_concrete_witness :
    let F := SuccinctWhp.numBucketsWhp testN
    let C_f := cubbiesPerFac testN
    let K := cubbySize testN
    let n := F * (C_f * (K + 1))
    let loadC : Fin F → Fin C_f → ℕ := fun _ _ => K + 1
    ¬ (C_f * K + 2 * deltaFac testN ≤ n / F) ∧
    0 < F * C_f ∧
    (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = F * C_f ∧
    (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) ≤ zone2Slots testN ∧
    ∀ f : Fin F, (∑ cl : Fin C_f, (loadC f cl - K)) ≤ capBackFac testN + deltaFac testN := by
  intro F C_f K n loadC
  let loadF : Fin F → ℕ := fun _ => C_f * (K + 1)
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hcf_pos : 0 < C_f := cubbiesPerFac_testN_pos
  have hsumC : ∀ f : Fin F, ∑ cl : Fin C_f, loadC f cl = loadF f := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumF : ∑ f : Fin F, loadF f = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hCf_lt_2δ : C_f < 2 * deltaFac testN := by
    have h := cubbiesPerFac_lt (c := 0) (n_max := testN) le_rfl
    rw [Nat.pow_succ, Nat.mul_comm, ← cubbySize, cubbySize_eq_slabScale_pow] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left 2 slabScale_pow6_le_deltaFac_testN)
  have hnot_case3 : ¬ (C_f * K + 2 * deltaFac testN ≤ n / F) := by
    have hdiv : n / F = C_f * (K + 1) := Nat.mul_div_cancel_left _ hF_pos
    rw [hdiv, Nat.mul_add, Nat.mul_one]
    omega
  have hn_le : n ≤ testN := by
    have hCfK : C_f * K ≤ testN / F - 4 * deltaFac testN := Nat.div_mul_le_self _ _
    have h4δ_le : 4 * deltaFac testN ≤ testN / F := four_mul_deltaFac_testN_le
    have hfac_tot : C_f * (K + 1) ≤ testN / F := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc n = F * (C_f * (K + 1)) := rfl
      _ ≤ F * (testN / F) := Nat.mul_le_mul_left F hfac_tot
      _ ≤ testN := Nat.mul_div_le testN F
  have ⟨hfac, _, hcub, _⟩ := test_facConc_and_cubbyConc_nonvacuous
  have ⟨hspill_tot, hspill_fac⟩ :=
    sum_cubbySpillover_le_zone2Slots (c := 0) le_rfl hn_le loadF loadC hsumF hsumC hfac hcub
  have heval : (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = F * C_f := by
    have hsub (f : Fin F) (cl : Fin C_f) : loadC f cl - K = 1 := by
      dsimp only [loadC]
      omega
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact ⟨hnot_case3, Nat.mul_pos hF_pos hcf_pos, heval, hspill_tot, hspill_fac⟩

/-- High-load saturation-regime (`hcase3`) witness at `n = testN` exercising
`sum_cubbySpillover_le_zone2Slots` and attaining exact equality with `zone2Slots testN > 0`. -/
theorem test_sum_cubbySpillover_high_load_witness :
    let F := SuccinctWhp.numBucketsWhp testN
    let C_f := cubbiesPerFac testN
    let K := cubbySize testN
    let M := testN / F
    let loadC : Fin F → Fin C_f → ℕ := fun _ cl => M / C_f + if cl.val < M % C_f then 1 else 0
    C_f * K + 2 * deltaFac testN ≤ testN / F ∧
    0 < zone2Slots testN ∧
    (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = zone2Slots testN ∧
    (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) ≤ zone2Slots testN ∧
    ∀ f : Fin F, (∑ cl : Fin C_f, (loadC f cl - K)) ≤ capBackFac testN + deltaFac testN := by
  intro F C_f K M loadC
  let loadF : Fin F → ℕ := fun _ => M
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hcf_pos : 0 < C_f := cubbiesPerFac_testN_pos
  have hFM_eq : F * M = testN := by
    have hle : SuccinctWhp.bWhp testN ≤ bMinKick 0 := by
      have hlog : Nat.log 2 testN = bMinKick 0 := by
        unfold testN kickThreshold
        exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
      unfold SuccinctWhp.bWhp
      omega
    exact Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 hle)
  have hsumF : ∑ f : Fin F, loadF f = testN := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hFM_eq]
  have hsumC : ∀ f : Fin F, ∑ cl : Fin C_f, loadC f cl = loadF f := fun _ => by
    have hr_lt : M % C_f < C_f := Nat.mod_lt M hcf_pos
    have hcard_r : #{cl : Fin C_f | cl.val < M % C_f} = M % C_f := by
      rw [Finset.card_filter,
        Fin.sum_univ_eq_sum_range (fun k => if k < M % C_f then 1 else 0) C_f,
        ← Finset.card_filter]
      have hfilt : (Finset.range C_f).filter (· < M % C_f) = Finset.range (M % C_f) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    calc ∑ cl : Fin C_f, (M / C_f + if cl.val < M % C_f then 1 else 0)
        = (∑ _cl : Fin C_f, M / C_f) +
            ∑ cl : Fin C_f, if cl.val < M % C_f then 1 else 0 := Finset.sum_add_distrib
      _ = C_f * (M / C_f) + M % C_f := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              ← Finset.card_filter, hcard_r]
      _ = M := Nat.div_add_mod M C_f
  have hfac : FacConc testN testN loadF := fun _ => by
    dsimp only [loadF, M, F]
    omega
  have hcub : CubbyConc testN loadF loadC := fun _ cl => by
    dsimp only [loadF, loadC, C_f]
    split_ifs <;> omega
  have hCfK_le : C_f * K ≤ M - 4 * deltaFac testN := Nat.div_mul_le_self _ _
  have h4δ_le : 4 * deltaFac testN ≤ M := four_mul_deltaFac_testN_le
  have hcase3 : C_f * K + 2 * deltaFac testN ≤ M := by omega
  have hδ_pos : 0 < deltaFac testN :=
    lt_of_lt_of_le (pow_pos (slabScale_pos testN) 6) slabScale_pow6_le_deltaFac_testN
  have hK_le_q : K ≤ M / C_f := (Nat.le_div_iff_mul_le hcf_pos).mpr (by
    rw [Nat.mul_comm]
    omega)
  have hper_eq (f : Fin F) : (∑ cl : Fin C_f, (loadC f cl - K)) + C_f * K = M := by
    have hall : ∀ cl : Fin C_f, K ≤ loadC f cl := fun cl => by
      dsimp only [loadC]
      omega
    have h1 := (Finset.sum_add_distrib (s := Finset.univ)
      (f := fun cl : Fin C_f => loadC f cl - K) (g := fun _ => K)).symm
    rw [Finset.sum_congr rfl fun cl _ => Nat.sub_add_cancel (hall cl), hsumC f,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  have htot_eq : (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) + F * C_f * K = testN := by
    have h1 := (Finset.sum_add_distrib (s := Finset.univ)
      (f := fun f : Fin F => ∑ cl : Fin C_f, (loadC f cl - K)) (g := fun _ => C_f * K)).symm
    rw [Finset.sum_congr rfl fun f _ => hper_eq f, hsumF,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc] at h1
    exact h1
  have hspill_eq : (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = zone2Slots testN := by
    unfold zone2Slots
    change (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = testN - F * C_f * K
    omega
  have hz2_pos : 0 < zone2Slots testN := by
    have hlt : F * (C_f * K) < F * M := Nat.mul_lt_mul_of_pos_left (by omega) hF_pos
    unfold zone2Slots
    change 0 < testN - F * C_f * K
    rw [Nat.mul_assoc]
    omega
  have ⟨hspill_tot, hspill_fac⟩ :=
    sum_cubbySpillover_le_zone2Slots (c := 0) le_rfl le_rfl loadF loadC hsumF hsumC hfac hcub
  exact ⟨hcase3, hz2_pos, hspill_eq, hspill_tot, hspill_fac⟩

/-- Concrete large-regime non-vacuity and nontrivial-bound checks for
`toOuterMeasure_not_facConc_le` and `toOuterMeasure_facConc_and_not_cubbyConc_le` (the joint event
`FacConc ∧ ¬ CubbyConc`) on `{0, 1}`, verifying that the shared upper bound is strictly below `1`.
-/
theorem test_tail_bounds_concrete :
    let u0 : Fin testU := ⟨0, lt_trans Nat.zero_lt_one one_lt_testU⟩
    let u1 : Fin testU := ⟨1, one_lt_testU⟩
    let S : Finset (Fin testU) := {u0, u1}
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | ¬ FacConc testN #S (facLoad 0 testU testN θ S)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | FacConc testN #S (facLoad 0 testU testN θ S) ∧
        ¬ CubbyConc testN (facLoad 0 testU testN θ S) (cubbyLoad 0 testU testN θ S)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro u0 u1 S
  have hbm := le_bMinKick 0
  have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ bMinKick 0))
  have hS : #S ≤ testN := by
    have hcard : #S ≤ 2 := Finset.card_le_two
    omega
  have hlt1 : 1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
    have hden_gt : (1 : ℝ≥0∞) < 64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3) := by
      have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
        have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
        omega
      exact_mod_cast h1
    rw [one_div, ENNReal.inv_lt_one]
    exact hden_gt
  exact ⟨toOuterMeasure_not_facConc_le (c := 0) le_rfl S hS,
    toOuterMeasure_facConc_and_not_cubbyConc_le (c := 0) le_rfl testN_le_testU S hS, hlt1⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc

end
