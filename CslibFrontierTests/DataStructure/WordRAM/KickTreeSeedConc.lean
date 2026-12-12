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
5. Concrete large-regime tail bounds instantiating `toOuterMeasure_not_facConc_le` (on a
   `(deltaFac testN + 2)`-key facility collision set) and
   `toOuterMeasure_facConc_and_not_cubbyConc_le` (the joint event `FacConc ∧ ¬ CubbyConc` on a
   `(deltaCub testN + 2)`-key cubby collision set), certifying under `zeroTheta` that both tail
   events have strictly positive measure and upper bound strictly below `1`.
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
  ⟨⟨0, Nat.two_pow_pos _⟩, fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- Concrete all-zero 32-seed prefix bundle at `c = 0`, `testU`, `testN`. -/
@[expose] def zeroTheta : KickSeedPrefix 0 testU testN 32 :=
  fun _ => zeroSeed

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

private theorem evalSingleSeed_zeroTheta (idx : Fin 32) (salt xWord sOut : ℕ) :
    evalSingleSeed 0 testU testN idx zeroTheta salt xWord sOut = 0 := by
  unfold evalSingleSeed
  dsimp only [zeroTheta]
  rw [evalSalted_zeroSeed, Nat.zero_and]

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
    have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := testN) le_rfl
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
    have h := cubbiesPerFac_lt testN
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
  have hper_eq (f : Fin F) : (∑ cl : Fin C_f, (loadC f cl - K)) = M - C_f * K := by
    rw [Finset.sum_tsub_distrib Finset.univ fun _ _ => hK_le_q.trans (Nat.le_add_right _ _),
      hsumC f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hspill_eq : (∑ f : Fin F, ∑ cl : Fin C_f, (loadC f cl - K)) = zone2Slots testN := by
    simp_rw [hper_eq]
    rw [Finset.sum_tsub_distrib Finset.univ fun _ _ => (by omega : C_f * K ≤ M),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hFM_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc]
    rfl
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
`toOuterMeasure_not_facConc_le` (on a `(deltaFac testN + 2)`-key single-facility collision set)
and `toOuterMeasure_facConc_and_not_cubbyConc_le` (the joint event `FacConc ∧ ¬ CubbyConc` on a
`(deltaCub testN + 2)`-key single-cubby collision set), certifying via `zeroTheta` that both
failure events have strictly positive probability and shared upper bound strictly below `1`. -/
theorem test_tail_bounds_concrete :
    let F := SuccinctWhp.numBucketsWhp testN
    let K := cubbySize testN
    let S_fac : Finset (Fin testU) := (Finset.range (deltaFac testN + 2)).attach.image
      fun k => ⟨k.val * F, by
        have hF_pos : 0 < F := Nat.two_pow_pos _
        have hδ_pos : 1 ≤ deltaFac testN :=
          (Nat.one_le_pow 6 _ (slabScale_pos testN)).trans slabScale_pow6_le_deltaFac_testN
        have h4δ := four_mul_deltaFac_testN_le
        have hlt : k.val < deltaFac testN + 2 := Finset.mem_range.mp k.property
        calc k.val * F < (deltaFac testN + 2) * F := Nat.mul_lt_mul_of_pos_right hlt hF_pos
          _ ≤ (4 * deltaFac testN) * F := Nat.mul_le_mul_right F (by omega)
          _ ≤ (testN / F) * F := Nat.mul_le_mul_right F h4δ
          _ ≤ testN := Nat.div_mul_le_self testN F
          _ < 4 * testN := by
            have := Nat.two_pow_pos (bMinKick 0); unfold testN kickThreshold at *; omega⟩
    let S_cub : Finset (Fin testU) := (Finset.range (deltaCub testN + 2)).attach.image
      fun k => ⟨k.val * (F * K), by
        have hF_pos : 0 < F := Nat.two_pow_pos _
        have hL_ge : 26224640 ≤ slabScale testN :=
          (log_ge_of_kickThreshold (c := 0) le_rfl).trans (SuccinctWhp.log_le_scaleWhp testN)
        have hK_eq : K = (slabScale testN) ^ 6 := cubbySize_eq_slabScale_pow testN
        have hdc_lt_K : deltaCub testN + 2 ≤ K := by
          unfold deltaCub
          rw [hK_eq]
          have h4_le_6 : (slabScale testN) ^ 4 ≤ (slabScale testN) ^ 6 :=
            Nat.pow_le_pow_right (slabScale_pos testN) (by decide)
          have hdiv : (slabScale testN) ^ 4 / 64 + 2 ≤ (slabScale testN) ^ 4 := by
            have h4_ge : 64 ≤ (slabScale testN) ^ 4 := by
              calc 64 ≤ 26224640 ^ 4 := by decide
                _ ≤ (slabScale testN) ^ 4 := Nat.pow_le_pow_left hL_ge 4
            omega
          exact hdiv.trans h4_le_6
        have hFL12 := numFac_mul_scale_pow12_le (c := 0) (n_max := testN) le_rfl
        have hFK_pos : 0 < F * K :=
          Nat.mul_pos hF_pos (by rw [hK_eq]; positivity)
        have hlt : k.val < deltaCub testN + 2 := Finset.mem_range.mp k.property
        calc k.val * (F * K) < (deltaCub testN + 2) * (F * K) :=
            Nat.mul_lt_mul_of_pos_right hlt hFK_pos
          _ ≤ K * (F * K) := Nat.mul_le_mul_right _ hdc_lt_K
          _ = F * (slabScale testN) ^ 12 := by rw [hK_eq]; ring
          _ ≤ testN := hFL12
          _ < 4 * testN := by
            have := Nat.two_pow_pos (bMinKick 0); unfold testN kickThreshold at *; omega⟩
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | ¬ FacConc testN #S_fac (facLoad 0 testU testN θ S_fac)} ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | ¬ FacConc testN #S_fac (facLoad 0 testU testN θ S_fac)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | FacConc testN #S_cub (facLoad 0 testU testN θ S_cub) ∧
        ¬ CubbyConc testN (facLoad 0 testU testN θ S_cub) (cubbyLoad 0 testU testN θ S_cub)} ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | FacConc testN #S_cub (facLoad 0 testU testN θ S_cub) ∧
        ¬ CubbyConc testN (facLoad 0 testU testN θ S_cub) (cubbyLoad 0 testU testN θ S_cub)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro F K S_fac S_cub
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hL_ge : 26224640 ≤ slabScale testN :=
    (log_ge_of_kickThreshold (c := 0) le_rfl).trans (SuccinctWhp.log_le_scaleWhp testN)
  have hK_eq : K = (slabScale testN) ^ 6 := cubbySize_eq_slabScale_pow testN
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have hSfac_card : #S_fac = deltaFac testN + 2 := by
    rw [Finset.card_image_of_injective _ fun a b hab => by
      have hv := congrArg Fin.val hab
      exact Subtype.ext (Nat.mul_right_cancel hF_pos hv)]
    rw [Finset.card_attach, Finset.card_range]
  have hSfac_le : #S_fac ≤ testN := by
    rw [hSfac_card]
    have hδ_pos : 1 ≤ deltaFac testN :=
      (Nat.one_le_pow 6 _ (slabScale_pos testN)).trans slabScale_pow6_le_deltaFac_testN
    have h4δ := four_mul_deltaFac_testN_le
    calc deltaFac testN + 2 ≤ 4 * deltaFac testN := by omega
      _ ≤ testN / F := h4δ
      _ ≤ testN := Nat.div_le_self testN F
  have hScub_card : #S_cub = deltaCub testN + 2 := by
    rw [Finset.card_image_of_injective _ fun a b hab => by
      have hv := congrArg Fin.val hab
      exact Subtype.ext (Nat.mul_right_cancel (Nat.mul_pos hF_pos hK_pos) hv)]
    rw [Finset.card_attach, Finset.card_range]
  have hScub_le_df : #S_cub ≤ deltaFac testN := by
    rw [hScub_card]
    have hdc_lt_K : deltaCub testN + 2 ≤ K := by
      unfold deltaCub
      rw [hK_eq]
      have h4_le_6 : (slabScale testN) ^ 4 ≤ (slabScale testN) ^ 6 :=
        Nat.pow_le_pow_right (slabScale_pos testN) (by decide)
      have h4_ge : 64 ≤ (slabScale testN) ^ 4 := by
        calc 64 ≤ 26224640 ^ 4 := by decide
          _ ≤ (slabScale testN) ^ 4 := Nat.pow_le_pow_left hL_ge 4
      omega
    exact hdc_lt_K.trans
      (by rw [hK_eq]; exact slabScale_pow6_le_deltaFac_testN)
  have hScub_le : #S_cub ≤ testN :=
    hScub_le_df.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (four_mul_deltaFac_testN_le.trans (Nat.div_le_self testN F)))
  have hδF : deltaFac testN + 2 < F := by
    have hlt_pow := Nat.lt_pow_succ_log_self Nat.one_lt_two testN
    rw [Nat.pow_succ, Nat.mul_comm _ 2,
      ← numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl, ← mul_assoc] at hlt_pow
    have h4δ_lt : 4 * deltaFac testN < (slabScale testN) ^ 10 := by
      have hL2_pos : 0 < F * (slabScale testN) ^ 2 :=
        Nat.mul_pos hF_pos (pow_pos (slabScale_pos testN) 2)
      have hdiv : deltaFac testN * (F * (8 * (slabScale testN) ^ 2)) ≤ testN :=
        Nat.div_mul_le_self _ _
      nlinarith
    have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := testN) le_rfl
    have hlogN : Nat.log 2 testN = bMinKick 0 := by
      unfold testN kickThreshold; exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
    have h1 := Dynamic.one_le_logLogFactor testN
    have hexp : 10 * Dynamic.logLogFactor testN + 2 ≤ SuccinctWhp.bWhp testN := by
      unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
      omega
    have hpow : (slabScale testN) ^ 10 * 4 ≤ F := by
      calc (slabScale testN) ^ 10 * 4
          = 2 ^ (10 * Dynamic.logLogFactor testN) * 2 ^ 2 := by
            unfold slabScale; rw [← Nat.pow_mul, Nat.mul_comm _ 10]
        _ = 2 ^ (10 * Dynamic.logLogFactor testN + 2) := (Nat.pow_add 2 _ 2).symm
        _ ≤ 2 ^ SuccinctWhp.bWhp testN := Nat.pow_le_pow_right two_pos hexp
        _ = F := rfl
    have hδ_pos : 1 ≤ deltaFac testN :=
      (Nat.one_le_pow 6 _ (slabScale_pos testN)).trans slabScale_pow6_le_deltaFac_testN
    omega
  have hmem_fac : zeroTheta ∈ {θ | ¬ FacConc testN #S_fac (facLoad 0 testU testN θ S_fac)} := by
    intro hconc
    let f0 : Fin F := ⟨0, hF_pos⟩
    have hfac_zero : ∀ u ∈ S_fac, (encodeKey 0 testU testN zeroTheta u).fac = 0 := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      unfold encodeKey
      dsimp only
      rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
        show F = 2 ^ SuccinctWhp.bWhp testN from rfl, Nat.mul_mod_left]
    have hload0 : facLoad 0 testU testN zeroTheta S_fac f0 = #S_fac := by
      unfold facLoad
      rw [Finset.filter_true_of_mem fun u hu => hfac_zero u hu]
    have hup := (hconc f0).1
    rw [hload0, Nat.div_eq_of_lt (hSfac_card.symm ▸ hδF), zero_add, hSfac_card] at hup
    omega
  have hmem_cub : zeroTheta ∈ {θ | FacConc testN #S_cub (facLoad 0 testU testN θ S_cub) ∧
      ¬ CubbyConc testN (facLoad 0 testU testN θ S_cub) (cubbyLoad 0 testU testN θ S_cub)} := by
    have hzero_coords : ∀ u ∈ S_cub, (encodeKey 0 testU testN zeroTheta u).fac = 0 ∧
        (encodeKey 0 testU testN zeroTheta u).cLocal = 0 := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      unfold encodeKey
      dsimp only
      have hfac0 :
          ((k.val * (F * K)) &&& (2 ^ SuccinctWhp.bWhp testN - 1)) ^^^
            evalFacSeed 0 testU testN zeroTheta ((k.val * (F * K)) >>> SuccinctWhp.bWhp testN) =
            0 := by
        rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
          show F = 2 ^ SuccinctWhp.bWhp testN from rfl,
          show k.val * (2 ^ SuccinctWhp.bWhp testN * K) =
            (k.val * K) * 2 ^ SuccinctWhp.bWhp testN by ring,
          Nat.mul_mod_left]
      have hrest : (k.val * (F * K)) >>> SuccinctWhp.bWhp testN = k.val * K := by
        rw [Nat.shiftRight_eq_div_pow, show F = 2 ^ SuccinctWhp.bWhp testN from rfl,
          Nat.mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have hcub0 : (k.val * K) &&& (K - 1) = 0 := by
        rw [show K = 2 ^ cubbyExp testN from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mul_mod_left]
      rw [hfac0, hrest, hcub0, evalSingleSeed_zeroTheta, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]
      exact ⟨rfl, rfl⟩
    refine ⟨fun f => ?_, fun hcub => ?_⟩
    · have hload_le : facLoad 0 testU testN zeroTheta S_cub f ≤ #S_cub :=
        Finset.card_filter_le _ _
      have hdiv_le : #S_cub / SuccinctWhp.numBucketsWhp testN ≤ #S_cub := Nat.div_le_self _ _
      have hdf_le {x : ℕ} : deltaFac testN ≤ x + deltaFac testN + 1 :=
        (Nat.le_add_left _ _).trans (Nat.le_succ _)
      exact ⟨hload_le.trans (hScub_le_df.trans hdf_le),
        hdiv_le.trans (hScub_le_df.trans hdf_le)⟩
    · let f0 : Fin F := ⟨0, hF_pos⟩
      let cl0 : Fin (cubbiesPerFac testN) := ⟨0, cubbiesPerFac_testN_pos⟩
      have hfac0 : facLoad 0 testU testN zeroTheta S_cub f0 = #S_cub := by
        unfold facLoad
        rw [Finset.filter_true_of_mem fun u hu => (hzero_coords u hu).1]
      have hcub0 : cubbyLoad 0 testU testN zeroTheta S_cub f0 cl0 = #S_cub := by
        unfold cubbyLoad
        rw [Finset.filter_true_of_mem fun u hu => hzero_coords u hu]
      have hcub_lt_cf : #S_cub < cubbiesPerFac testN := by
        rw [hScub_card]
        have hcf_lo := cubbiesPerFac_bounds (c := 0) (n_max := testN) le_rfl
        have hdc_lt_half : deltaCub testN + 2 ≤ (slabScale testN) ^ 6 / 2 := by
          unfold deltaCub
          have h4_ge : 64 ≤ (slabScale testN) ^ 4 := by
            calc 64 ≤ 26224640 ^ 4 := by decide
              _ ≤ (slabScale testN) ^ 4 := Nat.pow_le_pow_left hL_ge 4
          have h4_mul : (slabScale testN) ^ 4 * 2 ≤ (slabScale testN) ^ 6 := by
            calc (slabScale testN) ^ 4 * 2 ≤ (slabScale testN) ^ 4 * (slabScale testN) ^ 2 :=
                  Nat.mul_le_mul_left _ (by nlinarith)
              _ = (slabScale testN) ^ 6 := by ring
          omega
        omega
      have hup := (hcub f0 cl0).1
      rw [hcub0, hfac0, Nat.div_eq_of_lt hcub_lt_cf, zero_add, hScub_card] at hup
      omega
  have hpos_of_mem : ∀ {E : Set (KickSeedPrefix 0 testU testN 32)}, zeroTheta ∈ E →
      0 < (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure E := by
    intro E hmem
    rw [PMF.toOuterMeasure_apply_fintype]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ zeroTheta))
    simp [hmem, PMF.uniformOfFintype_apply, ENNReal.inv_pos]
  have hlt1 : 1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
    have hden_gt : (1 : ℝ≥0∞) < 64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3) := by
      have h2 : 2 ≤ testN := by
        have hbm := le_bMinKick 0
        exact (by decide : 2 ≤ 2 ^ 1).trans
          (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ bMinKick 0))
      have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
        have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
        omega
      exact_mod_cast h1
    rw [one_div, ENNReal.inv_lt_one]
    exact hden_gt
  exact ⟨hpos_of_mem hmem_fac, toOuterMeasure_not_facConc_le (c := 0) le_rfl S_fac hSfac_le,
    hpos_of_mem hmem_cub,
    toOuterMeasure_facConc_and_not_cubbyConc_le (c := 0) le_rfl S_cub hScub_le, hlt1⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc

end
