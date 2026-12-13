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
   `(deltaCub testN + 2)`-key cubby collision set), certifying via `zeroTheta` that both tail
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

private theorem two_le_testN : 2 ≤ testN := by
  have hbm := le_bMinKick 0
  exact (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ bMinKick 0))

private theorem testN_lt_testU : testN < testU := by
  have h2 := two_le_testN
  unfold testU
  omega

/-- The concrete universe `testU` contains at least two keys (`0` and `1`). -/
theorem one_lt_testU : 1 < testU :=
  (Nat.one_lt_two.trans_le two_le_testN).trans testN_lt_testU

/-- At `testN = kickThreshold 0`, every facility allocates at least one Zone-1 cubby. -/
theorem cubbiesPerFac_testN_pos : 0 < cubbiesPerFac testN :=
  Nat.zero_lt_of_lt (cubbiesPerFac_bounds (c := 0) (n_max := testN) le_rfl)

private theorem slabScale_pow6_le_deltaFac_testN :
    (slabScale testN) ^ 6 ≤ deltaFac testN := by
  have hFL12 := numFac_mul_scale_pow12_le (c := 0) (n_max := testN) le_rfl
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have hL_pos : 0 < slabScale testN := slabScale_pos testN
  have hL := le_slabScale_of_kickThreshold (c := 0) (n_max := testN) le_rfl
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

private theorem one_le_deltaFac_testN : 1 ≤ deltaFac testN :=
  (Nat.one_le_pow 6 _ (slabScale_pos testN)).trans slabScale_pow6_le_deltaFac_testN

private theorem four_mul_deltaFac_testN_le :
    4 * deltaFac testN ≤ testN / SuccinctWhp.numBucketsWhp testN := by
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have h1 : SuccinctWhp.numBucketsWhp testN * (8 * (slabScale testN) ^ 2) * deltaFac testN ≤
      testN := Nat.mul_div_le testN _
  have hL2 : 1 ≤ (slabScale testN) ^ 2 := one_le_pow₀ (slabScale_pos testN)
  exact (Nat.le_div_iff_mul_le hF_pos).mpr (by nlinarith)

private theorem deltaFac_add_two_mul_le_testN :
    (deltaFac testN + 2) * SuccinctWhp.numBucketsWhp testN ≤ testN := by
  have hδ := one_le_deltaFac_testN
  calc (deltaFac testN + 2) * SuccinctWhp.numBucketsWhp testN
      ≤ (4 * deltaFac testN) * SuccinctWhp.numBucketsWhp testN :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (testN / SuccinctWhp.numBucketsWhp testN) * SuccinctWhp.numBucketsWhp testN :=
        Nat.mul_le_mul_right _ four_mul_deltaFac_testN_le
    _ ≤ testN := Nat.div_mul_le_self _ _

private theorem deltaCub_add_two_le_half :
    deltaCub testN + 2 ≤ (slabScale testN) ^ 6 / 2 := by
  have hL := le_slabScale_of_kickThreshold (c := 0) (n_max := testN) le_rfl
  have h4_ge : 64 ≤ (slabScale testN) ^ 4 :=
    (by omega : 64 ≤ slabScale testN).trans (Nat.le_self_pow (by decide) _)
  have h2_le : 2 ≤ (slabScale testN) ^ 2 :=
    (by omega : 2 ≤ slabScale testN).trans (Nat.le_self_pow (by decide) _)
  have h4_mul : (slabScale testN) ^ 4 * 2 ≤ (slabScale testN) ^ 6 := by
    calc (slabScale testN) ^ 4 * 2 ≤ (slabScale testN) ^ 4 * (slabScale testN) ^ 2 :=
          Nat.mul_le_mul_left _ h2_le
      _ = (slabScale testN) ^ 6 := by ring
  unfold deltaCub
  omega

private theorem ten_mul_logLog_add_two_le_bWhp :
    10 * Dynamic.logLogFactor testN + 2 ≤ SuccinctWhp.bWhp testN := by
  have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := testN) le_rfl
  have hlogN : Nat.log 2 testN = bMinKick 0 := by
    unfold testN kickThreshold
    exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
  have h1 := Dynamic.one_le_logLogFactor testN
  unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
  omega

private theorem deltaFac_add_two_lt_numBuckets :
    deltaFac testN + 2 < SuccinctWhp.numBucketsWhp testN := by
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two testN
  rw [Nat.pow_succ, Nat.mul_comm _ 2,
    ← numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl, ← mul_assoc] at hlt
  have hpos : 0 < SuccinctWhp.numBucketsWhp testN * (slabScale testN) ^ 2 :=
    Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (slabScale_pos testN) 2)
  have hdiv : deltaFac testN * (SuccinctWhp.numBucketsWhp testN * (8 * (slabScale testN) ^ 2)) ≤
      testN := Nat.div_mul_le_self _ _
  have h4δ_lt : 4 * deltaFac testN < (slabScale testN) ^ 10 := by
    nlinarith
  have hexp : Dynamic.logLogFactor testN * 10 ≤ SuccinctWhp.bWhp testN := by
    have := ten_mul_logLog_add_two_le_bWhp
    omega
  have hpow : (slabScale testN) ^ 10 ≤ SuccinctWhp.numBucketsWhp testN := by
    calc (slabScale testN) ^ 10 = 2 ^ (Dynamic.logLogFactor testN * 10) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ SuccinctWhp.bWhp testN := Nat.pow_le_pow_right two_pos hexp
  have hδ := one_le_deltaFac_testN
  omega

/-- Every facility-collision index `k < deltaFac testN + 2` yields a universe key
`k * SuccinctWhp.numBucketsWhp testN < testU`. -/
theorem mul_numFac_lt_testU {k : ℕ} (hk : k < deltaFac testN + 2) :
    k * SuccinctWhp.numBucketsWhp testN < testU := by
  calc k * SuccinctWhp.numBucketsWhp testN
      < (deltaFac testN + 2) * SuccinctWhp.numBucketsWhp testN :=
        Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)
    _ ≤ testN := deltaFac_add_two_mul_le_testN
    _ < testU := testN_lt_testU

/-- Every cubby-collision index `k < deltaCub testN + 2` yields a universe key
`k * (SuccinctWhp.numBucketsWhp testN * cubbySize testN) < testU`. -/
theorem mul_numFac_cubbySize_lt_testU {k : ℕ} (hk : k < deltaCub testN + 2) :
    k * (SuccinctWhp.numBucketsWhp testN * cubbySize testN) < testU := by
  have hdc_le_K : deltaCub testN + 2 ≤ cubbySize testN := by
    rw [cubbySize_eq_slabScale_pow]
    exact deltaCub_add_two_le_half.trans (Nat.div_le_self _ _)
  calc k * (SuccinctWhp.numBucketsWhp testN * cubbySize testN)
      < (deltaCub testN + 2) * (SuccinctWhp.numBucketsWhp testN * cubbySize testN) :=
        Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ ≤ cubbySize testN * (SuccinctWhp.numBucketsWhp testN * cubbySize testN) :=
        Nat.mul_le_mul_right _ hdc_le_K
    _ = SuccinctWhp.numBucketsWhp testN * (slabScale testN) ^ 12 := by
        rw [cubbySize_eq_slabScale_pow]
        ring
    _ ≤ testN := numFac_mul_scale_pow12_le (c := 0) (n_max := testN) le_rfl
    _ < testU := testN_lt_testU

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

private theorem encodeKey_fac_zeroTheta_of_dvd {u : Fin testU}
    (hdvd : SuccinctWhp.numBucketsWhp testN ∣ u.val) :
    (encodeKey 0 testU testN zeroTheta u).fac = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  unfold encodeKey
  dsimp only
  rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod, hq,
    show SuccinctWhp.numBucketsWhp testN = 2 ^ SuccinctWhp.bWhp testN from rfl,
    Nat.mul_mod_right]

private theorem encodeKey_cLocal_zeroTheta_of_dvd {u : Fin testU}
    (hdvd : SuccinctWhp.numBucketsWhp testN * cubbySize testN ∣ u.val) :
    (encodeKey 0 testU testN zeroTheta u).cLocal = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  unfold encodeKey
  dsimp only
  have hrest : u.val >>> SuccinctWhp.bWhp testN = cubbySize testN * q := by
    rw [hq, Nat.shiftRight_eq_div_pow,
      show SuccinctWhp.numBucketsWhp testN = 2 ^ SuccinctWhp.bWhp testN from rfl,
      Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hcub0 : (cubbySize testN * q) &&& (cubbySize testN - 1) = 0 := by
    rw [show cubbySize testN = 2 ^ cubbyExp testN from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_right]
  rw [hrest, hcub0, evalSingleSeed_zeroTheta, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]

private theorem card_attach_image_mul {n m : ℕ} (hm : 0 < m)
    (f : {x : ℕ // x ∈ Finset.range n} → Fin testU) (hf : ∀ k, (f k).val = k.val * m) :
    #((Finset.range n).attach.image f) = n := by
  rw [Finset.card_image_of_injective _ fun a b hab => by
    have hv := congrArg Fin.val hab
    rw [hf a, hf b] at hv
    exact Subtype.ext (Nat.mul_right_cancel hm hv),
    Finset.card_attach, Finset.card_range]

private theorem facLoad_zeroTheta_eq_card {S : Finset (Fin testU)}
    (hfac : ∀ u ∈ S, (encodeKey 0 testU testN zeroTheta u).fac = 0) :
    facLoad 0 testU testN zeroTheta S ⟨0, Nat.two_pow_pos _⟩ = #S := by
  unfold facLoad
  rw [Finset.filter_true_of_mem fun u hu => hfac u hu]

private theorem pos_toOuterMeasure_of_zeroTheta_mem
    {E : Set (KickSeedPrefix 0 testU testN 32)} (hmem : zeroTheta ∈ E) :
    0 < (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply_fintype]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ zeroTheta))
  simp [hmem, PMF.uniformOfFintype_apply, ENNReal.inv_pos]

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
    have := ten_mul_logLog_add_two_le_bWhp
    omega
  have hfac0 : (encodeKey 0 testU testN zeroTheta u0).fac = 0 :=
    encodeKey_fac_zeroTheta_of_dvd (Nat.dvd_zero _)
  have hfac1 : (encodeKey 0 testU testN zeroTheta u1).fac = 1 := by
    unfold encodeKey
    dsimp only [u1]
    rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hb_pos))]
  have hcl0 : (encodeKey 0 testU testN zeroTheta u0).cLocal = 0 :=
    encodeKey_cLocal_zeroTheta_of_dvd (Nat.dvd_zero _)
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
      fun k => ⟨k.val * F, mul_numFac_lt_testU (Finset.mem_range.mp k.property)⟩
    let S_cub : Finset (Fin testU) := (Finset.range (deltaCub testN + 2)).attach.image
      fun k => ⟨k.val * (F * K), mul_numFac_cubbySize_lt_testU (Finset.mem_range.mp k.property)⟩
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
  have hSfac_card : #S_fac = deltaFac testN + 2 :=
    card_attach_image_mul hF_pos _ fun _ => rfl
  have hSfac_le : #S_fac ≤ testN :=
    hSfac_card ▸ (Nat.le_mul_of_pos_right _ hF_pos).trans deltaFac_add_two_mul_le_testN
  have hScub_card : #S_cub = deltaCub testN + 2 :=
    card_attach_image_mul (Nat.mul_pos hF_pos (Nat.two_pow_pos _)) _ fun _ => rfl
  have hScub_le_df : #S_cub ≤ deltaFac testN :=
    hScub_card ▸ deltaCub_add_two_le_half.trans
      ((Nat.div_le_self _ _).trans slabScale_pow6_le_deltaFac_testN)
  have hScub_le : #S_cub ≤ testN := by
    omega
  have hmem_fac : zeroTheta ∈ {θ | ¬ FacConc testN #S_fac (facLoad 0 testU testN θ S_fac)} := by
    intro hconc
    have hload0 := facLoad_zeroTheta_eq_card (S := S_fac) fun u hu => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact encodeKey_fac_zeroTheta_of_dvd (Nat.dvd_mul_left F k.val)
    have hup := (hconc ⟨0, hF_pos⟩).1
    rw [hload0, Nat.div_eq_of_lt (hSfac_card.symm ▸ deltaFac_add_two_lt_numBuckets),
      zero_add, hSfac_card] at hup
    omega
  have hmem_cub : zeroTheta ∈ {θ | FacConc testN #S_cub (facLoad 0 testU testN θ S_cub) ∧
      ¬ CubbyConc testN (facLoad 0 testU testN θ S_cub) (cubbyLoad 0 testU testN θ S_cub)} := by
    have hzero_coords : ∀ u ∈ S_cub, (encodeKey 0 testU testN zeroTheta u).fac = 0 ∧
        (encodeKey 0 testU testN zeroTheta u).cLocal = 0 := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨encodeKey_fac_zeroTheta_of_dvd ⟨k.val * K, by ring⟩,
        encodeKey_cLocal_zeroTheta_of_dvd (Nat.dvd_mul_left (F * K) k.val)⟩
    refine ⟨fun f => ?_, fun hcub => ?_⟩
    · have hdf {x : ℕ} : #S_cub ≤ x + deltaFac testN + 1 :=
        hScub_le_df.trans ((Nat.le_add_left _ x).trans (Nat.le_succ _))
      exact ⟨(Finset.card_filter_le _ _).trans hdf, (Nat.div_le_self _ _).trans hdf⟩
    let cl0 : Fin (cubbiesPerFac testN) := ⟨0, cubbiesPerFac_testN_pos⟩
    have hfac0 := facLoad_zeroTheta_eq_card fun u hu => (hzero_coords u hu).1
    have hcub0 : cubbyLoad 0 testU testN zeroTheta S_cub ⟨0, hF_pos⟩ cl0 = #S_cub := by
      unfold cubbyLoad
      rw [Finset.filter_true_of_mem hzero_coords]
    have hcub_lt_cf : #S_cub < cubbiesPerFac testN := hScub_card ▸
      lt_of_le_of_lt deltaCub_add_two_le_half
        (cubbiesPerFac_bounds (c := 0) (n_max := testN) le_rfl)
    have hup := (hcub ⟨0, hF_pos⟩ cl0).1
    rw [hcub0, hfac0, Nat.div_eq_of_lt hcub_lt_cf, zero_add, hScub_card] at hup
    omega
  have hlt1 : 1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
    have := one_le_pow₀ (n := SuccinctWhp.cEff 0 + 3) ((by omega : 1 ≤ 2).trans two_le_testN)
    rw [one_div, ENNReal.inv_lt_one]
    exact_mod_cast (by omega : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3))
  exact ⟨pos_toOuterMeasure_of_zeroTheta_mem hmem_fac,
    toOuterMeasure_not_facConc_le (c := 0) le_rfl S_fac hSfac_le,
    pos_toOuterMeasure_of_zeroTheta_mem hmem_cub,
    toOuterMeasure_facConc_and_not_cubbyConc_le (c := 0) le_rfl S_cub hScub_le, hlt1⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSeedConc

end
