/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc

/-!
# Concrete Parameter, Invariance, and Tail Tests for `KickTree.ConcHelpers` and `KickTree.Z2Conc`

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`, and
tiny key universe `U = 2 < n_max` exercising:
1. Shared `ConcHelpers` mini-table sizing (`bktTableCells_bounds`) and Zone-2 arithmetic bounds
   (`bktCapKick_le_z2CapKick`, `z2CapKick_le_slabScale_sq`, `numZ2Buckets_le_two_mul`,
   `facBits_add_z2SubBits_eq`, `z2StaticBits_le_nMax`).
2. `updateSeedAt` coordinate invariance (`encodeKey_updateSeedAt_eq`,
   `z2BucketOf_updateSeedAt_eq`).
3. All Zone-2 tail bounds without `n_max ≤ U` (`toOuterMeasure_not_goodSeedAt_le`,
   `toOuterMeasure_z2BucketOverflow_seed24_le`, `toOuterMeasure_z2BucketOverflow_le`,
   `toOuterMeasure_z2CubeSum_gt_le`, `toOuterMeasure_cubbyLoad_gt_six_le`, and
   `toOuterMeasure_sPrefMaxLoad_gt_le`), verified nontrivial (`< 1`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeZ2Conc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped ENNReal

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  (0, (fun _ => 0, fun _ => 0))

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Mini-table sizing and Zone-2 parameter bounds hold at `c = 0, n_max = kickThreshold 0`. -/
theorem test_z2Conc_params_testN :
    (4 * 1 ^ 3 ≤ bktTableCells 1 ∧ bktTableCells 1 ≤ 32 * 1 ^ 3) ∧
      bktCapKick testN ≤ z2CapKick 0 testN ∧
      z2CapKick 0 testN ≤ (slabScale testN) ^ 2 ∧
      numZ2Buckets testN ≤ 2 * testN ∧
      SuccinctWhp.bWhp testN + z2SubBits testN = z2BucketBits testN ∧
      numZ2Buckets testN * z2TableCells testN * (Nat.log 2 testN + 2) ≤ testN :=
  ⟨bktTableCells_bounds le_rfl, bktCapKick_le_z2CapKick le_rfl,
    z2CapKick_le_slabScale_sq le_rfl, numZ2Buckets_le_two_mul le_rfl,
    facBits_add_z2SubBits_eq le_rfl, (z2StaticBits_le_nMax le_rfl).2⟩

/-- Coordinate updates preserve `encodeKey` (`24 ≤ j`) and `z2BucketOf` (`j ∉ {0, 24}`). -/
theorem test_updateSeedAt_invariance :
    let θ := zeroTheta 2
    let s := zeroSeedAt 2
    encodeKey 0 2 testN (updateSeedAt 25 θ s) 0 = encodeKey 0 2 testN θ 0 ∧
      z2BucketOf 0 2 testN (updateSeedAt 25 θ s) 1 = z2BucketOf 0 2 testN θ 1 :=
  ⟨encodeKey_updateSeedAt_eq (by decide) (zeroTheta 2) (zeroSeedAt 2) 0,
    z2BucketOf_updateSeedAt_eq (by decide) (by decide) (zeroTheta 2) (zeroSeedAt 2) 1⟩

private theorem two_le_testN : 2 ≤ testN :=
  (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))

private theorem inv16_testN_lt_one :
    1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 := two_le_testN
  have h1 : 1 < 16 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
    have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
    omega
  rw [one_div, ENNReal.inv_lt_one]
  exact_mod_cast h1

/-- Non-vacuous `GoodSeedAt`, cubby-load, and `z2CubeSum` concentration checks at `U = 2 < testN`.
-/
theorem test_goodSeedAt_and_cubbyLoad_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ¬ GoodSeedAt 25 (∅ : Finset (Fin (2 ^ SuccinctWhp.w0Whp 2))) θ} ≤
      1 / (256 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 4)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad 0 2 testN θ Z f cl ≤ 6 * cubbySize testN} ≤
      1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ Z | (encodeKey 0 2 testN θ u).fac = f.val} ≤ 4 * (slabScale testN) ^ 10) ∧
        256 * numZ2Buckets testN < z2CubeSum 0 2 testN θ Z} ≤
      1 / (32 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro Z
  have h2 : #Z ≤ 2 * testN := by
    have ht := two_le_testN
    simp only [Z, Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨toOuterMeasure_not_goodSeedAt_le (c := 0) le_rfl 25 ∅ (by decide),
    toOuterMeasure_cubbyLoad_gt_six_le (c := 0) le_rfl Z h2,
    toOuterMeasure_z2CubeSum_gt_le (c := 0) le_rfl (fun _ => Z) (fun _ => h2) fun _ _ => rfl,
    inv16_testN_lt_one⟩

/-- Non-vacuous Zone-2 overflow and `sPref` max-load tail bounds at `U = 2 < testN` (zero `hnU`).
-/
theorem test_z2Conc_tail_bounds_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (SingleKickSeed 0 2 testN)).toOuterMeasure
      {s24 : SingleKickSeed 0 2 testN | ¬ ∀ b : Fin (numZ2Buckets testN),
        #{u ∈ Z | z2BucketOf 0 2 testN (updateSeedAt 24 (zeroTheta 2) s24) u = b} ≤
          z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ Z | (encodeKey 0 2 testN θ u).fac = f.val} ≤ 4 * (slabScale testN) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets testN),
          #{u ∈ Z | z2BucketOf 0 2 testN θ u = b} ≤ z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad 0 2 testN θ Z f cl ≤ 6 * cubbySize testN) ∧
        ∃ f cl r, z2CapKick 0 testN < sPrefLoad 0 2 testN θ Z f cl r} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) := by
  intro Z
  have h2 : #Z ≤ 2 * testN := by
    have ht := two_le_testN
    simp only [Z, Finset.card_univ, Fintype.card_fin]
    omega
  have hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
      #{u ∈ Z | (encodeKey 0 2 testN (zeroTheta 2) u).fac = f.val} ≤
        4 * (slabScale testN) ^ 10 := fun _ => by
    have hL : 1 ≤ (slabScale testN) ^ 10 := one_le_pow₀ (slabScale_pos testN)
    exact (Finset.card_filter_le Z _).trans (by
      simp only [Z, Finset.card_univ, Fintype.card_fin]
      omega)
  exact ⟨toOuterMeasure_z2BucketOverflow_seed24_le (c := 0) le_rfl (zeroTheta 2) Z h2 hfac,
    toOuterMeasure_z2BucketOverflow_le (c := 0) le_rfl Z h2,
    toOuterMeasure_sPrefMaxLoad_gt_le (c := 0) le_rfl Z⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeZ2Conc
