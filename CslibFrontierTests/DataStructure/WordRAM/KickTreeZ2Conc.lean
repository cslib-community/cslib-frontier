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

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0` across
both the tiny universe `U = 2 < n_max` (zero-`hnU` API checks) and the large universe
`testU = 4 * testN` exercising:
1. Shared `ConcHelpers` mini-table sizing (`bktTableCells_bounds`) and Zone-2 arithmetic bounds
   (`bktCapKick_le_z2CapKick`, `z2CapKick_le_slabScale_sq`, `numZ2Buckets_le_two_mul`,
   `facBits_add_z2SubBits_eq`, `z2StaticBits_le_nMax`).
2. Universally quantified `Function.update` coordinate invariance (`encodeKey_update_eq`,
   `z2BucketOf_update_eq`) paired with a concrete non-tautology and coordinate-`0` sensitivity
   witness (`oneBotSeedAt U ≠ zeroSeedAt U`, changing both `encodeKey` and `z2BucketOf` at seed
   `0` while preserving both at seed `25`).
3. All Zone-2 tail bounds (`toOuterMeasure_not_goodSeedAt_le`, `toOuterMeasure_cubbyLoad_gt_six_le`,
   `toOuterMeasure_z2BucketOverflow_seed24_le`, `toOuterMeasure_z2BucketOverflow_of_inv24_le`,
   `toOuterMeasure_z2BucketOverflow_le`, `toOuterMeasure_z2CubeSum_gt_le`, and
   `toOuterMeasure_sPrefMaxLoad_gt_le`), verified nontrivial (`< 1`):
   - At `U = 2 < testN`: nonempty 2-key window `Z.image toW0` and non-constant `Seed 24`-invariant
     family `evenFacSub Z`.
   - At `testU = 4 * testN`: large key set `Z` of size `SuccinctWhp.numBucketsWhp testN >
     4 * (slabScale testN) ^ 10` (so `hfac` fails for a constant map yet holds with per-facility
     load `1` under `zeroTheta testU`), non-constant `Seed 24`-invariant family `evenFacSub Z` with
     `4 * (slabScale testN) ^ 10 < #(evenFacSub Z (zeroTheta testU))`, and
     `SuccinctWhp.bWhp testN + cubbyExp testN + 2 ≤ keyBits testU` (exercising the non-empty
     `hkey` branch of `toOuterMeasure_sPrefMaxLoad_gt_le`).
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

/-- Concrete large key universe `U = 4 * testN > testN`. -/
@[expose] def testU : ℕ := 4 * testN

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Concrete non-zero single-seed element at universe `U`: bottom table returns `1` on coordinate
`0` and `0` elsewhere, so every `evalSalted` query evaluates to `1`. -/
@[expose] def oneBotSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  ⟨0, fun _ => 0,
    fun i _ => if i.val = 0 then ⟨1, (by decide : 1 < 5).trans_le (bkt_hs5 (c := 0) le_rfl)⟩
      else 0⟩

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Non-constant `Seed 24`-invariant subset selecting keys in `Z` whose facility index is even. -/
@[expose] def evenFacSub {U : ℕ} (Z : Finset (Fin U)) (θ : KickSeedPrefix 0 U testN 32) :
    Finset (Fin U) :=
  Z.filter fun u => (encodeKey 0 U testN θ u).fac % 2 = 0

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

private theorem bWhp_testN_gt :
    4 + 10 * Dynamic.logLogFactor testN < SuccinctWhp.bWhp testN := by
  have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := testN) le_rfl
  have hell := sixtyFive_le_logLogFactor (c := 0) (n_max := testN) le_rfl
  unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
  omega

private theorem dTabKick_zero_pos : 0 < dTabKick 0 :=
  Nat.mul_pos (Nat.mul_pos two_pos
    (lt_of_lt_of_le (by decide) (SuccinctWhp.le_qTabWhp _))) (Nat.succ_pos _)

private theorem bCharWhp_testN_pos : 0 < SuccinctWhp.bCharWhp testN := by
  have h := (by decide : 1 < 5).trans_le (bkt_hs5 (c := 0) (n_max := testN) le_rfl)
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h
  omega

private theorem equivFin_symm_zero :
    (Cslib.BitString.equivFin (SuccinctWhp.bCharWhp testN)).symm 0 = 0 :=
  (Cslib.BitString.equivFin _).symm_apply_eq.mpr
    (Fin.ext ((Nat.zero_mod _).trans (Cslib.BitString.val_equivFin_false _).symm))

private theorem evalSalted_zeroSeedAt (U : ℕ)
    (p : Fin (2 ^ SuccinctWhp.bCharWhp testN) × Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN) (zeroSeedAt U) p).val = 0 := by
  unfold BitPackedDoubleTabulation.evalSalted Cslib.Probability.simpleTabEval
  dsimp only [zeroSeedAt, BitPackedDoubleTabulation.Seed.bot]
  rw [Finset.sum_eq_zero fun _ _ => by simp only [Pi.zero_apply]; exact equivFin_symm_zero]
  exact Cslib.BitString.val_equivFin_false _

private theorem evalSalted_oneBotSeedAt (U : ℕ)
    (p : Fin (2 ^ SuccinctWhp.bCharWhp testN) × Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN)
      (oneBotSeedAt U) p).val = 1 := by
  let i0 : Fin (dTabKick 0) := ⟨0, dTabKick_zero_pos⟩
  unfold BitPackedDoubleTabulation.evalSalted Cslib.Probability.simpleTabEval
  rw [Finset.sum_eq_single i0]
  · dsimp only [oneBotSeedAt, BitPackedDoubleTabulation.Seed.bot, i0]
    rw [ite_eq_left rfl, Equiv.apply_symm_apply]
  · intro i _ hi
    dsimp only [oneBotSeedAt, BitPackedDoubleTabulation.Seed.bot]
    rw [ite_eq_right fun h => hi (Fin.ext h)]
    exact equivFin_symm_zero
  · exact fun h => absurd (Finset.mem_univ i0) h

private theorem evalFacSeed_zeroTheta (U xWord : ℕ) :
    evalFacSeed 0 U testN (zeroTheta U) xWord = 0 := by
  unfold evalFacSeed
  dsimp only
  rw [dite_eq_left (bkt_hs5 (c := 0) (n_max := testN) le_rfl)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_cases hk : k < SuccinctWhp.bWhp testN
  · rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb bCharWhp_testN_pos _ _ hk]
    split_ifs
    · dsimp only [zeroTheta]
      rw [evalSalted_zeroSeedAt, Nat.zero_testBit]
    · rfl
  · exact Nat.testBit_lt_two_pow
      ((MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ _ _ _ _ _ _).isLt.trans_le
        (Nat.pow_le_pow_right two_pos (not_lt.mp hk)))

private theorem evalFacSeed_update0_testBit0 (U xWord : ℕ) :
    (evalFacSeed 0 U testN (Function.update (zeroTheta U) 0 (oneBotSeedAt U)) xWord).testBit 0 =
      true := by
  have hb_pos : 0 < SuccinctWhp.bWhp testN := by
    have := bWhp_testN_gt
    omega
  unfold evalFacSeed
  dsimp only
  rw [dite_eq_left (bkt_hs5 (c := 0) (n_max := testN) le_rfl),
    MultiLimbDoubleTabulation.testBit_evalMultiLimb bCharWhp_testN_pos _ _ hb_pos]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, show (0 : ℕ) < 5 by decide, ↓reduceDIte,
    Function.update_self]
  rw [evalSalted_oneBotSeedAt]
  decide

private theorem encodeKey_fac_zeroTheta {U : ℕ} (u : Fin U)
    (hu : u.val < SuccinctWhp.numBucketsWhp testN) :
    (encodeKey 0 U testN (zeroTheta U) u).fac = u.val := by
  unfold encodeKey
  dsimp only
  rw [evalFacSeed_zeroTheta, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hu

private theorem encodeKey_fac_update0_zero {U : ℕ} (hU : 0 < U) :
    ((encodeKey 0 U testN (Function.update (zeroTheta U) 0 (oneBotSeedAt U)) ⟨0, hU⟩).fac).testBit
      0 = true := by
  unfold encodeKey
  dsimp only
  rw [Nat.zero_and, Nat.zero_xor]
  exact evalFacSeed_update0_testBit0 U _

private theorem z2BucketOf_testBit0 (U : ℕ) (θ : KickSeedPrefix 0 U testN 32) (u : Fin U) :
    (z2BucketOf 0 U testN θ u).val.testBit 0 = (encodeKey 0 U testN θ u).fac.testBit 0 := by
  have hb_pos : 0 < SuccinctWhp.bWhp testN := by
    have := bWhp_testN_gt
    omega
  have hz2_pos : 0 < z2BucketBits testN := by
    have hsum := facBits_add_z2SubBits_eq (c := 0) (n_max := testN) le_rfl
    omega
  unfold z2BucketOf numZ2Buckets
  dsimp only
  rw [Nat.testBit_mod_two_pow, decide_eq_true hz2_pos, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ SuccinctWhp.bWhp testN ≤ 0),
    Bool.false_and, Bool.or_false]

private theorem evenFacSub_update24 {U : ℕ} (Z : Finset (Fin U))
    (θ : KickSeedPrefix 0 U testN 32) (s : SingleKickSeed 0 U testN) :
    evenFacSub Z (Function.update θ 24 s) = evenFacSub Z θ :=
  Finset.filter_congr fun u _ => by
    rw [encodeKey_update_eq (j := 24) (by decide) θ s u]

private theorem evenFacSub_nonconst {U : ℕ} (hU : 0 < U) {Z : Finset (Fin U)} (h0 : ⟨0, hU⟩ ∈ Z) :
    evenFacSub Z (Function.update (zeroTheta U) 0 (oneBotSeedAt U)) ≠
      evenFacSub Z (zeroTheta U) := by
  intro heq
  have hmem0 : ⟨0, hU⟩ ∈ evenFacSub Z (zeroTheta U) := by
    rw [evenFacSub, Finset.mem_filter]
    refine ⟨h0, ?_⟩
    rw [encodeKey_fac_zeroTheta ⟨0, hU⟩ (Nat.two_pow_pos _)]
    rfl
  have hmem1 : ⟨0, hU⟩ ∈ evenFacSub Z (Function.update (zeroTheta U) 0 (oneBotSeedAt U)) :=
    heq.symm ▸ hmem0
  have hmod := (Finset.mem_filter.mp hmem1).2
  have hbit := encodeKey_fac_update0_zero hU
  rw [Nat.testBit_zero, decide_eq_true_eq] at hbit
  omega

/-- Coordinate updates preserve `encodeKey` (`24 ≤ j`) and `z2BucketOf` (`j ∉ {0, 24}`) for
arbitrary universe `U`, seed bundle `θ`, replacement seed `s`, and key `u`. -/
theorem test_update_invariance (U : ℕ) (θ : KickSeedPrefix 0 U testN 32)
    (s : SingleKickSeed 0 U testN) (u : Fin U) :
    encodeKey 0 U testN (Function.update θ 24 s) u = encodeKey 0 U testN θ u ∧
    encodeKey 0 U testN (Function.update θ 25 s) u = encodeKey 0 U testN θ u ∧
    z2BucketOf 0 U testN (Function.update θ 25 s) u = z2BucketOf 0 U testN θ u :=
  ⟨encodeKey_update_eq (by decide) θ s u,
    encodeKey_update_eq (by decide) θ s u,
    z2BucketOf_update_eq (by decide) (by decide) θ s u⟩

/-- Non-tautology and sensitivity witness for `test_update_invariance`: `oneBotSeedAt U ≠
zeroSeedAt U`, so updating coordinate `25` yields a distinct seed bundle while preserving
`encodeKey` and `z2BucketOf`, whereas updating coordinate `0` changes both `encodeKey` and
`z2BucketOf` on key `0`. -/
theorem test_update_invariance_nontrivial {U : ℕ} (hU : 0 < U) :
    let u0 : Fin U := ⟨0, hU⟩
    let θ0 := zeroTheta U
    let θ25 := Function.update θ0 25 (oneBotSeedAt U)
    let θ1 := Function.update θ0 0 (oneBotSeedAt U)
    θ25 ≠ θ0 ∧
    encodeKey 0 U testN θ25 u0 = encodeKey 0 U testN θ0 u0 ∧
    z2BucketOf 0 U testN θ25 u0 = z2BucketOf 0 U testN θ0 u0 ∧
    encodeKey 0 U testN θ1 u0 ≠ encodeKey 0 U testN θ0 u0 ∧
    z2BucketOf 0 U testN θ1 u0 ≠ z2BucketOf 0 U testN θ0 u0 := by
  intro u0 θ0 θ25 θ1
  have hθ25_ne : θ25 ≠ θ0 := by
    intro heq
    have h25 := congrFun heq 25
    dsimp only [θ25] at h25
    rw [Function.update_self] at h25
    have hbot := congrArg (fun s : SingleKickSeed 0 U testN =>
      (s.bot ⟨0, dTabKick_zero_pos⟩ 0).val) h25
    dsimp only [oneBotSeedAt, zeroTheta, zeroSeedAt, BitPackedDoubleTabulation.Seed.bot] at hbot
    rw [ite_eq_left rfl] at hbot
    change (1 : ℕ) = 0 % 2 ^ SuccinctWhp.bCharWhp testN at hbot
    rw [Nat.zero_mod] at hbot
    omega
  have hbit0 : (encodeKey 0 U testN θ0 u0).fac.testBit 0 = false := by
    rw [encodeKey_fac_zeroTheta u0 (Nat.two_pow_pos _)]
    exact Nat.zero_testBit 0
  have hbit1 : (encodeKey 0 U testN θ1 u0).fac.testBit 0 = true := encodeKey_fac_update0_zero hU
  have henc_ne : encodeKey 0 U testN θ1 u0 ≠ encodeKey 0 U testN θ0 u0 := fun heq => by
    have hb := congrArg (fun ek => ek.fac.testBit 0) heq
    rw [hbit1, hbit0] at hb
    exact Bool.noConfusion hb
  have hz2_ne : z2BucketOf 0 U testN θ1 u0 ≠ z2BucketOf 0 U testN θ0 u0 := fun heq => by
    have hb := congrArg (fun b : Fin (numZ2Buckets testN) => b.val.testBit 0) heq
    rw [z2BucketOf_testBit0, z2BucketOf_testBit0, hbit1, hbit0] at hb
    exact Bool.noConfusion hb
  exact ⟨hθ25_ne, encodeKey_update_eq (by decide) θ0 (oneBotSeedAt U) u0,
    z2BucketOf_update_eq (by decide) (by decide) θ0 (oneBotSeedAt U) u0, henc_ne, hz2_ne⟩

/-- Tiny-universe (`U = 2 < testN`) API checks for `GoodSeedAt`, `cubbyLoad`, and `z2CubeSum` on
the nonempty 2-key window `Z.image toW0` and the non-constant `Seed 24`-invariant family
`evenFacSub Z`. -/
theorem test_goodSeedAt_and_cubbyLoad_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    let W : Finset (Fin (2 ^ SuccinctWhp.w0Whp 2)) := Z.image toW0
    #W = 2 ∧
    evenFacSub Z (Function.update (zeroTheta 2) 0 (oneBotSeedAt 2)) ≠ evenFacSub Z (zeroTheta 2) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ¬ GoodSeedAt 25 W θ} ≤
      1 / (256 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 4)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad 0 2 testN θ Z f cl ≤ 6 * cubbySize testN} ≤
      1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ evenFacSub Z θ | (encodeKey 0 2 testN θ u).fac = f.val} ≤
            4 * (slabScale testN) ^ 10) ∧
        256 * numZ2Buckets testN < z2CubeSum 0 2 testN θ (evenFacSub Z θ)} ≤
      1 / (32 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro Z W
  have hcardW : #W = 2 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective Z (f := toW0) fun _ _ h => Fin.ext (congrArg Fin.val h)]
    simp [Z]
  have h2 : #Z ≤ 2 * testN := by
    have ht := two_le_testN
    simp only [Z, Finset.card_univ, Fintype.card_fin]
    omega
  have hW_le : #W ≤ 8 * testN := by
    have ht := two_le_testN
    omega
  exact ⟨hcardW, evenFacSub_nonconst (by decide) (Finset.mem_univ _),
    toOuterMeasure_not_goodSeedAt_le (c := 0) le_rfl 25 W hW_le,
    toOuterMeasure_cubbyLoad_gt_six_le (c := 0) le_rfl Z h2,
    toOuterMeasure_z2CubeSum_gt_le (c := 0) le_rfl (evenFacSub Z)
      (fun θ => (Finset.card_filter_le Z _).trans h2) (evenFacSub_update24 Z),
    inv16_testN_lt_one⟩

/-- Tiny-universe (`U = 2 < testN`) zero-`hnU` API acceptance checks for Zone-2 overflow and
`sPref` max-load tail bounds (paired with the non-degenerate large-universe test
`test_z2Conc_tail_bounds_largeU`). -/
theorem test_z2Conc_tail_bounds_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (SingleKickSeed 0 2 testN)).toOuterMeasure
      {s24 : SingleKickSeed 0 2 testN | ¬ ∀ b : Fin (numZ2Buckets testN),
        #{u ∈ Z | z2BucketOf 0 2 testN (Function.update (zeroTheta 2) 24 s24) u = b} ≤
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

private theorem numFac_le_testN : SuccinctWhp.numBucketsWhp testN ≤ testN :=
  (Nat.le_mul_of_pos_right _ (pow_pos (slabScale_pos testN) 12)).trans
    (numFac_mul_scale_pow12_le (c := 0) le_rfl)

private theorem four_mul_facCap_lt_numFac :
    4 * (4 * (slabScale testN) ^ 10) < SuccinctWhp.numBucketsWhp testN := by
  have hpow : 4 * (4 * (slabScale testN) ^ 10) = 2 ^ (4 + 10 * Dynamic.logLogFactor testN) := by
    unfold slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10, ← Nat.mul_assoc]
  rw [hpow]
  exact Nat.pow_lt_pow_right Nat.one_lt_two bWhp_testN_gt

private theorem keyBits_testU_ge :
    SuccinctWhp.bWhp testN + cubbyExp testN + 2 ≤ keyBits testU := by
  have hU : testU = 2 ^ (bMinKick 0 + 2) := by
    unfold testU testN kickThreshold
    rw [Nat.pow_add, show (2 ^ 2 : ℕ) = 4 by decide, Nat.mul_comm]
  have hkey : keyBits testU = bMinKick 0 + 2 := by
    unfold keyBits
    rw [hU, Nat.clog_pow 2 _ Nat.one_lt_two]
  have hlog : Nat.log 2 testN = bMinKick 0 := by
    unfold testN kickThreshold
    exact Nat.log_pow Nat.one_lt_two (bMinKick 0)
  have hb := bWhp_testN_gt
  unfold SuccinctWhp.bWhp cubbyExp at *
  omega

/-- The number of facilities at `testN` fits strictly inside the large key universe `testU`. -/
theorem numFac_lt_testU : SuccinctWhp.numBucketsWhp testN < testU := by
  have hle := numFac_le_testN
  have ht := two_le_testN
  unfold testU
  omega

/-- Large-universe (`testU = 4 * testN`) non-degenerate Zone-2 concentration checks:
`Z` has size `SuccinctWhp.numBucketsWhp testN > 4 * (slabScale testN) ^ 10` (so a constant map
fails `hfac`, while `zeroTheta testU` achieves per-facility load `1`), `evenFacSub Z` is a
non-constant `Seed 24`-invariant family with `4 * (slabScale testN) ^ 10 < #(evenFacSub Z
(zeroTheta testU))`, and `keyBits testU` satisfies the non-empty `hkey` regime of
`toOuterMeasure_sPrefMaxLoad_gt_le`. -/
theorem test_z2Conc_tail_bounds_largeU :
    let facKey (f : Fin (SuccinctWhp.numBucketsWhp testN)) : Fin testU :=
      ⟨f.val, f.isLt.trans numFac_lt_testU⟩
    let Z : Finset (Fin testU) := Finset.univ.image facKey
    let W : Finset (Fin (2 ^ SuccinctWhp.w0Whp testU)) := Z.image toW0
    4 * (slabScale testN) ^ 10 < #Z ∧
    #W = #Z ∧
    4 * (slabScale testN) ^ 10 < #(evenFacSub Z (zeroTheta testU)) ∧
    evenFacSub Z (Function.update (zeroTheta testU) 0 (oneBotSeedAt testU)) ≠
      evenFacSub Z (zeroTheta testU) ∧
    SuccinctWhp.bWhp testN + cubbyExp testN + 2 ≤ keyBits testU ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | ¬ GoodSeedAt 25 W θ} ≤
      1 / (256 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 4)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad 0 testU testN θ Z f cl ≤ 6 * cubbySize testN} ≤
      1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (SingleKickSeed 0 testU testN)).toOuterMeasure
      {s24 : SingleKickSeed 0 testU testN | ¬ ∀ b : Fin (numZ2Buckets testN),
        #{u ∈ Z | z2BucketOf 0 testU testN (Function.update (zeroTheta testU) 24 s24) u = b} ≤
          z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ evenFacSub Z θ | (encodeKey 0 testU testN θ u).fac = f.val} ≤
            4 * (slabScale testN) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets testN),
          #{u ∈ evenFacSub Z θ | z2BucketOf 0 testU testN θ u = b} ≤ z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ Z | (encodeKey 0 testU testN θ u).fac = f.val} ≤ 4 * (slabScale testN) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets testN),
          #{u ∈ Z | z2BucketOf 0 testU testN θ u = b} ≤ z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ evenFacSub Z θ | (encodeKey 0 testU testN θ u).fac = f.val} ≤
            4 * (slabScale testN) ^ 10) ∧
        256 * numZ2Buckets testN < z2CubeSum 0 testU testN θ (evenFacSub Z θ)} ≤
      1 / (32 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 testU testN 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad 0 testU testN θ Z f cl ≤ 6 * cubbySize testN) ∧
        ∃ f cl r, z2CapKick 0 testN < sPrefLoad 0 testU testN θ Z f cl r} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (16 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  intro facKey Z W
  have hcardZ : #Z = SuccinctWhp.numBucketsWhp testN := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective Finset.univ (f := facKey) fun _ _ h =>
      Fin.ext (Fin.mk.inj h), Finset.card_univ, Fintype.card_fin]
  have hcardW : #W = #Z :=
    Finset.card_image_of_injective Z (f := toW0) fun _ _ h => Fin.ext (Fin.mk.inj h)
  have hZ_le : #Z ≤ 2 * testN := by
    have hle := numFac_le_testN
    omega
  have hW_le : #W ≤ 8 * testN := by
    omega
  have hZ_gt : 4 * (slabScale testN) ^ 10 < #Z := by
    have h4cap := four_mul_facCap_lt_numFac
    omega
  have heven_gt : 4 * (slabScale testN) ^ 10 < #(evenFacSub Z (zeroTheta testU)) := by
    let half := SuccinctWhp.numBucketsWhp testN / 2
    let evenKey (k : Fin half) : Fin testU := facKey ⟨2 * k.val, by omega⟩
    have hinj : Function.Injective evenKey := fun _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only [evenKey, facKey] at hv
      omega)
    have hsub : Finset.univ.image evenKey ⊆ evenFacSub Z (zeroTheta testU) := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem facKey (Finset.mem_univ _), ?_⟩
      rw [encodeKey_fac_zeroTheta (evenKey k) (by dsimp only [evenKey, facKey]; omega)]
      dsimp only [evenKey, facKey]
      omega
    have hcard_half : half ≤ #(evenFacSub Z (zeroTheta testU)) := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have h4cap := four_mul_facCap_lt_numFac
    have hL : 1 ≤ (slabScale testN) ^ 10 := one_le_pow₀ (slabScale_pos testN)
    dsimp only [half] at hcard_half
    omega
  have h0Z : ⟨0, lt_trans (Nat.two_pow_pos _) numFac_lt_testU⟩ ∈ Z :=
    Finset.mem_image_of_mem facKey (Finset.mem_univ ⟨0, Nat.two_pow_pos _⟩)
  have hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
      #{u ∈ Z | (encodeKey 0 testU testN (zeroTheta testU) u).fac = f.val} ≤
        4 * (slabScale testN) ^ 10 := fun f => by
    have hfilt : {u ∈ Z | (encodeKey 0 testU testN (zeroTheta testU) u).fac = f.val} =
        {facKey f} := by
      ext u
      simp only [Z, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨g, rfl⟩, hg⟩
        rw [encodeKey_fac_zeroTheta (facKey g) g.isLt] at hg
        exact congrArg facKey (Fin.ext hg)
      · rintro rfl
        exact ⟨⟨f, rfl⟩, encodeKey_fac_zeroTheta (facKey f) f.isLt⟩
    rw [hfilt, Finset.card_singleton]
    have hL : 1 ≤ (slabScale testN) ^ 10 := one_le_pow₀ (slabScale_pos testN)
    omega
  exact ⟨hZ_gt, hcardW, heven_gt,
    evenFacSub_nonconst (lt_trans (Nat.two_pow_pos _) numFac_lt_testU) h0Z,
    keyBits_testU_ge,
    toOuterMeasure_not_goodSeedAt_le (c := 0) le_rfl 25 W hW_le,
    toOuterMeasure_cubbyLoad_gt_six_le (c := 0) le_rfl Z hZ_le,
    toOuterMeasure_z2BucketOverflow_seed24_le (c := 0) le_rfl (zeroTheta testU) Z hZ_le hfac,
    toOuterMeasure_z2BucketOverflow_of_inv24_le (c := 0) le_rfl (evenFacSub Z)
      (fun θ => (Finset.card_filter_le Z _).trans hZ_le) (evenFacSub_update24 Z),
    toOuterMeasure_z2BucketOverflow_le (c := 0) le_rfl Z hZ_le,
    toOuterMeasure_z2CubeSum_gt_le (c := 0) le_rfl (evenFacSub Z)
      (fun θ => (Finset.card_filter_le Z _).trans hZ_le) (evenFacSub_update24 Z),
    toOuterMeasure_sPrefMaxLoad_gt_le (c := 0) le_rfl Z,
    inv16_testN_lt_one⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeZ2Conc
