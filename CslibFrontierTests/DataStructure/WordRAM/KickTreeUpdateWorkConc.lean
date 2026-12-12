/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.UpdateWorkConc

/-!
# Concrete Expected-Work Tests for `KickTree.UpdateWorkConc`

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`:
1. Subset-supremum work `bktSubWork` and `le_bktSubWork`.
2. Small-universe (`U = 2 < n_max`) API/wiring checks (`expect_minValidSalt_succ_le`,
   `expect_sPrefUpdateWork_z2Cap_le`, `expect_sPrefUpdateWork_le`, `expect_z2UpdateWork_le`
   with zero `n_max ≤ U` hypotheses; on `Fin 2`, `0` and `1` never collide so `2 ≤ #B` vanishes).
3. Non-vacuous large-universe (`U = 4 * n_max`) expected-work bounds on `S = {0, testN}` with
   explicit witness `zeroTheta (4 * testN)` certifying `#B = 2` collision and strict positivity of
   every Zone-1 and Zone-2 rebuild-work integrand.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeUpdateWorkConc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Finset
open scoped BigOperators

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Subset-supremum work `bktSubWork` bounds single-subset work via `le_bktSubWork`. -/
theorem test_le_bktSubWork_tinyU :
    (#(Finset.univ : Finset (Fin 2))) ^ 3 *
      (kickMinValidSalt 0 2 testN 25 (zeroTheta 2) Finset.univ + 1) ≤
      bktSubWork 0 2 testN 25 (zeroTheta 2) Finset.univ :=
  le_bktSubWork 25 (zeroTheta 2) Subset.rfl (by decide)

private theorem two_le_testN : 2 ≤ testN :=
  (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))

/-- Small-universe (`U = 2 < testN`) API wiring checks for expected salt-trial and Zone-1/Zone-2
rebuild work (`0` and `1` differ on low bits, so the `2 ≤ #B` branches vanish on `Fin 2`). -/
theorem test_updateWork_expect_bounds_tinyU :
    (𝔼 sd : SingleKickSeed 0 2 testN,
      ((kickMinValidSalt 0 2 testN 25 (Function.update (zeroTheta 2) 25 sd) Finset.univ + 1 :
        ℕ) : ℝ)) ≤ 3 ∧
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let S := (Finset.univ : Finset (Fin 2))
       let x : Fin 2 := 0
       let B := {u ∈ insert x S |
          (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
          (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal ∧
          (encodeKey 0 2 testN θ u).sPref = (encodeKey 0 2 testN θ x).sPref}
       if #{u ∈ S | (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
            (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal} ≤
            6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 2 testN 25 θ B : ℝ) else 0)) ≤ 13500 ∧
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let S := (Finset.univ : Finset (Fin 2))
       let x : Fin 2 := 0
       let B := {u ∈ insert x S |
          (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
          (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal ∧
          (encodeKey 0 2 testN θ u).sPref = (encodeKey 0 2 testN θ x).sPref}
       if #{u ∈ S | (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
            (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal} ≤
            6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ bktCapKick testN then
         (bktSubWork 0 2 testN 25 θ B : ℝ) else 0)) ≤ 13500 ∧
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let x : Fin 2 := 0
       let B := {u ∈ insert x (Finset.univ : Finset (Fin 2)) |
          z2BucketOf 0 2 testN θ u = z2BucketOf 0 2 testN θ x}
       if #{u ∈ (Finset.univ : Finset (Fin 2)) |
            (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac} ≤
            4 * (slabScale testN) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 2 testN 26 θ B : ℝ) else 0)) ≤ 160 := by
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact two_le_testN.trans (Nat.le_mul_of_pos_left testN (by decide))
  have hbkt : #(Finset.univ : Finset (Fin 2)) ≤ bktCapKick testN := by
    unfold bktCapKick
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN :=
    hbkt.trans (bktCapKick_le_z2CapKick le_rfl)
  exact ⟨expect_minValidSalt_succ_le (c := 0) le_rfl 25 (zeroTheta 2) Finset.univ hcap,
    expect_sPrefUpdateWork_z2Cap_le (c := 0) le_rfl (fun _ _ => Finset.univ) (fun _ _ => 0),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => Finset.univ) (fun _ _ => 0),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => Finset.univ) (fun _ => h2_le)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)⟩

private theorem zero_lt_four_mul_testN : 0 < 4 * testN :=
  Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) two_le_testN)

private theorem testN_lt_four_mul_testN : testN < 4 * testN := by
  have := two_le_testN
  omega

private def zeroKey4 : Fin (4 * testN) :=
  ⟨0, zero_lt_four_mul_testN⟩

private def testNKey4 : Fin (4 * testN) :=
  ⟨testN, testN_lt_four_mul_testN⟩

private def pair0TestN : Finset (Fin (4 * testN)) :=
  {zeroKey4, testNKey4}

private theorem card_pair0TestN : #pair0TestN = 2 :=
  Finset.card_pair
    (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le (by decide) two_le_testN)))

private theorem evalSingleSeed_zeroTheta_zero (U : ℕ) (j : Fin 32) (s x b : ℕ) :
    evalSingleSeed 0 U testN j (zeroTheta U) s x b =
      evalSingleSeed 0 U testN j (zeroTheta U) 0 0 b := rfl

private theorem evalFacSeed_zeroTheta_zero (U x : ℕ) :
    evalFacSeed 0 U testN (zeroTheta U) x = evalFacSeed 0 U testN (zeroTheta U) 0 := by
  unfold evalFacSeed
  dsimp only
  split_ifs with hs
  · have hb : 0 < SuccinctWhp.bCharWhp testN :=
      Nat.pos_of_ne_zero fun hz => by simp [hz] at hs
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < SuccinctWhp.bWhp testN
    · rw [Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hk,
        Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hk]
      split_ifs <;> rfl
    · have hlt {m : Fin (2 ^ SuccinctWhp.bWhp testN)} : m.val.testBit k = false :=
        Nat.testBit_lt_two_pow
          (m.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hk)))
      exact hlt.trans hlt.symm
  · rfl

private theorem testN_bit_splits :
    testN &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 ∧
      (testN >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1) = 0 ∧
      ((testN >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&& (cubbySize testN - 1) = 0 := by
  have hmul := numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl
  have hpow : 2 ^ Nat.log 2 testN = testN := by
    change 2 ^ Nat.log 2 (2 ^ bMinKick 0) = 2 ^ bMinKick 0
    rw [Nat.log_pow Nat.one_lt_two]
  have hcub : (FeistelQuotient.slabScale testN) ^ 12 = cubbySize testN * cubbySize testN := by
    rw [cubbySize_eq_slabScale_pow, ← pow_add]
  rw [hpow, SuccinctWhp.numBucketsWhp, hcub] at hmul
  have hsh1 : testN >>> SuccinctWhp.bWhp testN = cubbySize testN * cubbySize testN := by
    rw [Nat.shiftRight_eq_div_pow]
    nth_rw 1 [← hmul]
    rw [Nat.mul_div_right _ (Nat.two_pow_pos _)]
  have h1 : testN &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    nth_rw 1 [← hmul]
    rw [Nat.mul_mod_right]
  refine ⟨h1, by rw [hsh1, cubbySize, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_right], ?_⟩
  rw [hsh1, Nat.shiftRight_eq_div_pow, cubbySize, Nat.mul_div_right _ (Nat.two_pow_pos _),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

private theorem encodeKey_zero_eq_testN :
    let θ := zeroTheta (4 * testN)
    (encodeKey 0 (4 * testN) testN θ zeroKey4).fac =
        (encodeKey 0 (4 * testN) testN θ testNKey4).fac ∧
      (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal =
        (encodeKey 0 (4 * testN) testN θ testNKey4).cLocal ∧
      (encodeKey 0 (4 * testN) testN θ zeroKey4).sPref =
        (encodeKey 0 (4 * testN) testN θ testNKey4).sPref := by
  intro θ
  obtain ⟨hs1, hs2, hs3⟩ := testN_bit_splits
  have hu0 : zeroKey4.val = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    · unfold encodeKey
      dsimp only [θ, testNKey4]
      simp only [hu0, Nat.zero_and, Nat.zero_shiftRight, hs1, hs2, hs3,
        evalFacSeed_zeroTheta_zero, evalSingleSeed_zeroTheta_zero]

private theorem z2BucketOf_zero_eq_testN :
    z2BucketOf 0 (4 * testN) testN (zeroTheta (4 * testN)) zeroKey4 =
      z2BucketOf 0 (4 * testN) testN (zeroTheta (4 * testN)) testNKey4 := by
  apply Fin.ext
  unfold z2BucketOf z2HashOf
  dsimp only
  rw [encodeKey_zero_eq_testN.1, evalSingleSeed_zeroTheta_zero,
    evalSingleSeed_zeroTheta_zero (4 * testN) 24 3 testNKey4.val]

private theorem testN_branch_bounds :
    2 ≤ z2CapKick 0 testN ∧ 2 ≤ bktCapKick testN ∧ 2 ≤ 6 * cubbySize testN ∧
      2 ≤ 4 * (FeistelQuotient.slabScale testN) ^ 10 := by
  have hbkt : 2 ≤ bktCapKick testN := by
    unfold bktCapKick
    omega
  have hz2 : 2 ≤ z2CapKick 0 testN := hbkt.trans (bktCapKick_le_z2CapKick le_rfl)
  have hcub : 2 ≤ 6 * cubbySize testN :=
    Nat.le_trans (by decide) (Nat.mul_le_mul_left 6 (Nat.two_pow_pos _))
  have hsc : 2 ≤ 4 * (FeistelQuotient.slabScale testN) ^ 10 :=
    Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 (Nat.one_le_pow _ _ (Nat.two_pow_pos _)))
  exact ⟨hz2, hbkt, hcub, hsc⟩

private theorem filter_pair0TestN_eq {P : Fin (4 * testN) → Prop} [DecidablePred P]
    (h0 : P zeroKey4) (h1 : P testNKey4) :
    {u ∈ insert zeroKey4 pair0TestN | P u} = pair0TestN := by
  have hmem : zeroKey4 ∈ pair0TestN := by
    unfold pair0TestN
    exact Finset.mem_insert_self _ _
  rw [Finset.insert_eq_of_mem hmem]
  refine Finset.filter_true_of_mem fun u hu => ?_
  simp only [pair0TestN, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact h0
  · exact h1

private theorem sPref_zeroTheta_pair0TestN :
    let θ := zeroTheta (4 * testN)
    {u ∈ insert zeroKey4 pair0TestN |
      (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ zeroKey4).fac ∧
      (encodeKey 0 (4 * testN) testN θ u).cLocal =
        (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal ∧
      (encodeKey 0 (4 * testN) testN θ u).sPref =
        (encodeKey 0 (4 * testN) testN θ zeroKey4).sPref} = pair0TestN :=
  filter_pair0TestN_eq ⟨rfl, rfl, rfl⟩
    ⟨encodeKey_zero_eq_testN.1.symm, encodeKey_zero_eq_testN.2.1.symm,
      encodeKey_zero_eq_testN.2.2.symm⟩

private theorem z2_zeroTheta_pair0TestN :
    let θ := zeroTheta (4 * testN)
    {u ∈ insert zeroKey4 pair0TestN |
      z2BucketOf 0 (4 * testN) testN θ u = z2BucketOf 0 (4 * testN) testN θ zeroKey4} =
      pair0TestN :=
  filter_pair0TestN_eq rfl z2BucketOf_zero_eq_testN.symm

private theorem bktSubWork_zeroTheta_pos (j : Fin 32) :
    (0 : ℝ) < bktSubWork 0 (4 * testN) testN j (zeroTheta (4 * testN)) pair0TestN := by
  have hle := le_bktSubWork j (zeroTheta (4 * testN)) Subset.rfl card_pair0TestN.ge
  have h0 : 0 < (#pair0TestN) ^ 3 *
      (kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) pair0TestN + 1) := by
    rw [card_pair0TestN]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  exact_mod_cast h0.trans_le hle

/-- Non-vacuous large-universe (`U = 4 * testN`) expected-work checks on `{0, testN}`,
certifying via `zeroTheta (4 * testN)` that `0` and `testN` collide in both Zone-1 `sPref` and
Zone-2 buckets (`#B = 2`), activating all three `if` branches with `0 < bktSubWork`. -/
example :
    let fZone1 : ℕ → KickSeedPrefix 0 (4 * testN) testN 32 → ℝ := fun cap θ =>
      let B := {u ∈ insert zeroKey4 pair0TestN |
        (encodeKey 0 (4 * testN) testN θ u).fac =
          (encodeKey 0 (4 * testN) testN θ zeroKey4).fac ∧
        (encodeKey 0 (4 * testN) testN θ u).cLocal =
          (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal ∧
        (encodeKey 0 (4 * testN) testN θ u).sPref =
          (encodeKey 0 (4 * testN) testN θ zeroKey4).sPref}
      if #{u ∈ pair0TestN |
          (encodeKey 0 (4 * testN) testN θ u).fac =
            (encodeKey 0 (4 * testN) testN θ zeroKey4).fac ∧
          (encodeKey 0 (4 * testN) testN θ u).cLocal =
            (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal} ≤
            6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ cap then
        (bktSubWork 0 (4 * testN) testN 25 θ B : ℝ) else 0
    let fZone2 : KickSeedPrefix 0 (4 * testN) testN 32 → ℝ := fun θ =>
      let B := {u ∈ insert zeroKey4 pair0TestN |
        z2BucketOf 0 (4 * testN) testN θ u = z2BucketOf 0 (4 * testN) testN θ zeroKey4}
      if #{u ∈ pair0TestN |
          (encodeKey 0 (4 * testN) testN θ u).fac =
            (encodeKey 0 (4 * testN) testN θ zeroKey4).fac} ≤
            4 * (FeistelQuotient.slabScale testN) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
        (bktSubWork 0 (4 * testN) testN 26 θ B : ℝ) else 0
    (𝔼 sd : SingleKickSeed 0 (4 * testN) testN,
      ((kickMinValidSalt 0 (4 * testN) testN 25 (Function.update (zeroTheta (4 * testN)) 25 sd)
        pair0TestN + 1 : ℕ) : ℝ)) ≤ 3 ∧
    (𝔼 θ, fZone1 (z2CapKick 0 testN) θ) ≤ 13500 ∧
    (𝔼 θ, fZone1 (bktCapKick testN) θ) ≤ 13500 ∧
    (𝔼 θ, fZone2 θ) ≤ 160 ∧
    0 < fZone1 (z2CapKick 0 testN) (zeroTheta (4 * testN)) ∧
    0 < fZone1 (bktCapKick testN) (zeroTheta (4 * testN)) ∧
    0 < fZone2 (zeroTheta (4 * testN)) := by
  intro fZone1 fZone2
  have hp_le : #pair0TestN ≤ 2 * testN := by
    rw [card_pair0TestN]
    exact two_le_testN.trans (Nat.le_mul_of_pos_left testN (by decide))
  obtain ⟨hz2, hbkt, hcub, hsc⟩ := testN_branch_bounds
  have hcap : #pair0TestN ≤ z2CapKick 0 testN := card_pair0TestN.symm ▸ hz2
  refine ⟨expect_minValidSalt_succ_le (c := 0) le_rfl 25 (zeroTheta (4 * testN)) pair0TestN hcap,
    expect_sPrefUpdateWork_z2Cap_le (c := 0) le_rfl (fun _ _ => pair0TestN) (fun _ _ => zeroKey4),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => pair0TestN) (fun _ _ => zeroKey4),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => pair0TestN) (fun _ => hp_le)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => zeroKey4) (fun _ _ => rfl) (fun _ _ => rfl),
    ?_, ?_, ?_⟩
  · dsimp only [fZone1]
    rw [sPref_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [(Finset.card_filter_le _ _).trans (card_pair0TestN.symm ▸ hcub),
      le_refl, hz2, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 25]
  · dsimp only [fZone1]
    rw [sPref_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [(Finset.card_filter_le _ _).trans (card_pair0TestN.symm ▸ hcub),
      le_refl, hbkt, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 25]
  · dsimp only [fZone2]
    rw [z2_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [(Finset.card_filter_le _ _).trans (card_pair0TestN.symm ▸ hsc),
      le_refl, hz2, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 26]

end CslibFrontierTests.DataStructure.WordRAM.KickTreeUpdateWorkConc
