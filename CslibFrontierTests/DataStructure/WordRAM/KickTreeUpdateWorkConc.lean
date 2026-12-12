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
  have h2 := two_le_testN
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN := by
    unfold z2CapKick
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
  exact ⟨expect_minValidSalt_succ_le (c := 0) le_rfl 25 (zeroTheta 2) Finset.univ hcap,
    expect_sPrefUpdateWork_z2Cap_le (c := 0) le_rfl (fun _ _ => Finset.univ) (fun _ _ => 0),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => Finset.univ) (fun _ _ => 0),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => Finset.univ) (fun _ => h2_le)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- Zero key `0 : Fin (4 * testN)` for large-universe checks. -/
@[expose] def zeroKey4 : Fin (4 * testN) :=
  ⟨0, by have := two_le_testN; omega⟩

/-- Large-universe 2-key set `{0, testN}` inside `Fin (4 * testN)`. -/
@[expose] def pair0TestN : Finset (Fin (4 * testN)) :=
  {zeroKey4, ⟨testN, by have := two_le_testN; omega⟩}

private theorem card_pair0TestN : #pair0TestN = 2 := by
  have h2 := two_le_testN
  exact Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ testN; omega))

private theorem evalSingleSeed_zeroTheta_zero (U : ℕ) (j : Fin 32) (s x b : ℕ) :
    evalSingleSeed 0 U testN j (zeroTheta U) s x b =
      evalSingleSeed 0 U testN j (zeroTheta U) 0 0 b := rfl

private theorem evalFacSeed_zeroTheta_zero (U x : ℕ) :
    evalFacSeed 0 U testN (zeroTheta U) x = evalFacSeed 0 U testN (zeroTheta U) 0 := by
  unfold evalFacSeed
  dsimp only
  split_ifs with hs
  · have hb : 0 < SuccinctWhp.bCharWhp testN := by
      by_contra h0
      have hz : SuccinctWhp.bCharWhp testN = 0 := by omega
      rw [hz, pow_zero] at hs
      omega
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < SuccinctWhp.bWhp testN
    · rw [Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hk,
        Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hk]
      split_ifs
      · rfl
      · rfl
    · have hlt {m : Fin (2 ^ SuccinctWhp.bWhp testN)} : m.val.testBit k = false := by
        have hm : m.val < 2 ^ k :=
          m.isLt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hk))
        rw [← Nat.mod_eq_of_lt hm, ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and,
          Nat.testBit_two_pow_sub_one, decide_eq_false (lt_irrefl k), Bool.and_false]
      exact hlt.trans hlt.symm
  · rfl

private theorem testN_bit_splits :
    testN &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 ∧
      (testN >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1) = 0 ∧
      ((testN >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&& (cubbySize testN - 1) = 0 := by
  have hmul := numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl
  unfold SuccinctWhp.numBucketsWhp FeistelQuotient.slabScale at hmul
  rw [← Nat.pow_mul, ← Nat.pow_add] at hmul
  have hexp : SuccinctWhp.bWhp testN + 2 * cubbyExp testN = Nat.log 2 testN := by
    have heq := Nat.pow_right_injective le_rfl hmul
    unfold cubbyExp
    omega
  have htest : testN = 2 ^ (SuccinctWhp.bWhp testN + 2 * cubbyExp testN) := by
    rw [hexp]
    change 2 ^ bMinKick 0 = 2 ^ Nat.log 2 (2 ^ bMinKick 0)
    rw [Nat.log_pow Nat.one_lt_two]
  have h1 : testN &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 := by
    conv_lhs =>
      arg 1
      rw [htest]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_add, Nat.mul_mod_right]
  have hsh1 : testN >>> SuccinctWhp.bWhp testN = 2 ^ (2 * cubbyExp testN) := by
    conv_lhs =>
      arg 1
      rw [htest]
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_right _ (Nat.two_pow_pos _)]
  have h2 : (testN >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1) = 0 := by
    rw [hsh1, cubbySize, Nat.and_two_pow_sub_one_eq_mod, Nat.two_mul, Nat.pow_add,
      Nat.mul_mod_right]
  have hsh2 : (testN >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN = 2 ^ cubbyExp testN := by
    rw [hsh1, Nat.shiftRight_eq_div_pow, Nat.two_mul, Nat.pow_add,
      Nat.mul_div_right _ (Nat.two_pow_pos _)]
  have h3 :
      ((testN >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&& (cubbySize testN - 1) = 0 := by
    rw [hsh2, cubbySize, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  exact ⟨h1, h2, h3⟩

private theorem encodeKey_zero_eq_testN :
    let θ := zeroTheta (4 * testN)
    let u₁ : Fin (4 * testN) := ⟨testN, by have := two_le_testN; omega⟩
    (encodeKey 0 (4 * testN) testN θ zeroKey4).fac = (encodeKey 0 (4 * testN) testN θ u₁).fac ∧
      (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal =
        (encodeKey 0 (4 * testN) testN θ u₁).cLocal ∧
      (encodeKey 0 (4 * testN) testN θ zeroKey4).sPref =
        (encodeKey 0 (4 * testN) testN θ u₁).sPref := by
  intro θ u₁
  obtain ⟨hs1, hs2, hs3⟩ := testN_bit_splits
  have hu0 : zeroKey4.val = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    · unfold encodeKey
      dsimp only [θ, u₁]
      simp only [hu0, Nat.zero_and, Nat.zero_shiftRight, hs1, hs2, hs3,
        evalFacSeed_zeroTheta_zero, evalSingleSeed_zeroTheta_zero]

private theorem z2BucketOf_zero_eq_testN :
    let u₁ : Fin (4 * testN) := ⟨testN, by have := two_le_testN; omega⟩
    z2BucketOf 0 (4 * testN) testN (zeroTheta (4 * testN)) zeroKey4 =
      z2BucketOf 0 (4 * testN) testN (zeroTheta (4 * testN)) u₁ := by
  apply Fin.ext
  unfold z2BucketOf z2HashOf
  dsimp only
  rw [encodeKey_zero_eq_testN.1, evalSingleSeed_zeroTheta_zero,
    evalSingleSeed_zeroTheta_zero (4 * testN) 24 3 testN]

private theorem testN_branch_bounds :
    2 ≤ z2CapKick 0 testN ∧ 2 ≤ bktCapKick testN ∧ 2 ≤ 6 * cubbySize testN ∧
      2 ≤ 4 * (FeistelQuotient.slabScale testN) ^ 10 := by
  have hz2 : 2 ≤ z2CapKick 0 testN := by
    unfold z2CapKick
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
  have hbkt : 2 ≤ bktCapKick testN := by
    unfold bktCapKick
    omega
  have hcub : 2 ≤ 6 * cubbySize testN := by
    have hpos : 1 ≤ cubbySize testN := Nat.two_pow_pos _
    omega
  have hsc : 2 ≤ 4 * (FeistelQuotient.slabScale testN) ^ 10 := by
    unfold FeistelQuotient.slabScale
    have hpos : 1 ≤ (2 ^ Dynamic.logLogFactor testN) ^ 10 :=
      Nat.one_le_pow _ _ (Nat.two_pow_pos _)
    omega
  exact ⟨hz2, hbkt, hcub, hsc⟩

private theorem sPref_zeroTheta_pair0TestN :
    let θ := zeroTheta (4 * testN)
    {u ∈ insert zeroKey4 pair0TestN |
      (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ zeroKey4).fac ∧
      (encodeKey 0 (4 * testN) testN θ u).cLocal =
        (encodeKey 0 (4 * testN) testN θ zeroKey4).cLocal ∧
      (encodeKey 0 (4 * testN) testN θ u).sPref =
        (encodeKey 0 (4 * testN) testN θ zeroKey4).sPref} = pair0TestN := by
  have h0 : zeroKey4 ∈ pair0TestN := Finset.mem_insert_self _ _
  rw [Finset.insert_eq_of_mem h0]
  refine Finset.filter_true_of_mem fun u hu => ?_
  simp only [pair0TestN, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨encodeKey_zero_eq_testN.1.symm, encodeKey_zero_eq_testN.2.1.symm,
      encodeKey_zero_eq_testN.2.2.symm⟩

private theorem z2_zeroTheta_pair0TestN :
    let θ := zeroTheta (4 * testN)
    {u ∈ insert zeroKey4 pair0TestN |
      z2BucketOf 0 (4 * testN) testN θ u = z2BucketOf 0 (4 * testN) testN θ zeroKey4} =
      pair0TestN := by
  have h0 : zeroKey4 ∈ pair0TestN := Finset.mem_insert_self _ _
  rw [Finset.insert_eq_of_mem h0]
  refine Finset.filter_true_of_mem fun u hu => ?_
  simp only [pair0TestN, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · rfl
  · exact z2BucketOf_zero_eq_testN.symm

private theorem bktSubWork_zeroTheta_pos (j : Fin 32) :
    (0 : ℝ) < bktSubWork 0 (4 * testN) testN j (zeroTheta (4 * testN)) pair0TestN := by
  have hle := le_bktSubWork j (zeroTheta (4 * testN)) Subset.rfl
    (by rw [card_pair0TestN])
  have hpos : 0 < bktSubWork 0 (4 * testN) testN j (zeroTheta (4 * testN)) pair0TestN :=
    Nat.lt_of_lt_of_le (by rw [card_pair0TestN]; positivity) hle
  exact_mod_cast hpos

/-- Non-vacuous large-universe (`U = 4 * testN`) expected-work checks on `{0, testN}`,
certifying via `zeroTheta (4 * testN)` that `0` and `testN` collide in both Zone-1 `sPref` and
Zone-2 buckets (`#B = 2`), activating all three `if` branches with `0 < bktSubWork`. -/
theorem test_updateWork_expect_bounds_largeU :
    (𝔼 sd : SingleKickSeed 0 (4 * testN) testN,
      ((kickMinValidSalt 0 (4 * testN) testN 25 (Function.update (zeroTheta (4 * testN)) 25 sd)
        pair0TestN + 1 : ℕ) : ℝ)) ≤ 3 ∧
    (𝔼 θ : KickSeedPrefix 0 (4 * testN) testN 32,
      (let x : Fin (4 * testN) := zeroKey4
       let B := {u ∈ insert x pair0TestN |
          (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ x).fac ∧
          (encodeKey 0 (4 * testN) testN θ u).cLocal =
            (encodeKey 0 (4 * testN) testN θ x).cLocal ∧
          (encodeKey 0 (4 * testN) testN θ u).sPref =
            (encodeKey 0 (4 * testN) testN θ x).sPref}
       if #{u ∈ pair0TestN |
            (encodeKey 0 (4 * testN) testN θ u).fac =
              (encodeKey 0 (4 * testN) testN θ x).fac ∧
            (encodeKey 0 (4 * testN) testN θ u).cLocal =
              (encodeKey 0 (4 * testN) testN θ x).cLocal} ≤
            6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 (4 * testN) testN 25 θ B : ℝ) else 0)) ≤ 13500 ∧
    (𝔼 θ : KickSeedPrefix 0 (4 * testN) testN 32,
      (let x : Fin (4 * testN) := zeroKey4
       let B := {u ∈ insert x pair0TestN |
          (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ x).fac ∧
          (encodeKey 0 (4 * testN) testN θ u).cLocal =
            (encodeKey 0 (4 * testN) testN θ x).cLocal ∧
          (encodeKey 0 (4 * testN) testN θ u).sPref =
            (encodeKey 0 (4 * testN) testN θ x).sPref}
       if #{u ∈ pair0TestN |
            (encodeKey 0 (4 * testN) testN θ u).fac =
              (encodeKey 0 (4 * testN) testN θ x).fac ∧
            (encodeKey 0 (4 * testN) testN θ u).cLocal =
              (encodeKey 0 (4 * testN) testN θ x).cLocal} ≤
            6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ bktCapKick testN then
         (bktSubWork 0 (4 * testN) testN 25 θ B : ℝ) else 0)) ≤ 13500 ∧
    (𝔼 θ : KickSeedPrefix 0 (4 * testN) testN 32,
      (let x : Fin (4 * testN) := zeroKey4
       let B := {u ∈ insert x pair0TestN |
          z2BucketOf 0 (4 * testN) testN θ u = z2BucketOf 0 (4 * testN) testN θ x}
       if #{u ∈ pair0TestN |
            (encodeKey 0 (4 * testN) testN θ u).fac =
              (encodeKey 0 (4 * testN) testN θ x).fac} ≤
            4 * (FeistelQuotient.slabScale testN) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 (4 * testN) testN 26 θ B : ℝ) else 0)) ≤ 160 ∧
    0 < (let θ := zeroTheta (4 * testN)
         let x : Fin (4 * testN) := zeroKey4
         let B := {u ∈ insert x pair0TestN |
            (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ x).fac ∧
            (encodeKey 0 (4 * testN) testN θ u).cLocal =
              (encodeKey 0 (4 * testN) testN θ x).cLocal ∧
            (encodeKey 0 (4 * testN) testN θ u).sPref =
              (encodeKey 0 (4 * testN) testN θ x).sPref}
         if #{u ∈ pair0TestN |
              (encodeKey 0 (4 * testN) testN θ u).fac =
                (encodeKey 0 (4 * testN) testN θ x).fac ∧
              (encodeKey 0 (4 * testN) testN θ u).cLocal =
                (encodeKey 0 (4 * testN) testN θ x).cLocal} ≤
              6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
           (bktSubWork 0 (4 * testN) testN 25 θ B : ℝ) else 0) ∧
    0 < (let θ := zeroTheta (4 * testN)
         let x : Fin (4 * testN) := zeroKey4
         let B := {u ∈ insert x pair0TestN |
            (encodeKey 0 (4 * testN) testN θ u).fac = (encodeKey 0 (4 * testN) testN θ x).fac ∧
            (encodeKey 0 (4 * testN) testN θ u).cLocal =
              (encodeKey 0 (4 * testN) testN θ x).cLocal ∧
            (encodeKey 0 (4 * testN) testN θ u).sPref =
              (encodeKey 0 (4 * testN) testN θ x).sPref}
         if #{u ∈ pair0TestN |
              (encodeKey 0 (4 * testN) testN θ u).fac =
                (encodeKey 0 (4 * testN) testN θ x).fac ∧
              (encodeKey 0 (4 * testN) testN θ u).cLocal =
                (encodeKey 0 (4 * testN) testN θ x).cLocal} ≤
              6 * cubbySize testN ∧ 2 ≤ #B ∧ #B ≤ bktCapKick testN then
           (bktSubWork 0 (4 * testN) testN 25 θ B : ℝ) else 0) ∧
    0 < (let θ := zeroTheta (4 * testN)
         let x : Fin (4 * testN) := zeroKey4
         let B := {u ∈ insert x pair0TestN |
            z2BucketOf 0 (4 * testN) testN θ u = z2BucketOf 0 (4 * testN) testN θ x}
         if #{u ∈ pair0TestN |
              (encodeKey 0 (4 * testN) testN θ u).fac =
                (encodeKey 0 (4 * testN) testN θ x).fac} ≤
              4 * (FeistelQuotient.slabScale testN) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
           (bktSubWork 0 (4 * testN) testN 26 θ B : ℝ) else 0) := by
  have h2 := two_le_testN
  have hp_le : #pair0TestN ≤ 2 * testN := by rw [card_pair0TestN]; omega
  obtain ⟨hz2, hbkt, hcub, hsc⟩ := testN_branch_bounds
  have hcap : #pair0TestN ≤ z2CapKick 0 testN := card_pair0TestN.symm ▸ hz2
  have hc1 : #{u ∈ pair0TestN |
      (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) u).fac =
        (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) zeroKey4).fac ∧
      (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) u).cLocal =
        (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) zeroKey4).cLocal} ≤
      6 * cubbySize testN := (Finset.card_filter_le _ _).trans (card_pair0TestN.symm ▸ hcub)
  have hc2 : #{u ∈ pair0TestN |
      (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) u).fac =
        (encodeKey 0 (4 * testN) testN (zeroTheta (4 * testN)) zeroKey4).fac} ≤
      4 * (FeistelQuotient.slabScale testN) ^ 10 :=
    (Finset.card_filter_le _ _).trans (card_pair0TestN.symm ▸ hsc)
  refine ⟨expect_minValidSalt_succ_le (c := 0) le_rfl 25 (zeroTheta (4 * testN)) pair0TestN hcap,
    expect_sPrefUpdateWork_z2Cap_le (c := 0) le_rfl (fun _ _ => pair0TestN) (fun _ _ => zeroKey4),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => pair0TestN) (fun _ _ => zeroKey4),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => pair0TestN) (fun _ => hp_le)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => zeroKey4) (fun _ _ => rfl) (fun _ _ => rfl),
    ?_, ?_, ?_⟩
  · dsimp only
    rw [sPref_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [hc1, le_refl, hz2, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 25]
  · dsimp only
    rw [sPref_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [hc1, le_refl, hbkt, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 25]
  · dsimp only
    rw [z2_zeroTheta_pair0TestN, card_pair0TestN]
    simp only [hc2, le_refl, hz2, and_self, ↓reduceIte, bktSubWork_zeroTheta_pos 26]

end CslibFrontierTests.DataStructure.WordRAM.KickTreeUpdateWorkConc
