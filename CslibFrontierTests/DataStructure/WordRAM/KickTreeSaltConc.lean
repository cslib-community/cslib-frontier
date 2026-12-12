/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc

/-!
# Concrete Parameter and Tail Tests for `KickTree.SaltConc`

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`:
1. Salt budget & mini-table sizing (`sMaxKick_lt_two_pow_bCharWhp`, `bktTableExp_cap_cond`,
   `two_mul_sMaxKick_le_kIndepKick`) and pure `SaltConc` definitions.
2. Small-universe (`U = 2 < n_max`) signature and hash-width checks
   (`toOuterMeasure_saltSearchFail_le`, `toOuterMeasure_saltSearchFail_of_inv_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`,
   `toOuterMeasure_supSaltLogSum_le`, `< 1`); on a singleton bucket family the bit-length sum is
   bounded below `8 * n_max`.
3. Non-vacuous large-universe (`U = 4 * n_max`) tail bounds for `toOuterMeasure_saltSearchFail_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_saltSearchFail_of_inv_le`, and
   `toOuterMeasure_saltBitLenSum_of_inv_le` over `2 * n_max` disjoint 2-element buckets,
   certifying each failure and bit-length sum tail event nonempty via `zeroTheta (4 * testN)`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltConc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

private theorem two_le_z2CapKick : 2 ≤ z2CapKick 0 testN := by
  unfold z2CapKick
  exact (by decide : 2 ≤ 4 * 7 * 4).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))

/-- Salt budget and mini-table sizing bounds hold at `c = 0, n_max = kickThreshold 0`. -/
theorem test_saltConc_params_testN :
    sMaxKick 0 testN < 2 ^ SuccinctWhp.bCharWhp testN ∧
      (bktTableExp 2 ≤ SuccinctWhp.bCharWhp testN ∧ 4 * 2 ^ 2 ≤ 2 ^ bktTableExp 2) ∧
      2 * sMaxKick 0 testN ≤ kIndepKick testN :=
  ⟨sMaxKick_lt_two_pow_bCharWhp le_rfl, bktTableExp_cap_cond le_rfl two_le_z2CapKick,
    two_mul_sMaxKick_le_kIndepKick le_rfl⟩

/-- Salted primitive definitions typecheck and relate consistently on `Fin 2`. -/
theorem test_saltConc_primitives_tinyU :
    let θ := zeroTheta 2
    kickSaltCollisionFree 0 2 testN 25 θ Finset.univ (kickMinValidSalt 0 2 testN 25 θ Finset.univ) ∨
      kickMinValidSalt 0 2 testN 25 θ Finset.univ = sMaxKick 0 testN := by
  by_cases hlt : kickMinValidSalt 0 2 testN 25 (zeroTheta 2) Finset.univ < sMaxKick 0 testN
  · exact Or.inl (saltCollisionFree_minValidSalt _ _ hlt)
  · exact Or.inr (le_antisymm (minValidSalt_le _ _ _) (Nat.le_of_not_lt hlt))

private theorem two_le_testN : 2 ≤ testN :=
  (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))

private theorem inv64_testN_lt_one :
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 := two_le_testN
  have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
    have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
    omega
  rw [one_div, ENNReal.inv_lt_one]
  exact_mod_cast h1

/-- Small-universe (`U = 2 < testN`) signature check for `SaltConc` failure, bit-length sum,
and subset-supremum tail bounds (here a single 2-key bucket cannot exceed `8 * testN`). -/
theorem test_saltConc_tail_bounds_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ∃ B ∈ ({Z} : Finset (Finset (Fin 2))),
        kickMinValidSalt 0 2 testN 25 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ ({Z} : Finset (Finset (Fin 2))),
        Nat.log 2 (kickMinValidSalt 0 2 testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 2 testN θ Z,
        Nat.log 2 (supMinValidSalt 0 2 testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 := two_le_testN
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact two_le_z2CapKick
  have hcard1 : #({Finset.univ} : Finset (Finset (Fin 2))) ≤ 2 * testN := by
    rw [Finset.card_singleton]
    omega
  have hbi : #(({Finset.univ} : Finset (Finset (Fin 2))).biUnion id) ≤ 8 * testN := by
    rw [Finset.singleton_biUnion, id_eq]
    exact h2_le.trans (by omega)
  exact ⟨toOuterMeasure_saltSearchFail_le (c := 0) le_rfl 25 {Finset.univ} hcard1
      (fun B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_saltBitLenSum_gt_le (c := 0) le_rfl 25 {Finset.univ}
      (by simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton]) hcard1
      (fun B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_supSaltLogSum_le (c := 0) le_rfl Finset.univ h2_le,
    inv64_testN_lt_one⟩

/-- Small-universe (`U = 2 < testN`) signature check for invariant-family tail bounds
(`toOuterMeasure_saltSearchFail_of_inv_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`) and hash
width sanity check. -/
theorem test_saltConc_inv_and_hash_tinyU :
    (kickSaltHash 0 2 testN 25 (zeroTheta 2) 2 (0, 0)).val < bktTableCells 2 ∧
    (kickFullSaltHash 0 2 testN 25 (zeroTheta 2) (0, 0)).val < 2 ^ SuccinctWhp.bCharWhp testN ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | ∃ B ∈ ({Finset.univ} : Finset (Finset (Fin 2))),
        kickMinValidSalt 0 2 testN 26 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ ({Finset.univ} : Finset (Finset (Fin 2))),
        Nat.log 2 (kickMinValidSalt 0 2 testN 26 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) := by
  have h2 := two_le_testN
  have hcap : #(Finset.univ : Finset (Fin 2)) ≤ z2CapKick 0 testN := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact two_le_z2CapKick
  have hcard1 : ∀ _ : KickSeedPrefix 0 2 testN 32,
      #({Finset.univ} : Finset (Finset (Fin 2))) ≤ 2 * testN := fun _ => by
    rw [Finset.card_singleton]
    omega
  have hbi : ∀ _ : KickSeedPrefix 0 2 testN 32,
      #(({Finset.univ} : Finset (Finset (Fin 2))).biUnion id) ≤ 8 * testN := fun _ => by
    rw [Finset.singleton_biUnion, id_eq, Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨(kickSaltHash 0 2 testN 25 (zeroTheta 2) 2 (0, 0)).isLt,
    (kickFullSaltHash 0 2 testN 25 (zeroTheta 2) (0, 0)).isLt,
    toOuterMeasure_saltSearchFail_of_inv_le (c := 0) le_rfl 26 (fun _ => {Finset.univ})
      (fun _ _ => rfl) hcard1
      (fun _ B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi,
    toOuterMeasure_saltBitLenSum_of_inv_le (c := 0) le_rfl 26 (fun _ => {Finset.univ})
      (fun _ _ => rfl)
      (fun _ => by simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton])
      hcard1
      (fun _ B hB => (Finset.mem_singleton.mp hB).symm ▸ hcap) hbi⟩

/-- Disjoint 2-element test bucket `{2 * k, 2 * k + 1}` inside `Fin (4 * testN)`. -/
@[expose] def pairBucket (k : Fin (2 * testN)) : Finset (Fin (4 * testN)) :=
  {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

/-- Family of `2 * testN` pairwise disjoint 2-element buckets inside `Fin (4 * testN)`. -/
@[expose] def pairBuckets : Finset (Finset (Fin (4 * testN))) :=
  Finset.univ.image pairBucket

private theorem pairBucket_injective : Function.Injective pairBucket := by
  intro k₁ k₂ h
  have hmem : (⟨2 * k₁.val, by omega⟩ : Fin (4 * testN)) ∈ pairBucket k₂ := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  simp only [pairBucket, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
  exact Fin.ext (by omega)

private theorem pairBuckets_card : #pairBuckets = 2 * testN := by
  rw [pairBuckets, Finset.card_image_of_injective _ pairBucket_injective,
    Finset.card_univ, Fintype.card_fin]

private theorem pairBuckets_props :
    (pairBuckets : Set (Finset (Fin (4 * testN)))).PairwiseDisjoint id ∧
      #pairBuckets ≤ 2 * testN ∧
      (∀ B ∈ pairBuckets, #B ≤ z2CapKick 0 testN) ∧
      #(pairBuckets.biUnion id) ≤ 8 * testN := by
  refine ⟨?_, pairBuckets_card.le, ?_, ?_⟩
  · intro B₁ h1 B₂ h2 hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hk : k₁ ≠ k₂ := fun heq => hne (congrArg pairBucket heq)
    change Disjoint (pairBucket k₁) (pairBucket k₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [pairBucket, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu1 hu2
    exact hk (Fin.ext (by omega))
  · intro B hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    rw [pairBucket, Finset.card_pair (Fin.ne_of_val_ne (by dsimp only; omega))]
    exact two_le_z2CapKick
  · exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)

private theorem kickMinValidSalt_zeroTheta_eq {U : ℕ} (j : Fin 32)
    {B : Finset (Fin U)} {u v : Fin U} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    kickMinValidSalt 0 U testN j (zeroTheta U) B = sMaxKick 0 testN := by
  classical
  have hconst : ∀ s : ℕ,
      kickSaltHash 0 U testN j (zeroTheta U) (#B) (s, u) =
        kickSaltHash 0 U testN j (zeroTheta U) (#B) (s, v) := fun _ => rfl
  unfold kickMinValidSalt minValidSalt
  split_ifs with hex
  · obtain ⟨s, _, hcf⟩ := hex
    exact absurd (hconst s) (hcf u hu v hv huv)
  · rfl

private theorem kickMinValidSalt_zeroTheta_pairBucket (j : Fin 32) {B : Finset (Fin (4 * testN))}
    (hB : B ∈ pairBuckets) :
    kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B = sMaxKick 0 testN := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
  exact kickMinValidSalt_zeroTheta_eq j (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Fin.ne_of_val_ne (by dsimp only; omega))

private theorem sum_zeroTheta_pairBuckets_gt (j : Fin 32) :
    8 * testN < ∑ B ∈ pairBuckets,
      Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B + 1) := by
  have h2 := two_le_testN
  have hlog_n : 1 ≤ Nat.log 2 testN := Nat.le_log_of_pow_le Nat.one_lt_two h2
  have hs_ge : 2 ^ 5 ≤ sMaxKick 0 testN + 1 := by
    unfold sMaxKick
    have : 4 * (SuccinctWhp.cEff 0 + 8) * 1 ≤ 4 * (SuccinctWhp.cEff 0 + 8) * Nat.log 2 testN :=
      Nat.mul_le_mul_left _ hlog_n
    omega
  have hlog_s : 5 ≤ Nat.log 2 (sMaxKick 0 testN + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hs_ge
  have hsum : ∑ B ∈ pairBuckets,
      Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN j (zeroTheta (4 * testN)) B + 1) =
      (2 * testN) * Nat.log 2 (sMaxKick 0 testN + 1) := by
    rw [Finset.sum_congr rfl fun B hB => by rw [kickMinValidSalt_zeroTheta_pairBucket j hB],
      Finset.sum_const, smul_eq_mul, pairBuckets_card]
  rw [hsum]
  nlinarith

/-- Non-vacuous `SaltConc` failure and bit-length sum tail bounds at `U = 4 * testN` (`j = 25`)
over `2 * testN` disjoint 2-element buckets, certifying both measured tail events nonempty via
`zeroTheta (4 * testN)`. -/
theorem test_saltConc_tail_bounds_largeU :
    (zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN}) ∧
    (zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)}) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 25 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  obtain ⟨hdisj, hcard, hcap, hbi⟩ := pairBuckets_props
  have hB0 : pairBucket ⟨0, by have := two_le_testN; omega⟩ ∈ pairBuckets :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ⟨⟨_, hB0, kickMinValidSalt_zeroTheta_pairBucket 25 hB0⟩,
    sum_zeroTheta_pairBuckets_gt 25,
    toOuterMeasure_saltSearchFail_le (c := 0) le_rfl 25 pairBuckets hcard hcap hbi,
    toOuterMeasure_saltBitLenSum_gt_le (c := 0) le_rfl 25 pairBuckets hdisj hcard hcap hbi,
    inv64_testN_lt_one⟩

/-- Non-vacuous invariant-family `SaltConc` failure and bit-length sum tail bounds at
`U = 4 * testN` (`j = 26`) over `2 * testN` disjoint 2-element buckets, certifying both measured
tail events nonempty via `zeroTheta (4 * testN)`. -/
theorem test_saltConc_inv_tail_bounds_largeU :
    (zeroTheta (4 * testN) ∈
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN}) ∧
    (zeroTheta (4 * testN) ∈
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)}) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | ∃ B ∈ pairBuckets,
        kickMinValidSalt 0 (4 * testN) testN 26 θ B = sMaxKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 (4 * testN) testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ pairBuckets,
        Nat.log 2 (kickMinValidSalt 0 (4 * testN) testN 26 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  obtain ⟨hdisj, hcard, hcap, hbi⟩ := pairBuckets_props
  have hB0 : pairBucket ⟨0, by have := two_le_testN; omega⟩ ∈ pairBuckets :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ⟨⟨_, hB0, kickMinValidSalt_zeroTheta_pairBucket 26 hB0⟩,
    sum_zeroTheta_pairBuckets_gt 26,
    toOuterMeasure_saltSearchFail_of_inv_le (c := 0) le_rfl 26 (fun _ => pairBuckets)
      (fun _ _ => rfl) (fun _ => hcard) (fun _ => hcap) (fun _ => hbi),
    toOuterMeasure_saltBitLenSum_of_inv_le (c := 0) le_rfl 26 (fun _ => pairBuckets)
      (fun _ _ => rfl) (fun _ => hdisj) (fun _ => hcard) (fun _ => hcap) (fun _ => hbi),
    inv64_testN_lt_one⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltConc
