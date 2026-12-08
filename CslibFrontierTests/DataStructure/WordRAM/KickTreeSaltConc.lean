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

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`, and
tiny key universe `U = 2 < n_max` exercising:
1. Salt budget & mini-table sizing (`sMaxKick_lt_two_pow_bCharWhp`, `bktTableExp_cap_cond`,
   `two_mul_sMaxKick_le_kIndepKick`) and pure `SaltConc` definitions.
2. All `SaltConc` high-probability tail bounds without `n_max ≤ U`
   (`toOuterMeasure_saltSearchFail_le`, `toOuterMeasure_saltSearchFail_of_inv_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`, and
   `toOuterMeasure_supSaltLogSum_le`), verified nontrivial (`< 1`).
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
  (0, (fun _ => 0, fun _ => 0))

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Salt budget and mini-table sizing bounds hold at `c = 0, n_max = kickThreshold 0`. -/
theorem test_saltConc_params_testN :
    sMaxKick 0 testN < 2 ^ SuccinctWhp.bCharWhp testN ∧
      (bktTableExp 2 ≤ SuccinctWhp.bCharWhp testN ∧ 4 * 2 ^ 2 ≤ 2 ^ bktTableExp 2) ∧
      2 * sMaxKick 0 testN ≤ kIndepKick testN := by
  have h2 : 2 ≤ z2CapKick 0 testN := by
    unfold z2CapKick
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
  exact ⟨sMaxKick_lt_two_pow_bCharWhp le_rfl, bktTableExp_cap_cond le_rfl h2,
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

/-- Non-vacuous `SaltConc` failure and bit-length sum tail bounds at `U = 2 < testN`. -/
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
    unfold z2CapKick
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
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

/-- Invariant-family tail checks (`toOuterMeasure_saltSearchFail_of_inv_le`,
`toOuterMeasure_saltBitLenSum_of_inv_le`) and hash width sanity check at `U = 2`. -/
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
    unfold z2CapKick
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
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

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltConc
