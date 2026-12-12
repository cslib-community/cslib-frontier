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

Plain-import (`public import`, no `import all`) checks at `c = 0`, `n_max = kickThreshold 0`, and
tiny key universe `U = 2 < n_max` exercising:
1. Subset-supremum work `bktSubWork` and `le_bktSubWork`.
2. Single-bucket expected salted search trials (`expect_minValidSalt_succ_le`, `≤ 3`).
3. Zone-1 and Zone-2 expected bucket-rebuild work (`expect_sPrefUpdateWork_z2Cap_le`,
   `expect_sPrefUpdateWork_le` `≤ 13500`, and `expect_z2UpdateWork_le` `≤ 160`) with zero
   `n_max ≤ U` hypotheses.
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

/-- Non-vacuous expected salt-trial and Zone-1/Zone-2 rebuild work checks at `U = 2 < testN`. -/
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

/-- Boundary check when `SOf` / `Z2Of` are empty (`#B = 1 < 2`, conditioning event `Cond` has
probability `0`): all three indicator-truncated expectation bounds still hold without `0 < ℙ[Cond]`
(the gated expectation is `0`). -/
example :
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let S := (∅ : Finset (Fin 2))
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
      (let S := (∅ : Finset (Fin 2))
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
       let B := {u ∈ insert x (∅ : Finset (Fin 2)) |
          z2BucketOf 0 2 testN θ u = z2BucketOf 0 2 testN θ x}
       if #{u ∈ (∅ : Finset (Fin 2)) |
            (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac} ≤
            4 * (slabScale testN) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 2 testN 26 θ B : ℝ) else 0)) ≤ 160 :=
  ⟨expect_sPrefUpdateWork_z2Cap_le (c := 0) le_rfl (fun _ _ => ∅) (fun _ _ => 0),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => ∅) (fun _ _ => 0),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => ∅) (fun _ => Nat.zero_le _)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeUpdateWorkConc
