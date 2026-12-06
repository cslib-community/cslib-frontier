/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltZ2Conc
public import CslibFrontier.Probability.KWiseIndependent.SaltSearch
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses and Concentration/Expectation Checks for `SaltSearch` and `SaltZ2Conc`

1. **General `SaltSearch` concrete witnesses**:
   - Concrete colliding-then-valid salted hash `toySaltHash : ℕ × Fin 2 → Fin (2 ^ 1)` verifying
     `SaltCollisionFree`, `minValidSalt = 1`, `saltCollisionFree_minValidSalt`, `minValidSalt_mono`,
     and `supMinValidSaltMasked = 1`.
   - Non-vacuous finite-universe `2 * sMax`-wise independent witness `(Fin 1 × Bool → Fin 16)`
     exercising `dens_minValidSalt_eq_sMax_le`, `avg_minValidSalt_succ_le_two`,
     `avg_sup_minValidSalt_succ_le_add_two`, `dens_sum_log_minValidSalt_gt_le`, and
     `dens_sum_log_supMinValidSalt_gt_le`.
2. **`KickTree.SaltZ2Conc` checks (`c = 0`, `n_max = kickThreshold 0`, `U = 2 < n_max`)**:
   - Exercises Zone-2 arithmetic bounds (`sMaxKick_lt_two_pow_bCharWhp`, `z2StaticBits_le_nMax`),
     `updateSeedAt` invariance (`encodeKey_updateSeedAt_eq`, `z2BucketOf_updateSeedAt_eq`), and all
     headline concentration (`< 1`) and expected-work (`≤ 13500`, `≤ 160`) theorems without `hnU`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltZ2Conc

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset Fintype
open scoped BigOperators ENNReal

/-! ### 1. Concrete `SaltSearch` witnesses -/

/-- Toy salted hash on `Fin 2` that collides at salt `0` and is collision-free at salt `1`. -/
@[expose] def toySaltHash : ℕ × Fin 2 → Fin (2 ^ 1)
  | (0, _) => 0
  | (_, x) => ⟨x.val, x.isLt⟩

/-- Concrete witness: `toySaltHash` collides at salt `0`, succeeds at salt `1`, and satisfies
`saltCollisionFree_minValidSalt` and `minValidSalt_mono`. -/
theorem test_minValidSalt_concrete :
    ¬ SaltCollisionFree toySaltHash Finset.univ 0 ∧
      SaltCollisionFree toySaltHash Finset.univ 1 ∧
      minValidSalt toySaltHash Finset.univ 4 = 1 ∧
      SaltCollisionFree toySaltHash Finset.univ (minValidSalt toySaltHash Finset.univ 4) ∧
      minValidSalt toySaltHash {0} 4 ≤ minValidSalt toySaltHash Finset.univ 4 ∧
      supMinValidSaltMasked (fun _ => 1) toySaltHash Finset.univ 4 = 1 := by
  have h0 : ¬ SaltCollisionFree toySaltHash Finset.univ 0 := by
    intro h
    have hne := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    exact hne rfl
  have h1 : SaltCollisionFree toySaltHash Finset.univ 1 := by
    intro u _ v _ huv
    fin_cases u
    · fin_cases v
      · exact absurd rfl huv
      · decide
    · fin_cases v
      · decide
      · exact absurd rfl huv
  have hmin : minValidSalt toySaltHash Finset.univ 4 = 1 :=
    minValidSalt_eq_of_first toySaltHash Finset.univ (by decide) h1 fun t ht => by
      have : t = 0 := by omega
      subst this
      exact h0
  refine ⟨h0, h1, hmin,
    saltCollisionFree_minValidSalt toySaltHash Finset.univ (by simp [hmin]),
    minValidSalt_mono toySaltHash (by decide) 4, ?_⟩
  have hsub : (Finset.univ : Finset (Fin 2)).powerset.filter (fun Q' => 2 ≤ #Q') =
      {Finset.univ} := by
    decide
  unfold supMinValidSaltMasked
  rw [hsub, Finset.sup_singleton]
  refine minValidSalt_eq_of_first _ Finset.univ (by decide) (fun u _ v _ huv => ?_) fun t ht => ?_
  · fin_cases u
    · fin_cases v
      · exact absurd rfl huv
      · decide
    · fin_cases v
      · decide
      · exact absurd rfl huv
  · have : t = 0 := by omega
    subst this
    intro h
    exact (h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)) rfl

private theorem isKWise_pi_eval {α Y : Type*} [Fintype α] [DecidableEq α] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (k : ℕ) : IsKWiseIndependentHash k (fun (f : α → Y) x => f x) := by
  classical
  refine ⟨fun {T} _ y => ?_⟩
  have hcard : #{f : α → Y | T.restrict f = y} = (Fintype.card Y) ^ (Fintype.card α - #T) := by
    let e : (α → Y) ≃ (T → Y) × ({a : α // a ∉ T} → Y) :=
      { toFun := fun f => (T.restrict f, fun a => f a.val)
        invFun := fun p a => if h : a ∈ T then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
        left_inv := fun f => funext fun a => by
          by_cases h : a ∈ T
          · simp [h]
          · simp [h]
        right_inv := fun p => Prod.ext (funext fun ⟨a, ha⟩ => by simp [ha])
          (funext fun ⟨a, ha⟩ => by simp [ha]) }
    have hbij : #{f : α → Y | T.restrict f = y} = Fintype.card ({a : α // a ∉ T} → Y) := by
      refine Finset.card_bij (fun f _ a => f a.val) (fun _ _ => Finset.mem_univ _)
        (fun f₁ h₁ f₂ h₂ h => ?_) (fun g _ => ⟨e.symm (y, g), ?_, ?_⟩)
      · funext a
        by_cases ha : a ∈ T
        · have hf1 := congrFun (Finset.mem_filter.mp h₁).2 ⟨a, ha⟩
          have hf2 := congrFun (Finset.mem_filter.mp h₂).2 ⟨a, ha⟩
          exact hf1.trans hf2.symm
        · exact congrFun h ⟨a, ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ⟨a, ha⟩ => by simp [e, ha]⟩
      · funext ⟨a, ha⟩
        simp [e, ha]
    rw [hbij, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Finset.dens_eq_card_div_card, hcard, Fintype.card_fun, inv_eq_one_div]
  have hle : #T ≤ Fintype.card α := Finset.card_le_univ T
  have hY : (Fintype.card Y : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ hY) (pow_ne_zero _ hY), one_mul]
  norm_cast
  rw [← pow_add, Nat.sub_add_cancel hle]

open Classical in
/-- Non-vacuous finite-universe `2`-wise independent witness exercising `SaltSearch` tail,
expectation (`≤ 2`), and subset-supremum (`≤ #B + 2`) bounds. -/
theorem test_saltSearch_finite_witness :
    let H : (Fin 1 × Bool → Fin (2 ^ 4)) → ℕ × Bool → Fin (2 ^ 4) :=
      fun f p => if h : p.1 < 1 then f (⟨p.1, h⟩, p.2) else 0
    (dens ({f : Fin 1 × Bool → Fin (2 ^ 4) | minValidSalt (H f) Finset.univ 1 = 1} :
      Finset _) : ℝ) ≤ (1 : ℝ) / 4 ∧
    (∑ f : Fin 1 × Bool → Fin (2 ^ 4),
      ((minValidSalt (H f) Finset.univ 1 + 1 : ℕ) : ℝ)) /
      Fintype.card (Fin 1 × Bool → Fin (2 ^ 4)) ≤ 2 ∧
    (∑ f : Fin 1 × Bool → Fin (2 ^ 4),
      ((supMinValidSaltMasked (fun _ => 4) (H f) Finset.univ 1 + 1 : ℕ) : ℝ)) /
      Fintype.card (Fin 1 × Bool → Fin (2 ^ 4)) ≤ ((Finset.univ : Finset Bool).card : ℝ) + 2 := by
  intro H
  have hh_eq : (fun (f : Fin 1 × Bool → Fin (2 ^ 4)) (p : Fin 1 × Bool) => H f (p.1.val, p.2)) =
      fun f p => f p := by
    funext f ⟨s, b⟩
    rw [Fin.eq_zero s]
    simp [H]
  have hh : IsKWiseIndependentHash (2 * 1)
      (fun (f : Fin 1 × Bool → Fin (2 ^ 4)) (p : Fin 1 × Bool) => H f (p.1.val, p.2)) :=
    hh_eq ▸ isKWise_pi_eval (α := Fin 1 × Bool) (Y := Fin (2 ^ 4)) 2
  have hY : 4 * #(Finset.univ : Finset Bool) ^ 2 ≤ Fintype.card (Fin (2 ^ 4)) := by decide
  have hYpos : 0 < Fintype.card (Fin (2 ^ 4)) := by decide
  refine ⟨(dens_minValidSalt_eq_sMax_le hh Finset.univ hY hYpos).trans_eq (by ring),
    avg_minValidSalt_succ_le_two hh Finset.univ hY hYpos,
    avg_sup_minValidSalt_succ_le_add_two hh Finset.univ (fun m _ hmB => ⟨le_rfl, by
      have : m ≤ 2 := hmB.trans (by decide)
      nlinarith⟩)⟩

open Classical in
/-- Non-vacuous finite-universe witness instantiating `dens_sum_log_minValidSalt_gt_le` and
`dens_sum_log_supMinValidSalt_gt_le`. -/
theorem test_saltSearch_log_sum_witness :
    let H : (Fin 1 × Fin 2 → Fin (2 ^ 2)) → ℕ × Fin 2 → Fin (2 ^ 2) :=
      fun f p => if h : p.1 < 1 then f (⟨p.1, h⟩, p.2) else 0
    (dens ({f : Fin 1 × Fin 2 → Fin (2 ^ 2) | (3 + 2) * (1 : ℝ) <
      ∑ b ∈ ({0} : Finset (Fin 2)),
        (Nat.log 2 (minValidSalt (maskSaltHash 2 (H f)) {b} 1 + 1) : ℝ)} : Finset _) : ℝ) ≤
      2 * (3 * (1 : ℝ) * 3 / 2 ^ 2) ^ 1 ∧
    (dens ({f : Fin 1 × Fin 2 → Fin (2 ^ 2) | (3 + 2) * (1 : ℝ) <
      ∑ b ∈ ({0} : Finset (Fin 2)),
        (Nat.log 2 (supMinValidSaltMasked (fun _ => 2) (H f) {b} 1 + 1) : ℝ)} :
      Finset _) : ℝ) ≤ 2 * (3 * (1 : ℝ) * 3 / 2 ^ 2) ^ 1 := by
  intro H
  have hh_eq : (fun (f : Fin 1 × Fin 2 → Fin (2 ^ 2)) (p : Fin 1 × Fin 2) => H f (p.1.val, p.2)) =
      fun f p => f p := by
    funext f ⟨s, b⟩
    rw [Fin.eq_zero s]
    simp [H]
  have hh : IsKWiseIndependentHash 2
      (fun (f : Fin 1 × Fin 2 → Fin (2 ^ 2)) (p : Fin 1 × Fin 2) => H f (p.1.val, p.2)) :=
    hh_eq ▸ isKWise_pi_eval (α := Fin 1 × Fin 2) (Y := Fin (2 ^ 2)) 2
  have h1 := dens_sum_log_minValidSalt_gt_le (m := 1) (D := 1) (cap := 1) (kDeg := 2)
    (sMax := 1) le_rfl Nat.one_pos (by decide) (maskExp := fun _ => 2) hh le_rfl le_rfl
    {0} (fun b => {b}) (fun _ _ => by simp) (fun _ _ _ _ h => by simp [h])
    (fun _ _ => ⟨le_rfl, by simp⟩) (μ := 3) (a := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := dens_sum_log_supMinValidSalt_gt_le (m := 1) (D := 1) (cap := 1) (kDeg := 2)
    (sMax := 1) le_rfl Nat.one_pos (by decide) (maskExp := fun _ => 2) hh le_rfl le_rfl
    {0} (fun b => {b}) (fun _ _ => by simp) (fun _ _ _ _ h => by simp [h])
    (fun _ h2 h1 => absurd (h2.trans h1) (by decide)) (μ := 3) (a := 2)
    (by simpa using (by norm_num : (1 : ℝ) + 1 ≤ 3 * 1)) (by norm_num) (by norm_num)
  simpa only [Nat.cast_one] using And.intro h1 h2

/-! ### 2. `SaltZ2Conc` arithmetic, `updateSeedAt`, and large-regime tail/work checks (`U = 2`) -/

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete all-zero single-seed element at universe `U`. -/
@[expose] def zeroSeedAt (U : ℕ) : SingleKickSeed 0 U testN :=
  (0, (fun _ => 0, fun _ => 0))

/-- Concrete all-zero 32-seed prefix at universe `U`. -/
@[expose] def zeroTheta (U : ℕ) : KickSeedPrefix 0 U testN 32 :=
  fun _ => zeroSeedAt U

/-- Zone-2 parameter bounds hold at `c = 0, n_max = kickThreshold 0`. -/
theorem test_saltZ2_params_testN :
    sMaxKick 0 testN < 2 ^ SuccinctWhp.bCharWhp testN ∧
      bktCapKick testN ≤ z2CapKick 0 testN ∧
      z2CapKick 0 testN ≤ (slabScale testN) ^ 2 ∧
      numZ2Buckets testN ≤ 2 * testN ∧
      SuccinctWhp.bWhp testN + z2SubBits testN = z2BucketBits testN ∧
      numZ2Buckets testN * z2TableCells testN * (Nat.log 2 testN + 2) ≤ testN :=
  ⟨sMaxKick_lt_two_pow_bCharWhp le_rfl, bktCapKick_le_z2CapKick le_rfl,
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

private theorem inv64_testN_lt_one :
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))
  have h1 : 1 < 64 * testN ^ (SuccinctWhp.cEff 0 + 3) := by
    have hp : 1 ≤ testN ^ (SuccinctWhp.cEff 0 + 3) := one_le_pow₀ (by omega)
    omega
  rw [one_div, ENNReal.inv_lt_one]
  exact_mod_cast h1

/-- Non-vacuous concentration checks for `SaltZ2Conc` at `U = 2 < testN` (zero `hnU`, zero `hZ`
on `sPrefMaxLoad`). -/
theorem test_saltZ2_tail_bounds_tinyU :
    let Z : Finset (Fin 2) := Finset.univ
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp testN),
          #{u ∈ Z | (encodeKey 0 2 testN θ u).fac = f.val} ≤ 4 * (slabScale testN) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets testN),
          #{u ∈ Z | z2BucketOf 0 2 testN θ u = b} ≤ z2CapKick 0 testN} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad 0 2 testN θ Z f cl ≤ 6 * cubbySize testN) ∧
        ∃ f cl r, z2CapKick 0 testN < sPrefLoad 0 2 testN θ Z f cl r} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    (PMF.uniformOfFintype (KickSeedPrefix 0 2 testN 32)).toOuterMeasure
      {θ | 8 * testN < ∑ B ∈ nonOverflowSPrefBuckets 0 2 testN θ Z,
        Nat.log 2 (supMinValidSalt 0 2 testN 25 θ B + 1)} ≤
      1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) ∧
    1 / (64 * (testN : ℝ≥0∞) ^ (SuccinctWhp.cEff 0 + 3)) < 1 := by
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨toOuterMeasure_z2BucketOverflow_le (c := 0) le_rfl Finset.univ h2_le,
    toOuterMeasure_sPrefMaxLoad_gt_le (c := 0) le_rfl Finset.univ,
    toOuterMeasure_supSaltLogSum_le (c := 0) le_rfl Finset.univ h2_le,
    inv64_testN_lt_one⟩

/-- Non-vacuous expected-work and `expect_minValidSalt_succ_le` checks at `U = 2 < testN`. -/
theorem test_saltZ2_expect_bounds_tinyU :
    (𝔼 sd : SingleKickSeed 0 2 testN,
      ((kickMinValidSalt 0 2 testN 25 (updateSeedAt 25 (zeroTheta 2) sd) Finset.univ + 1 : ℕ) :
        ℝ)) ≤ 3 ∧
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let S := (Finset.univ : Finset (Fin 2))
       let x : Fin 2 := 0
       let B := {u ∈ insert x S |
          (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
          (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal ∧
          (encodeKey 0 2 testN θ u).sPref = (encodeKey 0 2 testN θ x).sPref}
       if #{u ∈ S | (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac ∧
            (encodeKey 0 2 testN θ u).cLocal = (encodeKey 0 2 testN θ x).cLocal} ≤
            6 * cubbySize testN ∧
          2 ≤ #B ∧ #B ≤ bktCapKick testN then
         (bktSubWork 0 2 testN 25 θ B : ℝ)
       else 0)) ≤ 13500 ∧
    (𝔼 θ : KickSeedPrefix 0 2 testN 32,
      (let x : Fin 2 := 0
       let B := {u ∈ insert x (Finset.univ : Finset (Fin 2)) |
          z2BucketOf 0 2 testN θ u = z2BucketOf 0 2 testN θ x}
       if #{u ∈ (Finset.univ : Finset (Fin 2)) |
            (encodeKey 0 2 testN θ u).fac = (encodeKey 0 2 testN θ x).fac} ≤
            4 * (slabScale testN) ^ 10 ∧
          2 ≤ #B ∧ #B ≤ z2CapKick 0 testN then
         (bktSubWork 0 2 testN 26 θ B : ℝ)
       else 0)) ≤ 160 := by
  have h2_le : #(Finset.univ : Finset (Fin 2)) ≤ 2 * testN := by
    have h2 : 2 ≤ testN := (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right two_pos ((by decide : 1 ≤ 26224640).trans (le_bMinKick 0)))
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hcap : 2 ≤ z2CapKick 0 testN := by
    unfold z2CapKick
    exact (by decide : 2 ≤ 4 * 7 * 4).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_add_left 7 _)) (Nat.le_add_left 4 _))
  exact ⟨expect_minValidSalt_succ_le (c := 0) le_rfl 25 (zeroTheta 2) Finset.univ
      ((by simp [Finset.card_univ, Fintype.card_fin] :
        #(Finset.univ : Finset (Fin 2)) ≤ 2).trans hcap),
    expect_sPrefUpdateWork_le (c := 0) le_rfl (fun _ _ => Finset.univ) (fun _ _ => 0),
    expect_z2UpdateWork_le (c := 0) le_rfl (fun _ => Finset.univ) (fun _ => h2_le)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSaltZ2Conc
