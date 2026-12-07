/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `EllenbergGijswijtCapSetAndNaslundSawin`

Ordinary-`import` client checks (`0 import all`, `0 native_decide`, `0 sorry`) exercising:
1. Tao's all-field, all-arity diagonal slice-rank `iff` (`hasOrderSliceRankLe_diagonal_iff`),
   large-support kernel vectors (`exists_ortho_card_support_ge`), and closure laws
   (`hasOrderSliceRankLe_zero`, `HasOrderSliceRankLe.mono`, `HasOrderSliceRankLe.add`,
   `HasOrderSliceRankLe.pullback` across distinct universes), plus the `k = 1` boundary
   counterexample.
2. BCCGNU tri-colored sum-free bounds (`card_tricoloredSumFree_le_lowDeg`,
   `tricoloredSumFree_pow_mul_le_all_prime`), Ellenberg–Gijswijt odd-prime cap-set bounds on
   Mathlib's `ThreeAPFree` (`threeAPFree_zmod3_iff`, `card_threeAPFree_le_lowDeg`,
   `card_threeAPFree_zmod3_cube_le`, `capSetCramerNum_mul_le`,
   `card_threeAPFree_all_odd_prime_le`), and Pellegrino's `20`-cap and product lower bounds
   (`pellegrinoCap4`, `threeAPFree_and_card_pellegrinoCap4`, `exists_threeAPFree_prodConcat`,
   `exists_threeAPFree_zmod3_twenty_pow`).
3. Croot–Lev–Pach `(ZMod 4)^n` bounds and `6^m` lower bounds (`card_zmodFour_threeAPFree_le`,
   `card_zmodFour_threeAPFree_cube_le`, `exists_zmodFour_threeAPFree_six_pow`), including the
   `2`-torsion boundary separating `IsZModFourThreeAPFree` from Mathlib's `ThreeAPFree`.
4. Naslund–Sawin `3`-sunflower-free bounds on `¬ Cslib.ContainsSunflower 3`, uniform product powers,
   and `3^m` lower bounds (`card_uniform_threeSunflowerFree_le`,
   `card_uniform_threeSunflowerFree_cube_le`, `card_threeSunflowerFree_cube_le`,
   `exists_uniform_threeSunflowerFree_pow`, `exists_threeSunflowerFree_three_pow`).
5. `#print axioms` guards on all 24 public theorems and `assert_not_exists Real` / `Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.Additive
namespace EllenbergGijswijtCapSetAndNaslundSawin

open Finset
open Cslib.Combinatorics.SliceRankMethod

/-! ### 1. Tao's diagonal slice-rank theorem, structural closure, and `k = 1` boundary -/

example : HasOrderSliceRankLe (ZMod 2) 3 (0 : (Fin 3 → Fin 2) → ZMod 2) 2 :=
  (hasOrderSliceRankLe_zero (ZMod 2) (A := Fin 2) 3).mono (by decide) (by decide)

example :
    let T₁ : (Fin 2 → Fin 2) → ZMod 3 := fun x => if x 0 = 0 then 1 else 0
    let T₂ : (Fin 2 → Fin 2) → ZMod 3 := fun x => if x 1 = 1 then 2 else 0
    HasOrderSliceRankLe (ZMod 3) 2 (fun y : Fin 2 → ULift.{1} (Fin 3) => (T₁ + T₂) (fun i =>
      if (y i).down = 0 then 0 else 1)) 2 := by
  intro T₁ T₂
  have h₁_slice : IsCoordSlice (ZMod 3) 0 T₁ :=
    ⟨fun a => if a = 0 then 1 else 0, fun _ => 1, fun x => by simp only [T₁, mul_one]⟩
  have h₁ : HasOrderSliceRankLe (ZMod 3) 2 T₁ 1 :=
    ⟨fun _ => 0, fun _ => T₁, fun _ => h₁_slice,
      fun x => by simp only [univ_unique, Fin.default_eq_zero, sum_singleton]⟩
  have h₂ : HasOrderSliceRankLe (ZMod 3) 2 T₂ 1 :=
    ⟨fun _ => 1, fun _ => T₂,
      fun _ => ⟨fun a => if a = 1 then 2 else 0, fun _ => 1, fun x => by simp only [T₂, mul_one]⟩,
      fun x => by simp only [univ_unique, Fin.default_eq_zero, sum_singleton]⟩
  exact (h₁.add h₂).pullback (fun _ (b : ULift.{1} (Fin 3)) => if b.down = 0 then 0 else 1)

/-- Concrete `ZMod 2` witness for `exists_ortho_card_support_ge` on `Fin 4` with `r₀ = 1`:
orthogonal to `![1, 1, 0, 0]` with support size at least `4 - 1 = 3`. -/
example :
    let u : Fin 1 → Fin 4 → ZMod 2 := fun _ => ![1, 1, 0, 0]
    ∃ h : Fin 4 → ZMod 2, (∀ t : Fin 1, ∑ a : Fin 4, u t a * h a = 0) ∧
      3 ≤ #(univ.filter fun a : Fin 4 => h a ≠ 0) := by
  intro u
  simpa only [Fintype.card_fin] using exists_ortho_card_support_ge (ZMod 2) u

/-- Closed non-vacuous trilinear diagonal tensor over `ZMod 2` on `Fin 3`: slice rank is `≤ 3` and
strictly NOT `≤ 2`. -/
example :
    let diag3 : (Fin 3 → Fin 3) → ZMod 2 :=
      fun x => if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0
    HasOrderSliceRankLe (ZMod 2) 3 diag3 3 ∧ ¬ HasOrderSliceRankLe (ZMod 2) 3 diag3 2 := by
  intro diag3
  have hdiag : ∀ x : Fin 3 → Fin 3, diag3 x ≠ 0 ↔ ∀ i j : Fin 3, x i = x j := by
    intro x
    dsimp only [diag3]
    split_ifs with h
    · refine ⟨fun _ => ?_, fun _ => by decide⟩
      have hall : ∀ k : Fin 3, x k = x 0 := fun k => by
        fin_cases k
        · rfl
        · exact h.left.symm
        · exact (h.left.trans h.right).symm
      exact fun i j => (hall i).trans (hall j).symm
    · refine ⟨fun h0 => absurd rfl h0, fun hall => False.elim (h ⟨hall 0 1, hall 1 2⟩)⟩
  rw [hasOrderSliceRankLe_diagonal_iff (ZMod 2) (by decide) hdiag 3,
    hasOrderSliceRankLe_diagonal_iff (ZMod 2) (by decide) hdiag 2, Fintype.card_fin]
  decide

/-- Empty-carrier and singleton-carrier edge cases of `hasOrderSliceRankLe_diagonal_iff`. -/
example :
    HasOrderSliceRankLe ℚ 2 (fun _ : Fin 2 → Empty => (0 : ℚ)) 0 ∧
      ¬ HasOrderSliceRankLe ℚ 2 (fun _ : Fin 2 → PUnit => (1 : ℚ)) 0 := by
  have hempty : ∀ x : Fin 2 → Empty, (0 : ℚ) ≠ 0 ↔ ∀ i j : Fin 2, x i = x j :=
    fun x => Empty.elim (x 0)
  have hunit : ∀ x : Fin 2 → PUnit, (1 : ℚ) ≠ 0 ↔ ∀ i j : Fin 2, x i = x j :=
    fun _ => ⟨fun _ _ _ => rfl, fun _ => one_ne_zero⟩
  rw [hasOrderSliceRankLe_diagonal_iff ℚ (by decide) hempty 0,
    hasOrderSliceRankLe_diagonal_iff ℚ (by decide) hunit 0, Fintype.card_empty, Fintype.card_punit]
  decide

/-- Boundary witness showing `2 ≤ k` is sharp in `hasOrderSliceRankLe_diagonal_iff`: at `k = 1`,
every `T : (Fin 1 → Fin 2) → ZMod 2` (automatically vacuously diagonal since `Fin 1` is a
subsingleton) has slice rank `≤ 1 < Fintype.card (Fin 2)`. -/
example : HasOrderSliceRankLe (ZMod 2) 1 (fun _ : Fin 1 → Fin 2 => (1 : ZMod 2)) 1 :=
  ⟨fun _ => 0, fun _ _ => 1,
    fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => by simp only [mul_one]⟩,
    fun _ => by simp only [univ_unique, Fin.default_eq_zero, sum_singleton]⟩

/-! ### 2. BCCGNU tri-colored sum-free, Ellenberg–Gijswijt cap sets, Cramer, and Pellegrino -/

example : lowDegMonomialCount 2 3 = 4 := by decide
example : lowDegMonomialCount 3 4 = 15 := by decide
example : capSetCramerNum 3 = 89281 := by decide
example : capSetCramerDen 3 = 32400 := by decide

/-- Non-trivial `m = 2` tri-colored sum-free witness over `ZMod 2` (`p = 2, n = 2`), exercising
both `card_tricoloredSumFree_le_lowDeg` and `tricoloredSumFree_pow_mul_le_all_prime`. -/
example :
    let x : Fin 2 → Fin 2 → ZMod 2 := ![![0, 0], ![1, 0]]
    let y : Fin 2 → Fin 2 → ZMod 2 := ![![0, 0], ![0, 1]]
    let z : Fin 2 → Fin 2 → ZMod 2 := ![![0, 0], ![1, 1]]
    (∀ i j k : Fin 2, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
      2 ≤ 3 * lowDegMonomialCount 2 2 ∧ 20 ^ 2 * 2 ≤ 3 * (19 * 2) ^ 2 := by
  intro x y z
  have hdiag : ∀ i j k : Fin 2, x i + y j + z k = 0 ↔ i = j ∧ j = k := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact ⟨hdiag, card_tricoloredSumFree_le_lowDeg 2 x y z hdiag,
    tricoloredSumFree_pow_mul_le_all_prime 2 x y z hdiag⟩

/-- Positive (`4`-cap `{00, 10, 01, 11}`) and negative (`3`-AP `{00, 10, 20}`) boundary checks for
Mathlib's `ThreeAPFree` and both directions of `threeAPFree_zmod3_iff` on `(ZMod 3)^2`. -/
example :
    let cap2 : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
    let line2 : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    ThreeAPFree (cap2 : Set (Fin 2 → ZMod 3)) ∧ ¬ ThreeAPFree (line2 : Set (Fin 2 → ZMod 3)) ∧
      (∀ x ∈ (cap2 : Set (Fin 2 → ZMod 3)), ∀ y ∈ (cap2 : Set (Fin 2 → ZMod 3)),
        ∀ z ∈ (cap2 : Set (Fin 2 → ZMod 3)), x + y + z = 0 → x = y ∧ y = z) := by
  intro cap2 line2
  have hcap : ThreeAPFree (cap2 : Set (Fin 2 → ZMod 3)) := by decide
  have hnot : ¬ ThreeAPFree (line2 : Set (Fin 2 → ZMod 3)) := by decide
  have hsum : ∀ x ∈ (cap2 : Set (Fin 2 → ZMod 3)), ∀ y ∈ (cap2 : Set (Fin 2 → ZMod 3)),
      ∀ z ∈ (cap2 : Set (Fin 2 → ZMod 3)), x + y + z = 0 → x = y ∧ y = z :=
    (threeAPFree_zmod3_iff (cap2 : Set (Fin 2 → ZMod 3))).mp hcap
  have hcap_roundtrip : ThreeAPFree (cap2 : Set (Fin 2 → ZMod 3)) :=
    (threeAPFree_zmod3_iff (cap2 : Set (Fin 2 → ZMod 3))).mpr hsum
  exact ⟨hcap_roundtrip, hnot, hsum⟩

/-- Closed witnesses for `pellegrinoCap4`, `threeAPFree_and_card_pellegrinoCap4`,
`card_threeAPFree_le_lowDeg`, `card_threeAPFree_zmod3_cube_le`, and
`exists_threeAPFree_zmod3_twenty_pow` (`20^2 = 400 > 256 = 2^8` in `(ZMod 3)^8`). -/
example :
    (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∈ pellegrinoCap4 ∧
      (0 : Fin 4 → ZMod 3) ∉ pellegrinoCap4 ∧
      #pellegrinoCap4 = 20 ∧
      20 ≤ 3 * lowDegMonomialCount 3 4 ∧
      5625 ^ 4 * 20 ^ 3 ≤ 27 * 117649 ^ 4 ∧
      (∃ C : Finset (Fin 8 → ZMod 3),
        ThreeAPFree (C : Set (Fin 8 → ZMod 3)) ∧ #C = 400 ∧ 2 ^ 8 < #C) := by
  obtain ⟨hpCap, hpCard⟩ := threeAPFree_and_card_pellegrinoCap4
  have hlow := hpCard ▸ card_threeAPFree_le_lowDeg 3 (by decide) hpCap
  have hcube := hpCard ▸ card_threeAPFree_zmod3_cube_le hpCap
  obtain ⟨C, hC, hC400, hCgt⟩ := exists_threeAPFree_zmod3_twenty_pow 2
  refine ⟨by decide, by decide, hpCard, hlow, hcube, C, hC, ?_, hCgt (by decide)⟩
  simpa only [show 20 ^ 2 = 400 by decide] using hC400

/-- Closed witnesses for `exists_threeAPFree_prodConcat`, all three conjuncts of
`capSetCramerNum_mul_le` (at `p = 3` and `p = 11`, exercising the `p ≥ 9` Bernoulli-cubic branch),
and `card_threeAPFree_all_odd_prime_le` at `p = 5`. -/
example :
    let A5 : Finset (Fin 2 → ZMod 5) := {![0, 0], ![1, 0], ![0, 1]}
    ThreeAPFree (A5 : Set (Fin 2 → ZMod 5)) ∧ 25 ^ 2 * #A5 ≤ 3 * (23 * 5) ^ 2 ∧
      (∃ C : Finset (Fin 4 → ZMod 5), ThreeAPFree (C : Set (Fin 4 → ZMod 5)) ∧ #C = 9) ∧
      (1 ≤ capSetCramerDen 3 ∧ 25 * capSetCramerNum 3 ≤ 23 * 3 * capSetCramerDen 3 ∧
        capSetCramerDen 3 ^ 4 * lowDegMonomialCount 3 4 ≤ capSetCramerNum 3 ^ 4) ∧
      (1 ≤ capSetCramerDen 11 ∧ 25 * capSetCramerNum 11 ≤ 23 * 11 * capSetCramerDen 11 ∧
        capSetCramerDen 11 ^ 2 * lowDegMonomialCount 11 2 ≤ capSetCramerNum 11 ^ 2) := by
  intro A5
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA5 : ThreeAPFree (A5 : Set (Fin 2 → ZMod 5)) := by decide
  obtain ⟨C, hC, hCcard⟩ := exists_threeAPFree_prodConcat hA5 hA5
  have hA5_card : #A5 = 3 := by decide
  obtain ⟨hden3, hmul3, hlow3⟩ := capSetCramerNum_mul_le (p := 3) (by decide) (by decide)
  obtain ⟨hden11, hmul11, hlow11⟩ := capSetCramerNum_mul_le (p := 11) (by decide) (by decide)
  exact ⟨hA5, card_threeAPFree_all_odd_prime_le 5 (by decide) hA5,
    ⟨C, hC, by rw [hCcard, hA5_card]⟩,
    ⟨hden3, hmul3, hlow3 4⟩, ⟨hden11, hmul11, hlow11 2⟩⟩

/-! ### 3. Croot–Lev–Pach `(ZMod 4)^n` bounds and `6^m` lower bounds -/

/-- Positive (`6`-element base), negative (`3`-AP), and `2`-torsion boundary checks showing
`IsZModFourThreeAPFree` admits `{0, 2}` while Mathlib's `ThreeAPFree` rejects `{0, 2}` on
`(ZMod 4)^1`. -/
example :
    let A4 : Finset (Fin 2 → ZMod 4) := {![0, 0], ![2, 2], ![0, 1], ![2, 1], ![1, 0], ![1, 2]}
    let bad4 : Finset (Fin 2 → ZMod 4) := {![0, 0], ![1, 0], ![2, 0]}
    let torsion2 : Finset (Fin 1 → ZMod 4) := {![0], ![2]}
    IsZModFourThreeAPFree A4 ∧ ¬ IsZModFourThreeAPFree bad4 ∧
      IsZModFourThreeAPFree torsion2 ∧ ¬ ThreeAPFree (torsion2 : Set (Fin 1 → ZMod 4)) ∧
      #A4 ≤ 3 * 2 ^ 2 * ∑ j ∈ range (2 / 3 + 1), (2 : ℕ).choose j ∧
      #A4 ^ 3 ≤ 27 * 54 ^ 2 ∧
      (∃ B : Finset (Fin 4 → ZMod 4), IsZModFourThreeAPFree B ∧ #B = 36 ∧ 2 ^ 4 < #B) := by
  intro A4 bad4 torsion2
  have hA4 : IsZModFourThreeAPFree A4 := by decide
  have hbad4 : ¬ IsZModFourThreeAPFree bad4 := by decide
  have htor : IsZModFourThreeAPFree torsion2 := by decide
  have htor_not : ¬ ThreeAPFree (torsion2 : Set (Fin 1 → ZMod 4)) := by decide
  obtain ⟨B, hB, hB36, hBgt⟩ := exists_zmodFour_threeAPFree_six_pow 2
  refine ⟨hA4, hbad4, htor, htor_not, card_zmodFour_threeAPFree_le hA4,
    card_zmodFour_threeAPFree_cube_le hA4, B, hB, ?_, hBgt (by decide)⟩
  simpa only [show 6 ^ 2 = 36 by decide] using hB36

/-! ### 4. Naslund–Sawin `3`-sunflower-free bounds on `¬ Cslib.ContainsSunflower 3` -/

example :
    let unif3 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    let mixed3 : Finset (Finset (Fin 3)) := {∅, {0, 1}, {1, 2}, {0, 2}}
    let sf3 : Finset (Finset (Fin 3)) := {{0}, {0, 1}, {0, 2}}
    ¬ Cslib.ContainsSunflower 3 unif3 ∧ ¬ Cslib.ContainsSunflower 3 mixed3 ∧
      Cslib.ContainsSunflower 3 sf3 ∧
      #unif3 ≤ 3 * ∑ j ∈ range (3 / 3 + 1), (3 : ℕ).choose j ∧
      4 ^ 3 * #unif3 ^ 3 ≤ 27 * 27 ^ 3 ∧
      4 ^ 3 * #mixed3 ^ 3 ≤ 27 * (3 + 1) ^ 3 * 27 ^ 3 ∧
      (∃ ℱ : Finset (Finset (Fin 6)),
        ¬ Cslib.ContainsSunflower 3 ℱ ∧ (∀ X ∈ ℱ, #X = 4) ∧ #ℱ = 9) ∧
      (∃ 𝒢 : Finset (Finset (Fin 6)),
        ¬ Cslib.ContainsSunflower 3 𝒢 ∧ (∀ X ∈ 𝒢, #X = 4) ∧ #𝒢 = 9) := by
  intro unif3 mixed3 sf3
  have ofTriples : ∀ {ℱ : Finset (Finset (Fin 3))},
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
        A ≠ B → B ≠ C → A ≠ C → ¬ (A ∩ B = B ∩ C ∧ B ∩ C = A ∩ C)) →
      ¬ Cslib.ContainsSunflower 3 ℱ := by
    intro ℱ h ⟨S, hSℱ, hScard, K, hK⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hScard
    have hAS : A ∈ ({A, B, C} : Finset (Finset (Fin 3))) := mem_insert_self A _
    have hBS : B ∈ ({A, B, C} : Finset (Finset (Fin 3))) :=
      mem_insert_of_mem (mem_insert_self B _)
    have hCS : C ∈ ({A, B, C} : Finset (Finset (Fin 3))) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C))
    exact h A (hSℱ hAS) B (hSℱ hBS) C (hSℱ hCS) hAB hBC hAC
      ⟨(hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hBS) hAB).trans
          (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).symm,
        (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).trans
          (hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hCS) hAC).symm⟩
  have hunif_sf : ¬ Cslib.ContainsSunflower 3 unif3 := ofTriples (by decide)
  have hunif_k : ∀ A ∈ unif3, #A = 2 := by decide
  have hunif_card : #unif3 = 3 := by decide
  have hmixed_sf : ¬ Cslib.ContainsSunflower 3 mixed3 := ofTriples (by decide)
  have hsf3 : Cslib.ContainsSunflower 3 sf3 := by
    refine ⟨sf3, Subset.rfl, by decide, {0}, by decide, ?_⟩
    intro s hs t ht hst
    have hmem : ∀ x ∈ sf3, x = {0} ∨ x = {0, 1} ∨ x = {0, 2} := by decide
    rcases hmem s (mem_coe.mp hs) with rfl | rfl | rfl <;>
      rcases hmem t (mem_coe.mp ht) with rfl | rfl | rfl <;>
      first | exact absurd rfl hst | decide
  obtain ⟨ℱ, hℱ_sf, hℱ_unif, hℱ_card⟩ :=
    exists_uniform_threeSunflowerFree_pow hunif_sf hunif_k hunif_card 2
  obtain ⟨𝒢, h𝒢_sf, h𝒢_unif, h𝒢_card⟩ := exists_threeSunflowerFree_three_pow 2
  exact ⟨hunif_sf, hmixed_sf, hsf3,
    card_uniform_threeSunflowerFree_le hunif_sf hunif_k,
    card_uniform_threeSunflowerFree_cube_le hunif_sf hunif_k,
    card_threeSunflowerFree_cube_le hmixed_sf,
    ⟨ℱ, hℱ_sf, hℱ_unif, by simpa only [show 3 ^ 2 = 9 by decide] using hℱ_card⟩,
    ⟨𝒢, h𝒢_sf, h𝒢_unif, by simpa only [show 3 ^ 2 = 9 by decide] using h𝒢_card⟩⟩

/-! ### 5. Standard-axiom guards on all 24 public theorems -/

/-- info: 'Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_zero

/-- info: 'Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.mono

/-- info: 'Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.add

/-- info: 'Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.pullback

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge

/-- info: 'Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg

/-- info: 'Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime

/-- info: 'Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.capSetCramerNum_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.capSetCramerNum_mul_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat

/-- info: 'Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow

/-- info: 'Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow

end EllenbergGijswijtCapSetAndNaslundSawin
end CslibFrontierTests.Foundations.Combinatorics.Additive
