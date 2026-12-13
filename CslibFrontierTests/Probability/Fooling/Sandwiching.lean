/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.Fooling.Sandwiching
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `CslibFrontier.Probability.Fooling.Sandwiching`

Concrete closed non-vacuity witnesses for `Cslib.BitString.IsUpperSandwiched`,
`Cslib.BitString.IsLowerSandwiched`, `Cslib.BitString.IsSandwiched`,
`Cslib.BitString.IsGapSandwiched`, `Cslib.BitString.isUpperSandwiched_iff_forall_expect_sub_le`,
`Cslib.BitString.isSandwiched_iff_forall_fools`,
`Cslib.BitString.isGapSandwiched_iff_forall_oscillation`,
`Cslib.BitString.isGapSandwiched_two_mul_of_forall_fools`, `Cslib.BitString.gatedParity`,
`Cslib.BitString.gatedParity_sharp_factor_two_dichotomy`,
`Cslib.BitString.IsGapSandwiched.not_bool`,
`Cslib.BitString.isGapSandwiched_and_two_disjoint`,
`Cslib.BitString.isGapSandwiched_or_bonferroni`, `Cslib.BitString.isGapSandwiched_of_zeroEnergy`,
and `Cslib.BitString.IsSandwiched.exists_bitString_kWiseIndependent_approx`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Fooling.Sandwiching

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Concrete evaluation checks on `gatedParity` -/

example : gatedParity 3 1 1 ![true, true, false] = true := rfl
example : gatedParity 3 1 1 ![true, true, true] = false := rfl
example : gatedParity 3 1 1 ![false, true, false] = false := rfl

/-! ### Concrete witnesses for Farkas dualities and `gatedParity` factor-`2` dichotomy -/

private def gp311 : BitString 3 → ℝ :=
  fun x => bitVal ℝ (gatedParity 3 1 1 x)

private theorem gp311_fools :
    ∀ X : PMF (BitString 3), IsKWiseIndependent 1 X → Fools X (1 / 4) gp311 := by
  have h := (gatedParity_sharp_factor_two_dichotomy (n := 3) (m := 1) (k := 1) le_rfl le_rfl).left
  norm_num at h
  exact h

/-- Concrete witness for `IsSandwiched`, `IsLowerSandwiched`, `IsUpperSandwiched`, and
`isSandwiched_iff_forall_fools` (`n = 3, m = 1, k = 1, ε = 1 / 4`). -/
private theorem gp311_isSandwiched : IsSandwiched 1 (1 / 4) gp311 :=
  isSandwiched_iff_forall_fools.mpr gp311_fools

example : IsLowerSandwiched 1 (1 / 4) gp311 ∧ IsUpperSandwiched 1 (1 / 4) gp311 :=
  gp311_isSandwiched

/-- Concrete witness for `isUpperSandwiched_iff_forall_expect_sub_le` evaluated on the uniform
distribution. -/
example :
    (∑ x : BitString 3, ((PMF.uniformOfFintype (BitString 3)) x).toReal * gp311 x) -
      𝔼 x : BitString 3, gp311 x ≤ 1 / 4 :=
  isUpperSandwiched_iff_forall_expect_sub_le.mp gp311_isSandwiched.right
    (PMF.uniformOfFintype (BitString 3)) (isKWiseIndependent_uniformOfFintype 1)

/-- Concrete witness for `isGapSandwiched_two_mul_of_forall_fools` (`2 * (1 / 4) = 1 / 2`). -/
example : IsGapSandwiched 1 (1 / 2) gp311 := by
  have h := isGapSandwiched_two_mul_of_forall_fools gp311_fools
  norm_num at h
  exact h

/-- Concrete witness for `gatedParity_sharp_factor_two_dichotomy` (`n = 3, m = 1, k = 1`):
`(1 / 4)`-fooled, `(1 / 2)`-gap-sandwiched, and NOT `(1 / 3)`-gap-sandwiched. -/
example :
    (∀ X : PMF (BitString 3), IsKWiseIndependent 1 X → Fools X (1 / 4) gp311) ∧
    IsGapSandwiched 1 (1 / 2) gp311 ∧ ¬ IsGapSandwiched 1 (1 / 3) gp311 := by
  have hdich := gatedParity_sharp_factor_two_dichotomy (n := 3) (m := 1) (k := 1) le_rfl le_rfl
  refine ⟨gp311_fools, ?_, ?_⟩
  · have h2 := hdich.right.left
    norm_num at h2
    exact h2
  · exact hdich.right.right (1 / 3) (by norm_num)

/-- Boundary `m = 0` witness for `gatedParity_sharp_factor_two_dichotomy` (`n = 2, m = 0, k = 1`):
`(1 / 2)`-fooled, `1`-gap-sandwiched, and NOT `(3 / 4)`-gap-sandwiched. -/
example :
    let G : BitString 2 → ℝ := fun x => bitVal ℝ (gatedParity 2 0 1 x)
    (∀ X : PMF (BitString 2), IsKWiseIndependent 1 X → Fools X (1 / 2) G) ∧
    IsGapSandwiched 1 1 G ∧ ¬ IsGapSandwiched 1 (3 / 4) G := by
  intro G
  have hdich := gatedParity_sharp_factor_two_dichotomy (n := 2) (m := 0) (k := 1)
    (Nat.zero_le 1) le_rfl
  refine ⟨?_, ?_, hdich.right.right (3 / 4) (by norm_num)⟩
  · have h1 := hdich.left
    norm_num at h1
    exact h1
  · have h2 := hdich.right.left
    norm_num at h2
    exact h2

/-- Concrete witness for `isGapSandwiched_iff_forall_oscillation`: refutes `ε = 1 / 3` oscillation
bound on `gp311` and verifies `ε = 1 / 2` oscillation bound. -/
example :
    (∀ X Y : PMF (BitString 3), IsKWiseIndependent 1 X → IsKWiseIndependent 1 Y →
      |(∑ x, (X x).toReal * gp311 x) - ∑ x, (Y x).toReal * gp311 x| ≤ 1 / 2) ∧
    ¬ (∀ X Y : PMF (BitString 3), IsKWiseIndependent 1 X → IsKWiseIndependent 1 Y →
      |(∑ x, (X x).toReal * gp311 x) - ∑ x, (Y x).toReal * gp311 x| ≤ 1 / 3) := by
  have hdich := gatedParity_sharp_factor_two_dichotomy (n := 3) (m := 1) (k := 1) le_rfl le_rfl
  have hgap : IsGapSandwiched 1 (1 / 2) gp311 := by
    have h2 := hdich.right.left
    norm_num at h2
    exact h2
  refine ⟨isGapSandwiched_iff_forall_oscillation.mp hgap, fun hosc => ?_⟩
  exact hdich.right.right (1 / 3) (by norm_num) (isGapSandwiched_iff_forall_oscillation.mpr hosc)

/-- Concrete witness for `IsGapSandwiched.not_bool` (sharpness preserved under negation). -/
example :
    IsGapSandwiched 1 (1 / 2) (fun x : BitString 3 => bitVal ℝ (!gatedParity 3 1 1 x)) ∧
    ¬ IsGapSandwiched 1 (1 / 3) (fun x : BitString 3 => bitVal ℝ (!gatedParity 3 1 1 x)) := by
  have hdich := gatedParity_sharp_factor_two_dichotomy (n := 3) (m := 1) (k := 1) le_rfl le_rfl
  have hgap : IsGapSandwiched 1 (1 / 2) gp311 := by
    have h2 := hdich.right.left
    norm_num at h2
    exact h2
  refine ⟨hgap.not_bool, fun hnot => ?_⟩
  have hdouble := hnot.not_bool
  simp only [Bool.not_not] at hdouble
  exact hdich.right.right (1 / 3) (by norm_num) hdouble

/-! ### Range-free witness (`Lᵢ < 0`, `Uᵢ > 1`) for `isGapSandwiched_and_two_disjoint` -/

example :
    let L₁ : BitString 2 → ℝ := fun x => bitVal ℝ (x 0) - 1 / 8
    let U₁ : BitString 2 → ℝ := fun x => bitVal ℝ (x 0) + 1 / 8
    let L₂ : BitString 2 → ℝ := fun x => bitVal ℝ (x 1) - 1 / 8
    let U₂ : BitString 2 → ℝ := fun x => bitVal ℝ (x 1) + 1 / 8
    L₁ ![false, false] < 0 ∧ 1 < U₁ ![true, false] ∧
    L₂ ![false, false] < 0 ∧ 1 < U₂ ![false, true] ∧
    IsGapSandwiched 2 (5 / 8) (fun x : BitString 2 => bitVal ℝ (x 0 && x 1)) := by
  intro L₁ U₁ L₂ U₂
  refine ⟨by norm_num [L₁], by norm_num [U₁], by norm_num [L₂], by norm_num [U₂], ?_⟩
  have hdisj : Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by decide
  have hmem_coord (i : Fin 2) :
      (fun x : BitString 2 => bitVal ℝ (x i) - 1 / 8) ∈ lowDegree ℝ (Fin 2) 1 ∧
      (fun x : BitString 2 => bitVal ℝ (x i) + 1 / 8) ∈ lowDegree ℝ (Fin 2) 1 :=
    ⟨Submodule.sub_mem _ (bitVal_mem_lowDegree i) (const_mem_lowDegree 1 (1 / 8)),
      Submodule.add_mem _ (bitVal_mem_lowDegree i) (const_mem_lowDegree 1 (1 / 8))⟩
  have hgap_coord (i : Fin 2) :
      𝔼 x : BitString 2, ((bitVal ℝ (x i) + 1 / 8) - (bitVal ℝ (x i) - 1 / 8)) ≤ 1 / 4 := by
    have hconst :
        (fun x : BitString 2 => (bitVal ℝ (x i) + (1 / 8 : ℝ)) - (bitVal ℝ (x i) - 1 / 8)) =
          fun _ => 1 / 4 := funext fun x => by ring
    rw [hconst, expect_const univ_nonempty]
  have hand := isGapSandwiched_and_two_disjoint hdisj
    (k₁ := 1) (k₂ := 1) (ε₁ := 1 / 4) (ε₂ := 1 / 4)
    (f₁ := fun x => x 0) (f₂ := fun x => x 1)
    (L₁ := L₁) (U₁ := U₁) (L₂ := L₂) (U₂ := U₂)
    ⟨(hmem_coord 0).left, (hmem_coord 0).right,
      fun x => ⟨by dsimp only [L₁]; linarith, by dsimp only [U₁]; linarith⟩, hgap_coord 0⟩
    ⟨(hmem_coord 1).left, (hmem_coord 1).right,
      fun x => ⟨by dsimp only [L₂]; linarith, by dsimp only [U₂]; linarith⟩, hgap_coord 1⟩
    ⟨fun x y hxy => by
        have h0 := hxy 0 (mem_singleton_self 0)
        simp only [L₁, U₁, h0, and_self],
      fun x y hxy => by
        have h1 := hxy 1 (mem_singleton_self 1)
        simp only [L₂, U₂, h1, and_self]⟩
  norm_num at hand
  exact hand

/-! ### Concrete witness for `isGapSandwiched_or_bonferroni` -/

example :
    IsGapSandwiched 2
      (𝔼 x : BitString 3, ∑ S ∈ powersetCard 2 (univ : Finset (Fin 3)), ∏ j ∈ S, bitVal ℝ (x j))
      (fun x : BitString 3 => bitVal ℝ (decide (∃ j : Fin 3, x j = true))) :=
  isGapSandwiched_or_bonferroni (M := 3) (w := 1) (h := 0) (fun j x => x j) bitVal_mem_lowDegree

/-! ### Concrete witness for `isGapSandwiched_of_zeroEnergy` -/

example :
    let g : BitString 2 → ℝ := fun x => (bitVal ℝ (x 0) + bitVal ℝ (x 1)) / 2
    let h : BitString 2 → ℝ := fun x => (1 - bitVal ℝ (x 0)) * (1 - bitVal ℝ (x 1))
    g ![true, false] = 1 / 2 ∧ h ![false, false] = 1 ∧
    IsGapSandwiched 4
      ((𝔼 x : BitString 2, (bitVal ℝ (x 0 || x 1) - g x) ^ 2) +
        𝔼 x : BitString 2, (1 - bitVal ℝ (x 0 || x 1) - h x) ^ 2)
      (fun x : BitString 2 => bitVal ℝ (x 0 || x 1)) := by
  intro g h
  have hg_mem : g ∈ lowDegree ℝ (Fin 2) 1 := by
    have hg_eq : g = (1 / 2 : ℝ) • ((fun x : BitString 2 => bitVal ℝ (x 0)) +
        fun x : BitString 2 => bitVal ℝ (x 1)) := by
      funext x
      simp only [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hg_eq]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (bitVal_mem_lowDegree 0) (bitVal_mem_lowDegree 1))
  have hh_mem : h ∈ lowDegree ℝ (Fin 2) 2 :=
    mul_mem_lowDegree (a := 1) (b := 1) (one_sub_mem_lowDegree (bitVal_mem_lowDegree 0))
      (one_sub_mem_lowDegree (bitVal_mem_lowDegree 1))
  have hg0 (x : BitString 2) (hx : (x 0 || x 1) = false) : g x = 0 := by
    obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp hx
    simp only [g, h0, h1, bitVal_false]
    norm_num
  have hh0 (x : BitString 2) (hx : (x 0 || x 1) = true) : h x = 0 := by
    rcases Bool.or_eq_true_iff.mp hx with h0 | h1
    · simp only [h, h0, bitVal_true, sub_self, zero_mul]
    · simp only [h, h1, bitVal_true, sub_self, mul_zero]
  refine ⟨by norm_num [g], by norm_num [h], ?_⟩
  exact isGapSandwiched_of_zeroEnergy (d₁ := 1) (d₂ := 2) hg_mem hh_mem hg0 hh0

/-! ### Concrete witnesses for `IsSandwiched.exists_bitString_kWiseIndependent_approx` -/

/-- Boundary witness (`n = 4, m = 1, k = 2`, seed length `4`, sample-space size `16`). -/
example :
    let G : BitString 4 → ℝ := fun x => bitVal ℝ (gatedParity 4 1 2 x)
    ∃ sample : BitString (max 1 (Nat.clog 2 4) * 2) → BitString 4,
      Cslib.Probability.IsKWiseIndependentHash 2 sample ∧
      Fintype.card (BitString (max 1 (Nat.clog 2 4) * 2)) = 16 ∧
      |(𝔼 s, G (sample s)) - 𝔼 x, G x| ≤ 1 / 4 := by
  intro G
  have hfools : ∀ X : PMF (BitString 4), IsKWiseIndependent 2 X → Fools X (1 / 4) G := by
    have h := (gatedParity_sharp_factor_two_dichotomy (n := 4) (m := 1) (k := 2)
      (by omega) le_rfl).left
    norm_num at h
    exact h
  have hsand : IsSandwiched 2 (1 / 4) G := isSandwiched_iff_forall_fools.mpr hfools
  obtain ⟨sample, hh, herr⟩ := hsand.exists_bitString_kWiseIndependent_approx
  have hcard : Fintype.card (BitString (max 1 (Nat.clog 2 4) * 2)) = 16 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  exact ⟨sample, hh, hcard, herr⟩

/-- Strict seed-compression witness (`n = 8, m = 1, k = 2`, seed length `6 < 8`,
`|BitString 6| = 64 < 256 = |BitString 8|`). -/
example :
    let G : BitString 8 → ℝ := fun x => bitVal ℝ (gatedParity 8 1 2 x)
    ∃ sample : BitString (max 1 (Nat.clog 2 8) * 2) → BitString 8,
      Cslib.Probability.IsKWiseIndependentHash 2 sample ∧
      Fintype.card (BitString (max 1 (Nat.clog 2 8) * 2)) = 64 ∧
      Fintype.card (BitString (max 1 (Nat.clog 2 8) * 2)) < Fintype.card (BitString 8) ∧
      |(𝔼 s, G (sample s)) - 𝔼 x, G x| ≤ 1 / 4 := by
  intro G
  have hfools : ∀ X : PMF (BitString 8), IsKWiseIndependent 2 X → Fools X (1 / 4) G := by
    have h := (gatedParity_sharp_factor_two_dichotomy (n := 8) (m := 1) (k := 2)
      (by omega) (by omega)).left
    norm_num at h
    exact h
  have hsand : IsSandwiched 2 (1 / 4) G := isSandwiched_iff_forall_fools.mpr hfools
  obtain ⟨sample, hh, herr⟩ := hsand.exists_bitString_kWiseIndependent_approx
  have hcard : Fintype.card (BitString (max 1 (Nat.clog 2 8) * 2)) = 64 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  have hlt : Fintype.card (BitString (max 1 (Nat.clog 2 8) * 2)) <
      Fintype.card (BitString 8) := by
    rw [hcard]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  exact ⟨sample, hh, hcard, hlt, herr⟩

end CslibFrontierTests.Probability.Fooling.Sandwiching
