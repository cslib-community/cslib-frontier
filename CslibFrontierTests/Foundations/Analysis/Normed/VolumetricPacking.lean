/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.Normed.VolumetricPacking
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for volumetric covering and packing lower bounds

Concrete instances and tight witnesses for `Cslib.Metric` volumetric lower bounds:
* tight 1D cover of `closedBall (0 : ℝ) 2` by `{-1, 1}` at `ε = 1`, giving
  `coveringNumber (closedBall (0 : ℝ) 2) 1 = 2` and
  `2 ≤ (packingNumber (closedBall (0 : ℝ) 2) 1).toNat`;
* degenerate `R = 0` boundary on `ℝ`;
* tight 2D sup-norm cover of `closedBall (0 : Fin 2 → ℝ) 1` by 4 half-centers at `ε = 1 / 2`;
* volumetric packing witness `9 ≤ P.card` inside `closedBall (0 : Fin 2 → ℝ) 3` at `ε = 1`.
-/

namespace CslibFrontierTests.Foundations.Analysis.Normed.VolumetricPacking

open Cslib.Metric

example :
    2 ≤ ({-1, 1} : Finset ℝ).card ∧
      coveringNumber (Metric.closedBall (0 : ℝ) 2) 1 = 2 ∧
      2 ≤ (packingNumber (Metric.closedBall (0 : ℝ) 2) 1).toNat := by
  let T : Finset ℝ := {-1, 1}
  have hcov : ∀ x ∈ Metric.closedBall (0 : ℝ) 2, ∃ y ∈ T, dist x y ≤ 1 := fun x hx => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    rcases le_or_gt x 0 with hx0 | hx0
    · exact ⟨-1, by simp [T], by rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
    · exact ⟨1, by simp [T], by rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have hlow := pow_div_le_card_of_cover_closedBall (x₀ := (0 : ℝ)) (R := 2) (ε := 1)
    (by norm_num) (by norm_num) hcov
  have hcov_low := pow_div_le_coveringNumber_closedBall_toNat (0 : ℝ) (R := 2) (ε := 1)
    (by norm_num) (by norm_num)
  have hpack := pow_div_le_packingNumber_closedBall_toNat (0 : ℝ) (R := 2) (ε := 1)
    (by norm_num) (by norm_num)
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, pow_one] at hlow hcov_low hpack
  norm_num at hlow hcov_low hpack
  have hcov_up : coveringNumber (Metric.closedBall (0 : ℝ) 2) 1 ≤ (2 : ℕ) :=
    (coveringNumber_le_card hcov).trans (Nat.cast_le.2 Finset.card_le_two)
  have hlt : coveringNumber (Metric.closedBall (0 : ℝ) 2) 1 < ⊤ :=
    lt_of_le_of_lt hcov_up (ENat.natCast_lt_top 2)
  have htoNat : (coveringNumber (Metric.closedBall (0 : ℝ) 2) 1).toNat = 2 :=
    le_antisymm (ENat.toNat_le_of_le_natCast hcov_up) hcov_low
  exact ⟨hlow, by rw [← ENat.natCast_toNat hlt.ne, htoNat]; rfl, hpack⟩

example : (0 / (1 : ℝ)) ^ Module.finrank ℝ ℝ ≤ (({0} : Finset ℝ).card : ℝ) :=
  pow_div_le_card_of_cover_closedBall (x₀ := (0 : ℝ)) (R := 0) (ε := 1) le_rfl one_pos
    fun _ hx => ⟨0, Finset.mem_singleton_self 0, (Metric.mem_closedBall.1 hx).trans zero_le_one⟩

example :
    let T : Finset (Fin 2 → ℝ) :=
      {![(-1 : ℝ) / 2, -1 / 2], ![(-1 : ℝ) / 2, 1 / 2],
       ![(1 : ℝ) / 2, -1 / 2], ![(1 : ℝ) / 2, 1 / 2]}
    (1 / (1 / 2 : ℝ)) ^ Module.finrank ℝ (Fin 2 → ℝ) ≤ (T.card : ℝ) := by
  intro T
  refine pow_div_le_card_of_cover_closedBall (x₀ := (0 : Fin 2 → ℝ)) (R := 1) (ε := 1 / 2)
    zero_le_one (by norm_num) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  have pick (a : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) :
      ∃ b : ℝ, (b = -1 / 2 ∨ b = 1 / 2) ∧ |a - b| ≤ 1 / 2 := by
    rcases le_or_gt a 0 with h | h
    · exact ⟨-1 / 2, Or.inl rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨1 / 2, Or.inr rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨b0, hb0, hab0⟩ := pick (x 0) (abs_le.1 (by simpa [Real.norm_eq_abs] using hx 0))
  obtain ⟨b1, hb1, hab1⟩ := pick (x 1) (abs_le.1 (by simpa [Real.norm_eq_abs] using hx 1))
  refine ⟨![b0, b1], ?_, ?_⟩
  · rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp [T]
  · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs, Pi.sub_apply] using hab0
    · simpa [Real.norm_eq_abs, Pi.sub_apply] using hab1

example :
    ∃ P : Finset (Fin 2 → ℝ), 9 ≤ P.card ∧
      (∀ x ∈ P, x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 3) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (1 : ℝ) < dist x y := by
  obtain ⟨P, hcard, hball, hsep⟩ := exists_separated_closedBall_of_volumetric (0 : Fin 2 → ℝ)
    (R := 3) (ε := 1) (by norm_num) one_pos
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  rw [hfin, div_one] at hcard
  norm_num at hcard
  exact ⟨P, hcard, hball, hsep⟩

end CslibFrontierTests.Foundations.Analysis.Normed.VolumetricPacking
