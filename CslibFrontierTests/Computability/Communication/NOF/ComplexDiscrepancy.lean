/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NOF.ComplexDiscrepancy

set_option linter.privateModule false

/-!
# Witness tests for complex NOF discrepancy and cylinder norm

Concrete exact closed-form evaluations of `NOF.complexDiscrepancyUnif` and `NOF.complexCylinderNorm`
on `phaseProductTensor` (2- and 3-party `AND` sign tensors at `β = π`, 3-party mixed phase-product
tensor at `β = ![π / 2, 3π / 2]`, and 4-party constant tensor at `β = 0`).
-/

open Cslib Cslib.Communication Cslib.Communication.NOF Finset BitString
open scoped BigOperators

/-- Two- and three-party `AND` sign tensors (`β = π`): exact discrepancy and `μ_NOF^ℂ`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 2 1 ![Real.pi]) = Real.sqrt 2 / 2 ∧
      complexCylinderNorm (phaseProductTensor 2 1 ![Real.pi]) = Real.sqrt 2 ∧
      complexDiscrepancyUnif (phaseProductTensor 3 1 ![Real.pi]) = Real.cos (Real.pi / 8) ∧
      complexCylinderNorm (phaseProductTensor 3 1 ![Real.pi]) = 1 / Real.cos (Real.pi / 8) := by
  have hβ : ∀ t : Fin 1,
      0 ≤ (![Real.pi] : Fin 1 → ℝ) t ∧ (![Real.pi] : Fin 1 → ℝ) t ≤ 2 * Real.pi := fun t => by
    fin_cases t; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 2) le_rfl 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 2) le_rfl 1 _ hβ,
    complexDiscrepancyUnif_phaseProductTensor (k := 3) (by omega) 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 3) (by omega) 1 _ hβ]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, foldedAngle_pi, sub_self, zero_div,
    Real.cos_zero, show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num,
    Real.cos_pi_div_four]
  refine ⟨trivial, ?_, trivial, trivial⟩
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Three-party mixed phase-product tensor with `β₀ = π / 2 ≤ π` and `β₁ = 3π / 2 > π`
(both folding to `π / 2`): `disc_unif^ℂ = cos(π / 16)²` and
`μ_NOF^ℂ = (cos(π / 16) / cos(π / 8))²`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 3 2 ![Real.pi / 2, 3 * Real.pi / 2]) =
        Real.cos (Real.pi / 16) ^ 2 ∧
      complexCylinderNorm (phaseProductTensor 3 2 ![Real.pi / 2, 3 * Real.pi / 2]) =
        (Real.cos (Real.pi / 16) / Real.cos (Real.pi / 8)) ^ 2 := by
  let β : Fin 2 → ℝ := ![Real.pi / 2, 3 * Real.pi / 2]
  have hβ : ∀ t : Fin 2, 0 ≤ β t ∧ β t ≤ 2 * Real.pi := fun t => by
    fin_cases t <;> simp only [β, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf0 : foldedAngle (Real.pi / 2) = Real.pi / 2 := min_eq_left (by linarith [Real.pi_pos])
  have hf1 : foldedAngle (3 * Real.pi / 2) = Real.pi / 2 := by
    unfold foldedAngle; rw [min_eq_right (by linarith [Real.pi_pos])]; ring
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 3) (by omega) 2 β hβ,
    complexCylinderNorm_phaseProductTensor (k := 3) (by omega) 2 β hβ]
  simp only [Fin.prod_univ_two, β, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, hf1,
    show (2 : ℝ) ^ 3 = 8 by norm_num, show Real.pi / 2 / 8 = Real.pi / 16 by ring,
    show (Real.pi - Real.pi / 2) / 8 = Real.pi / 16 by ring, sq, and_self]

/-- Four-party constant tensor (`β = 0`): `disc_unif^ℂ = 1` and `μ_NOF^ℂ = 1`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 4 1 ![0]) = 1 ∧
      complexCylinderNorm (phaseProductTensor 4 1 ![0]) = 1 := by
  have hβ : ∀ t : Fin 1, 0 ≤ (![0] : Fin 1 → ℝ) t ∧ (![0] : Fin 1 → ℝ) t ≤ 2 * Real.pi :=
    fun t => by
      fin_cases t
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 4) (by omega) 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 4) (by omega) 1 _ hβ,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, foldedAngle_zero, zero_div, Real.cos_zero, sub_zero,
    div_self (cos_pi_div_two_pow_pos (k := 4) (by omega)).ne', and_self]
