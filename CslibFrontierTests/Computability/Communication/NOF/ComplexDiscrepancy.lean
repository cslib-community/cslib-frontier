/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NOF.ComplexDiscrepancy
import CslibFrontier.Computability.Communication.NOF.WeaklyUnboundedGIP

set_option linter.privateModule false

/-!
# Witness and non-vacuity tests for complex NOF discrepancy and `PP_k^{NOF}(GIP_{k,m})`

Concrete instantiations verifying non-vacuity and exact closed-form evaluations for
`NOF.complexDiscrepancyUnif`, `NOF.complexCylinderNorm`, `NOF.discrepancy_gip_le_cos_pow`, and
`NOF.PublicCoin.ppComplexityFun` on `NOF.gip`.
-/

open Cslib Cslib.Communication Cslib.Communication.NOF Finset Probability BitString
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

/-- Three-party `GIP_{3, 10}` uniform Boolean discrepancy is at most `cos(π / 8) ^ 10`. -/
example :
    discrepancy (PMF.uniformOfFintype (Fin 3 → BitString 10)) gip ≤
      Real.cos (Real.pi / 8) ^ 10 := by
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using discrepancy_gip_le_cos_pow (k := 3) (by omega) 10

/-- Non-vacuous two-sided sandwich on `PP_3^{NOF}(GIP_{3, 100})` together with an explicit
constructive depth-`3` public-coin protocol witness. -/
example :
    (100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8)) ≤
        PublicCoin.ppComplexityFun (gip : (Fin 3 → BitString 100) → Bool) ∧
      PublicCoin.ppComplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤
        5 + (100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8)) ∧
      ∃ μ : PublicCoin (fun _ : Fin 3 => BitString 100) Bool,
        μ.depth ≤ 3 ∧
        μ.Solves (1 / 2 - (1 / 8) * Real.cos (Real.pi / 8) ^ 100)
          (fun x b => gip x = b) Set.univ := by
  have hs := PublicCoin.ppComplexityFun_gip_sandwich (k := 3) (by omega) 100
  have hp := PublicCoin.exists_simultaneous_gip_protocol (k := 3) (by omega) 100
  norm_num at hs hp ⊢
  exact ⟨hs.1, hs.2, hp⟩

/-- Consistent deterministic lower bound and trivial upper bound for `GIP_{3, 100}`. -/
example :
    Protocol.ecomplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤ 101 ∧
      ∀ c : ℕ, Protocol.ecomplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤ c →
        (100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8)) ≤ c := by
  refine ⟨Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 3 => BitString 100) (i := 0) (j := 1)
    (by decide) (fun v => v ⟨0, by decide⟩) id (fun _ => rfl) gip, fun c hc => ?_⟩
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    Protocol.mul_logb_sec_le_of_ecomplexityFun_gip_le (k := 3) (by omega) hc
