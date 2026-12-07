/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Probability.Gaussian.MarkovKreinHermiteSandwich
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for `MarkovKreinHermiteSandwich`

Client-side `module` tests verifying concrete values of `markovKreinUpper`, `markovKreinLower`,
`hermiteOddQuot`, and `wallisGap` at `k = 0, 1, 2`, the explicit quartic formula for
`markovKreinUpper 1`, the extremal point-mass witness `Measure.dirac 0` on both `[0, ∞)` and
`(0, ∞)`, and affine rescaling / moment-matching fooling for `gaussianReal 3 4`.
-/

open scoped Polynomial
open Polynomial MeasureTheory

namespace ProbabilityTheory.MarkovKreinHermiteSandwichTests

/-- Concrete `k = 0, 1, 2` base values, degrees, Wallis gaps, and standard Gaussian integrals. -/
example :
    markovKreinUpper 0 = 1 ∧
    markovKreinLower 0 = 0 ∧
    wallisGap 0 = 1 ∧
    wallisGap 1 = 2 / 3 ∧
    wallisGap 2 = 8 / 15 ∧
    (markovKreinUpper 1).natDegree = 4 ∧
    (markovKreinLower 1).natDegree = 4 ∧
    ∫ x, (markovKreinUpper 1).eval x ∂gaussianReal 0 1 = 5 / 6 ∧
    ∫ x, (markovKreinLower 1).eval x ∂gaussianReal 0 1 = 1 / 6 ∧
    ∫ x, ((markovKreinUpper 1).eval x - (markovKreinLower 1).eval x) ∂gaussianReal 0 1 = 2 / 3 := by
  have hw1 : wallisGap 1 = 2 / 3 := by
    rw [wallisGap_succ 0, wallisGap_zero]
    norm_num
  have hw2 : wallisGap 2 = 8 / 15 := by
    rw [wallisGap_succ 1, hw1]
    norm_num
  refine ⟨markovKreinUpper_zero, markovKreinLower_zero, wallisGap_zero, hw1, hw2,
    markovKreinUpper_natDegree 1, markovKreinLower_natDegree 1, ?_, ?_, ?_⟩
  · rw [integral_markovKreinUpper 1, hw1]
    norm_num
  · rw [integral_markovKreinLower 1, hw1]
    norm_num
  · rw [integral_markovKreinUpper_sub_lower 1, hw1]

/-- Concrete odd-Hermite quotient identity `hermiteOddQuot 1 = X ^ 2 - C 3`. -/
example : hermiteOddQuot 1 = X ^ 2 - C 3 := by
  have h2 : (Polynomial.hermite 2).map (algebraMap ℤ ℝ) = X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ_succ 0, Polynomial.hermite_one, Polynomial.hermite_zero]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Nat.cast_zero, zero_add,
      Polynomial.C_1, Polynomial.map_one, one_mul, sq]
  change (Polynomial.hermite 2).map (algebraMap ℤ ℝ) - C ((2 : ℕ) : ℝ) * 1 = X ^ 2 - C 3
  rw [h2, mul_one]
  have hc : C ((2 : ℕ) : ℝ) + (1 : ℝ[X]) = C 3 := by
    rw [← Polynomial.C_1, ← map_add]
    norm_num
  linear_combination -hc

/-- Concrete non-vacuous identification of `markovKreinUpper 1` with its explicit quartic formula
via `markovKreinUpper_unique`. -/
example :
    markovKreinUpper 1 =
      C (1 / 18 : ℝ) * X ^ 4 - C (Real.sqrt 3 / 36) * X ^ 3 -
        C (1 / 3 : ℝ) * X ^ 2 + C (Real.sqrt 3 / 4) * X + 1 := by
  let p : ℝ[X] :=
    C (1 / 18 : ℝ) * X ^ 4 - C (Real.sqrt 3 / 36) * X ^ 3 -
      C (1 / 3 : ℝ) * X ^ 2 + C (Real.sqrt 3 / 4) * X + 1
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdeg : p.natDegree ≤ 4 * 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> first | omega | norm_num
  have hroot_sq : ∀ r : ℝ, Polynomial.aeval r (Polynomial.hermite 3) = 0 →
      r = 0 ∨ r ^ 2 = 3 := fun r hr => by
    have h3 : Polynomial.hermite 3 = X ^ 3 - 3 * X := by
      rw [Polynomial.hermite_succ_succ 1, Polynomial.hermite_succ_succ 0,
        Polynomial.hermite_one, Polynomial.hermite_zero]
      simp only [Nat.cast_one, Nat.cast_zero, zero_add, C_1, one_mul]
      ring
    rw [h3, map_sub, map_pow, map_mul, map_ofNat, aeval_X] at hr
    rcases mul_eq_zero.mp (by linear_combination hr : r * (r ^ 2 - 3) = 0) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h2)
  have hderiv : ∀ x : ℝ, (derivative p).eval x =
      (2 / 9 : ℝ) * x ^ 3 - (Real.sqrt 3 / 12) * x ^ 2 - (2 / 3 : ℝ) * x + Real.sqrt 3 / 4 := by
    intro x
    simp only [p, derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, derivative_X, derivative_one, eval_add, eval_sub, eval_mul, eval_pow,
      eval_C, eval_X, eval_one, eval_zero, Nat.cast_ofNat]
    ring
  symm
  refine markovKreinUpper_unique hdeg ?_ ?_ ?_
  · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    norm_num
  · intro r hr hrt
    have hr2 : r ^ 2 = 3 := (hroot_sq r hrt).resolve_left (ne_of_lt hr)
    have hreq : r = -Real.sqrt 3 := by nlinarith
    refine ⟨?_, ?_⟩
    · simp only [hreq, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      nlinarith [hsq]
    · rw [hderiv, hreq]
      nlinarith [hsq]
  · intro r hr hrt
    have hr2 : r ^ 2 = 3 := (hroot_sq r hrt).resolve_left (ne_of_gt hr)
    have hreq : r = Real.sqrt 3 := by nlinarith
    refine ⟨?_, ?_⟩
    · simp only [hreq, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      nlinarith [hsq]
    · rw [hderiv, hreq]
      nlinarith [hsq]

/-- Concrete non-Gaussian extremal witness (`Measure.dirac 0` at `k = 1`, `δ = 1 / 6`)
saturating `abs_measureReal_sub_half_le_of_approx_markovKrein` on both `[0, ∞)` and `(0, ∞)`. -/
example :
    |(Measure.dirac (0 : ℝ)).real (Set.Ici 0) - 1 / 2| ≤ wallisGap 1 / 2 + 1 / 6 ∧
    |(Measure.dirac (0 : ℝ)).real (Set.Ioi 0) - 1 / 2| ≤ wallisGap 1 / 2 + 1 / 6 ∧
    wallisGap 1 / 2 + 1 / 6 = (1 / 2 : ℝ) := by
  have hw1 : wallisGap 1 = 2 / 3 := by
    rw [wallisGap_succ 0, wallisGap_zero]
    norm_num
  have hU_int : Integrable (fun x : ℝ => (markovKreinUpper 1).eval x) (Measure.dirac 0) :=
    integrable_dirac (by norm_num)
  have hL_int : Integrable (fun x : ℝ => (markovKreinLower 1).eval x) (Measure.dirac 0) :=
    integrable_dirac (by norm_num)
  have hδU : |∫ x, (markovKreinUpper 1).eval x ∂Measure.dirac 0 -
      ∫ x, (markovKreinUpper 1).eval x ∂gaussianReal 0 1| ≤ 1 / 6 := by
    rw [integral_dirac, markovKreinUpper_eval_zero, integral_markovKreinUpper, hw1]
    norm_num
  have hδL : |∫ x, (markovKreinLower 1).eval x ∂Measure.dirac 0 -
      ∫ x, (markovKreinLower 1).eval x ∂gaussianReal 0 1| ≤ 1 / 6 := by
    rw [integral_dirac, markovKreinLower_eval_zero, integral_markovKreinLower, hw1]
    norm_num
  exact ⟨abs_measureReal_sub_half_le_of_approx_markovKrein 1 Set.Ioi_subset_Ici_self Set.Subset.rfl
      hU_int hL_int hδU hδL,
    abs_measureReal_sub_half_le_of_approx_markovKrein 1 Set.Subset.rfl Set.Ioi_subset_Ici_self
      hU_int hL_int hδU hδL,
    by rw [hw1]; norm_num⟩

/-- Concrete affine-rescaled degree-`8` (`k = 2`) sandwich and moment-matching fooling for
`gaussianReal 3 4` (`μ = 3, v = 4`) with exact gap `8 / 15` and discrepancy `≤ 4 / 15`. -/
example :
    ∃ L U : ℝ[X],
      L.natDegree = 8 ∧ U.natDegree = 8 ∧
      (∀ x : ℝ, L.eval x ≤ Set.indicator (Set.Ioi (3 : ℝ)) (fun _ => (1 : ℝ)) x) ∧
      (∀ x : ℝ, Set.indicator (Set.Ici (3 : ℝ)) (fun _ => (1 : ℝ)) x ≤ U.eval x) ∧
      ∫ x, (U.eval x - L.eval x) ∂gaussianReal 3 4 = 8 / 15 ∧
      |(gaussianReal 3 4).real (Set.Ici 3) - 1 / 2| ≤ 4 / 15 := by
  have hv : (4 : NNReal) ≠ 0 := by norm_num
  have hw2 : wallisGap 2 = 8 / 15 := by
    rw [wallisGap_succ 1, wallisGap_succ 0, wallisGap_zero]
    norm_num
  obtain ⟨L, U, hLd, hUd, hL, hU, -, -, hgap⟩ :=
    exists_affine_markovKrein_sandwich 2 3 (v := 4) hv
  have hint : Integrable (fun x : ℝ => x ^ (4 * 2)) (gaussianReal 3 4) := by
    have h := integrable_eval_gaussianReal (μ := 3) (v := 4) (X ^ (4 * 2))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_pow, eval_X]
  have hmom : |(gaussianReal 3 4).real (Set.Ici 3) - 1 / 2| ≤ wallisGap 2 / 2 :=
    abs_measureReal_sub_half_le_of_gaussian_moment_eq 2 3 hv Set.Ioi_subset_Ici_self Set.Subset.rfl
      hint (fun _ _ _ => rfl)
  exact ⟨L, U, hLd, hUd, hL, hU, hgap.trans hw2, by linarith⟩

end ProbabilityTheory.MarkovKreinHermiteSandwichTests
