/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.RandomMatrix.StieltjesConcentration

/-!
# Tests for Stieltjes concentration and spectral stability of random matrices

Concrete finite-spectrum evaluations of `eigCount`, `empiricalCDF`, `empiricalStieltjes`,
spectral exclusion (`no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt`), and single-row
Hermitian perturbation stability (`abs_empiricalCDF_sub_le_of_offRowCol_eq`).
-/

namespace CslibFrontierTests.Probability.RandomMatrix.StieltjesConcentrationTests

open Cslib.Probability.RandomMatrix Set

/-- Exact `eigCount` and `empiricalCDF` evaluation on `![-1, 0, 1] : Fin 3 → ℝ` at `x = 0`. -/
example :
    eigCount ![-1, 0, 1] (Iic (0 : ℝ)) = 2 ∧
      empiricalCDF ![-1, 0, 1] 0 = 2 / 3 := by
  have hcount : eigCount ![-1, 0, 1] (Iic (0 : ℝ)) = 2 := by
    classical
    unfold eigCount
    rw [show (Finset.univ.filter fun i : Fin 3 => (![-1, 0, 1] : Fin 3 → ℝ) i ∈ Iic (0 : ℝ)) =
        {0, 1} by
      ext i
      fin_cases i <;> norm_num]
    decide
  refine ⟨hcount, ?_⟩
  rw [empiricalCDF, hcount]
  norm_num

/-- Sharp boundary check on `norm_empiricalStieltjes_le`: for `lam = ![0, 0]` at `z = Complex.I`,
`empiricalStieltjes ![0, 0] I = I`, achieving equality `‖empiricalStieltjes ![0, 0] I‖ = 1`. -/
example :
    empiricalStieltjes ![0, 0] Complex.I = Complex.I ∧
      ‖empiricalStieltjes ![0, 0] Complex.I‖ = (Complex.I.im)⁻¹ := by
  have heq : empiricalStieltjes ![0, 0] Complex.I = Complex.I := by
    simp [empiricalStieltjes, Fin.sum_univ_two]
    ring
  have _hle := norm_empiricalStieltjes_le ![0, 0] (by simp : 0 < Complex.I.im)
  refine ⟨heq, ?_⟩
  rw [heq]
  simp

/-- Concrete spectral-exclusion check (`no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt`):
for `lam = ![3, -3]` at `E = 0, η = 1`, `Im(s(i)) = 1/10 < 1/4 = (2 · 2 · 1)⁻¹`, certifying no
eigenvalue lies in `[-1, 1]`. -/
example : ∀ i : Fin 2, (![3, -3] : Fin 2 → ℝ) i ∉ Icc (-1 : ℝ) 1 := by
  have him :
      (empiricalStieltjes ![3, -3] ((0 : ℂ) + (1 : ℂ) * Complex.I)).im <
        (2 * (2 : ℝ) * 1)⁻¹ := by
    have hcalc : empiricalStieltjes ![3, -3] ((0 : ℂ) + (1 : ℂ) * Complex.I) =
        (1 / 10 : ℂ) * Complex.I := by
      simp only [empiricalStieltjes, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_add, one_mul]
      have h1 : ((3 : ℂ) - Complex.I) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
      have h2 : ((-3 : ℂ) - Complex.I) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
      field_simp [h1, h2]
      apply Complex.ext
      · simp
      · simp
        norm_num
    rw [hcalc]
    norm_num
  have hexcl := no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt (m := 2)
    (lam := ![3, -3]) (E := 0) (η := 1) one_pos him
  intro i
  convert hexcl i using 2
  norm_num

/-- Concrete `hermitianOfRows` single-row perturbation witness on `2 × 2` real Hermitian matrices:
modifying row `0` from diagonal `1` to diagonal `5` (keeping row/column `1` fixed at `0`) changes
`empiricalCDF` at `x = 2` by at most `1 / 2`. -/
example :
    let vA : ∀ r : Fin 2, HermitianRow ℝ r :=
      fun r => if r = 0 then (fun _ => 0, 1) else (fun _ => 0, 0)
    let vB : ∀ r : Fin 2, HermitianRow ℝ r :=
      fun r => if r = 0 then (fun _ => 0, 5) else (fun _ => 0, 0)
    |empiricalCDF (isHermitian_hermitianOfRows vA).eigenvalues 2 -
      empiricalCDF (isHermitian_hermitianOfRows vB).eigenvalues 2| ≤ 1 / 2 := by
  intro vA vB
  have hoff : ∀ i j : Fin 2, i ≠ 0 → j ≠ 0 →
      hermitianOfRows vA i j = hermitianOfRows vB i j := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [hermitianOfRows, vA, vB]
  simpa using abs_empiricalCDF_sub_le_of_offRowCol_eq
    (isHermitian_hermitianOfRows vA) (isHermitian_hermitianOfRows vB) 0 hoff 2

end CslibFrontierTests.Probability.RandomMatrix.StieltjesConcentrationTests
