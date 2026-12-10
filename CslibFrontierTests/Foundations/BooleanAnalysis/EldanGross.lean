/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.EldanGross
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Concrete non-triviality check for `CslibFrontier.Foundations.BooleanAnalysis.EldanGross`

Evaluates `eldan_gross_sensitivity` on 2-bit parity `xor (x 0) (x 1)` (where `Var[F] = 1`,
`∑ i, influence i F ^ 2 = 2 > 1`, and `𝔼[√(sens_f)] = √2`) to verify concrete numerical
non-triviality (`0 < LHS ≤ √2`) without log-domain degeneracy.
-/

namespace CslibFrontierTests.EldanGross

open Cslib.BitString Finset
open scoped BigOperators

/-- Concrete evaluated non-triviality check for `eldan_gross_sensitivity` on 2-bit parity:
`Var[F] = 1`, `∑ Infᵢ² = 2`, `𝔼[√(sens_f)] = √2`, and
`0 < (1 / 16) * 1 * √(log (2 + e / 2)) ≤ √2`. -/
example :
    0 < (1 / 16 : ℝ) * 1 * Real.sqrt (Real.log (2 + Real.exp 1 / 2)) ∧
      (1 / 16 : ℝ) * 1 * Real.sqrt (Real.log (2 + Real.exp 1 / 2)) ≤ Real.sqrt 2 := by
  let f : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)
  let F : (Fin 2 → Bool) → ℝ := fun x => signVal (f x)
  have hF_eq : F = chi ℝ univ := by
    funext x
    rw [chi_eq_prod_univ, Fin.prod_univ_two]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [F, f, h0, h1, signVal]
  have hmean : (𝔼 x : Fin 2 → Bool, F x) = 0 := by
    rw [hF_eq, ← fourierCoeff_empty, fourierCoeff_chi, ite_eq_right (by decide)]
  have hvar : (𝔼 x : Fin 2 → Bool, (F x - 𝔼 y : Fin 2 → Bool, F y) ^ 2) = 1 := by
    simp only [hmean, sub_zero, F, sq, signVal_mul_self, Fintype.expect_const]
  have hinf (i : Fin 2) : influence i F = 1 := by
    rw [hF_eq, influence_chi, ite_eq_left (mem_univ i)]
  have hsum_inf : (∑ i : Fin 2, influence i F ^ 2) = 2 := by
    simp [hinf]
  have hsens (x : Fin 2 → Bool) :
      #{i : Fin 2 | f (Function.update x i (!x i)) ≠ f x} = 2 := by
    have hmem : ∀ i : Fin 2, f (Function.update x i (!x i)) ≠ f x := fun i => by
      fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1]
    simp [hmem]
  have hexp_sens :
      (𝔼 x : Fin 2 → Bool,
        Real.sqrt (#{i : Fin 2 | f (Function.update x i (!x i)) ≠ f x} : ℝ)) = Real.sqrt 2 := by
    simp [hsens]
  have hbound := eldan_gross_sensitivity f (hvar.symm ▸ zero_lt_one)
  rw [show (𝔼 x : Fin 2 → Bool, (signVal (f x) - 𝔼 y : Fin 2 → Bool, signVal (f y)) ^ 2) = 1 from
      hvar,
    show (∑ i : Fin 2, influence i (fun z => signVal (f z)) ^ 2) = 2 from hsum_inf,
    hexp_sens] at hbound
  refine ⟨?_, hbound⟩
  have harg : (1 : ℝ) < 2 + Real.exp 1 / 2 := lt_add_of_lt_of_nonneg one_lt_two (by positivity)
  have hlog : 0 < Real.log (2 + Real.exp 1 / 2) := Real.log_pos harg
  positivity

end CslibFrontierTests.EldanGross
