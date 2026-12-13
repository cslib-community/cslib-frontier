/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta

/-! Non-vacuity and balance boundary witnesses for Talagrand's inequality, Friedgut's junta
theorem, coordinate-set variation, and equality in the Poincaré inequality. -/

set_option linter.privateModule false

namespace CslibFrontierTests.KahnKalaiLinialFriedgut

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Nonconstant `and₂` satisfies Talagrand's `Inf < 1` hypothesis. -/
private def and₂ (x : Fin 2 → Bool) : Bool := x 0 && x 1

private theorem influence_and₂_lt_one (i : Fin 2) :
    influence i (fun x => signVal (and₂ x)) < 1 := by
  rw [influence_signVal]
  calc 𝔼 x, (if and₂ (Function.update x i !x i) = and₂ x then (0 : ℝ) else 1)
      < 𝔼 _x : Fin 2 → Bool, (1 : ℝ) := by
        refine expect_lt_expect (fun x _ => by split_ifs <;> norm_num) ⟨0, mem_univ _, ?_⟩
        have h : and₂ (Function.update 0 i !(0 : Fin 2 → Bool) i) = and₂ 0 := by
          fin_cases i <;> decide
        rw [ite_eq_left h]; exact one_pos
    _ = 1 := expect_const univ_nonempty 1

example : 𝔼 x, (signVal (and₂ x) - 𝔼 y, signVal (and₂ y)) ^ 2 ≤
    6 * ∑ i, influence i (fun x => signVal (and₂ x)) /
      Real.log (influence i fun x => signVal (and₂ x))⁻¹ :=
  expect_sub_expect_sq_le_six_mul_sum_influence_div_log and₂ influence_and₂_lt_one

/-- Balance is essential in the degree-1 characterization: constant `false` has `I = 0 ≤ 1` and
satisfies Poincaré equality, yet is not a literal. -/
example : totalInfluence (fun _ : Fin 2 → Bool => signVal false) ≤ 1 ∧
    ¬∃ (i : Fin 2) (b : Bool), (fun _ : Fin 2 → Bool => false) = fun x => b ^^ x i := by
  refine ⟨?_, ?_⟩
  · have h := (totalInfluence_signVal_eq_expect_sub_expect_sq_iff
      (fun _ : Fin 2 → Bool => false)).2 (Or.inl ⟨false, rfl⟩)
    simp only [sub_self, sq, mul_zero, expect_const univ_nonempty] at h
    linarith
  · rintro ⟨i, b, hi⟩
    have h0 := congrFun hi (fun _ => false)
    have h1 := congrFun hi (fun _ => true)
    cases b <;> simp at h0 h1

end CslibFrontierTests.KahnKalaiLinialFriedgut
