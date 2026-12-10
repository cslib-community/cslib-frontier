/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.RobustPolynomials
import Mathlib.Tactic.NormNum

/-! # Tests for Sherstov's noise-robust polynomials and log-free composition

Exercises the public definitions and headline theorems of
`CslibFrontier.Foundations.BooleanAnalysis.RobustPolynomials` on concrete small instances:
Sherstov's noise-robust polynomial theorems, error reduction, log-free approximate-degree
composition, and the `O(√(m · n))` upper bounds for `AND_m ∘ OR_n` and `BitString.tribes`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.RobustPolynomials

open Cslib Cslib.BitString Cslib.QueryComplexity

/-- Concrete noise-robust polynomial witness for `x ↦ bitVal ℝ (x 0)` on `BitString 2`
(both dyadic error `1 / 2` and arbitrary `ε = 1 / 10`). -/
example :
    (∃ P : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ 289 * (9 * 1 + 2 * 1 + 24) ∧
      |MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ) + (1 / 3 : ℝ)) P - 1| ≤ 1 / 2) ∧
    (∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 289 * (9 * 1 + 2 * Nat.clog 2 ⌈((1 / 10 : ℝ))⁻¹⌉₊ + 24) ∧
      |MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ) - (1 / 3 : ℝ)) Q - 1| ≤ 1 / 10) := by
  have hp : (fun x : BitString 2 => bitVal ℝ (x 0)) ∈ lowDegree ℝ (Fin 2) 1 := by
    have hfun : (fun x : BitString 2 => bitVal ℝ (x 0)) = BitString.monomial ℝ {(0 : Fin 2)} := by
      funext x
      simp [BitString.monomial]
    rw [hfun]
    exact Submodule.subset_span ⟨{0}, by simp, rfl⟩
  have hbd (x : BitString 2) : |bitVal ℝ (x 0)| ≤ 1 := by cases x 0 <;> norm_num [bitVal]
  obtain ⟨P, hdeg, herr⟩ := exists_robust_mvPolynomial hp hbd 1
  obtain ⟨Q, hQdeg, hQerr⟩ := exists_robust_mvPolynomial_eps hp hbd (ε := 1 / 10) (by norm_num)
  refine ⟨⟨P, hdeg, ?_⟩, ⟨Q, hQdeg, ?_⟩⟩
  · have h := herr (fun _ => true) (fun _ => 1 / 3) (fun _ => by norm_num)
    simpa [bitVal] using h
  · have h := hQerr (fun _ => true) (fun _ => -(1 / 3)) (fun _ => by norm_num)
    simpa [bitVal, sub_eq_add_neg] using h

/-- Concrete error reduction, `AND_2 ∘ OR_2`, and `tribes 2 2` approximate-degree bounds. -/
example :
    approxDegree ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ (tribes 2 2) ≤
      73 * approxDegree (1 / 3) (tribes 2 2) ∧
    approxDegree (1 / 3) (tribes 2 2) ≤ 2577591 ∧
    approxDegree (1 / 3)
      (fun x : BitString (2 * 2) =>
        threshold 2 2 fun j : Fin 2 =>
          threshold 2 1 fun i : Fin 2 => x (finProdFinEquiv (j, i))) ≤ 2577591 := by
  have hsqrt4 : Nat.sqrt (2 * 2) = 2 := Nat.sqrt_eq 2
  refine ⟨?_, ?_, ?_⟩
  · exact (approxDegree_pow_half_le (tribes 2 2) 2).trans_eq (by norm_num)
  · exact (approxDegree_tribes_le_sqrt 2 2).trans (by simp only [hsqrt4]; norm_num)
  · exact (approxDegree_andOfOr_le_sqrt 2 2).trans (by simp only [hsqrt4]; norm_num)

end CslibFrontierTests.RobustPolynomials
