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
Chebyshev extremal growth, `multilinearSignPoly`, `majSignPoly`, Sherstov's noise-robust
polynomial theorem, error reduction, log-free approximate-degree composition, and the
`O(√(m · n))` upper bounds for `AND_m ∘ OR_n` and `BitString.tribes`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.RobustPolynomials

open Cslib Cslib.BitString Cslib.QueryComplexity Polynomial

/-- Concrete Chebyshev extremal growth check for `h = X` at `x = 5 / 4` (`d = 2`). -/
example :
    |(X : ℝ[X]).eval (5 / 4 : ℝ)| ≤ (Polynomial.Chebyshev.T ℝ 2).eval (5 / 4 : ℝ) ∧
    (Polynomial.Chebyshev.T ℝ 2).eval (5 / 4 : ℝ) ≤ (2 : ℝ) ^ 2 := by
  refine ⟨abs_eval_le_eval_T_of_abs_eval_le_one (d := 2) (by simp) ?_ (by norm_num),
    eval_T_five_fourths_le 2⟩
  intro t ht
  rw [eval_X, abs_le]
  exact ht

/-- Concrete checks for `multilinearSignPoly` on a degree-`1` function on `BitString 2`. -/
example :
    let p : BitString 2 → ℝ := fun x => bitVal ℝ (x 0)
    (multilinearSignPoly 1 p).totalDegree ≤ 1 ∧
    MvPolynomial.eval (fun i => signVal ((fun _ : Fin 2 => true) i))
      (multilinearSignPoly 1 p) = 1 := by
  dsimp only
  have hp : (fun x : BitString 2 => bitVal ℝ (x 0)) ∈ lowDegree ℝ (Fin 2) 1 := by
    have hfun : (fun x : BitString 2 => bitVal ℝ (x 0)) = BitString.monomial ℝ {(0 : Fin 2)} := by
      funext x
      simp [BitString.monomial]
    rw [hfun]
    exact Submodule.subset_span ⟨{0}, by simp, rfl⟩
  refine ⟨totalDegree_multilinearSignPoly_le 1 _, ?_⟩
  simpa [bitVal] using eval_signVal_multilinearSignPoly hp (fun _ => true)

/-- Concrete evaluation, degree, range, and sign-approximation checks for `majSignPoly`. -/
example :
    (majSignPoly 1).eval (1 / 2 : ℝ) = 11 / 16 ∧
    (majSignPoly 2).natDegree ≤ 5 ∧
    |(majSignPoly 2).eval (1 / 2 : ℝ)| ≤ 1 ∧
    |(majSignPoly 2).eval (1 / 2 : ℝ) - 1| ≤ (1 - (1 / 2 : ℝ) ^ 2) ^ 2 := by
  refine ⟨?_, natDegree_majSignPoly_le 2,
    abs_eval_majSignPoly_le_one 2 (by norm_num),
    abs_eval_majSignPoly_sub_sign_le 2 (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)⟩
  simp [majSignPoly, majPoly, show Finset.Icc (1 + 1) (2 * 1 + 1) = {2, 3} by decide]
  norm_num [Nat.choose]

/-- Concrete noise-robust polynomial witness for `x ↦ bitVal ℝ (x 0)` on `BitString 2`. -/
example :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ 289 * (9 * 1 + 2 * 1 + 24) ∧
      |MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ) + (1 / 3 : ℝ)) P - 1| ≤ 1 / 2 := by
  have hp : (fun x : BitString 2 => bitVal ℝ (x 0)) ∈ lowDegree ℝ (Fin 2) 1 := by
    have hfun : (fun x : BitString 2 => bitVal ℝ (x 0)) = BitString.monomial ℝ {(0 : Fin 2)} := by
      funext x
      simp [BitString.monomial]
    rw [hfun]
    exact Submodule.subset_span ⟨{0}, by simp, rfl⟩
  have hbd (x : BitString 2) : |bitVal ℝ (x 0)| ≤ 1 := by cases x 0 <;> norm_num [bitVal]
  obtain ⟨P, hdeg, herr⟩ := exists_robust_mvPolynomial hp hbd 1
  refine ⟨P, hdeg, ?_⟩
  have h := herr (fun _ => true) (fun _ => 1 / 3) (fun _ => by norm_num)
  simpa [bitVal] using h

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
