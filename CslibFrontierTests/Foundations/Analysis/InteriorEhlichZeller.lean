/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.InteriorEhlichZeller
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Analysis.InteriorEhlichZeller`

Concrete non-vacuous witnesses (both constant boundary and non-constant degree-1 polynomials) for
the coarse global Lagrange bound and the linear-density interior Ehlich–Zeller bound.
-/

namespace Cslib.Foundations.Analysis.InteriorEhlichZellerTests

open Polynomial

example : |(C (1 : ℝ)).eval 5| ≤ ((0 : ℕ) + 1 : ℝ) * (5 / 2 : ℝ) ^ 0 * 1 :=
  Polynomial.abs_eval_le_coarse_of_forall_nat (d := 0) (N := 10)
    (by simp only [natDegree_C, le_refl]) (by norm_num)
    (fun _ _ => by simp only [eval_C]; norm_num) ⟨by norm_num, by norm_num⟩

example : |(X : ℝ[X]).eval (11 / 2)| ≤ ((1 : ℕ) + 1 : ℝ) * (5 / 2 : ℝ) ^ 1 * 10 :=
  Polynomial.abs_eval_le_coarse_of_forall_nat (d := 1) (N := 10)
    natDegree_X_le (by norm_num)
    (fun k hk => by
      rw [eval_X, abs_of_nonneg (Nat.cast_nonneg k)]
      exact_mod_cast hk)
    ⟨by norm_num, by norm_num⟩

example : |(X : ℝ[X]).eval 160| ≤ 2 * (320 : ℝ) :=
  Polynomial.abs_eval_le_two_mul_of_forall_nat_interior (d := 1) (N := 320)
    natDegree_X_le (by norm_num)
    (fun k hk => by
      rw [eval_X, abs_of_nonneg (Nat.cast_nonneg k)]
      exact_mod_cast hk)
    ⟨by norm_num, by norm_num⟩

example : |(C (3 : ℝ)).eval 5| ≤ 2 * (3 : ℝ) :=
  Polynomial.abs_eval_le_two_mul_of_forall_nat_interior (d := 0) (N := 10)
    (by simp only [natDegree_C, le_refl]) (by norm_num)
    (fun _ _ => by simp only [eval_C]; norm_num) ⟨by norm_num, by norm_num⟩

end Cslib.Foundations.Analysis.InteriorEhlichZellerTests
