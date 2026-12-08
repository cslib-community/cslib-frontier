/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver`

Concrete checks for `gurvitsFactor`, `Matrix.rowLinearProd`,
`gurvits_regular_permanent_lower_bound`, and Schrijver's permanent and bipartite matching lower
bounds.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.VanDerWaerdenSchrijver

open Cslib.VanDerWaerden Finset

/-- Concrete values of `gurvitsFactor` at small degrees. -/
example : gurvitsFactor 0 = 1 ∧ gurvitsFactor 1 = 1 ∧
    gurvitsFactor 2 = 1 / 2 ∧ gurvitsFactor 3 = 4 / 9 := by
  refine ⟨gurvitsFactor_zero, gurvitsFactor_one, ?_, ?_⟩
  · rw [gurvitsFactor_succ 1]; norm_num
  · rw [gurvitsFactor_succ 2]; norm_num

/-- Schrijver's bound for the `3`-regular `4 × 4` derangement matrix gives `256 / 81 ≤ per A`. -/
example : (256 / 81 : ℝ) ≤
    ((Matrix.of fun i j : Fin 4 => if i ≠ j then (1 : ℕ) else 0).permanent : ℝ) :=
  le_trans (by norm_num) <|
    Matrix.schrijver_permanent_lower_bound (k := 3) (by omega)
      (A := Matrix.of fun i j : Fin 4 => if i ≠ j then (1 : ℕ) else 0)
      (fun i => by fin_cases i <;> simp [Fin.sum_univ_four])
      (fun j => by fin_cases j <;> simp [Fin.sum_univ_four])

/-- Schrijver's bipartite matching lower bound on `K_{3,3}` gives `64 / 27 ≤ #matchings`. -/
example : (64 / 27 : ℝ) ≤ (#{e : Fin 3 ≃ Fin 3 | ∀ a, (fun _ _ : Fin 3 => True) a (e a)} : ℝ) :=
  le_trans (by norm_num) <|
    Equiv.schrijver_card_filter_forall_rel_ge (fun _ _ : Fin 3 => True) (k := 3)
      (by omega) rfl (fun _ => by simp) (fun _ => by simp)

/-- The multilinear coefficient of `Matrix.rowLinearProd` on the `2 × 2` identity matrix is `1`. -/
example : (Matrix.rowLinearProd (1 : Matrix (Fin 2) (Fin 2) ℝ)).coeff
    (Finsupp.equivFunOnFinite.symm fun _ => 1) = 1 := by
  rw [Matrix.rowLinearProd_coeff_ones, Matrix.permanent_one]

/-- Positive and negative witnesses for `IsHStable`: `X 0 + X 1` is H-stable while `X 0 - X 1`
is not (vanishes at `(1, 1)`). -/
example :
    IsHStable (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∧
    ¬ IsHStable (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
  refine ⟨fun z hz h0 => ?_, fun h => h (fun _ => 1) (fun _ => by simp) (by simp)⟩
  have hre := congrArg Complex.re h0
  simp only [map_add, MvPolynomial.aeval_X, Complex.add_re, Complex.zero_re] at hre
  linarith [hz 0, hz 1]

end CslibFrontierTests.Foundations.Combinatorics.VanDerWaerdenSchrijver
