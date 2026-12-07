/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.HigmanTrick
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity Tests for `HigmanTrick`

This strict `module` client test exercises only the public API and checks:

1. The worked `2 × 2` example `[[1, x₀], [x₁, x₂ + x₀ x₁]]` has one multiplication gate, and
   `exists_higman_linearization` linearizes it uniformly across the free algebra
   `FreeAlgebra ℤ (Fin 3)` and non-commuting `2 × 2` integer matrices inside a `3 × 3` matrix with
   integer coefficients bounded by `5`.
2. The formula `x₀ + x₀` has no multiplication gate and evaluates to `2 x₀` (confirming why the
   coefficient bound must grow with formula size rather than remaining bounded by input constants),
   together with concrete witnesses for `Formula.exists_linear_of_cost_eq_zero`,
   `Formula.exists_eval_eq_add_mul`, and the empty-matrix boundary case (`r = 0`, `s = 0`).
-/

public section

namespace CslibFrontierTests.HigmanTrick

open Cslib.Circuits Cslib.Circuits.Arithmetic.Noncommutative.Higman

/-- The variable `xᵢ`. -/
abbrev var (i : Fin 3) : Formula (arithSignature ℤ) 3 := .input i

/-- The sum `F + G`. -/
abbrev addF (F G : Formula (arithSignature ℤ) 3) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) .add ![F, G]

/-- The product `F * G`. -/
abbrev mulF (F G : Formula (arithSignature ℤ) 3) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) .mul ![F, G]

/-- The constant `c`. -/
abbrev constF (c : ℤ) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) (.const c) Fin.elim0

/-- The worked example `[[1, x₀], [x₁, x₂ + x₀ x₁]]`. -/
abbrev example2 : Matrix (Fin 2) (Fin 2) (Formula (arithSignature ℤ) 3) :=
  !![constF 1, var 0; var 1, addF (var 2) (mulF (var 0) (var 1))]

/-- Three non-commuting `2 × 2` integer matrices (`e₁₂ * e₂₁ ≠ e₂₁ * e₁₂`). -/
abbrev noncommMatPoint : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0]]

/-- The worked example has exactly one multiplication gate. -/
theorem test_mulCount_example : mulCount example2 = 1 := by
  simp [mulCount, Fin.sum_univ_two, ArithOp.mulCost]

/-- The effective Higman's trick on the worked example: a single integer pencil `(A₀, A)` works
uniformly for both the free algebra `FreeAlgebra ℤ (Fin 3)` and non-commuting `2 × 2` integer
matrices. -/
theorem test_higman_example :
    ∃ (A₀ : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2)) ℤ)
      (A : Fin 3 → Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2)) ℤ),
      (∀ e f, |A₀ e f| ≤ ((5 * max 1 1 : ℕ) : ℤ)) ∧
      (∀ i e f, |A i e f| ≤ ((5 * max 1 1 : ℕ) : ℤ)) ∧
      (∃ (P Q : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2))
          (FreeAlgebra ℤ (Fin 3))),
        IsUnit P ∧ IsUnit Q ∧
        ∀ e f, (P * higmanPad (example2.map (evalZ (FreeAlgebra.ι ℤ))) (mulCount example2) * Q)
            e f =
          algebraMap ℤ _ (A₀ e f) + ∑ i, algebraMap ℤ _ (A i e f) * FreeAlgebra.ι ℤ i) ∧
      (∃ (P Q : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2))
          (Matrix (Fin 2) (Fin 2) ℤ)),
        IsUnit P ∧ IsUnit Q ∧
        ∀ e f, (P * higmanPad (example2.map (evalZ noncommMatPoint)) (mulCount example2) * Q)
            e f =
          algebraMap ℤ _ (A₀ e f) +
            ∑ i, algebraMap ℤ _ (A i e f) * noncommMatPoint i) := by
  obtain ⟨A₀, A, hA₀, hA, huniv⟩ :=
    exists_higman_linearization.{0} example2 (s := 5) (M := 1)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two])
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [maxAbsConst, Fin.univ_succ])
  exact ⟨A₀, A, hA₀, hA, huniv (FreeAlgebra.ι ℤ), huniv noncommMatPoint⟩

/-- `x₀ + x₀` evaluates to `2 x₀`, witnessing coefficient growth beyond input constants. -/
theorem test_add_self_coefficient_two :
    evalZ (FreeAlgebra.ι ℤ) (addF (var 0) (var 0)) = 2 * FreeAlgebra.ι ℤ (0 : Fin 3) := by
  simp [evalZ, two_mul]

/-- Concrete witness instantiating `Formula.exists_linear_of_cost_eq_zero` on `x₀ + x₀ + 3`. -/
theorem test_exists_linear_of_cost_eq_zero :
    let F := addF (addF (var 0) (var 0)) (constF 3)
    ∃ c₀ : ℤ, ∃ v : Fin 3 → ℤ,
      (∀ {R : Type} [Ring R] (x : Fin 3 → R),
        evalZ x F = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
      |c₀| ≤ (F.size * maxAbsConst F : ℕ) ∧ ∀ i, |v i| ≤ (F.leafSize : ℕ) := by
  intro F
  exact Formula.exists_linear_of_cost_eq_zero.{0} F
    (by simp [F, Fin.sum_univ_two, ArithOp.mulCost])

/-- Concrete witness instantiating `Formula.exists_eval_eq_add_mul` on `x₂ + x₀ * x₁`. -/
theorem test_exists_eval_eq_add_mul :
    let F := addF (var 2) (mulF (var 0) (var 1))
    ∃ a b c : Formula (arithSignature ℤ) 3,
      a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
        F.cost ArithOp.mulCost ∧
      (∀ {R : Type} [Ring R] (x : Fin 3 → R),
        evalZ x F = evalZ x a + evalZ x b * evalZ x c) := by
  intro F
  obtain ⟨a, b, c, hc, hev, _⟩ := Formula.exists_eval_eq_add_mul.{0} F
    (by simp [F, Fin.sum_univ_two, ArithOp.mulCost])
  exact ⟨a, b, c, hc, hev⟩

/-- Boundary witness at `r = 0, s = 0, M = 0` confirming no `1 ≤ s` side condition is needed. -/
theorem test_higman_empty_matrix :
    let Φ : Matrix (Fin 0) (Fin 2) (Formula (arithSignature ℤ) 3) := Matrix.of fun i => i.elim0
    ∃ (A₀ : Matrix (Fin (0 + mulCount Φ)) (Fin (2 + mulCount Φ)) ℤ)
      (A : Fin 3 → Matrix (Fin (0 + mulCount Φ)) (Fin (2 + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ ((0 * max 0 1 : ℕ) : ℤ)) ∧
      (∀ i e f, |A i e f| ≤ ((0 * max 0 1 : ℕ) : ℤ)) := by
  intro Φ
  obtain ⟨A₀, A, hA₀, hA, _⟩ :=
    exists_higman_linearization.{0} Φ (s := 0) (M := 0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨A₀, A, hA₀, hA⟩

end CslibFrontierTests.HigmanTrick
