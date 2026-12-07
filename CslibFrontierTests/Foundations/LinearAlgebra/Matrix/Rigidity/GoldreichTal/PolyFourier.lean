/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.GoldreichTal.PolyFourier
import Mathlib.Tactic.NormNum

/-!
# Tests for Goldreich–Tal Polynomial and Binary Fourier Primitives

Concrete witnesses exercising `shiftPoly`, `diffPoly`, `totalDegree_shiftPoly_add_self`,
`totalDegree_diffPoly`, `eval_diffPoly`, `funcFourier`, `fourier_inversion`, and
`parseval_sign_func` on non-trivial polynomials and Boolean functions over `Fin 2 → ZMod 2`.
-/

namespace CslibFrontierTests.GoldreichTalPolyFourier

open Cslib.GoldreichTalRigidity MvPolynomial

/-- Degree reduction and non-vanishing iterated directional difference on the degree-2 polynomial
`P(x₀, x₁) = x₀ * x₁` over `ZMod 2`: `diffPoly P ![1, 0] 0` has degree `≤ 1`, and taking a second
difference along `![0, 1]` has degree `0` and evaluates identically to `1`. -/
example :
    let P : MvPolynomial (Fin 2) (ZMod 2) := X 0 * X 1
    let D₁ : MvPolynomial (Fin 2) (ZMod 2) := diffPoly P ![1, 0] 0
    let D₂ : MvPolynomial (Fin 2) (ZMod 2) := diffPoly D₁ ![0, 1] 0
    P.totalDegree ≤ 2 ∧
    (shiftPoly P ![1, 0] + P).totalDegree ≤ 1 ∧
    D₁.totalDegree ≤ 1 ∧
    D₂.totalDegree = 0 ∧
    ∀ y : Fin 2 → ZMod 2, eval y D₂ = 1 := by
  intro P D₁ D₂
  have hdeg : P.totalDegree ≤ 2 := by
    calc (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)).totalDegree
        ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)).totalDegree +
            (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  have hD₁ : D₁.totalDegree ≤ 1 := totalDegree_diffPoly P hdeg ![1, 0] 0
  have hD₂ : D₂.totalDegree = 0 := Nat.le_zero.mp (totalDegree_diffPoly D₁ hD₁ ![0, 1] 0)
  refine ⟨hdeg, totalDegree_shiftPoly_add_self P hdeg ![1, 0], hD₁, hD₂, fun y => ?_⟩
  rw [show eval y D₂ = eval (![0, 1] + y) D₁ + eval (0 + y) D₁ from eval_diffPoly D₁ ![0, 1] 0 y,
    eval_diffPoly, eval_diffPoly]
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by
    generalize y 0 = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy1 : y 1 = 0 ∨ y 1 = 1 := by
    generalize y 1 = b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  simp only [P, map_mul, eval_X, Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;> rw [h0, h1] <;> decide

/-- Concrete Fourier coefficient, inversion, and Parseval identity on the non-constant AND function
`f(x₀, x₁) = x₀ * x₁` over `Fin 2 → ZMod 2`. -/
example :
    let f : (Fin 2 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1
    let F : (Fin 2 → ZMod 2) → ℝ := fun x => signBit (f x)
    funcFourier F 0 = 1 / 2 ∧
    (∑ c : Fin 2 → ZMod 2, funcFourier F c * signBit (vecInner c ![1, 1])) = -1 ∧
    (∑ c : Fin 2 → ZMod 2, (funcFourier F c) ^ 2) = 1 := by
  intro f F
  have h0 : funcFourier F 0 = 1 / 2 := by
    have huniv :
        (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, ![1, 1], ![1, 0], ![0, 1]} := by
      decide
    rw [funcFourier, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [F, f, vecInner, signBit]
    norm_num
  have hinv : (∑ c : Fin 2 → ZMod 2, funcFourier F c * signBit (vecInner c ![1, 1])) = -1 := by
    rw [← fourier_inversion F ![1, 1]]
    simp [F, f, signBit]
  exact ⟨h0, hinv, parseval_sign_func f⟩

end CslibFrontierTests.GoldreichTalPolyFourier
