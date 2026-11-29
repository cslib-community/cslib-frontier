/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
public import CslibFrontier.Computability.Circuit.Boolean.CycleMinorQuasipolynomial
public import Mathlib.Algebra.Field.ZMod

/-! Concrete `module` clients for homogenization and the quasi-polynomial lower bound for the
cycle-and-minor function. -/

public section

namespace CslibFrontierTests.CycleMinorQuasipolynomial

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.BranchingPrograms MvPolynomial

/-- The component of degree one of `x₀ x₁ + x₀` is `x₀`. -/
theorem homogeneousComponent_one_example :
    homogeneousComponent 1 (X 0 * X 1 + X 0 : MvPolynomial (Fin 2) ℚ) = X 0 := by
  rw [map_add, homogeneousComponent_of_mem ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)),
    homogeneousComponent_of_mem (isHomogeneous_X ℚ 0)]
  simp

/-- `x₀ x₁ + x₀` is computed within `5` nodes, so homogenization computes its component of degree
one, `x₀`, within `1 + 3 · 2² · 5 = 61` nodes. -/
example : ComputedWithin (X 0 : MvPolynomial (Fin 2) ℚ) 61 := by
  have h := (((computedWithin_X (K := ℚ) (0 : Fin 2)).mul (computedWithin_X 1)).add
    (computedWithin_X 0)).homogeneousComponent 1
  rwa [homogeneousComponent_one_example] at h

/-- Homogenization of a circuit keeps the number of outputs and bounds the size. -/
example {n m : ℕ} (c : Circuit (arithSignature ℚ) n m) (d : ℕ) :
    ∃ c' : Circuit (arithSignature ℚ) n m, c'.size ≤ 1 + 3 * (d + 1) ^ 2 * c.size ∧
      ∀ j, c'.eval (arithInterpretationWith ℚ C) X j =
        homogeneousComponent d (c.eval (arithInterpretationWith ℚ C) X j) :=
  c.exists_homogeneousComponent d

/-- The quasi-polynomial bound for syntactically multilinear circuits, in characteristic zero. -/
example : ∃ d₀ : ℕ, ∀ (F : Type) [Field F] [CharP F 0], ∀ d ≥ d₀,
    ∀ A : Circuit (arithSignature F) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
      A.ComputesMultilinear (cycleMinorFn d) →
        (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          ((1 + 3 * (d + 1) ^ 2 * (d * d + (A.size + 1)) : ℕ) : ℝ) :=
  rpow_logb_lt_size_of_syntacticallyMultilinear 0 (Or.inl rfl)

/-- The same in characteristic two, over `ZMod 2`. -/
example : ∃ d₀ : ℕ, ∀ (F : Type) [Field F] [CharP F 2], ∀ d ≥ d₀,
    ∀ A : Circuit (arithSignature F) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
      A.ComputesMultilinear (cycleMinorFn d) →
        (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          ((1 + 3 * (d + 1) ^ 2 * (d * d + (A.size + 1)) : ℕ) : ℝ) :=
  rpow_logb_lt_size_of_syntacticallyMultilinear 2 (Or.inr Nat.prime_two)

/-- The d-D and read-once parity corollaries. -/
example : (∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ c : Circuit Boolean.signature (CycleMinor.inputs d) 1,
      c.IsDeterministicDecomposable →
        c.Computes Boolean.interpretation (single (cycleMinorFn d)) →
          (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
            ((1 + 3 * (d + 1) ^ 2 * (d * d + (4 * c.size + 1)) : ℕ) : ℝ)) ∧
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {n : ℕ} (P : NBP (Fin (CycleMinor.inputs d)) Bool n), P.IsReadOnce →
      (∀ z, P.AcceptsParity z ↔ cycleMinorFn d z = true) →
        (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          ((1 + 3 * (d + 1) ^ 2 * (d * d + (2 + 5 * P.wireCount + 1)) : ℕ) : ℝ) :=
  ⟨Circuit.IsDeterministicDecomposable.rpow_logb_lt_size, NBP.rpow_logb_lt_wireCount⟩

end CslibFrontierTests.CycleMinorQuasipolynomial
