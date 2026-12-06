/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase

/-! Checks for the variable-base `PolyBounded` rules: the exponent form `f n ≤ (n + 2) ^ k` of
`Cslib.PolynomiallyBounded` used by the matrix-exponent sources, and `growth_poly` rounding up to
a power of two through the `@[growth_poly]` rule `PolyBounded.two_pow_clog`. -/

namespace CslibFrontierTests.PolyBoundedVariableBase

open Turing.MultiTapeTM

/-- On `ℕ`, polynomial boundedness is a bound by a fixed power of `n + 2`. -/
example (f : ℕ → ℕ) : Cslib.PolynomiallyBounded f ↔ ∃ k, ∀ n, f n ≤ (n + 2) ^ k := by
  constructor
  · intro hf
    exact ((PolyBounded.of_polynomiallyBounded id hf).grow fun n => Nat.le_add_right n 2)
      |>.exists_le_pow fun n => Nat.le_add_left 2 n
  · rintro ⟨k, hk⟩
    exact ((PolyBounded.of_le_pow (size := (· + 2)) k hk).comp
      (PolyBounded.self.add (PolyBounded.const 2))).polynomiallyBounded

/-- `growth_poly` rounds a polynomially bounded function up to a power of two. -/
example {α : Type*} {size u : α → ℕ} (hu : PolyBounded size u) :
    PolyBounded size fun a => 2 ^ Nat.clog 2 (u a + size a) * size a := by
  growth_poly

end CslibFrontierTests.PolyBoundedVariableBase
