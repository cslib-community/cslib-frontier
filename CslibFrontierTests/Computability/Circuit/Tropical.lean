/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Circuit.Tropical

/-!
# Ordinary-Import Tests for Tropical Polynomials and Circuits

Exercises `(max, +)` and `(min, +)` evaluation of `TropPoly` on concrete inputs, witnessing
strict separation between `eval` (`max`) and `evalMin` (`min`).
-/

open Cslib.Circuits.Tropical

namespace CslibFrontierTests.Computability.Circuit.Tropical

/-- On `v = (1, 3)`, `x₀ ⊕ x₁` evaluates to `max 1 3 = 3` in `(max, +)` and `min 1 3 = 1` in
`(min, +)`, while `x₀ ⊗ x₁` evaluates to `1 + 3 = 4` in both. -/
example :
    let p : TropPoly (Fin 2) := .add (.var 0) (.var 1)
    let q : TropPoly (Fin 2) := .mul (.var 0) (.var 1)
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    p.eval v = 3 ∧ p.evalMin v = 1 ∧ q.eval v = 4 ∧ q.evalMin v = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [TropPoly.eval, TropPoly.evalMin] <;> norm_num

end CslibFrontierTests.Computability.Circuit.Tropical
