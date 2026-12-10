/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Lupanov.FormulaSynthesis

/-! # Concrete sphere and neighbor-selector checks for Lupanov's formula synthesis -/

set_option linter.privateModule false

namespace CslibFrontierTests.LupanovFormula

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LupanovFormula

private def center : BitString 4 := fun _ => false

example : (Formula.openSphere center).eval interpretation center = false := by
  rw [Formula.eval_openSphere]; decide

example : (Formula.openSphere center).eval interpretation
    (BitString.flipOn {0, 1} center) = false := by
  rw [Formula.eval_openSphere]; decide

example : (Formula.openSphere center).eval interpretation
    (BitString.flipOn {3} center) = true := by
  simp only [Formula.eval_openSphere, decide_eq_true_eq]
  exact ⟨3, rfl⟩

example : (Formula.neighborSelector center {0, 2}).leafSize = 2 := by simp

example : (Formula.neighborSelector center {0, 2}).eval interpretation
    (BitString.flipOn {0} center) = true := by simp [Formula.eval_neighborSelector_flip]

example : (Formula.neighborSelector center {0, 2}).eval interpretation
    (BitString.flipOn {1} center) = false := by simp [Formula.eval_neighborSelector_flip]

example : ¬ (Formula.const true : Formula signature 0).IsConstantFree := by
  simp [Formula.IsConstantFree, Formula.const]

end CslibFrontierTests.LupanovFormula
