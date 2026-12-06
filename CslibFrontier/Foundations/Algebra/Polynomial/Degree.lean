/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, polynomial degree bounds)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Polynomial degree bounds

A strict degree cutoff for one factor and a weak cutoff for the other give a
strict cutoff for the product (`Polynomial.degree_mul_lt_add_of_lt_of_le`).
-/

public section

namespace Polynomial

/-- If the first factor has degree below `a` and the second has degree at most `b`,
their product has degree below `a + b`. -/
theorem degree_mul_lt_add_of_lt_of_le {R : Type*} [Semiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree < a) (hq : q.degree ≤ b) : (p * q).degree < ↑(a + b) := by
  rw [Nat.cast_add]
  exact (degree_mul_le_of_le le_rfl hq).trans_lt
    (WithBot.add_lt_add_right WithBot.coe_ne_bot hp)

end Polynomial
