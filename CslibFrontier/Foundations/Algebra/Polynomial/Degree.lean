/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, polynomial degree bounds)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial degree bounds

A strict degree cutoff for one factor and a weak cutoff for the other give a
strict cutoff for the product (`Polynomial.degree_mul_lt_add_of_lt_of_le`).
A strict cutoff on `degree` also bounds `natDegree` by its predecessor, including
for the zero polynomial (`Polynomial.natDegree_le_pred_of_degree_lt`).
-/

public section

namespace Polynomial

/-- A polynomial below the strict cutoff `d` has natural degree at most `d - 1`,
including when the polynomial is zero and `d = 0`. -/
theorem natDegree_le_pred_of_degree_lt {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (h : p.degree < d) : p.natDegree ≤ d - 1 :=
  natDegree_le_pred (natDegree_le_of_degree_le h.le) (coeff_eq_zero_of_degree_lt h)

/-- If the first factor has degree below `a` and the second has degree at most `b`,
their product has degree below `a + b`. -/
theorem degree_mul_lt_add_of_lt_of_le {R : Type*} [Semiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree < a) (hq : q.degree ≤ b) : (p * q).degree < ↑(a + b) := by
  rw [Nat.cast_add]
  exact (degree_mul_le_of_le le_rfl hq).trans_lt
    (WithBot.add_lt_add_right WithBot.coe_ne_bot hp)

end Polynomial
