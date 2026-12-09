/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.BooleanCubePolarization
import Mathlib.Tactic.NormNum

namespace Cslib.Algebra.Tests

open Cslib.Algebra

example : (∑ T ∈ (∅ : Finset ℕ).powerset, (-1 : ℤ) ^ ((∅ : Finset ℕ).card - T.card)) = 1 := by
  rw [sum_powerset_neg_one_pow (R := ℤ) (∅ : Finset ℕ)]
  norm_num

example : (∑ T ∈ ({1} : Finset ℕ).powerset, (-1 : ℤ) ^ (({1} : Finset ℕ).card - T.card)) = 0 := by
  rw [sum_powerset_neg_one_pow (R := ℤ) ({1} : Finset ℕ)]
  norm_num

example (x : Fin 2 → ℤ) :
    (∑ S : Finset (Fin 2), (-1 : ℤ) ^ (2 - S.card) * (∑ i ∈ S, x i) ^ 2) =
    ((Nat.factorial 2 : ℕ) : ℤ) * ∏ i : Fin 2, x i :=
  boolean_cube_polarization 2 x

end Cslib.Algebra.Tests
