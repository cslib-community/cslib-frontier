/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for full-rank-difference (FRD) tag encoding

Exercises `frdMatrix_zero`, `frdMatrix_sub_isUnit`, and `frdMatrix_isUnit` for the irreducible
quadratic `f = X ^ 2 + X + 1` over `ZMod 2` at width `w = 10`, and checks the degenerate
`w = 0` (`ZMod 1`) case.
-/

set_option linter.privateModule false

open Cslib.Crypto.LWE.Trapdoor Polynomial

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- For `n = 2` and `f = X ^ 2 + X + 1`: at `w = 10`, distinct tags have invertible FRD
difference, nonzero tags are invertible, and `frdMatrix 10 f 0 = 0`; at `w = 0`, distinct tags
still have invertible difference (`ZMod 1` is subsingleton). -/
example :
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u - frdMatrix 10 (X ^ 2 + X + 1) v)) ∧
    (∀ u : Fin 2 → ZMod 2, u ≠ 0 → IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u)) ∧
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 0 (X ^ 2 + X + 1) u - frdMatrix 0 (X ^ 2 + X + 1) v)) ∧
    frdMatrix 10 (X ^ 2 + X + 1) (0 : Fin 2 → ZMod 2) = 0 :=
  ⟨fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   fun _ hu => frdMatrix_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one hu,
   fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   frdMatrix_zero⟩
