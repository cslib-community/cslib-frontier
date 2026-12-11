/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian

/-! # Collected results: Pfaffian of an alternating matrix and Cayley's identity -/

register_result "cayley-pfaffian-sq" where
  title := "Cayley: the square of the Pfaffian of an alternating matrix equals its determinant"
  topic := "matrix analysis"
  sources := [
    { paper := Cayley1849, theorem := unverified, locator := unverified }
  ]
  theorems := [Matrix.pfaffian_sq]
  corollaries := [
    Matrix.pfaffian_stdSkew,
    Matrix.pfaffian_submatrix_perm
  ]
  review := .recorded
  scope := "For every commutative ring R (including characteristic 2), every m : ℕ, and every \
    alternating matrix A : Matrix (Fin (2 * m)) (Fin (2 * m)) R satisfying Aᵀ = -A and \
    ∀ i, A i i = 0, proves A.pfaffian ^ 2 = A.det where Matrix.pfaffian is defined directly on \
    the Wick expansion Cslib.Pfaffian.wick along List.finRange (2 * m). Also proves \
    (Matrix.stdSkew m).pfaffian = 1 and congruent permutation scaling \
    Matrix.pfaffian_submatrix_perm. The 1849 Crelle journal scan was not inspected locally; \
    citation is recorded at paper level."
