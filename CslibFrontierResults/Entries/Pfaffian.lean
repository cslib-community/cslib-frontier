/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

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
    Matrix.skewPerturb_pfaffian_sq,
    Matrix.skewPerturb_pfaffian_recurrence
  ]
  review := .recorded
  scope := "For every commutative ring R (including characteristic 2), every m : ℕ, and every \
    alternating matrix A : Matrix (Fin (2 * m)) (Fin (2 * m)) R satisfying Aᵀ = -A and \
    ∀ i, A i i = 0, proves A.pfaffian ^ 2 = A.det where Matrix.pfaffian is the combinatorial \
    signed sum over canonical ordered perfect matchings (Matrix.orderedMatchings m). Also proves \
    (Matrix.stdSkew m).pfaffian = 1 and the univariate square-root polynomial identity and \
    quadratic coefficient recurrence for det(stdSkew m + X • B). The 1849 Crelle journal scan \
    was not inspected locally; citation is recorded at paper level."
