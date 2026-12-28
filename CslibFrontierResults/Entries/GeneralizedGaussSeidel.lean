/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.GaussSeidel

/-! # Collected results: the generalized Gauss–Seidel iteration -/

register_result "generalized-gauss-seidel-finite-convergence" where
  title := "The generalized Gauss–Seidel iteration reaches b A* no later than the Jacobi \
    iteration from zero"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 5 (i) and Algorithm 2",
      locator := "Ch. 4, §4.2, pp. 130–132" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.gaussSeidelIter_eq_of_ge
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.jacobiFromZero_le_gaussSeidelIter,
    Cslib.Algorithms.ShortestPaths.gaussSeidelIter_le,
    Cslib.Algorithms.ShortestPaths.jacobiFromZero_succ
  ]
  review := .recorded
  scope := "The dioid is a Mathlib Semiring with PartialOrder and CanonicallyOrderedAdd. The \
    book splits A = L ⊕ U with zero diagonal and updates in index order; here each update \
    z_j ↦ b_j ⊕ (z A)_j uses the current value of every component including z_j, so no diagonal \
    hypothesis is needed, and the sweep order is any list visiting every index. The book's \
    variant with quasi-invertible diagonal and Theorem 5 (ii) (topological dioids) are not \
    covered. Existence of A* = A^(K) = A^(K+1) = ⋯ is the hypothesis \
    partialStar A (K + 1) = partialStar A K; the conclusion is that every sweep from K + 1 on \
    equals b A^(K), the step at which the Jacobi iterates from 0 reach it."
