/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse

/-! # Collected results: the quasi-inverse of a matrix over a semiring -/

register_result "semiring-quasi-inverse-least-solution" where
  title := "The quasi-inverse of a matrix over a dioid gives the least solutions of \
    Y = Y A + B and Z = A Z + B"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Properties 3.4.1 and 3.4.2",
      locator := "Ch. 4, §3.4, pp. 127–128" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.mul_partialStar_isLeast,
    Cslib.Algorithms.ShortestPaths.partialStar_mul_isLeast
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul,
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul_self,
    Cslib.Algorithms.ShortestPaths.partialStar_apply_eq_sum_walksLe,
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_pow,
    Cslib.Algorithms.ShortestPaths.jacobiIter_succ_eq_of_ge
  ]
  review := .recorded
  scope := "The book's dioid is a semiring whose canonical preorder is an order; here it is a \
    Mathlib Semiring with PartialOrder and CanonicallyOrderedAdd, which forces the given order to \
    be the canonical one. Existence of A* = A^(K) = A^(K+1) = ⋯ is the hypothesis \
    partialStar A (K + 1) = partialStar A K, which implies the whole chain \
    (partialStar_eq_of_succ_eq). B may be any m × n matrix, as in the book; minimality is \
    entrywise. Mathlib's MinTropical carries the order dual to its canonical order, so these \
    minimality statements do not apply to it as instantiated."

register_result "semiring-quasi-inverse-nilpotent" where
  title := "A matrix whose entries form a p-nilpotent set has quasi-inverse A^(p)"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 3 (Minoux 1976)",
      locator := "Ch. 4, §3.3, pp. 126–127" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_of_nilpotent
  ]
  review := .recorded
  scope := "p-nilpotency of the entry set F is stated as: every list of p + 1 entries of A, with \
    repetition and in any order, has product 0. The book requires p > 0; p = 0 is allowed here. \
    The theorem gives finite stabilization A^(k) = A^(p) for k ≥ p; the equations \
    A* = I + A A* = I + A* A then follow from partialStar_eq_one_add_mul and \
    partialStar_eq_one_add_mul_self. Multiplication need not be commutative."
