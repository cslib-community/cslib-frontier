/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.GeneralizedDijkstra

/-! # Collected results: the generalized Dijkstra algorithm in selective dioids -/

register_result "generalized-dijkstra-selective-dioid" where
  title := "The generalized Dijkstra algorithm computes the least solution b A* in selective \
    dioids whose multiplicative unit is the largest element"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 6 (Gondran 1975) and Algorithm 3",
      locator := "Ch. 4, §4.3, pp. 133–136" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.generalizedDijkstra_eq,
    Cslib.Algorithms.ShortestPaths.generalizedDijkstra_isLeast
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_eq_of_le,
    Cslib.Algorithms.ShortestPaths.vecMul_partialStar_dijkstraRelax,
    Cslib.Algorithms.ShortestPaths.partialStar_succ_card_sub_one
  ]
  review := .recorded
  scope := "The selective dioid with e largest is a Mathlib Semiring with PartialOrder and \
    CanonicallyOrderedAdd (so the order is the canonical one), the hypothesis ∀ a, a ≤ 1, and \
    selectivity ∀ a b, a + b = a ∨ a + b = b; idempotence of addition follows from a ≤ 1. \
    Theorem 6 needs only the partial order and a ≤ 1, and is stated in the form the algorithm \
    uses: for the system with settled set T (rows and columns of T masked to 0), an unsettled u \
    with b i ≤ b u for every unsettled i is final, and settling it with the relaxation \
    b_j ↦ b_j ⊕ b_u ⊗ a_uj leaves b A* unchanged. The proof uses least pre-fixed points rather \
    than the source's reduced system on n − 1 indices. b A* is b A^(n−1), which is stable here by \
    Theorem 1. The algorithm is a noncomputable functional specification; no running-time bound \
    (Proposition 4.3.1) is claimed. Mathlib's MinTropical carries the order dual to its canonical \
    order and is not an instance; the ideals of ℚ give an in-file witness."
