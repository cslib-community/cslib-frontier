/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.Flatness

/-!
# Collected results: Khinchin's flatness theorem
-/

register_result "khinchin-flatness-theorem" where
  title := "Khinchin's flatness theorem: dimension-only lattice width bound for lattice-free \
    compact convex sets"
  topic := "combinatorial optimization"
  sources := [
    { paper := Khinchin1948,
      theorem := unverified,
      locator := unverified },
    { paper := ReisRothvoss2023,
      theorem := "Corollary 9 (lattice-free convex-body flatness formulation)",
      locator := "arXiv:2303.14605v5 (2026-03-27), Section 1.1 and Section 7" }
  ]
  theorems := [Cslib.Geometry.khinchin_flatness]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-neon-6a8b-pr9389 checked khinchin_flatness, \
    intLattice, and flatnessConst at 60f4dadbf6e7b172b169c03c66dd2e2047a41fa2 on \
    https://github.com/cslib-community/cslib-frontier/pull/9389 (2026-12-01) against \
    ReisRothvoss2023 Corollary 9 (arXiv:2303.14605v5); Khinchin1948 Russian full text not \
    inspected firsthand (consistent with manual/sources.md)."
  scope := "For every dimension n ≥ 1 and every compact convex set K ⊆ ℝⁿ (IsCompact K, \
    Convex ℝ K) disjoint from the standard integer lattice Cslib.Geometry.intLattice n = ℤⁿ, \
    produces a nonzero integer vector w : Fin n → ℤ such that \
    (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ flatnessConst n for all x, y ∈ K, \
    where flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)! (flatnessConst 1 = 4). \
    Establishes Khinchin's dimension-only flatness theorem (Khinchin1948) for all compact convex \
    lattice-free sets in ℝⁿ (including empty and lower-dimensional sets, not only convex bodies \
    with nonempty interior). Unlike ReisRothvoss2023 Corollary 9 (arXiv:2303.14605v5, Section 1.1 \
    and Section 7), which bounds the number of intersecting integer hyperplanes ⟨c, x⟩ = δ \
    (at most lattice width + 1) by O(n log² (2n)) for convex bodies, this elementary proof \
    yields a factorial dimension-only constant via unimodular completion, Minkowski's first \
    theorem in the supremum norm, inductive primal–dual transference, and a maximum-volume \
    simplex sandwich. Classical existence proof (standard Lean axioms only); no algorithmic or \
    running-time claim is made. The 1948 Russian text of Khinchin1948 was not inspected locally \
    (recorded as unverified, matching manual/sources.md)."
