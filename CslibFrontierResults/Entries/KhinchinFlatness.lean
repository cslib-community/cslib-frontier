/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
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
    { paper := CodenottiHallHofscheier2021,
      theorem := "Khinchin's flatness theorem (unnumbered, Section 1)",
      locator := "arXiv:2110.02770v1 (2021-09-21), Section 1, p. 1" }
  ]
  theorems := [Cslib.Geometry.khinchin_flatness]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (intLattice, flatnessConst) and Cslib.Geometry.khinchin_flatness in \
    Flatness.lean against open-access CodenottiHallHofscheier2021 arXiv:2110.02770v1 \
    (https://arxiv.org/pdf/2110.02770v1.pdf, 2021-09-21, SHA-256 9739b24f2a7d2450, §1 p. 1). \
    Uninspected 1948 Russian original Khinchin1948 is omitted from sources and credited in scope; \
    agent review is not human review."
  scope := "For every dimension n ≥ 1 and every compact convex set K ⊆ ℝⁿ (IsCompact K, \
    Convex ℝ K) disjoint from the standard integer lattice Cslib.Geometry.intLattice n = ℤⁿ, \
    produces a nonzero integer vector w : Fin n → ℤ such that \
    (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ flatnessConst n for all x, y ∈ K, \
    where flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)! (flatnessConst 1 = 4). \
    Matches the unnumbered statement of Khinchin's flatness theorem in \
    CodenottiHallHofscheier2021 (arXiv:2110.02770v1, Section 1, p. 1), which defines convex \
    bodies K^d as nonempty compact convex sets in ℝ^d, lattice width \
    width_u(K) = sup_{x, y ∈ K} |u(x) - u(y)| for u ∈ (ℤ^d)* \\ {0}, and \
    Flt_d = sup { width(K) : K ∈ K^d, K ∩ ℤ^d = ∅ } < ∞; by symmetry of (x, y), the Lean \
    inequality is equivalent to width_w(K) ≤ flatnessConst n, and the Lean statement also handles \
    empty K and witnesses finiteness with the explicit elementary bound flatnessConst n. For \
    asymptotic comparison (not a source of this theorem), ReisRothvoss2023 Corollary 9 \
    (arXiv:2303.14605v5, Section 1.1 and Section 7) bounds the number of intersecting integer \
    hyperplanes ⟨c, x⟩ = δ by O(n log² (2n)) for convex bodies, whereas this elementary proof \
    yields a factorial dimension-only constant via unimodular completion, Minkowski's first \
    theorem in the supremum norm, inductive primal–dual transference, and a maximum-volume \
    simplex sandwich. Classical existence proof (standard Lean axioms only); no algorithmic or \
    running-time claim is made. The 1948 Russian text of Khinchin1948 was not inspected locally \
    and is credited here as historical origin rather than listed in sources."
