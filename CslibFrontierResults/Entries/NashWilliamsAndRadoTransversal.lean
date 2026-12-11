/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal

/-!
# Frank weighted matroid intersection, Rado transversal duality, and Nash-Williams tree packing
and graph arboricity
-/

register_result "frank-weighted-matroid-intersection" where
  title := "Frank's pure-ℤ weighted two-matroid intersection weight-splitting and min–max duality"
  topic := "combinatorial optimization"
  sources := [
    { paper := Frank1981, theorem := unverified, locator := unverified },
    { paper := Edmonds1970, theorem := unverified, locator := unverified },
    { paper := Schrijver2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.frank_card_weighted_matroid_intersection,
    Cslib.Combinatorics.MatroidDuality.frank_weighted_matroid_intersection,
    Cslib.Combinatorics.MatroidDuality.frank_maxWeight_eq_min_optSum
  ]
  review := .recorded
  reviewNote := "Prior FinRankMatroid statements/definitions checked by up-srccheck-batch-b \
    against Schrijver 2017 lecture notes §10.5–10.6 (SHA-256 771d9383); migrated Matroid \
    statements have not yet undergone a delta source check; Frank1981/Edmonds1970/Schrijver2003 \
    primary PDFs paywalled/unverified; not human review."
  scope := "Mathlib matroids M₁ M₂ : Matroid E on an arbitrary type E with arbitrary ground sets \
    M₁.E, M₂.E, signed integer weights w : E → ℤ, and zero Real or LP dependencies. Under \
    (M₁.E ∩ M₂.E).Finite (allowing M₁.E and M₂.E individually to be infinite), proves \
    fixed-cardinality k weight splitting (assuming a common k-element independent set exists) and \
    unconstrained integer weight splitting w = w₁ + w₂ simultaneously certifying M₁- and \
    M₂-optimality of a common independent set I; under [M₁.Finite] [M₂.Finite], proves strong \
    integer min–max duality \
    max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂)."

register_result "rado-transversal-duality" where
  title := "Rado's matroid transversal theorem, Rado–Ore defect min–max, and weighted potential \
    duality"
  topic := "combinatorics"
  sources := [
    { paper := Rado1942, theorem := unverified, locator := unverified },
    { paper := Ore1955, theorem := unverified, locator := unverified },
    { paper := Frank1981, theorem := unverified, locator := unverified },
    { paper := Schrijver2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_minmax,
    Cslib.Combinatorics.MatroidDuality.rado_transversal_iff,
    Cslib.Combinatorics.MatroidDuality.rado_weighted_transversal_duality
  ]
  review := .recorded
  reviewNote := "Prior FinRankMatroid statements/definitions checked by up-srccheck-batch-b \
    against Schrijver 2017 lecture notes §10.5–10.6 (SHA-256 771d9383); migrated Matroid \
    statements have not yet undergone a delta source check; primary PDFs paywalled/unverified; \
    not human review."
  scope := "Mathlib matroid M : Matroid E (arbitrary type E and arbitrary ground set M.E), finite \
    index type ι ([Fintype ι] for min–max and weighted duality, [Finite ι] for Rado's iff), family \
    A : ι → Finset E, and signed integer incidence weights w : ι → E → ℤ. Proves the Rado–Ore \
    partial-transversal defect min–max identity \
    max |J| = min_{K ⊆ ι} (M.eRk (⋃ i ∈ K, A i) + (|ι| - |K|)) in ℕ∞, Rado's exact full \
    transversal iff (∀ J, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i)), and (for [M.Finite]) weak + \
    strong pure-ℤ weighted transversal potential duality against p ≥ 0 and u with \
    w i e ≤ p i + u e on e ∈ A i."

register_result "nash-williams-spanning-tree-packing" where
  title := "Nash-Williams–Tutte edge-disjoint spanning-tree packing theorem and 2k-edge-connected \
    corollary"
  topic := "combinatorics"
  sources := [
    { paper := NashWilliams1961, theorem := unverified, locator := unverified },
    { paper := Tutte1961, theorem := unverified, locator := unverified },
    { paper := Edmonds1965Lehman,
      theorem := "Theorem 2",
      locator := "J. Res. NBS 69B (1965), Section 2.2, p. 74" }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.nash_williams_spanning_tree_packing_iff,
    Cslib.Combinatorics.MatroidDuality.tutte_nash_williams_of_two_mul_edgeCut_le
  ]
  corollaries := [
    Cslib.Combinatorics.MatroidDuality.spanning_tree_packing_completeGraph_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    Edmonds1965Lehman NIST PDF (SHA-256 58a51bc6); NashWilliams1961/Tutte1961 unverified; \
    not human review."
  scope := "Finite nonempty simple graphs G : SimpleGraph V ([Fintype V] [DecidableEq V] \
    [Nonempty V] [DecidableRel G.Adj]) and k : ℕ. Characterizes k pairwise edge-disjoint spanning \
    trees of G via partitionCrossEdges G P ≥ k * (P.parts.card - 1) over all \
    P : Finpartition (Finset.univ : Finset V), deduces k edge-disjoint spanning trees when every \
    proper nonempty cut has at least 2k edges, and evaluates the exact packing threshold k ≤ n / 2 \
    for K_n (n ≥ 2). Multigraphs are not modeled (simple graphs only)."

register_result "nash-williams-arboricity" where
  title := "Nash-Williams exact graph arboricity theorem and closed forms for complete, complete \
    bipartite, and planar-density graphs"
  topic := "combinatorics"
  sources := [
    { paper := NashWilliams1964, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.nash_williams_arboricity_iff,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff
  ]
  corollaries := [
    Cslib.Combinatorics.MatroidDuality.graphArboricity_completeGraph,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_completeBipartiteGraph,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_le_three_of_planar_density
  ]
  review := .recorded
  reviewNote := "Statements/definitions checked by up-srccheck-batch-b and cross-checked against \
    Schrijver 2017 lecture notes §10.6 (SHA-256 771d9383); NashWilliams1964 primary PDF \
    paywalled/unverified; not human review."
  scope := "Finite simple graphs G : SimpleGraph V ([Fintype V] [DecidableEq V] \
    [DecidableRel G.Adj]). Characterizes edge-disjoint decomposition into k acyclic subgraphs \
    (forests) by (inducedEdgeFinset G S).card ≤ k * (S.card - 1) for every S : Finset V with \
    2 ≤ S.card, defines computable graphArboricity G as the ceiling supremum over such S, and \
    evaluates graphArboricity K_n = (n + 1) / 2 (n ≥ 2), graphArboricity K_{m,n} = \
    (m * n + m + n - 2) / (m + n - 1) (m, n ≥ 1), and graphArboricity G ≤ 3 whenever every \
    S with |S| ≥ 3 has at most 3|S| - 6 induced edges. Multigraphs are not modeled (simple graphs \
    only)."
