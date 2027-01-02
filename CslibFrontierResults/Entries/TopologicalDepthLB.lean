/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Quantum.TopologicalDepthLB

/-!
# Collected results: correlation-decay, GHZ, and exact QECC state-preparation depth lower bounds

Splits the continuous-time BHV correlation-decay and GHZ state-preparation bounds (which cover
correlation decay and GHZ states, not general QECCs) from the exact ancilla-free Hamming-weight
`HasDistance` QECC depth bounds and the exact bipartite QECC pair-depth bound with product
ancillas.
-/

register_result "bhv-correlation-decay-and-state-prep-time" where
  title := "Bravyi-Hastings-Verstraete exponential correlation-decay and GHZ state-preparation \
    time lower bounds (time-independent local Hamiltonians, product initial states)"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Unnumbered connected-correlation decay bound following Eq. (2) and GHZ \
        state-preparation time lower bound (specialized to time-independent Hamiltonians and \
        product initial states, χ = 0)",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), pp. 2-3 \
        (unnumbered connected-correlation bound following Eq. (2) and GHZ state-preparation \
        application on p. 3)" }
  ]
  theorems := [
    Cslib.Quantum.bhv_connectedCorr_le,
    Cslib.Quantum.bhv_state_prep_time_lower_bound,
    Cslib.Quantum.bhv_state_prep_time_linear_lb,
    Cslib.Quantum.bhv_ghz_time_lower_bound
  ]
  review := .recorded
  scope := "Covers continuous-time connected-correlation decay and GHZ state preparation, not \
    general QECCs. Continuous-time evolution U(t) = e^{-i t H} (unitaryEvol) under a \
    time-independent finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits \
    over a finite simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with L2 \
    operator norm. For observables A supported on X and B supported on Y at graph distance L ≥ 1, \
    decay parameter μ ≥ 0, and arbitrary normalized product state piProdState φ, proves \
    connected-correlation decay \
    |C_{U(t)|φ⟩}(A, B)| ≤ 2 ‖A‖ ‖B‖ (|X| + |Y|) exp(r_BHV |t| - μ ⌊(L - 1) / 2⌋) with temporal \
    growth rate r_BHV = bhvRate Δ r J N_site μ (for μ > 0, v = r_BHV / μ = \
    bhvVelocity Δ r J N_site μ is the single-ball truncation velocity; because the bound uses \
    two balls of radius ⌊(L - 1) / 2⌋, the separation front advances at 2 v up to integer \
    rounding, matching BHV's L - 2 v t) (bhv_connectedCorr_le), the fidelity-tolerant \
    preparation time lower bound (bhv_state_prep_time_lower_bound), the explicit linear-in-L \
    regime (bhv_state_prep_time_linear_lb), and the 1D n-qubit GHZ instantiation \
    (bhv_ghz_time_lower_bound, with endpoint distance L = n - 1 and two balls of radius \
    ⌊(n - 2) / 2⌋, likewise advancing at separation front speed 2 v up to integer rounding). \
    Specialized to time-independent finite-range graph Hamiltonians \
    e^{-i t H} (rather than time-dependent nearest-neighbor Hamiltonians H(t)) and product \
    initial states (correlation length χ = 0, rather than finite correlation length χ > 0) \
    compared to the unnumbered connected-correlation bound on pp. 2-3 of \
    BravyiHastingsVerstraete2006 (arXiv:quant-ph/0603121v1)."

register_result "qecc-ancilla-free-hamming-distance-depth-lb" where
  title := "Exact ancilla-free Hamming-weight HasDistance QECC state-preparation depth lower bounds"
  topic := "quantum information"
  original := true
  sources := []
  theorems := [
    Cslib.Quantum.code_state_prep_exists_ball_card_ge_distance,
    Cslib.Quantum.code_state_prep_degree_depth_lb,
    Cslib.Quantum.code_state_prep_pathGraph_depth_lb
  ]
  review := .recorded
  scope := "Exact-only (zero approximation error), ancilla-free (no DistancePreservingExt) depth \
    lower bounds for layered r-local circuits preparing any code state of a qubit QECC \
    P : QuditOp n 2 satisfying Hamming-weight distance HasDistance P d (which enforces \
    2 ≤ codeDim P) from an arbitrary normalized product state piProdState φ. Proves existence of \
    a site whose (r * C.depth)-ball contains at least d vertices \
    (code_state_prep_exists_ball_card_ge_distance), the bounded-degree bound \
    d ≤ (Δ + 1)^(r * C.depth) (code_state_prep_degree_depth_lb), and the 1D pathGraph bound \
    d - 1 ≤ 2 * r * C.depth (code_state_prep_pathGraph_depth_lb). Separated from \
    code_state_bipartite_depth_lb, which allows product ancillas under a bipartite distinguishing \
    observable."

register_result "qecc-bipartite-observable-depth-lb" where
  title := "Exact bipartite-observable pair-depth lower bound for QECC states with product ancillas"
  topic := "quantum information"
  original := true
  sources := []
  theorems := [
    Cslib.Quantum.code_state_bipartite_depth_lb
  ]
  review := .recorded
  scope := "Exact-only (zero approximation error) pair-depth lower bound permitting arbitrary \
    distance-preserving product ancillas (ext : DistancePreservingExt G N). Given a qubit QECC \
    P : QuditOp n 2 satisfying HasDistance P d and two code states ψ₁, ψ₂ exactly prepared as \
    tensorExt ext ψ₁ ψ_anc₁ and tensorExt ext ψ₂ ψ_anc₂ by layered r-local circuits C₁, C₂ on \
    ext.graph from product states, if a product observable A * B supported on X, Y with \
    X.card < d, Y.card < d, and (L : ℕ∞) ≤ setEdist G X Y satisfies \
    expectVal ψ₁ (A * B) ≠ expectVal ψ₂ (A * B), then L ≤ 2 * r * max C₁.depth C₂.depth. \
    Bounds max C₁.depth C₂.depth for the pair rather than an individual code state's preparation \
    depth. On any G-local Pauli stabilizer code whose generators have graph diameter at most w, \
    any two regions X, Y with |X|, |Y| < d and setEdist G X Y > w are decoupled and have \
    correctable union by the Bravyi-Poulin-Terhal Union Lemma \
    (Cslib.Quantum.StabilizerCode.isCorrectable_union_of_decoupled), forcing identical \
    expectation values on all code states; thus the theorem is vacuous at L > w on G-local Pauli \
    stabilizer codes of generator diameter ≤ w and applies non-vacuously only at L ≤ w or to \
    non-local codes (witnessed on [[4, 2, 2]] over SimpleGraph.pathGraph 4 at L = 3)."
