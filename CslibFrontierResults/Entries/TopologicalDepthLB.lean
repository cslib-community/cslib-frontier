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
# Collected results: topological and correlation-based quantum state-preparation lower bounds
-/

register_result "bhv-correlation-decay-and-state-prep-time" where
  title := "Bravyi–Hastings–Verstraete exponential correlation-decay and state-preparation time \
    lower bounds (time-independent local Hamiltonians)"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Theorem 1 (exponential decay of connected correlations and linear \
        state-preparation time lower bound from product states)",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), pp. 2–3, Theorem 1" }
  ]
  theorems := [
    Cslib.Quantum.bhv_connectedCorr_le,
    Cslib.Quantum.bhv_state_prep_time_lower_bound,
    Cslib.Quantum.bhv_state_prep_time_linear_lb,
    Cslib.Quantum.bhv_ghz_time_lower_bound
  ]
  review := .recorded
  scope := "Continuous-time evolution U(t) = e^{-i t H} (unitaryEvol) under a time-independent \
    finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits over a finite \
    simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with L2 operator norm. \
    For observables A supported on X and B supported on Y at graph distance L ≥ 1, decay rate \
    μ ≥ 0, and arbitrary normalized product state quditProdState φ, proves connected-correlation \
    decay |C_{U(t)|φ⟩}(A, B)| ≤ 2 ‖A‖ ‖B‖ (|X| + |Y|) exp(v_BHV |t| - μ ⌊(L - 1) / 2⌋) \
    (bhv_connectedCorr_le), the fidelity-tolerant preparation time lower bound \
    (bhv_state_prep_time_lower_bound), the explicit linear-in-L regime \
    (bhv_state_prep_time_linear_lb), and the 1D n-qubit GHZ instantiation \
    (bhv_ghz_time_lower_bound). Specialized to time-independent finite-range graph Hamiltonians \
    e^{-i t H} rather than time-dependent local Hamiltonians H(t) as in \
    BravyiHastingsVerstraete2006 Theorem 1."
