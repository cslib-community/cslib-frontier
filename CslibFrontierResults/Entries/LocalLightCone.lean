/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Quantum.LocalLightCone

/-!
# Collected results: local quantum circuits and exact causal light cones
-/

register_result "layered-local-circuit-light-cone" where
  title := "Exact causal light cones, zero commutators, and correlator factorization for \
    layered local quantum circuits"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Discrete-time local-circuit light-cone and correlation-factorization analogue \
        of the effective light-cone correlation bound",
      locator := "arXiv:quant-ph/0603121v1 (SHA-256 06a2512c), p. 1 and pp. 2–3 (effective \
        light cone, connected correlation bound, and circuit-depth application)" }
  ]
  theorems := [
    Cslib.Quantum.layeredLocalCircuit_heisenberg_supportedOn,
    Cslib.Quantum.layeredLocalCircuit_forward_supportedOn,
    Cslib.Quantum.layeredLocalCircuit_comm_of_edist_gt,
    Cslib.Quantum.layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt,
    Cslib.Quantum.layeredLocalCircuit_run_correlator_factorizes,
    Cslib.Quantum.localAncillaExt_edist_eq,
    Cslib.Quantum.layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt
  ]
  review := .recorded
  reviewNote := "Primary-source locator verified by authoring pass against \
    BravyiHastingsVerstraete2006 arXiv:quant-ph/0603121v1 (SHA-256 06a2512c, pp. 1–3); PRL 97(5) \
    and historical continuous-time origin LiebRobinson1972 (CMP 28(3):251–257) were not \
    inspected locally. Independent non-author 6-point statement-and-definition check by agent \
    up-rev-12180-r3 (not human review; primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locator."
  scope := "Discrete-time LayeredLocalCircuit G r of depth d = C.depth on n qubits over an \
    arbitrary finite simple graph G : SimpleGraph (Fin n), where each layer consists of \
    pairwise-disjoint PlacedGates whose wire sets lie in radius-r graphBalls of G. Proves exact \
    r · d ball support growth under backward and forward Heisenberg evolution \
    (layeredLocalCircuit_heisenberg_supportedOn, layeredLocalCircuit_forward_supportedOn), \
    exact zero commutator outside separation r · d (layeredLocalCircuit_comm_of_edist_gt), \
    disjoint Heisenberg light cones and exact two-point correlator factorization on any \
    computational-basis input C.toCircuit.run x outside separation 2 · r · d \
    (layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt, \
    layeredLocalCircuit_run_correlator_factorizes), and exact metric isometry and light-cone \
    separation under local ancilla attachments (localAncillaExt_edist_eq, \
    layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt). Formalizes the exact \
    discrete-time circuit light cone rather than the continuous-time Hamiltonian exponential \
    tail of BravyiHastingsVerstraete2006 (formalized separately in LiebRobinson.lean)."
