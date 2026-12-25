/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QIP.IP
import CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE

/-! # Quantum interactive proofs equal polynomial space (Jain–Ji–Upadhyay–Watrous) -/

register_result "qip-eq-pspace" where
  title := "Jain–Ji–Upadhyay–Watrous: QIP equals PSPACE"
  topic := "quantum complexity"
  sources := [
    { paper := JainJiUpadhyayWatrous2011, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.QIP_eq_PSPACE,
    Cslib.Complexity.QIP_subset_PSPACE,
    Cslib.Complexity.PromiseQIP_eq_promiseClass_PSPACE,
    Cslib.Complexity.PromiseQIP_subset_promiseClass_PSPACE,
    Cslib.Complexity.promiseClass_PSPACE_subset_PromiseQIP
  ]
  corollaries := [
    Cslib.Complexity.PSPACE_subset_QIP
  ]
  review := .recorded
  scope := "Proves QIP enc = PSPACE enc, QIP enc ⊆ PSPACE enc, and the promise-problem \
    counterparts PromiseQIP enc = promiseClass (PSPACE enc), \
    PromiseQIP enc ⊆ promiseClass (PSPACE enc), and promiseClass (PSPACE enc) ⊆ PromiseQIP enc \
    for every α : Type (universe 0) and every injective binary encoding enc : α ↪ List Bool, \
    accompanied by PSPACE_subset_QIP from QIP.IP. PromiseQIP and QIP use polynomial-time uniform \
    verifiers (UniformInteractiveVerifier) generated from the unary input length over the fixed \
    gate set PhaseGateCode (Hadamard, NOT, CNOT, Toffoli, S = diag(1, i), controlled-S, and their \
    inverses), exchanging polynomially many messages with completeness 2/3 and soundness 1/3 \
    against unrestricted finite-dimensional unitary prover strategies (equivalently general \
    finite-dimensional CPTP-channel provers via mem_PromiseQIP_iff_qipChannelValue in \
    QIP.UniformBridge). PSPACE is total deterministic decision by one native multi-tape Turing \
    machine in polynomial space (ComputableInPolySpace), and promiseClass (PSPACE enc) comprises \
    promise problems separated by a PSPACE enc language. The upper bound pads 0-message verifiers \
    to 2 messages, reduces to perfect completeness at threshold 1/2 (soundness at most 35/36), \
    computes exact GaussianInt / (√2)^h entries in polynomial space (Aharonov2003, \
    FortnowRogers1999), lifts through Kitaev–Watrous round compression (KitaevWatrous2000, \
    Watrous2008) without compiling back to a gate set, and invokes the fixed-point matrix \
    multiplicative-weights SDP solver (AroraHazanKale2012, JainJiUpadhyayWatrous2011); the lower \
    bound uses PSPACE ⊆ IP (Shamir1992) and IP ⊆ AM[poly] (GoldwasserSipser1986). Equivalence to \
    arbitrary elementary universal gate sets (Solovay–Kitaev), uniform QIP(m) = QIP(3) gate \
    compilation, and general inverse-polynomial-gap multi-round thresholds are not proved. \
    The primary-source J. ACM 58(6) PDF was not inspected locally, so theorem and locator remain \
    unverified pending an independent primary-source check."
