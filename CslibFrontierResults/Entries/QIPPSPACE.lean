/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QIP.IP
import CslibFrontier.Computability.Complexity.Classes.QIP.InputUniform
import CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE

/-! # Quantum interactive proofs equal polynomial space (Jain–Ji–Upadhyay–Watrous) -/

register_result "qip-eq-pspace" where
  title := "Jain–Ji–Upadhyay–Watrous: QIP equals PSPACE"
  topic := "quantum complexity"
  sources := [
    { paper := JainJiUpadhyayWatrous2011,
      theorem := "QIP = PSPACE (unnumbered)",
      locator := "§1.2, p. 4 and §§3–4, pp. 13–23 (author's Nov. 29, 2011 manuscript; \
        journal pagination unchecked)" }
  ]
  theorems := [
    Cslib.Complexity.QIPInput_eq_PSPACE,
    Cslib.Complexity.PromiseQIPInput_eq_promiseClass_PSPACE,
    Cslib.Complexity.QIP_eq_PSPACE,
    Cslib.Complexity.PromiseQIP_eq_promiseClass_PSPACE
  ]
  corollaries := [
    Cslib.Complexity.QIPInput_eq_QIP,
    Cslib.Complexity.PromiseQIPInput_eq_PromiseQIP,
    Cslib.Complexity.QIPInput_subset_PSPACE,
    Cslib.Complexity.PromiseQIPInput_subset_promiseClass_PSPACE,
    Cslib.Complexity.QIP_subset_QIPInput,
    Cslib.Complexity.PromiseQIP_subset_PromiseQIPInput,
    Cslib.Complexity.QIP_subset_PSPACE,
    Cslib.Complexity.PromiseQIP_subset_promiseClass_PSPACE,
    Cslib.Complexity.promiseClass_PSPACE_subset_PromiseQIP,
    Cslib.Complexity.PSPACE_subset_QIP
  ]
  review := .recorded
  reviewNote := "Initial outside-authoring-fleet primary-source check at 7d764a4a4ba0 \
    (https://github.com/cslib-community/cslib-frontier/pull/22212, 2026-12-25, against the \
    Nov. 29, 2011 author manuscript https://cs.uwaterloo.ca/~watrous/Papers/QIPequalsPSPACE.pdf) \
    recorded the manuscript locator and requested a bridge or direct upper bound for \
    full-input-generated verifiers. InputUniformInteractiveVerifier, QIPInput, PromiseQIPInput, \
    the direct upper bound, and the equivalence QIPInput = QIP = PSPACE (and promise counterpart) \
    were added after 7d764a4a4ba0; kept at .recorded awaiting outside-authoring-fleet recheck \
    before promoting to .externalAgentReviewed."
  scope := "Proves QIPInput enc = PSPACE enc, PromiseQIPInput enc = promiseClass (PSPACE enc), \
    QIP enc = PSPACE enc, and PromiseQIP enc = promiseClass (PSPACE enc), together with the exact \
    equivalences QIPInput enc = QIP enc and PromiseQIPInput enc = PromiseQIP enc and the \
    constituent inclusions (including PSPACE_subset_QIP from QIP.IP), for every α : Type \
    (universe 0) and every injective binary encoding enc : α ↪ List Bool. PromiseQIPInput and \
    QIPInput use full-input-generated polynomial-time verifiers (InputUniformInteractiveVerifier \
    in QIP.InputUniform) whose unary register widths and circuit turns are computed in polynomial \
    time from the full binary input x : List Bool, starting in the all-zero basis state with no \
    x.length ≤ privateWidth x bound (matching §2.4, p. 10 of the Nov. 29, 2011 author manuscript). \
    PromiseQIP and QIP use length-uniform verifiers (UniformInteractiveVerifier) generated from \
    unary x.length with x placed in inputState, embedded with exact acceptance-probability \
    preservation via UniformInteractiveVerifier.toInputUniform (prepending NOT gates on the 1-bits \
    of x). Both models use the PhaseGateCode gate set (Hadamard, NOT, CNOT, Toffoli, \
    S = diag(1, i), controlled-S, and their inverses, containing the manuscript's Toffoli, \
    Hadamard, and S gates), polynomially many messages (empty initial turn for prover-first \
    protocols), completeness 2/3, and soundness 1/3 against unrestricted finite-dimensional \
    unitary prover strategies (equivalently general finite-dimensional CPTP-channel provers via \
    mem_PromiseQIPInput_iff_qipChannelValue and mem_PromiseQIP_iff_qipChannelValue). PSPACE is \
    total deterministic decision by one native multi-tape Turing machine in polynomial space \
    (ComputableInPolySpace), and promiseClass (PSPACE enc) comprises promise problems separated by \
    a PSPACE enc language. The upper bound is proved directly for PromiseQIPInput by padding \
    0-message verifiers to 2 messages, reducing to perfect completeness at threshold 1/2 \
    (soundness at most 35/36), computing exact GaussianInt / (√2)^h entries in polynomial space \
    (Aharonov2003, FortnowRogers1999), lifting through Kitaev–Watrous round compression \
    (KitaevWatrous2000, Watrous2008) without compiling back to a gate set, and invoking the \
    fixed-point matrix multiplicative-weights SDP solver (AroraHazanKale2012, \
    JainJiUpadhyayWatrous2011); the lower bound uses PSPACE ⊆ IP (Shamir1992) and IP ⊆ AM[poly] \
    (GoldwasserSipser1986). Equivalence to arbitrary elementary universal gate sets \
    (Solovay–Kitaev), uniform QIP(m) = QIP(3) gate compilation, and general \
    inverse-polynomial-gap multi-round thresholds are not proved. The locator cites the Nov. 29, \
    2011 author manuscript; published J. ACM 58(6) pagination is unchecked."
