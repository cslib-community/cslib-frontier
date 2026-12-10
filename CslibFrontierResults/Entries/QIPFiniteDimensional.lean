/-
Copyright (c) 2026 Karn Seth, Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QIP.Purification
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization
import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification

/-!
# Collected results: finite-dimensional Kitaev–Watrous QIP theory
-/

register_result "kitaev-watrous-qip-purification" where
  title := "Kitaev–Watrous: CPTP prover purification and bounded-workspace compression for \
    finite-dimensional QIP verifiers"
  topic := "quantum complexity"
  sources := [
    { paper := KitaevWatrous2000,
      theorem := "Sections 2.2–2.3 (purification of quantum interactive proofs)",
      locator := "STOC 2000 author PDF, pp. 3–5" },
    { paper := Watrous2008,
      theorem := "Section VI.1",
      locator := "arXiv:0804.3401v1, pp. 25–26" }
  ]
  theorems := [
    Cslib.Quantum.qipValue_channel_eq_unitary,
    Cslib.Quantum.qipValue_channel_eq_unitary_bounded
  ]
  corollaries := [
    Cslib.Quantum.stinespring_dilation,
    Cslib.Quantum.exists_unitaryProver_of_channelProver,
    Cslib.Quantum.exists_bounded_unitaryProver
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against KitaevWatrous2000 STOC 2000 author PDF (SHA-256 c07fb0109b0d9873; ACM proceedings \
    pagination not checked) and Watrous2008 arXiv:0804.3401v1 PDF (SHA-256 a60cd89068df12aa), \
    extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Single-instance finite-dimensional verifier-value (MAP) formalization over arbitrary \
    finite register types VReg, MReg ([Fintype] [DecidableEq]): proves Stinespring dilation for \
    bundled Kraus CPTPChannel, exact equality between optimal CPTP channel-prover value \
    (qipChannelValue), unrestricted unitary-prover value (qipUnitaryValue), and bounded-workspace \
    unitary-prover value (qipUnitaryValueBounded at boundedProverDim). Does not formalize uniform \
    polynomial-time quantum circuit families (UniformInteractiveVerifier / Cslib.Complexity.QIP)."

register_result "kitaev-watrous-qip-parallelization" where
  title := "Kitaev–Watrous: m-to-3 message parallelization for finite-dimensional QIP verifiers"
  topic := "quantum complexity"
  sources := [
    { paper := KitaevWatrous2000,
      theorem := "Theorem 4 and Lemma 5 (single-instance finite-dimensional MAP core)",
      locator := "STOC 2000 author PDF, §4 pp. 6–7" },
    { paper := Watrous2008,
      theorem := "Theorem 12 (parallelization component, finite-dimensional MAP core)",
      locator := "arXiv:0804.3401v1, §VI.2 pp. 26–27" }
  ]
  theorems := [
    Cslib.Quantum.kitaevWatrous_m_to_three
  ]
  corollaries := [
    Cslib.Quantum.halveVerifier_completeness,
    Cslib.Quantum.halveVerifier_soundness
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against KitaevWatrous2000 STOC 2000 author PDF (SHA-256 c07fb0109b0d9873; ACM proceedings \
    pagination not checked) and Watrous2008 arXiv:0804.3401v1 PDF (SHA-256 a60cd89068df12aa), \
    extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Single-instance finite-dimensional verifier-value (MAP) core of Kitaev–Watrous \
    m-to-3 parallelization, framed as a finite-dimensional step toward uniform complexity-class \
    QIP(3) = QIP (which remains open over UniformInteractiveVerifier / Cslib.Complexity.QIP). For \
    every m ≥ 1 verifier V with perfect completeness 1 and soundness ≤ s, constructs a 3-message \
    finite-register verifier compressToThreeVerifier V with completeness 1 and soundness at most \
    1 - (1 - s) / m² via iterated round halving (halveVerifier) rather than KitaevWatrous2000 \
    §4's direct 3-message Figure 3 protocol. Uniform circuit compilation is not claimed here."

register_result "kitaev-watrous-qip3-parallel-repetition" where
  title := "Kitaev–Watrous: k-fold parallel repetition soundness s^k for finite-dimensional \
    3-message QIP verifiers"
  topic := "quantum complexity"
  sources := [
    { paper := KitaevWatrous2000,
      theorem := "Theorem 6 and Lemma 7 (single-instance finite-dimensional MAP core)",
      locator := "STOC 2000 author PDF, §5 pp. 7–8" },
    { paper := Watrous2008,
      theorem := "Theorem 12 (parallel-repetition component, finite-dimensional MAP core)",
      locator := "arXiv:0804.3401v1, §VI.2 pp. 26–27" }
  ]
  theorems := [
    Cslib.Quantum.qip3_parallel_soundness,
    Cslib.Quantum.qip3_parallel_amplification_arbitrary
  ]
  corollaries := [
    Cslib.Quantum.qip3_parallel_completeness,
    Cslib.Quantum.qip3_parallel_perfect_completeness
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against KitaevWatrous2000 STOC 2000 author PDF (SHA-256 c07fb0109b0d9873; ACM proceedings \
    pagination not checked) and Watrous2008 arXiv:0804.3401v1 PDF (SHA-256 a60cd89068df12aa), \
    extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Single-instance finite-dimensional verifier-value (MAP) core of Kitaev–Watrous \
    3-message parallel repetition, framed as a finite-dimensional step toward uniform \
    QIP(3, 1, b) ⊆ QIP(3, 1, b ^ k) (uniform circuit-family inclusion over \
    UniformInteractiveVerifier / Cslib.Complexity.QIP remains open). Proves exact k-fold parallel \
    AND completeness, soundness ≤ s ^ k against arbitrary entangled finite-dimensional provers \
    via Hahn–Banach SDP duality, and arbitrary error amplification below any ε > 0."
