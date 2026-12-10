/-
Copyright (c) 2026 Karn Seth, Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QIP.Purification

/-!
# Collected results: finite-dimensional Kitaev–Watrous QIP purification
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
