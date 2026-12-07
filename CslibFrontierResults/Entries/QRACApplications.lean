/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications

/-!
# Collected results: applications of Nayak's QRAC bound
-/

register_result "qrac-classical-ceiling-and-single-qubit-separations" where
  title := "Classical 1-bit RAC 3/4 ceiling and explicit 2↦1 and 3↦1 single-qubit QRAC \
    separations"
  topic := "quantum information"
  sources := [
    { paper := AmbainisNayakTaShmaVazirani2002,
      theorem := "Section 1 (2↦1 and Chuang 3↦1 single-qubit encodings) and Section 3 Lemma 3.1 \
        (cos²(π/8) single-qubit 2↦1 QRAC)",
      locator := "arXiv:quant-ph/9804043v2 (SHA-256 a7618921), Section 1 p. 2 and Section 3 \
        Lemma 3.1 pp. 4–5" }
  ]
  theorems := [
    Cslib.Quantum.classicalRAC2AvgProb_le,
    Cslib.Quantum.classicalRAC2SharedAvgProb_le,
    Cslib.Quantum.classicalRAC_worstCase_le,
    Cslib.Quantum.qrac2_successProb_eq,
    Cslib.Quantum.qrac2_successProb_eq_cos_sq,
    Cslib.Quantum.qrac2_strictly_beats_classical,
    Cslib.Quantum.qrac3_successProb_eq,
    Cslib.Quantum.qrac3_strictly_beats_classical
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against \
    AmbainisNayakTaShmaVazirani2002 preprint arXiv:quant-ph/9804043v2 (SHA-256 a7618921, \
    Section 1 p. 2 and Section 3 Lemma 3.1 pp. 4–5); JACM 49(4) journal pagination was not \
    inspected locally. Independent non-author 6-point statement-and-definition check by agent \
    up-rev-12180-r3 (not human review; primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Proves that any randomized or shared-randomness classical (2, 1) 1-bit random access \
    code achieves average recovery probability at most 3/4 (classicalRAC2AvgProb_le, \
    classicalRAC2SharedAvgProb_le) and any private-coin classical 1-bit RAC over |ι| ≥ 2 bits \
    achieves worst-case probability at most 3/4 (classicalRAC_worstCase_le; note ANTV Lemma 3.2 \
    gives the stricter 1/2 worst-case ceiling for private-coin 2↦1 codes). Exhibits explicit \
    single-qubit Bloch-sphere encodings achieving per-input/per-bit probability \
    cos²(π/8) = (2 + √2)/4 > 3/4 for 2↦1 (qrac2_successProb_eq_cos_sq, \
    qrac2_strictly_beats_classical) and (1 + 1/√3)/2 > 3/4 for 3↦1 (credited to Chuang in \
    ANTV Section 1; qrac3_successProb_eq, qrac3_strictly_beats_classical)."

register_result "nayak-qrac-worst-case-and-entanglement-assisted-bounds" where
  title := "Worst-case and entanglement-assisted Nayak QRAC dimension bounds"
  topic := "quantum information"
  sources := [
    { paper := Nayak1999,
      theorem := "Theorem 2.3 (worst-case (n, m, p) QRAC lower bound)",
      locator := "arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc), Section 2 Theorem 2.3 p. 2 and \
        Section 4.4 pp. 5–6" }
  ]
  theorems := [
    Cslib.Quantum.nayak_qrac_worstCase_le_holevoInformation,
    Cslib.Quantum.nayak_qrac_worstCase_le_logb_card,
    Cslib.Quantum.nayak_qrac_dim_ge,
    Cslib.Quantum.entanglementAssisted_nayak_qrac_sum_le_logb_card,
    Cslib.Quantum.entanglementAssisted_nayak_qrac_qubits_le,
    Cslib.Quantum.entanglementAssisted_qrac_qubits_worstCase_le
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against Nayak1999 preprint \
    arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc, Section 2 Theorem 2.3 p. 2 and Section 4.4 \
    pp. 5–6); FOCS 1999 proceedings pagination was not inspected locally. Independent non-author \
    6-point statement-and-definition check by agent up-rev-12180-r3 (not human review; \
    primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Over any finite index type ι and finite-dimensional Hilbert space ℂ^P, builds on \
    SubsetQRAC.lean and Holevo.lean to prove the worst-case Holevo, log-dimension, and \
    exponentiated dimension lower bounds 2^{(1 - H_2(p)) |ι|} ≤ |P| for density-matrix QRACs \
    with recovery probability p ≥ 1/2 (nayak_qrac_worstCase_le_holevoInformation, \
    nayak_qrac_worstCase_le_logb_card, nayak_qrac_dim_ge), together with the entanglement-assisted \
    bound |ι| (1 - H_2(p)) ≤ 2m when Alice applies local trace-preserving Kraus channels K x to \
    half of a shared bipartite state σ and sends an m-qubit register \
    (entanglementAssisted_nayak_qrac_sum_le_logb_card, \
    entanglementAssisted_nayak_qrac_qubits_le, entanglementAssisted_qrac_qubits_worstCase_le)."

register_result "one-way-qfa-index-dimension-bound" where
  title := "Exponential dimension lower bound for measure-once Kraus 1-way QFA on the INDEX \
    language"
  topic := "quantum complexity"
  sources := [
    { paper := Nayak1999,
      theorem := "Theorem 2.3 and Section 4.4 (QRAC-to-one-way communication / indexing bound)",
      locator := "arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc), Section 2 Theorem 2.3 p. 2 and \
        Section 4.4 pp. 5–6" },
    { paper := AmbainisNayakTaShmaVazirani2002,
      theorem := "Section 5.2 Claim 5.1 (QFA-to-QRAC state-dimension lower bound)",
      locator := "arXiv:quant-ph/9804043v2 (SHA-256 a7618921), Section 5.2 Claim 5.1 pp. 9–10" }
  ]
  theorems := [
    Cslib.Quantum.krausAutomaton_indexWord_dim_ge,
    Cslib.Quantum.krausAutomaton_indexLanguage_dim_ge,
    Cslib.Quantum.unitaryQFA_indexWord_dim_ge
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against Nayak1999 \
    arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc, Section 2 Theorem 2.3 p. 2 and Section 4.4 \
    pp. 5–6) and AmbainisNayakTaShmaVazirani2002 arXiv:quant-ph/9804043v2 (SHA-256 a7618921, \
    Section 5.2 Claim 5.1 pp. 9–10); FOCS 1999 and JACM 49(4) paginations were not inspected \
    locally. Independent non-author 6-point statement-and-definition check by agent \
    up-rev-12180-r3 (not human review; primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Via dual Kraus pullbacks of POVMs (krausPullbackPOVM), proves that any measure-once \
    Kraus-channel or unitary 1-way quantum finite automaton (OneWayQFA) deciding the indexing \
    language L_n = {w # i : w ∈ {0, 1}ⁿ, i ∈ Fin n, wᵢ = 1} over the n-dependent alphabet \
    Bool ⊕ Option (Fin n) with two-sided error bound p ∈ [1/2, 1] requires Hilbert space \
    dimension |P| ≥ 2^{(1 - H_2(p)) n}. Scoped explicitly to measure-once Kraus/unitary automata \
    as a direct corollary of Nayak's QRAC bound; does not formalize the Kondacs–Watrous \
    measure-many 1-way QFA-vs-DFA lower bound over {0, 1} for {w0 : |w| ≤ n} (Nayak Theorem 2.1, \
    ANTV Theorem 1.3)."
