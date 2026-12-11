/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.QuantumLLL

/-!
# Collected results: Quantum Lovász Local Lemma
-/

register_result "quantum-lovasz-local-lemma" where
  title := "Ambainis–Kempe–Sattath Quantum Lovász Local Lemma (asymmetric and symmetric criteria \
    for frustration-free k-QSAT)"
  topic := "quantum complexity"
  sources := [
    { paper := AmbainisKempeSattath2012,
      theorem := "Theorem 4, Lemma 11, Theorem 14, Lemma 15, and Eq. (3)",
      locator := "arXiv:0911.1696v1 (SHA-256 55e86110), Section 1 Theorem 4 p. 3, Section 2 \
        Lemma 11 pp. 6–7, and Section 3 Theorem 14, Lemma 15, and Eq. (3), pp. 8–10" }
  ]
  theorems := [
    Cslib.Quantum.quantum_lll_inductive_of_depGraph,
    Cslib.Quantum.quantum_lll_asymmetric_of_depGraph,
    Cslib.Quantum.quantum_lll_asymmetric,
    Cslib.Quantum.quantum_lll_symmetric_kQSAT,
    Cslib.Quantum.quantum_lll_symmetric_rational
  ]
  corollaries := [
    Cslib.Quantum.quantum_lll_inductive
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against \
    AmbainisKempeSattath2012 arXiv:0911.1696v1 (SHA-256 55e86110, Section 1 Theorem 4 p. 3, \
    Section 2 Lemma 11 pp. 6–7, Section 3 Theorem 14, Lemma 15, and Eq. (3), pp. 8–10); \
    JACM 59(5) journal pagination was not inspected locally. Independent non-author 6-point \
    statement-and-definition check by agent up-rev-12180-r3 (not human review; primary-source \
    PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "For any QuantumSATInstance n q m on n qudits of local dimension q ≥ 1 with m local \
    orthogonal projectors badProj i lifted via KnillLaflamme.liftOp from supports supp i, \
    relative codimension relCodim i = dim(bad_i) / q^{|supp i|}, and conflict neighborhood \
    conflictNeighbors i (or any dependency graph Γ containing all distinct overlapping pairs), \
    proves the division-free inductive relative-dimension bound \
    (quantum_lll_inductive_of_depGraph, matching Lemma 15), the asymmetric QLLL quantitative \
    dimension lower bound q^n ∏ (1 - x_i) ≤ finrank solutionSubspace and frustration-freeness \
    (quantum_lll_asymmetric_of_depGraph, quantum_lll_asymmetric, matching Theorem 14), the \
    symmetric e · p · (d + 1) ≤ 1 criterion covering both d = 0 and d ≥ 1 \
    (quantum_lll_symmetric_kQSAT, matching Theorem 4), and the rational 4 · p · d ≤ 1 (d ≥ 1) \
    criterion (quantum_lll_symmetric_rational). Non-constructive existential subspace-intersection \
    QLLL specialized to lifted local-projector instances (using disjoint-support factorization \
    corresponding to Lemma 11); does not formalize abstract non-tensor R-independent subspaces or \
    Section 4's random k-QSAT threshold (Theorem 7)."
