/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.DensityMatrix.Nayak

/-!
# Collected results: Nayak's bound for quantum random access codes
-/

register_result "watrous-nayak-theorem-5-53" where
  title := "Nayak's theorem bounding coordinatewise mutual information under product priors"
  topic := "quantum information"
  sources := [
    { paper := Watrous2018,
      theorem := "Theorem 5.53",
      locator := "Chapter 5, Section 5.3.3, printed pp. 303–304, eqs. (5.290)–(5.299) \
        (TQI.5.pdf#page=54; model p. 302; dimension form uses Holevo bound eq. (5.277))" }
  ]
  theorems := [
    Cslib.Quantum.sum_mutualInfo_measureDensity_le_holevoInformation,
    Cslib.Quantum.sum_mutualInfo_measureDensity_le_logb_card
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine checked Watrous (2018) TQI.5.pdf \
    (SHA-256 cb6145939a5b337a4f03c09892a19ed3dfb28ec77472c5f7b06ccba46857288a, Section 5.3.3 \
    p. 302, Theorem 5.53 pp. 303–304 eqs. (5.290)–(5.299) at TQI.5.pdf#page=54 and Holevo bound \
    eq. (5.277)) against sum_mutualInfo_measureDensity_le_holevoInformation and \
    sum_mutualInfo_measureDensity_le_logb_card at a2eafe8a154140eb597ae4eda3d55e2fd8b561ca. See \
    https://github.com/cslib-community/cslib-frontier/pull/10931#pullrequestreview-6184868281."
  scope := "Over any finite-dimensional quantum register ℂ^ι, finite coordinate alphabets X i, \
    finite outcome alphabets Y i, an independent product prior pi q : PMF (∀ i, X i), a \
    density-matrix ensemble ρ, and per-coordinate decoding POVMs M i : POVM (Y i) ι \
    (unrestricted POVMs), proves ∑ i, I(X_i; Z_i) ≤ χ(pi q, ρ) \
    (sum_mutualInfo_measureDensity_le_holevoInformation) and ∑ i, I(X_i; Z_i) ≤ log₂ |ι| \
    (sum_mutualInfo_measureDensity_le_logb_card). Callers obtain χ(pi q, ρ) ≤ S(ρ̄) in one step \
    via holevoInformation_le_vonNeumannEntropy. Instantiated in \
    CslibFrontierTests/QuantumNayak.lean on identityQRAC with a biased coin prior and on antvQRAC."

register_result "watrous-nayak-corollary-5-55" where
  title := "Nayak's bound for binary quantum random access codes"
  topic := "quantum information"
  sources := [
    { paper := Watrous2018,
      theorem := "Corollary 5.55",
      locator := "Chapter 5, Section 5.3.3, printed pp. 305–306, eqs. (5.306)–(5.312) \
        (TQI.5.pdf#page=56; model p. 302)" }
  ]
  theorems := [
    Cslib.Quantum.nayak_bound,
    Cslib.Quantum.nayak_qubits_bound,
    Cslib.Quantum.nayak_exact_qubits_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine checked Watrous (2018) TQI.5.pdf \
    (SHA-256 cb6145939a5b337a4f03c09892a19ed3dfb28ec77472c5f7b06ccba46857288a, Section 5.3.3 \
    p. 302, Corollary 5.55 pp. 305–306 eqs. (5.306)–(5.312) at TQI.5.pdf#page=56) against \
    QuantumRandomAccessCode, nayak_bound, nayak_qubits_bound, and nayak_exact_qubits_bound at \
    a2eafe8a154140eb597ae4eda3d55e2fd8b561ca. See \
    https://github.com/cslib-community/cslib-frontier/pull/10931#pullrequestreview-6184868281."
  scope := "Specialization of Theorem 5.53 via binary Fano (fano_binEntropy_testing_bound) to a \
    binary QuantumRandomAccessCode under the uniform prior over Fin n → Bool. Stated under the \
    per-coordinate uniform-average recovery hypothesis ∀ i, p ≤ C.avgCoordSuccessProb i with \
    1 / 2 ≤ p, strictly weaker than worst-case recovery ∀ x i, p ≤ C.coordSuccessProb x i \
    (bridged by QuantumRandomAccessCode.le_avgCoordSuccessProb); p ≤ 1 holds automatically when \
    n > 0 and n = 0 holds unconditionally. Proves n · (1 - h₂(p)) ≤ log₂ |ι| (nayak_bound), \
    n · (1 - h₂(p)) ≤ m when |ι| ≤ 2 ^ m (nayak_qubits_bound), and exact recovery n ≤ m at p = 1 \
    (nayak_exact_qubits_bound), with h₂(p) = Real.binEntropy p / Real.log 2 in bits. Verified in \
    CslibFrontierTests/QuantumNayak.lean on the identity (n, n, 1) code, the ANTV \
    (2, 1, cos²(π / 8)) single-qubit code, and exact (2, 1, 1) impossibility."
