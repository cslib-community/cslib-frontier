/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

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
      locator := "Chapter 5, Section 5.3.3, printed pp. 302–303" }
  ]
  theorems := [
    Cslib.Quantum.sum_mutualInfo_measureDensity_le_holevoInformation,
    Cslib.Quantum.sum_mutualInfo_measureDensity_le_logb_card
  ]
  scope := "Over any finite-dimensional quantum register ℂ^ι, finite coordinate alphabets X i, \
    finite outcome alphabets Y i, an independent product prior pi q : PMF (∀ i, X i), a \
    density-matrix ensemble ρ, and per-coordinate decoding POVMs M i : POVM (Y i) ι \
    (unrestricted POVMs), proves ∑ i, I(X_i; Z_i) ≤ χ(pi q, ρ) \
    (sum_mutualInfo_measureDensity_le_holevoInformation) and ∑ i, I(X_i; Z_i) ≤ log₂ |ι| \
    (sum_mutualInfo_measureDensity_le_logb_card). Callers obtain χ(pi q, ρ) ≤ S(ρ̄) in one step \
    via holevoInformation_le_vonNeumannEntropy. Instantiated in \
    CslibFrontierTests/QuantumNayak.lean on identityQRAC with a biased coin prior and on antvQRAC. \
    In this offline environment TQI.5.pdf was not inspected directly; left at recorded provenance \
    for independent reviewer verification."

register_result "watrous-nayak-corollary-5-55" where
  title := "Nayak's bound for binary quantum random access codes"
  topic := "quantum information"
  sources := [
    { paper := Watrous2018,
      theorem := "Corollary 5.55",
      locator := "Chapter 5, Section 5.3.3, printed p. 304" }
  ]
  theorems := [
    Cslib.Quantum.nayak_bound,
    Cslib.Quantum.nayak_qubits_bound,
    Cslib.Quantum.nayak_exact_qubits_bound
  ]
  scope := "Specialization of Theorem 5.53 via binary Fano (fano_binEntropy_testing_bound) to a \
    binary QuantumRandomAccessCode under the uniform prior over Fin n → Bool. Stated under the \
    per-coordinate uniform-average recovery hypothesis ∀ i, p ≤ C.avgCoordSuccessProb i with \
    1 / 2 ≤ p, strictly weaker than worst-case recovery ∀ x i, p ≤ C.coordSuccessProb x i \
    (bridged by QuantumRandomAccessCode.le_avgCoordSuccessProb); p ≤ 1 holds automatically when \
    n > 0 and n = 0 holds unconditionally. Proves n · (1 - h₂(p)) ≤ log₂ |ι| (nayak_bound), \
    n · (1 - h₂(p)) ≤ m when |ι| ≤ 2 ^ m (nayak_qubits_bound), and exact recovery n ≤ m at p = 1 \
    (nayak_exact_qubits_bound), with h₂(p) = Real.binEntropy p / Real.log 2 in bits. Verified in \
    CslibFrontierTests/QuantumNayak.lean on the identity (n, n, 1) code, the ANTV \
    (2, 1, cos²(π / 8)) single-qubit code, and exact (2, 1, 1) impossibility. Left at recorded \
    provenance in the offline environment without direct TQI.5.pdf inspection."
