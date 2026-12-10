/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationSeparation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification

/-!
# Classical-oracle polynomial barrier and forward-only permutation-oracle `QMA` vs `QCMA`
-/

register_result "classical-oracle-qma-polynomial-barrier" where
  title := "Degree-2T polynomial barrier for classical-oracle QMA verifiers"
  topic := "quantum complexity"
  sources := [
    { paper := BealsBuhrmanCleveMoscaDeWolf2001, theorem := unverified, locator := unverified },
    { paper := AaronsonKuperberg2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.classicalOracleQmaAcceptMatrix_entry_mem_lowDegree,
    Cslib.Quantum.classicalOracle_qma_yes_certificate_poly,
    Cslib.Quantum.bitTableUnitaryOracle_measureProb_mem_lowDegree,
    Cslib.Quantum.bitTableUnitaryOracle_qma_witness_poly_degree_le,
    Cslib.Quantum.bitTableUnitaryOracle_qma_yes_certificate_poly,
    Cslib.Quantum.bitTableUnitaryOracle_approxDegree_le_two_mul,
    Cslib.Quantum.bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq
  ]
  review := .recorded
  scope := "Acceptance POVM entries and witness-fixed acceptance probabilities of T-query \
    classical-oracle QMA verifiers have multilinear degree ≤ 2T in both the canonical query model \
    and the uniform unitary-oracle verifier model via bitTableUnitaryOracle, yielding \
    approximate-degree ≤ 2T and block-sensitivity ≤ 16T² bounds."

register_result "fefferman-kimmel-subset-preimage-verification" where
  title := "Subset-preimage verification: 4-query forward QMA upper bound and exponential forward \
    QCMA lower bound"
  topic := "quantum complexity"
  sources := [
    { paper := FeffermanKimmel2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.subsetPreimageVerifier_completeness,
    Cslib.Quantum.subsetPreimageVerifier_soundness,
    Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle,
    Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma,
    Cslib.Quantum.inPlacePerm_qcma_query_witness_lb
  ]
  review := .recorded
  scope := "Quantitative in-place forward-only permutation-oracle separation: \
    subsetPreimageVerifier makes 4 forward queries with completeness 1 and soundness ≤ 81/256 on \
    any preimage-structured distributional permutation oracle, while every forward-only QCMA \
    verifier with m witness bits and T queries satisfies a matching exponential trade-off against \
    adversarial distributional instances (forward-only queries P_σ without P_σ⁻¹)."

register_result "fefferman-kimmel-forward-permutation-oracle-qma-qcma" where
  title := "Unconditional forward-only in-place permutation oracle separation of QMA and QCMA"
  topic := "quantum complexity"
  sources := [
    { paper := FeffermanKimmel2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle,
    Cslib.Complexity.exists_distPermOracle_forwardQCMA_ssubset_forwardQMA
  ]
  review := .recorded
  scope := "Constructs a distributional in-place permutation oracle D such that \
    ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits. Holds in \
    the forward-only (P_σ without P_σ⁻¹) distributional in-place permutation oracle model; \
    classical-oracle QMA vs QCMA remains open."
