/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Advice
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation

/-!
# Collected results: unitary-oracle quantum advice and proof separations (`AaronsonKuperberg2007`)
-/

register_result "aaronson-kuperberg-query-advice-tradeoff" where
  title := "Aaronson–Kuperberg: unitary-oracle query–advice–witness tradeoff for marked-state \
    verification"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Section 3 Theorem 3.3 (query–advice–witness tradeoff) and Proof of Theorem 1.1 \
        (1-query marked-state upper bound)",
      locator := "Theory of Computing 3(7), 2007 (DOI 10.4086/toc.2007.v003a007), §3 printed \
        pp. 135–136 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.Quantum.aaronson_kuperberg_query_advice_tradeoff,
    Cslib.Complexity.unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (UniformUnitaryOracleVerifierFamily, BQPWithUnitaryOracleQPoly, \
    unitaryMarkedLanguage) and both registered theorems in Oracle/QMA/Advice.lean against \
    open-access Theory of Computing 3(7) PDF \
    (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed500f19998, \
    §3 pp. 135–136; also arXiv:quant-ph/0604056v4 2020-09-28 SHA-256 a17e1d7eb03b3899); agent \
    review is not human review."
  scope := "Quantitative query–advice–witness tradeoff in the uniform unitary-oracle quantum \
    circuit model: any T-query verifier receiving a bits of classical advice and an m-bit \
    classical witness cannot distinguish the identity oracle from every n-qubit Boolean phase \
    state reflection oracle phaseState f with gap ≥ ε whenever 32 T² (a + m + 1) < ε² 2^n \
    (aaronson_kuperberg_query_advice_tradeoff, strictly strengthening Haar-random bounds with \
    explicit constant 32), paired with the 1-query exact (completeness 1, soundness 0) \
    BQP^U/qpoly upper bound for unitaryMarkedLanguage \
    (unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly)."

register_result "aaronson-kuperberg-unitary-oracle-advice-and-proof-separation" where
  title := "Aaronson–Kuperberg: simultaneous unitary-oracle separations BQP^U/qpoly ⊄ \
    QCMA^U/poly, BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Theorem 1.1 (QMA^U ≠ QCMA^U) and Section 3 Theorem 3.4 \
        (BQP^U/qpoly ≠ BQP^U/poly via block-reflection oracle)",
      locator := "Theory of Computing 3(7), 2007 (DOI 10.4086/toc.2007.v003a007), §1.1 printed \
        p. 130 (PDF p. 2) and §3 printed pp. 136–137 (PDF pp. 8–9)" }
  ]
  theorems := [
    Cslib.Complexity.exists_blockReflectionOracle_advice_and_proof_separation,
    Cslib.Complexity.exists_BQPWithUnitaryOraclePoly_ssubset_QPoly,
    Cslib.Complexity.exists_simultaneous_advice_and_proof_separations
  ]
  corollaries := [
    Cslib.Complexity.unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly,
    Cslib.Complexity.unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (IsBlockReflectionOracle, unitaryBlockMarkedLanguage, \
    BQPWithUnitaryOraclePoly/QPoly, QCMAWithUnitaryOracle/Poly, QMAWithUnitaryOracle), all 3 \
    primary theorems, and both corollaries in Oracle/QMA/AdviceSeparation.lean against \
    open-access Theory of Computing 3(7) PDF \
    (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed500f19998, \
    pp. 130 & 136–137); agent review is not human review."
  scope := "Unconditional on bit strings (encBits) relative to a unitary oracle U. Constructs \
    a single block-diagonal reflection unitary oracle (IsBlockReflectionOracle U) whose \
    associated language unitaryBlockMarkedLanguage U lies in both BQP^U/qpoly and QMA^U but \
    outside QCMA^U/poly, simultaneously yielding BQP^U/qpoly ⊄ QCMA^U/poly, \
    BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U. Uses unitary (quantum) oracles rather than \
    classical oracles."
