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
      theorem := "Theorem 3.3 (query–advice–witness tradeoff)",
      locator := "Theory of Computing 3(7), pp. 129–157 (2007), \
        DOI 10.4086/toc.2007.v003a007; arXiv:quant-ph/0604056, Section 3" }
  ]
  theorems := [
    Cslib.Quantum.aaronson_kuperberg_query_advice_tradeoff,
    Cslib.Complexity.unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly
  ]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Quantitative query–advice–witness tradeoff in the uniform unitary-oracle quantum \
    circuit model: any T-query verifier receiving a bits of classical advice and an m-bit \
    classical witness cannot distinguish the identity oracle from every n-qubit phase \
    reflection oracle with gap ≥ ε whenever 32 T² (a + m + 1) < ε² 2^n \
    (aaronson_kuperberg_query_advice_tradeoff), paired with the 1-query BQP^U/qpoly upper \
    bound for unitaryMarkedLanguage \
    (unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly)."

register_result "aaronson-kuperberg-unitary-oracle-advice-and-proof-separation" where
  title := "Aaronson–Kuperberg: simultaneous unitary-oracle separations BQP^U/qpoly ⊄ \
    QCMA^U/poly, BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Section 3 unitary-oracle quantum advice and quantum proof separations",
      locator := "Theory of Computing 3(7), pp. 129–157 (2007), \
        DOI 10.4086/toc.2007.v003a007; arXiv:quant-ph/0604056, Section 3" }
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
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Unconditional on bit strings (encBits) relative to a unitary oracle U. Constructs \
    a single block-diagonal reflection unitary oracle (IsBlockReflectionOracle U) whose \
    associated language unitaryBlockMarkedLanguage U lies in both BQP^U/qpoly and QMA^U but \
    outside QCMA^U/poly, simultaneously yielding BQP^U/qpoly ⊄ QCMA^U/poly, \
    BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U. Uses unitary (quantum) oracles rather than \
    classical oracles."
