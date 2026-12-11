/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.A0PPContainment
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Collapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg

/-!
# Collected results: quantum-oracle `QMA` vs `QCMA` separation and `TQBF` collapse
-/

register_result "qma-phase-oracle-subset-a0pp-and-pp" where
  title := "Relativized QMA with a diagonal language phase oracle is contained in A₀PP^A and PP^A"
  topic := "quantum complexity"
  sources := [
    { paper := MarriottWatrous2005,
      theorem := "Theorem 3.4 and Remark 3.5 (unrelativized QMA ⊆ A₀PP ⊆ PP)",
      locator := "arXiv:cs/0506068v1, §2 (p. 5), §3 Theorem 3.4 (p. 13), and Remark 3.5 (p. 14)" }
  ]
  theorems := [
    Cslib.Complexity.QMA_phaseOracle_subset_A0PPWithOracle,
    Cslib.Complexity.QMA_phaseOracle_subset_PPWithOracle
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MarriottWatrous2005 (https://arxiv.org/pdf/cs/0506068v1, SHA-256 \
    8c41b42e, §2 p. 5, §3 Thm 3.4 p. 13, Rem 3.5 p. 14) and background model in \
    AaronsonKuperberg2007 (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, \
    SHA-256 d6ef3ed5, §1.1 p. 130 / PDF p. 2 & §2 pp. 133–134 / PDF pp. 5–6). Opened \
    QMAWithUnitaryOracle, UniformUnitaryOracleVerifierFamily, languagePhaseOracle, \
    A0PPWithOracle, and PPWithOracle. Historical credit Vyalyi2003 (ECCC TR03-021, \
    trace-of-powers proof) was not inspected directly and moved to scope."
  scope := "For every classical Boolean oracle `A : Set (List Bool)` and every input encoding, \
    polynomial-time uniform unitary-oracle quantum verifiers over `PhaseGateCode` querying \
    `languagePhaseOracle A` satisfy `QMA^{languagePhaseOracle A} ⊆ A₀PP^A ⊆ PP^A`. \
    MarriottWatrous2005 proves the unrelativized containment `QMA ⊆ A₀PP ⊆ PP` (Theorem 3.4 p. 13 \
    and Remark 3.5 p. 14; counting classes §2 p. 5); this theorem generalizes it to arbitrary \
    diagonal language phase oracles in the AaronsonKuperberg2007 §2 quantum-oracle model using \
    the oracle-independent realification and trace-of-powers method (historical credit: \
    Vyalyi2003, ECCC TR03-021, not inspected directly) in `RealifiedTrace.lean`."

register_result "aaronson-kuperberg-unitary-oracle-collapse" where
  title := "TQBF unitary oracle collapses QMA^U = QCMA^U = BQP^U = PSPACE"
  topic := "quantum complexity"
  original := true
  sources := [
    { paper := MarriottWatrous2005,
      theorem := "Theorem 3.4 and Remark 3.5 (unrelativized QMA ⊆ A₀PP ⊆ PP; generalized by \
        first two theorems)",
      locator := "arXiv:cs/0506068v1, §2 (p. 5) and §3 (pp. 13–14)" }
  ]
  theorems := [
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle,
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle,
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE,
    Cslib.Complexity.QMAWithUnitaryOracle_TQBF_collapse,
    Cslib.Complexity.exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MarriottWatrous2005 (https://arxiv.org/pdf/cs/0506068v1, SHA-256 \
    8c41b42e, §2 p. 5 & §3 pp. 13–14) and AaronsonKuperberg2007 \
    (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed5, §2 \
    pp. 133–134 / PDF pp. 5–6). Opened QMAWithUnitaryOracle, QCMAWithUnitaryOracle, \
    BQPWithUnitaryOracle, languageUnitaryOracle, and languageUnitaryPerm. Confirmed neither \
    cited paper proves a TQBF unitary-oracle collapse; repaired attribution with original := true."
  scope := "Library-original Baker–Gill–Solovay-style collapse assembled from relativized \
    `QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A` (generalizing MarriottWatrous2005 Theorem 3.4 / Remark 3.5 to \
    `languageUnitaryOracle A` in the AaronsonKuperberg2007 §2 quantum-oracle model) and `TQBF` \
    `PSPACE`-completeness (neither AaronsonKuperberg2007 nor MarriottWatrous2005 proves this \
    collapse). For polynomial-time uniform unitary-oracle verifiers over `PhaseGateCode` with \
    coherent arbitrary-arity, optionally controlled, optionally inverted queries to \
    `languageUnitaryOracle A`, proves `QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A` and, for \
    `A = encQBF '' TQBF`, collapses `QMA^U = QCMA^U = BQP^U = PSPACE` on `encBits`."

register_result "aaronson-kuperberg-unitary-oracle-separation" where
  title := "Aaronson–Kuperberg: unconditional quantum (unitary) oracle separation QCMA^U ⊂ QMA^U"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Theorem 1.1",
      locator := "Theory of Computing 3(7), 2007, §1.1 (p. 130 / PDF p. 2), §2 (pp. 133–134 / \
        PDF pp. 5–6), and §3 (pp. 134–137 / PDF pp. 6–9)" }
  ]
  theorems := [
    Cslib.Complexity.exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle,
    Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against AaronsonKuperberg2007 (Theory of Computing 3(7):129–157, \
    https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed5: §1.1 Thm 1.1 \
    p. 130 / PDF p. 2, §2 Def. 2.1 pp. 133–134 / PDF pp. 5–6, §3 Thm 3.3 pp. 135–136 / PDF \
    pp. 7–8 & Proof of Thm 1.1 pp. 136–137 / PDF pp. 8–9). Opened IsReflectionOracle, \
    reflectGate, unitaryMarkedLanguage, QMAWithUnitaryOracle, and QCMAWithUnitaryOracle."
  scope := "Unconditional separation relative to a diagonalized rank-1 Householder reflection \
    unitary oracle `U` (`IsReflectionOracle U`), where `unitaryMarkedLanguage U` (using `1^n` \
    in place of the paper's `0^n`) lies in `QMAWithUnitaryOracle U encBits` but outside \
    `QCMAWithUnitaryOracle U encBits`. Accepted proof-technique deviation: establishes the \
    query-witness lower bound via sub-Gaussian concentration over Boolean phase states and \
    diagonalization rather than Theorem 3.3's Haar measure over `ℂℙ^{2^n - 1}` and a random \
    unary oracle, proving the same existential separation `∃ U, QCMA^U ⊂ QMA^U`. Does not \
    separate `QMA` from `QCMA` relative to a classical Boolean language oracle (open problem)."

register_result "aaronson-kuperberg-unitary-oracle-barrier" where
  title := "Two-sided quantum-oracle relativization barrier for QMA vs QCMA \
    (TQBF collapse and Aaronson–Kuperberg separation)"
  topic := "quantum complexity"
  original := true
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Theorem 1.1 (separation conjunct only)",
      locator := "Theory of Computing 3(7), 2007, §1.1 (p. 130 / PDF p. 2), §2 (pp. 133–134 / \
        PDF pp. 5–6), and §3 (pp. 134–137 / PDF pp. 6–9)" }
  ]
  theorems := [
    Cslib.Complexity.aaronson_kuperberg_unitary_oracle_barrier
  ]
  corollaries := [
    Cslib.Complexity.QMAWithUnitaryOracle_TQBF_collapse,
    Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against AaronsonKuperberg2007 \
    (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed5: §1.1 \
    p. 130 / PDF p. 2, §2 pp. 133–134 / PDF pp. 5–6, §3 pp. 134–137 / PDF pp. 6–9) and \
    background counting containment in MarriottWatrous2005 (https://arxiv.org/pdf/cs/0506068v1, \
    SHA-256 8c41b42e, §2 p. 5 & §3 pp. 13–14). Opened aaronson_kuperberg_unitary_oracle_barrier \
    and both conjuncts. Confirmed AaronsonKuperberg2007 proves only the separation conjunct; \
    repaired attribution with original := true."
  scope := "Library-original two-sided packaging combining the `TQBF` unitary-oracle collapse \
    (`∃ U, QMA^U = QCMA^U = BQP^U = PSPACE`, not in AaronsonKuperberg2007; relying on \
    relativized counting containment generalizing MarriottWatrous2005 Theorem 3.4 / Remark 3.5) \
    with the Aaronson–Kuperberg reflection-oracle separation (`∃ U, QCMA^U ⊂ QMA^U`, \
    Theorem 1.1) in the polynomial-time uniform `PhaseGateCode` unitary-oracle model on `encBits`."
