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
# Collected results: Aaronson–Kuperberg quantum-oracle `QMA` vs `QCMA` separation and collapse
-/

register_result "qma-phase-oracle-subset-a0pp-and-pp" where
  title := "Relativized QMA with a diagonal language phase oracle is contained in A₀PP^A and PP^A"
  topic := "quantum complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Theorem 1",
      locator := "ECCC TR03-021, Definition 3 and the trace argument, pp. 5–7" },
    { paper := MarriottWatrous2005, theorem := unverified, locator := unverified },
    { paper := AaronsonKuperberg2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.QMA_phaseOracle_subset_A0PPWithOracle,
    Cslib.Complexity.QMA_phaseOracle_subset_PPWithOracle
  ]
  review := .recorded
  reviewNote := "Vyalyi2003 locator carried from CountingContainments.lean; MarriottWatrous2005 \
    and AaronsonKuperberg2007 primary-PDF theorem/locator verification and independent \
    statement-to-source check pending."
  scope := "For every classical Boolean oracle `A : Set (List Bool)` and every input encoding, \
    polynomial-time uniform unitary-oracle quantum verifiers over `PhaseGateCode` querying \
    `languagePhaseOracle A` satisfy `QMA^{languagePhaseOracle A} ⊆ A₀PP^A ⊆ PP^A`. Uses the \
    oracle-independent realification and trace-of-powers step in `RealifiedTrace.lean`."

register_result "aaronson-kuperberg-unitary-oracle-collapse" where
  title := "Aaronson–Kuperberg: TQBF unitary oracle collapses QMA^U = QCMA^U = BQP^U = PSPACE"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007, theorem := unverified, locator := unverified },
    { paper := MarriottWatrous2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle,
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle,
    Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE,
    Cslib.Complexity.QMAWithUnitaryOracle_TQBF_collapse,
    Cslib.Complexity.exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "For polynomial-time uniform unitary-oracle verifiers over `PhaseGateCode` with \
    coherent arbitrary-arity, optionally controlled, optionally inverted queries to \
    `languageUnitaryOracle A`, proves `QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A` and, for \
    `A = encQBF '' TQBF`, collapses `QMA^U = QCMA^U = BQP^U = PSPACE` on `encBits`."

register_result "aaronson-kuperberg-unitary-oracle-separation" where
  title := "Aaronson–Kuperberg: unconditional quantum (unitary) oracle separation QCMA^U ⊂ QMA^U"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle,
    Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Unconditional separation relative to a diagonalized rank-1 Householder reflection \
    unitary oracle `U` (`IsReflectionOracle U`), where `unitaryMarkedLanguage U` lies in \
    `QMAWithUnitaryOracle U encBits` but outside `QCMAWithUnitaryOracle U encBits`. Does not \
    separate `QMA` from `QCMA` relative to a classical Boolean language oracle (open problem)."

register_result "aaronson-kuperberg-unitary-oracle-barrier" where
  title := "Aaronson–Kuperberg: two-sided quantum-oracle relativization barrier for QMA vs QCMA"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.aaronson_kuperberg_unitary_oracle_barrier
  ]
  corollaries := [
    Cslib.Complexity.QMAWithUnitaryOracle_TQBF_collapse,
    Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Pairs the `TQBF` unitary-oracle collapse (`∃ U, QMA^U = QCMA^U = BQP^U = PSPACE`) \
    with the reflection-oracle separation (`∃ U, QCMA^U ⊂ QMA^U`) in the polynomial-time uniform \
    `PhaseGateCode` unitary-oracle model on `encBits`."
