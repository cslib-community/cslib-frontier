/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Collapse
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation

/-!
# Quantum-Oracle Separation (Aaronson–Kuperberg) and Two-Sided `QMA` vs `QCMA` Barrier

Combines the unconditional quantum (unitary) oracle separation
`Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle`
(`∃ U, QCMA^U ⊂ QMA^U`, in `Separation.lean`, formalizing Theorem 1.1 of
[Aaronson and Kuperberg][AaronsonKuperberg2007]) with the complementary library-original `TQBF`
collapse `Cslib.Complexity.exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle`
(`∃ U, QMA^U = QCMA^U = BQP^U = PSPACE`, in `Collapse.lean`) into a two-sided quantum-oracle
relativization barrier for `QMA` versus `QCMA`. [Aaronson and Kuperberg][AaronsonKuperberg2007]
proves only the separation conjunct; the `TQBF` collapse and two-sided barrier packaging are
library-original.

## Model and scientific scope

* `Cslib.Complexity.QMAWithUnitaryOracle U encBits`, `QCMAWithUnitaryOracle U encBits`, and
  `BQPWithUnitaryOracle U encBits` are polynomial-time uniform families of unitary-oracle quantum
  verifiers (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) over `PhaseGateCode` augmented
  with coherent arbitrary-arity, optionally controlled, optionally inverted unitary-oracle calls
  `U_k` / `U_k⁻¹`.
* On the separation side, `Cslib.Quantum.markedStateVerifier` decides `unitaryMarkedLanguage U`
  with `1` controlled-`U_n` query and exact `(1, 0)` completeness/soundness for every reflection
  oracle `U`, while sub-Gaussian concentration over the `2 ^ (2 ^ n)` Boolean phase states
  (`Cslib.Quantum.aaronson_kuperberg_query_witness_tradeoff`) proves the unconditional
  exponential query–witness lower bound `ε ^ 2 * 2 ^ n ≤ 32 * T ^ 2 * (m + 1)` and diagonalizes
  against all `QCMA^U` verifiers.
* On the collapse side, embedding `encQBF '' TQBF` as `languageUnitaryOracle (encQBF '' TQBF)`
  gives `QMA^U = QCMA^U = BQP^U = PSPACE` via `QMA^{U_A} ⊆ PP^A ⊆ PSPACE`.
* **Open problem:** This proves the landmark **quantum (unitary) oracle** separation of `QMA`
  from `QCMA` [Aaronson and Kuperberg][AaronsonKuperberg2007]. Whether `QMA^O ≠ QCMA^O` holds
  relative to a standard **classical** Boolean language oracle `O` remains a famous open problem
  in quantum complexity theory.

## Main results

* `Cslib.Complexity.aaronson_kuperberg_unitary_oracle_barrier`: two-sided unitary-oracle
  relativization barrier pairing `∃ U, QMA^U = QCMA^U = BQP^U = PSPACE` with
  `∃ U, QCMA^U ⊂ QMA^U`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
* [A. Kitaev, A. Shen, M. Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
-/

public section

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- **Two-Sided Quantum-Oracle Relativization Barrier for `QMA` vs `QCMA`**: pairs the
library-original `TQBF` unitary-oracle collapse relative to
`languageUnitaryOracle (encQBF '' TQBF)` (`QMA^U = QCMA^U = BQP^U = PSPACE`) with the
unconditional phase-state reflection-oracle separation (`QCMA^U ⊂ QMA^U`, Theorem 1.1 of
[Aaronson and Kuperberg][AaronsonKuperberg2007]). -/
theorem aaronson_kuperberg_unitary_oracle_barrier :
    (∃ U : UnitaryOracle,
      QMAWithUnitaryOracle U encBits = QCMAWithUnitaryOracle U encBits ∧
      QCMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits ∧
      BQPWithUnitaryOracle U encBits = PSPACE encBits) ∧
    (∃ U : UnitaryOracle,
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits) :=
  ⟨exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle,
    exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle⟩

end Cslib.Complexity
