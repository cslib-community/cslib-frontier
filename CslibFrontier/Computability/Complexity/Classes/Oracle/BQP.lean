/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SearchBarrier
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Simon

/-!
# Relativized `BQP` and the quantum relativization barriers

Umbrella module for bounded-error quantum polynomial time relative to a language oracle
(`Cslib.Complexity.BQPWithOracle`) and its classical inclusions, counting and space upper bounds,
`PSPACE`-complete collapses, and relativization barriers.

## Submodules

* `CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/Basic.lean`: `10*`-delimited
  variable-length coherent XOR bit-queries (`decodeQueryWord`, `encodeQueryWord`,
  `languageOracleTable`), `BQPWithOracle`, closure under complement (`compl_mem_BQPWithOracle`),
  and agreement with `BQP` on the empty oracle (`BQPWithOracle_empty`).
* `CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/Classical.lean`: simulation of
  probabilistic and deterministic oracle machines (`BPPWithOracle_subset_BQPWithOracle`,
  `PWithOracle_subset_BQPWithOracle`).
* `CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/Counting.lean`: real Feynman path-sum
  simulation (`BQPWithOracle_subset_PPWithOracle`, `BQPWithOracle_subset_PSPACE`) and collapse to
  `PSPACE` relative to any `PSPACE`-complete oracle such as `TQBF` (`BQPWithOracle_eq_PSPACE`,
  `exists_BQPWithOracle_eq_NPWithOracle`, `exists_BPPWithOracle_eq_BQPWithOracle`).
* `CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/SearchBarrier.lean`: the
  Bennett–Bernstein–Brassard–Vazirani quantum search lower bound and oracle separation `NP^A ⊈
  BQP^A` (`exists_NPWithOracle_not_subset_BQPWithOracle`, `bbbv_relativization_barrier`).
* `CslibFrontier/Computability/Complexity/Classes/Oracle/BQP/Simon.lean`: Simon's relativized
  quantum advantage `BPP^B ⊂ BQP^B` (`exists_BPPWithOracle_ssubset_BQPWithOracle`,
  `exists_PWithOracle_ssubset_BQPWithOracle`, `simon_relativization_barrier`).

## Main definitions

* `Cslib.Complexity.BQPWithOracle`: bounded-error quantum polynomial time relative to an oracle.
* `Cslib.Complexity.simonLanguage`: Simon's unary decision language relative to an oracle.

## Main results

* `Cslib.Complexity.BQPWithOracle_empty`: `BQP^∅ = BQP`.
* `Cslib.Complexity.compl_mem_BQPWithOracle_iff`: `BQP^A` is closed under complement.
* `Cslib.Complexity.BPPWithOracle_subset_BQPWithOracle`: `BPP^A ⊆ BQP^A`.
* `Cslib.Complexity.BQPWithOracle_subset_PPWithOracle`: `BQP^A ⊆ PP^A`.
* `Cslib.Complexity.BQPWithOracle_subset_PSPACE`: `A ∈ PSPACE → BQP^A ⊆ PSPACE`.
* `Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle`,
  `Cslib.Complexity.bbbv_relativization_barrier`: `∃ A, NP^A ⊈ BQP^A` and the two-sided `NP` vs
  `BQP` relativization barrier [BBBV1997].
* `Cslib.Complexity.exists_BPPWithOracle_ssubset_BQPWithOracle`,
  `Cslib.Complexity.simon_relativization_barrier`: `∃ B, BPP^B ⊂ BQP^B` and the two-sided `BPP` vs
  `BQP` relativization barrier [Simon1997].

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
-/
