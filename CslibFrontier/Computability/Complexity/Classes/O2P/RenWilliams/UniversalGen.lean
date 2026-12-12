/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Completeness
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.PolyTime
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Compression

/-!
# Universal De Morgan Truth-Table Generator and GGM Compression Circuits

Umbrella module re-exporting the four components of the Ren–Williams universal truth-table
generator and compression circuit library:

* `CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code`: arithmetic
  budget (`rwGateBudget`, `rwCompactBudgetLe`), flat gate-list layout (`rwGenCode`), cubic size
  bound (`length_rwGenCode_le`), compositional well-formedness (`isSome_ofCode_rwGenCode`), and
  certified generator circuit (`rwGenCircuit`).
* `CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Completeness`:
  semantic completeness (`rwGenCircuit_hits_of_size_le`), showing `rwGenCircuit n hn` hits the
  truth table of every `n`-input De Morgan circuit of size at most `2 ^ n / (5 * (n + 1))`.
* `CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.PolyTime`:
  polynomial-time computability of `(n, N) ↦ rwGenCode n N` in unary
  (`computableInPolyTime_rwGenCode`).
* `CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Compression`:
  multiplexer trees (`rwMuxVecCircuit`, `rwMuxTreeCircuit`), trivial truth-table synthesis
  (`exists_circuit_trivial_of_truthTable`), and Korten GGM compression circuits
  (`rwGGMTreeCircuit`, `exists_circuit_of_ggm_layers`).
-/
