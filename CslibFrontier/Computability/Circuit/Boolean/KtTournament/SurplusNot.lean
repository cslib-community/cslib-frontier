/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.Recurrence
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.EdgeRigidity
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.SixFive

/-!
# Surplus-`NOT` edge rigidity and the 4-level separation at `(6, 5)`

This umbrella module re-exports the surplus-`NOT` edge-rigidity development for negation-limited
Boolean circuits (`Cslib.Circuits.Boolean.KtTournament`):

* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.Recurrence`:
  the 1-D coupled ancestor-upset recurrence `step1D`/`eval1D`, exact DP maximum `phi1DStar`,
  sorting swap lemma `step1D_swap_le`, `TopoDAG.restrictPrefix` capacity bounds, and the sharp
  maximum direct in-degree trade-off bound `one_add_trChain_le_of_maxInDeg`.
* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.EdgeRigidity`:
  the exact surplus-`NOT` threshold `tStar`, its computable binary-search inverse `mMax`, the 1-D
  and circuit edge-rigidity laws (`tStar_le_of_circuit`, `edgeCount_ge_of_circuit`), exact 1-D
  attainment `exists_seq_eval1D_eq_pow`, and `Δ = 1` zero-edge-savings rigidity for all `t₀ ≥ 3`.
* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.SixFive`:
  the unconditional `(6, 5)` joint-monotonicity ceiling (`1 + trChain C X ≤ 14`), `Δ = 2`
  zero-edge-savings rigidity at `t₀ = 4`, the DAG ceiling `phiCap G ≤ 16`, and the kernel-checked
  4-level strict separation `14 < 16 < 17 < 38` (`witnessSixFive`, `grayCodeDAG`,
  `four_level_separation_six_five`).

The Lean formalization, `eval1D`/`tStar`/`mMax` law, `Δ = 1, 2` rigidity theorems, and `(6, 5)`
four-level separation are original; background on negation-limited Boolean circuit complexity
appears in [Markov1958], [Fischer1975], and [BealsNishinoTanaka1998].

## Implementation notes

The development is split into three submodules along the dependency DAG: `Recurrence` establishes
the shared 1-D recurrence, DP, and `TopoDAG` prefix bounds, while `EdgeRigidity` and `SixFive`
depend independently on `Recurrence` and elaborate in parallel.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/
