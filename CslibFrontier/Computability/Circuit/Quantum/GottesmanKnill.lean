/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Measurement

/-!
# Exact CHP stabilizer–destabilizer tableau soundness and Born-rule simulation

Umbrella module re-exporting exact computable CHP stabilizer–destabilizer tableau algebra, unitary
Heisenberg soundness, computational-basis Born-rule measurement simulation, and `T |+⟩`
non-Clifford impossibility corollaries — the algebraic/simulation half of the Gottesman–Knill
theorem ([Gottesman1998], §2–3; [AaronsonGottesman2004], §III; machine-checked
`WordRAM`/`MultiTapeTM` polynomial-time bounds are tracked in #2654) — on canonical pure-unitary
`Cslib.Quantum.Circuit` (started on `|x⟩` with final computational-basis measurement, together with
single-step post-measurement tableau updates):

* `CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau`: `2n × (2n + 1)` binary
  stabilizer–destabilizer tableaux over `𝔽₂`, exact modulo-4 `rowsum` phase tracking, the
  `Sp(2n, 𝔽₂)` validity characterization, symplectic invariance of Clifford generators, and
  computable measurement primitives (`firstAnticommutingStab`, `deterministicSign`,
  `measureUpdateRandom`). Lowering the computable CHP simulator onto canonical `WordRAM` or
  `MultiTapeTM` to establish machine-checked `O(n |C| + n²)` / `O(n |C| + n³)` running-time bounds
  (and `⊕L` membership, [AaronsonGottesman2004], Theorem 2) is tracked in #2654.
* `CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness`: canonical 8-gate
  `cliffordGateSet` (`{H, S, CNOT, X, Y, Z, CZ, SWAP}`), lossless circuit compilation, unitary
  embeddings of `PauliGroup` and `PauliRow`, exact Heisenberg conjugation soundness for all 8
  Clifford generators, and structural stabilizer soundness (`clifford_circuit_tableau_soundness`).
* `CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Measurement`: single-qubit
  measurement `{0, 1/2, 1}` dichotomy and post-measurement stabilizer soundness, sequential
  multi-qubit outcome probabilities (`tableauOutcomeProb`), the headline CHP Born-rule simulation
  theorems (`gottesman_knill_single_qubit_simulation`, `gottesman_knill_outcome_prob_exact`,
  `gottesman_knill_outcome_prob_dyadic`, `gottesman_knill_circuit_measure_eq`), and non-Clifford
  impossibility for `T |+⟩` (`tPlus_not_clifford_preparable`,
  `tPlus_marginal_not_clifford_preparable`).

## References

* [D. Gottesman, *The Heisenberg Representation of Quantum Computers*][Gottesman1998]
* [S. Aaronson and D. Gottesman, *Improved Simulation of Stabilizer Circuits*,
  Phys. Rev. A 70, 052328 (2004)][AaronsonGottesman2004]
-/
