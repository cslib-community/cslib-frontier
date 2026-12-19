/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Profile
public import CslibFrontier.Computability.Probabilistic.ControlTime.Stages

/-!
# Finite-control timed composition and polynomial envelopes

Re-exports the finite-control profile primitives (`ControlTime.Profile`) and higher-level stage
composition combinators (`ControlTime.Stages`) extending `Cslib.Probability.ComputesInControlTimeOn`
(`CslibFrontier.Computability.Probabilistic.ControlTime`) so concrete reductions explicitly track
tape counts, control-state cardinalities, and halting step schedules (`#5285`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/
