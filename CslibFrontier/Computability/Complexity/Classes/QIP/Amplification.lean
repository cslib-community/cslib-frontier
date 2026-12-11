/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.ParallelRepeat
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.Soundness

/-!
# Single-Instance Finite-Dimensional 3-Message QIP Parallel Repetition

Umbrella module re-exporting the 3-message quantum interactive proof parallel-repetition
constructions, completeness, soundness, and error-amplification theorems.

Single-instance finite-dimensional step toward uniform `QIP(3, 1, b) ⊆ QIP(3, 1, b ^ k)`
(#12378); this module does not prove the uniform complexity-class amplification theorem of
[KitaevWatrous2000] Theorem 6 or [Watrous2008] Theorem 12 over `UniformInteractiveVerifier` /
`Cslib.Complexity.QIP`.

For an arbitrary fixed 3-message finite-dimensional verifier `V` (arbitrary unitaries, no gate set
or uniformity), running `k` independent copies in parallel and accepting iff all `k` copies accept
(`Cslib.Quantum.parallelRepeatVerifier`) remains a 3-message protocol, preserves perfect
completeness `1`, and drives soundness exponentially to `s ^ k` against arbitrary entangled
finite-dimensional provers.

## Module layout

* `CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/ParallelRepeat.lean`:
  `parallelRepeatVerifier`, `parallelRepeatProver`, Kronecker-power operator monotonicity, and
  exact product completeness.
* `CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/PrimalChannels.lean`:
  quadratic-form helpers, 3-message verifier channels, accepting density matrices, and the Uhlmann
  primal SDP feasibility bound.
* `CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/DualCertificate.lean`:
  compactness/convexity of the SDP sets, Riesz representation, Hahn–Banach separation, and
  single-copy strictly positive definite dual certificates `QIP3DualCertificate`.
* `CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/Soundness.lean`:
  Kronecker lifting of dual certificates, weak duality, exact `s ^ k` soundness, and arbitrary
  error amplification.

## Main definitions

* `Cslib.Quantum.parallelRepeatVerifier`: `k`-fold parallel AND repetition of a 3-message verifier.
* `Cslib.Quantum.parallelRepeatProver`: `k`-fold tensor product of a 3-message unitary prover.

## Main results

* `Cslib.Quantum.acceptProb_parallelRepeatProver`: exact product acceptance probability
  `P.acceptProb ^ k` for `parallelRepeatProver P k`.
* `Cslib.Quantum.qip3_parallel_completeness`, `Cslib.Quantum.qip3_parallel_perfect_completeness`:
  `k`-fold parallel repetition achieves completeness at least `c ^ k` (preserving perfect
  completeness `1`).
* `Cslib.Quantum.qip3_parallel_soundness`: `k`-fold parallel repetition achieves soundness at most
  `s ^ k` against arbitrary entangled provers.
* `Cslib.Quantum.qip3_parallel_amplification_arbitrary`: a single verifier-independent repetition
  count `k` driving arbitrary soundness `s < 1` below any `ε > 0` while preserving perfect
  completeness `1`.

## Implementation notes

`DualCertificate.lean` is imported privately by `Soundness.lean`, so importing this umbrella
re-exports the parallel-repetition definitions, completeness, soundness, and amplification API
without pulling Hahn–Banach separation machinery into downstream callers' public interfaces.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/
