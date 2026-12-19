/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Init
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Swap
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.PhaseGap
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Spectrum
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Decomposition
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Jordan
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Reversible

/-!
# Szegedy Quantum Walk

Barrel re-exporting the focused submodules under `SzegedyWalk/` formalizing Szegedy's single-chain
(`Q = P`) discrete-time quantum walk on a finite Markov chain `P : Cslib.Probability.MarkovChain V`:

* `SzegedyWalk.Init`: domain simp attribute `szegedy_simps`.
* `SzegedyWalk.Swap`: register swap involution `szegedySwap` and orthogonal inert swap splitting
  `szegedyInertPos` / `szegedyInertNeg`.
* `SzegedyWalk.PhaseGap`: sharp trigonometric phase-gap bounds, unit-circle chordal distances, and
  abstract eigenphase quadratic gap amplification.
* `SzegedyWalk.Spectrum`: core operators (`transitionMatrix`, `discriminant`, `discriminantC`,
  `szegedyIsometryA`/`B`, `szegedyProjA`/`B`, `szegedyRefA`/`B`, `szegedyStep`, `szegedyWalk`),
  operator algebra (`szegedy_simps`), discriminant bound `|μ| ≤ 1`, forward spectral mapping, and
  converse spectral exhaustion.
* `SzegedyWalk.Decomposition`: orthogonal invariant-block decomposition (`szegedyEigenbasis`,
  `invBlock`, `busyOrth`, `decompBlock`), completeness, invariance, eigenvector splitting, and inert
  swap-symmetry projections.
* `SzegedyWalk.Jordan`: `λ = ±1` eigenspace characterizations, 2D Jordan plane rotations,
  `ProjectorPair` / Marriott–Watrous alternating-measurement bridge, and block geometry.
* `SzegedyWalk.Reversible`: walk-level quadratic phase-gap amplification, reversible `D_π^{1/2}`
  similarity, lazy-chain and simple-graph random-walk / Cheeger conductance bridges, and two-state
  tightness and asymptotic quadratic separation witnesses.

## References

- M. Szegedy, *Quantum Speed-Up of Markov Chain Based Algorithms*, FOCS 2004, pp. 32–41.
- F. Magniez, A. Nayak, J. Roland, M. Santha, *Search via Quantum Walk*, SIAM J. Comput. 40, 2011.
-/
