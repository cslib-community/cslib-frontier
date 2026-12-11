/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.AffineComplexity
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

/-!
# The acyclic batched Fourier size bounds (definitions only)

This module provides **definitions only**; [OpenAI, Theorem 1.1][OpenAI2026FiniteFourier]
(`OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`) is not proved in `CslibFrontier`
(proving it here is tracked in #8463).

[OpenAI, Theorem 1.1][OpenAI2026FiniteFourier] states uniform lower and upper bounds for
independently chosen finite abelian Fourier transforms of equal order over a splitting field,
with an upper estimate at exponent parameter `ε = 1/2` linear in `1 + log₂ n`.
`Cslib.Circuits.FourierSizeBounds` packages this acyclic specialization directly in terms of
`Cslib.Circuits.linearComplexity` (minimum `Circuit.multiarySize` over fan-in-two circuits on
`affineSignature K`, which coincides over every field with the binary linear circuit gate count of
[OpenAI2026FiniteFourier]).

## Main definitions

* `Cslib.Circuits.FourierSizeBounds`: unproved hypothesis predicate for the acyclic specialization
  of [OpenAI, Theorem 1.1][OpenAI2026FiniteFourier] at `ε = 1/2` (tracked in #8463).

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits

/-- Hypothesis predicate for the acyclic estimates of [OpenAI, Theorem 1.1][OpenAI2026FiniteFourier]
at `ε = 1/2`, for one field and fixed constants (not proved in `CslibFrontier`; tracked in #8463).
Each block carries a finite abelian group, proof of invertibility of its order, a splitting root,
point and character enumerations, and a transform direction. Gate counts are measured by
`Cslib.Circuits.linearComplexity`, with all gates shared across the batch. -/
@[expose] def FourierSizeBounds (K : Type) [Field K] (c C : ℝ) : Prop :=
  ∀ {J n : ℕ} (B : Fin J → FourierBlock.{0, 0} K n), 1 ≤ J → 2 ≤ n →
    let h : ℝ := J * (n : ℝ)
    c * h * Real.sqrt (Real.logb 2 n) ≤ (linearComplexity (batchMatrix B) : ℝ) ∧
      (linearComplexity (batchMatrix B) : ℝ) ≤ C * h * (1 + Real.logb 2 n)

end Cslib.Circuits
