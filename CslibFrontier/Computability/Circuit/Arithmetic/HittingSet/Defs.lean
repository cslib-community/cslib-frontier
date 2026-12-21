/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Fooling.LowDegreeHSG.HittingSet

/-!
# Hitting sets

Re-exports `Cslib.Circuits.Arithmetic.IsHittingSet` and
`Cslib.Circuits.Arithmetic.IsHittingSet.mono` from
`CslibFrontier/Probability/Fooling/LowDegreeHSG/HittingSet.lean` so that both the low-degree
polynomial hitting-set generators under `Probability` and the arithmetic-circuit identity-testing
modules under `Computability` share the same core definition without a reverse-layering import.

## Main definitions

* `Cslib.Circuits.Arithmetic.IsHittingSet`: `H` hits every nonzero polynomial of `𝒞`.

## Main results

* `IsHittingSet.mono`: a larger set hits a smaller class.
-/
