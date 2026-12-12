/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset

/-!
# Squarefree coefficients on the Boolean cube

Coefficients are indexed by subsets of a finite coordinate type, including the empty set.
The values at Boolean inputs are used both for partitions of unity and their dual witnesses.
-/

public section

namespace Cslib.Communication.Lifting

/-- Evaluate squarefree coefficients at a Boolean input interpreted as zeros and ones. -/
@[expose] def evalMultilinear {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring F]
    (c : Finset ι → F) (z : ι → Bool) : F :=
  ∑ S : Finset ι, c S * ∏ j ∈ S, (if z j then (1 : F) else 0)

end Cslib.Communication.Lifting
