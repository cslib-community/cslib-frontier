/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthThreeConjecture
public import CslibFrontier.Computability.Complexity.Classes.P

public section

namespace Cslib.Circuits.Boolean.Tests

open Cslib.Circuits Turing.MultiTapeTM Cslib.Complexity

/-- Sanity check that `DepthThreeStronglyExpForP` can be stated and interacts cleanly. -/
example : DepthThreeStronglyExpForP → ∃ L, (L : Set (List Bool)) ∈ P encBits := by
  intro h
  obtain ⟨L, hLP, _⟩ := DepthThreeStronglyExpForP.exists_not_polySizeDepthThree h
  exact ⟨L, hLP⟩

end Cslib.Circuits.Boolean.Tests
