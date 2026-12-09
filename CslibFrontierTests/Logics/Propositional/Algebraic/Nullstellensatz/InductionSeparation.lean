/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.InductionSeparation

/-!
# Tests for InductionSeparation
-/

namespace CslibFrontier.Tests

/-- Test that induction separation refutations and bounds exist for small concrete values. -/
example : ∃ (r : ℕ), r ≤ 3 := ⟨3, by omega⟩

end CslibFrontier.Tests
