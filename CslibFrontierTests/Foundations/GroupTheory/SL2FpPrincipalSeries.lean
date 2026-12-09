/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.SL2FpPrincipalSeries

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.SL2FpPrincipalSeries`

Concrete checks for the quadratic principal series of `SL₂(𝔽_p)` for `p ≡ 3 (mod 4)`.
-/

public section

namespace CslibFrontierTests.SL2FpPrincipalSeries

open Cslib.GroupTheory

example : ∃ (A B : SL2ZMod 3), A * B * A⁻¹ * B⁻¹ = -1 := by
  use ⟨!![0, -1; 1, 0], by decide⟩
  use ⟨!![1, 1; 1, 2], by decide⟩
  decide

end CslibFrontierTests.SL2FpPrincipalSeries
