/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Tests for `QuasiPolyBound`

A product of a constant and a power of a bounded number is bounded, and the bound is raised by
`QuasiPolyBound.mono`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Nat.QuasiPolyBound

open Cslib

/-- `7 * x ^ 2 + 3` is below `2 ^ u ^ e` for a suitable `e`, when `x` is. -/
example {u x e : ℕ} (hu : 2 ≤ u) (hx : QuasiPolyBound u x e) :
    ∃ e', QuasiPolyBound u (7 * x ^ 2 + 3) e' :=
  ⟨_, (((QuasiPolyBound.const hu 7).mul hu (hx.pow hu 2)).add hu (QuasiPolyBound.const hu 3))⟩

/-- Raising the exponent preserves a bound. -/
example {u a : ℕ} (hu : 2 ≤ u) (h : QuasiPolyBound u a 2) : QuasiPolyBound u a 5 :=
  h.mono hu (by norm_num)

/-- A bound of the form `c * 2 ^ u ^ e` is a bound of degree `e + c`. -/
example {u a : ℕ} (hu : 2 ≤ u) (h : a ≤ 3 * 2 ^ u ^ 4) : QuasiPolyBound u a 7 :=
  QuasiPolyBound.of_le_mul hu h

end CslibFrontierTests.Foundations.Data.Nat.QuasiPolyBound
