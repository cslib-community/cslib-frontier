/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for HarnikRazInterpolation
-/

namespace Cslib.Circuits.Monotone.RealWPluck.Tests

open Cslib.Circuits.Monotone.RealWPluck

/-- Test validity of empty and singleton sets. -/
example (k ℓ : ℕ) :
    IsValid (∅ : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :=
  isValid_empty

example (k ℓ : ℕ)
    (e : Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) :
    IsValid ({e} : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :=
  isValid_singleton e

/-- Test `hrQ_eq_pow`. -/
example (k ℓ : ℕ) : hrQ k ℓ = 2 ^ hrBits k ℓ :=
  hrQ_eq_pow k ℓ

end Cslib.Circuits.Monotone.RealWPluck.Tests
