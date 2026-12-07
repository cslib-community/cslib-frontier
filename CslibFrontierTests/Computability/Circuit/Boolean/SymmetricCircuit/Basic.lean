/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.Basic

/-!
# Tests for Symmetric Circuits Basic
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.Basic

open Cslib.Circuits.Boolean.SymmetricCircuit
open FirstOrder

/-- Smoke test that `RelCircuit.IsAut` can be constructed for the identity permutation. -/
example (L : Language) (n : ℕ) (C : RelCircuit L n) : C.IsAut 1 1 := by
  exact RelCircuit.isAut_one C

end CslibFrontierTests.Computability.Circuit.Boolean.SymmetricCircuit.Basic
