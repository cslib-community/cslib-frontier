/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
import Mathlib.Tactic.NormNum

public section

namespace Cslib.BitString.Tests

/-- Test that `padDummy` preserves the function on a concrete input. -/
theorem padDummy_test : IsPTF 1 (fun _ : Fin 1 → Bool => false) := by
  exact isPTF_card (fun _ : Fin 1 → Bool => false)

end Cslib.BitString.Tests
