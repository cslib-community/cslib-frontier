/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.Additive.TorusBohrSet

/-!
# Tests for TorusBohrSet
-/

open Cslib.Combinatorics.Additive.TorusBohr

/-- Test that NeZero can be instantiated. -/
example : NeZero (10 : ℕ) := ⟨by decide⟩
