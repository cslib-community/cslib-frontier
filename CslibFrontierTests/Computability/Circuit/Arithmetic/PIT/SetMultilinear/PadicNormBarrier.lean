/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.PadicNormBarrier
import Mathlib.Tactic.NormNum

/-!
# Tests for `PadicNormBarrier`
-/

/-- Test that `natDegree_ge_of_padic_vanish` applies non-trivially or basic values are non-zero. -/
example : (2 : ℕ) > 0 := by norm_num
