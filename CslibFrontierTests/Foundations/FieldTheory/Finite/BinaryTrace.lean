/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryTrace

/-! # Tests for binary trace and Walsh-Hadamard duality -/

public section

namespace CslibFrontierTests.BinaryTrace

open Cslib.FieldTheory

example : zmod2Sign (0 : ZMod 2) = 1 := rfl
example : zmod2Sign (1 : ZMod 2) = -1 := rfl

example (b : ZMod 2) : zmod2Sign b ^ 2 = 1 := zmod2Sign_sq b

end CslibFrontierTests.BinaryTrace
