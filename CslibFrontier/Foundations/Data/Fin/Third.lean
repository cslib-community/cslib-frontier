/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fin/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Basic

/-!
# The remaining element of `Fin 3`

`Fin.third` is the additive complement of two elements. For distinct inputs it differs from both.
-/

public section

namespace Fin

/-- The additive complement of two elements of `Fin 3`. For distinct inputs it is the third
element. -/
@[expose] def third (a b : Fin 3) : Fin 3 := -(a + b)

/-- For distinct inputs, the third element differs from the left input. -/
theorem third_ne_left : ∀ {a b : Fin 3}, a ≠ b → third a b ≠ a := by decide

/-- For distinct inputs, the third element differs from the right input. -/
theorem third_ne_right : ∀ {a b : Fin 3}, a ≠ b → third a b ≠ b := by decide

end Fin
