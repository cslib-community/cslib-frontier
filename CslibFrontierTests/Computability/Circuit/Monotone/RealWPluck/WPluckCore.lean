/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.WPluckCore`

Concrete checks for `isUnspread_empty`, `pruneFamily`, and elementary `WPluck` definitions.
-/

public section

namespace CslibFrontierTests.RealWPluckWPluckCore

open Cslib.Circuits.Monotone.RealWPluck

/-- `isUnspread_empty` holds for any positive real `r`. -/
example : IsUnspread (2 : ℝ) 3 (∅ : Finset (Finset (Fin 2))) :=
  isUnspread_empty (by norm_num)

/-- `pruneFamily` on an empty family returns the empty family. -/
example : (pruneFamily (U := Fin 2)
    { dom := {∅}, empty_mem := Finset.mem_singleton.mpr rfl,
      weight := fun _ => 0 }).dom.card = 1 := by
  rfl

end CslibFrontierTests.RealWPluckWPluckCore
