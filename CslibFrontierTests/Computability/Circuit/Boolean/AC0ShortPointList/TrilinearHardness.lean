/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness

/-!
# Tests for `AC0ShortPointList.TrilinearHardness`

Concrete witnesses exercising `trilinearSum`, `goldreichTal` (including cancellations mod 2 and
trailing-bit boundaries), `diffMult`, `freeX`, `freeY`, and `card_free_eq_add_freeX_freeY`.
-/

public section

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.TrilinearHardness

open Cslib.BitString Cslib.Circuits.Boolean.AC0ShortPointList Finset

-- Single active term `z_0 x_0 y_0 = 1`.
example : trilinearSum 2 ![true, false] ![true, false] ![true, false, false, false] = 1 := rfl

-- Cancellation mod 2: `z_1 (x_0 y_1 + x_1 y_0) = 1 + 1 = 0` in `ZMod 2`.
example : trilinearSum 2 ![true, true] ![true, true] ![false, true, false, false] = 0 := rfl

-- Nonzero cancellation-free evaluation on `a = 2`: `z_2 x_1 y_1 = 1`.
example : trilinearSum 2 ![false, true] ![false, true] ![false, false, true, false] = 1 := rfl

-- `goldreichTal` on `n = 8` (`a = 2`): evaluates `T_2` with both `true` and `false` witnesses,
-- and on `n = 5` (`a = 1`, trailing bit ignored).
example :
    goldreichTal 8 ![true, true, true, true, false, true, false, false] = false ∧
    goldreichTal 8 ![false, true, false, true, false, false, true, false] = true ∧
    goldreichTal 5 ![true, true, true, false, false] =
      goldreichTal 5 ![true, true, true, false, true] := by
  decide

-- Concrete difference multiplicity check: on `{0, 1, 3} ⊆ Fin 4`, shift `Δ = 1` hits `{0}` (1)
-- and shift `Δ = 2` hits `{1}` (1), while shift `Δ = 3` hits `{0}` (1).
example :
    let Jy : Finset (Fin 4) := {0, 1, 3}
    diffMult Jy 1 = 1 ∧ diffMult Jy 2 = 1 ∧ diffMult Jy 3 = 1 := by
  decide

-- Free-coordinate splitting `card_free_eq_add_freeX_freeY` on a concrete restriction of `Fin 4`.
example :
    let ρ : PartialAssignment (Fin (2 * 2)) := ![none, some true, none, none]
    #(freeX ρ) = 1 ∧ #(freeY ρ) = 2 ∧ #ρ.free = #(freeX ρ) + #(freeY ρ) := by
  intro ρ
  exact ⟨by decide, by decide, card_free_eq_add_freeX_freeY ρ⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.TrilinearHardness
