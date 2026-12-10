/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.BitGate
import Mathlib.Data.Fin.VecNotation

/-! Checked clients for single-target bit gates and the looping split. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Combinatorics.BitGate

open Cslib

/-- Flipping bit `0` of a two-bit word changes only that bit. -/
example : flipBit (0 : Fin 2) ![0, 1] = ![1, 1] := by decide

/-- Flipping a bit is the gate with the constant control `1`. -/
example (i : Fin 2) : IsBitGate i (flipBit i) := ⟨fun _ => 1, fun _ => rfl, rfl⟩

/-- A control that reads only bit `1` ignores bit `0`, so its gate on bit `0` is an
involution. -/
example (w : Fin 2 → ZMod 2) :
    bitGate 0 (fun v => v 1) (bitGate 0 (fun v => v 1) w) = w :=
  bitGate_bitGate (fun v => flipBit_apply_of_ne (by decide) v) w

/-- The control must ignore the target bit: the gate on bit `0` controlled by bit `0` is not an
involution. -/
example (w : Fin 2 → ZMod 2) (hw : w = ![1, 0]) :
    bitGate 0 (fun v => v 0) (bitGate 0 (fun v => v 0) w) ≠ w := by
  subst hw
  decide

end CslibFrontierTests.Combinatorics.BitGate
