/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Compression

/-! A vertex with a self-loop has room for one exterior bit. The loop consumes two incidences
and contributes one internal wire to volume. -/

set_option linter.privateModule false

open Cslib.Circuits.Frontier

private def loopWithLegs (I : Type) [Finite I] : OpenBitNetwork ℕ I Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ _ _ := 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ _ := rfl

example : (loopWithLegs Unit).Trivalent ∧ (loopWithLegs Unit).size = 2 ∧
    (loopWithLegs Unit).volume = 3 ∧ ¬ (loopWithLegs Bool).Trivalent := by
  simp [loopWithLegs, OpenBitNetwork.Trivalent, OpenBitNetwork.size, OpenBitNetwork.volume,
    Nat.card_eq_fintype_card]
