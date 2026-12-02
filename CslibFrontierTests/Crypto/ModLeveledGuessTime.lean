/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessBounds

/-! # Resource witnesses for the modular guessing branches -/

namespace Cslib.Crypto.Homomorphic.Leveled

open ModLeveledGuessInput

private def parameters := ModLeveledGameParameters.prepare ⟨1, 1, 1, 2, 1, 1⟩ 1 1

private def input (state : List Bool) : ModLeveledGuessInput :=
  (parameters, state, [true], [true, false, true, false])

private def probeEncrypt (_ : ℕ × List Bool × Bool) (_ : List Bool) := [false]

private def excess (x : ModLeveledGuessInput) : ℕ :=
  cost (fun _ => 2) (fun _ => 5) (fun p => 10 + p.2.length)
    (fun bit p => (if bit then 20 else 30) + p.2.2.2.length) probeEncrypt x -
      (encModLeveledGuessReplay x).length

-- With a padding tag the saved word is never decoded. The zero-link case passes one guess bit.
example : excess (input [true, true, false]) = 0 ∧
    excess (input [true, false, false]) = 11 := by decide +kernel

-- A rejected encrypted-link coordinate pays for decoding, then omits both splice and callback.
example : excess (input (false :: true :: Scheme.rejectLinkState)) = 2 := by decide +kernel

-- Two allocated positions and a one-bit primitive leave three bits for the matching game.
example :
    let saved := Scheme.activeLinkState [] ([false], [true, true]) [true] [] 0
    excess (input (false :: false :: saved)) = 40 ∧
      excess (input (false :: true :: saved)) = 30 := by decide +kernel

end Cslib.Crypto.Homomorphic.Leveled
