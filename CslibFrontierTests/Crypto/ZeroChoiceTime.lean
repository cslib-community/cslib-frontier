/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ZeroChoiceTime

/-!
# Zero-capacity and truncated zero-link jobs

Two one-bit key generations still run at zero capacity. Their empty secrets cause no encrypted
bit calls, and the external callback sees precisely the remaining seed.
-/

namespace CslibFrontierTests.Crypto.ZeroChoiceTime

open Cslib.Crypto.Homomorphic.Leveled Turing.MultiTapeTM

private def p : ModLeveledGameParameters := .prepare ⟨3, 0, 2, 0, 1, 11⟩ 2 0

private def key (_ : ℕ) (s : List Bool) : List Bool × List Bool := (s, [])

private def enc (_ : ℕ × List Bool × Bool) (s : List Bool) := s

private def tape := [true, false, false, true]

example : (p.zeroChoiceJob [true] tape).seed = [true, false] := rfl

example : (p.zeroChoiceArg key enc [true] tape).2 = [false, true] := rfl

example : (p.zeroChoiceArg key enc [true] [true]).2 = [] := rfl

example (f : (ℕ × List Bool × Bool) × List Bool → ℕ) :
    let j := p.zeroChoiceJob [true] tape
    j.zeroLinkMax (j.zeroKeys key) f = 0 := by
  change listMax _ _ = 0
  rfl

end CslibFrontierTests.Crypto.ZeroChoiceTime
