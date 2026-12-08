/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete

/-!
# Checked tests for `LinearCongruential.Concrete` seed-recovery games

Standalone private tests exercising
`CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete`:
`seedSearch_eq` via `succProbability_seedRecoveryGame_seedSearch` on `⟨16, 5, 3, 2⟩`,
`LinearCongruential.java8` recovery via `succProbability_seedRecoveryGame_of_forall` (`= 1`), the
degenerate `w = q` (`P.q ≤ P.w`) upper bound `≤ 1 / 16` via
`succProbability_seedRecoveryGame_le_inv_of_le`, and the `w = 0` boundary (`= 0`).
-/

-- Standalone private test module; exports no definitions or theorems.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgAttacks

open Cslib Cslib.Crypto Cslib.Crypto.PRG
open scoped NNReal

/-! ### Linear congruential generator seed recovery -/

private def p16Half : PRG.LinearCongruential := ⟨16, 5, 3, 2⟩

private def p16Deg : PRG.LinearCongruential := ⟨16, 5, 3, 16⟩

private def p1ZeroW : PRG.LinearCongruential := ⟨1, 0, 0, 0⟩

local instance : NeZero p16Half.q := ⟨by decide⟩
local instance : NeZero p16Deg.q := ⟨by decide⟩
local instance : NeZero p1ZeroW.q := ⟨by decide⟩
local instance : NeZero LinearCongruential.java8.q := ⟨by decide⟩

private theorem hshort_p16Half :
    ∀ d d' : ℤ, |d| < p16Half.w → |d'| < p16Half.w →
      (p16Half.q : ℤ) ∣ p16Half.a * d - d' → d = 0 := by
  rintro d d' hd hd' ⟨k, hk⟩
  simp only [p16Half, Nat.cast_ofNat, abs_lt] at hd hd' hk
  omega

example :
    Game.succProbability
      (LinearCongruential.seedRecoveryGame p16Half
        fun (r₁, r₂, r₃) => p16Half.seedSearch r₁ r₂ r₃) = 1 :=
  LinearCongruential.succProbability_seedRecoveryGame_seedSearch p16Half (by decide) hshort_p16Half

example :
    Game.succProbability
      (LinearCongruential.seedRecoveryGame LinearCongruential.java8
        fun (r₁, r₂, r₃) => LinearCongruential.java8.seedSearch r₁ r₂ r₃) = 1 :=
  LinearCongruential.succProbability_seedRecoveryGame_of_forall LinearCongruential.java8
    (by decide) fun hs => LinearCongruential.seedSearch_java8 hs

example (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (LinearCongruential.seedRecoveryGame p16Deg A) ≤ 1 / 16 := by
  simpa [p16Deg] using
    LinearCongruential.succProbability_seedRecoveryGame_le_inv_of_le p16Deg (by decide) A

example (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (LinearCongruential.seedRecoveryGame p1ZeroW A) = 0 := by
  simp [LinearCongruential.seedRecoveryGame, p1ZeroW, Game.succProbability]

end CslibFrontierTests.Crypto.ConcretePrgAttacks
