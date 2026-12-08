/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Primitives.PRG.LFSR
import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete
import CslibFrontier.Crypto.Primitives.PRG.NextBit

/-!
# Checked tests for concrete PRG bounds and explicit LCG attacks

Standalone private tests exercising:

1. **Next-bit guessing-advantage fixtures (`Primitives/PRG/NextBit.lean`):**
   direct `Game.coe_guessingAdvantage` / `Game.coe_succProbability` /
   `Generator.predictionAdvantage` rewrites on `LFSR.generator [true, false, true] 3 5` (`1 / 2`)
   and on the `2`-bit identity generator `idBitGen2` (`0`).
2. **LCG seed-recovery games (`Primitives/PRG/LinearCongruential/Concrete.lean`):**
   `seedSearch_eq` via `succProbability_seedRecoveryGame_seedSearch` on `⟨16, 5, 3, 2⟩`,
   `LinearCongruential.java8` recovery via `succProbability_seedRecoveryGame_of_forall` (`= 1`), the
   degenerate `w = q` (`P.q ≤ P.w`) upper bound `≤ 1 / 16` via
   `succProbability_seedRecoveryGame_le_inv_of_le`, and the `w = 0` boundary (`= 0`).
-/

-- Standalone private test module; exports no definitions or theorems.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgAttacks

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Next-bit guessing-advantage fixtures -/

example :
    (Game.guessingAdvantage ((LFSR.generator [true, false, true] 3 5).predictionExperiment 3
      (LFSR.predictor [true, false, true] 3 3)) : ℝ) = 1 / 2 := by
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability, ← Generator.predictionAdvantage]
  exact LFSR.predictionAdvantage_predictor [true, false, true] 3 (by decide)

private def idBitGen2 : PRG.Generator (BitString 2) (Fin 2 → Bool) := ⟨id⟩

private theorem idBitGen2_outputDist :
    idBitGen2.outputDist = uniformOfFintype (Fin 2 → Bool) := by
  simp [idBitGen2, Generator.outputDist, PMF.map_id]

example (i : Fin 2) (pred : PRG.Adversary (Fin i → Bool)) :
    (Game.guessingAdvantage (idBitGen2.predictionExperiment i pred) : ℝ) = 0 := by
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability, ← Generator.predictionAdvantage,
    ← Generator.advantage_predictionTest, Generator.advantage, Generator.realExperiment,
    idBitGen2_outputDist, Generator.idealExperiment, sub_self, abs_zero]

/-! ### 2. Linear congruential generator seed recovery -/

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
