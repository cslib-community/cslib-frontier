/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Checked tests for `LinearCongruential.Concrete` seed-recovery games

Standalone private tests exercising
`CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete`:
`LinearCongruential.java8` recovery via `succProbability_seedRecoveryGame_of_forall` (`= 1`),
losing guesses in the `0 < w < q` branch on `⟨16, 5, 3, 2⟩` (`= 1 / 16` for an in-range
constant guess and `= 0` for an out-of-range guess), the degenerate `w = q` (`P.q ≤ P.w`) upper
bound `≤ 1 / 16` and exact in-range constant probability `= 1 / 16`, and the `w = 0` boundary
(`= 0`).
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

private theorem succProbability_seedRecoveryGame_const_zero (P : PRG.LinearCongruential)
    [NeZero P.q] (hw : 0 < P.w) :
    Game.succProbability (LinearCongruential.seedRecoveryGame P fun _ => 0) = (P.q : ℝ≥0)⁻¹ := by
  have htrue : (LinearCongruential.seedRecoveryGame P fun _ => 0) true = (P.q : ENNReal)⁻¹ := by
    have hdec (s : Fin P.q) :
        @decide ((0 : ℕ) = s.val) (Classical.propDecidable _) = decide ((0 : Fin P.q) = s) := by
      simp [Fin.ext_iff]
    simp only [LinearCongruential.seedRecoveryGame, hw, ↓reduceIte,
      Cslib.Probability.DistributionalSearchProblem.experiment_pure, ← PMF.bind_pure_comp,
      Function.comp_def, hdec]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : Fin P.q),
      Fintype.card_fin]
  simp [Game.succProbability, htrue]

example :
    Game.succProbability (LinearCongruential.seedRecoveryGame p16Half fun _ => 0) = 1 / 16 := by
  simpa [p16Half] using succProbability_seedRecoveryGame_const_zero p16Half (by decide)

example :
    Game.succProbability (LinearCongruential.seedRecoveryGame p16Half fun _ => 16) = 0 := by
  have hzero : LinearCongruential.seedRecoveryGame p16Half (fun _ => 16) = PMF.pure false := by
    simp only [LinearCongruential.seedRecoveryGame, show 0 < p16Half.w by decide, ↓reduceIte,
      Cslib.Probability.DistributionalSearchProblem.experiment_pure]
    exact (congrArg (PMF.map · (Cslib.Probability.PMF.uniformOfFintype (Fin p16Half.q)))
      (funext fun s => @decide_eq_false _ (Classical.propDecidable _)
        (Nat.ne_of_gt s.isLt))).trans (PMF.map_const _ _)
  simp [Game.succProbability, hzero]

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

example :
    Game.succProbability (LinearCongruential.seedRecoveryGame p16Deg fun _ => 0) = 1 / 16 := by
  simpa [p16Deg] using succProbability_seedRecoveryGame_const_zero p16Deg (by decide)

example (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (LinearCongruential.seedRecoveryGame p1ZeroW A) = 0 := by
  simp [LinearCongruential.seedRecoveryGame, p1ZeroW, Game.succProbability]

end CslibFrontierTests.Crypto.ConcretePrgAttacks
