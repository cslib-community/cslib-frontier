/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
import CslibFrontier.Crypto.Game.StageControl
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRG.LFSR
import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import Mathlib.Tactic.NormNum

/-!
# Checked tests for concrete PRG bounds and explicit LFSR/LCG attacks

Standalone private tests exercising:

1. **Next-bit guessing-advantage bridge (`Primitives/PRG/NextBit.lean`):**
   `Generator.guessingAdvantage_predictionExperiment_eq` on `LFSR.generator [true, false, true] 3 5`
   (`1 / 2`) and on the 2-bit identity generator (`0`).
2. **Single-stage finite-control concrete budgets (`Crypto/Game/StageControl.lean`):**
   `Game.WithinControlTimeUpTo.mono`, `Game.not_withinControlTimeUpTo_zero_states`, uniform
   `IsPPT` schedule extraction (`Game.exists_polyControlSchedule_of_isPPT`), and
   concrete-to-asymptotic recovery (`Game.indistinguishable_of_withinControlTimeUpTo`).
3. **LFSR word-level concrete attack (`Computational/PseudorandomGenerator/LFSR.lean`):**
   exact `1 / 2` advantage of `rerunDistinguisher` (`LFSR.advantage_prg_rerunDistinguisher`) and
   `Game.WithinControlTimeUpTo encBool lenPlus1` refutation
   (`LFSR.not_indistinguishableWithin_wordGenerator`) against the description-size-aware error
   surface `fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n`.
4. **LCG seed-recovery games (`Primitives/PRG/LinearCongruential/Concrete.lean`):**
   `seedSearch_eq` via `succProbability_seedRecoveryGame_seedSearch` on `⟨16, 5, 3, 2⟩`,
   `LinearCongruential.java8` recovery via `succProbability_seedRecoveryGame_of_forall` (`= 1`), the
   degenerate `w = q` (`P.q ≤ P.w`) upper bound `≤ 1 / 16` via
   `succProbability_seedRecoveryGame_le_inv_of_le`, and the `w = 0` boundary (`= 0`).
-/

-- Standalone private test module; exports no definitions or theorems.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgAttacks

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Next-bit guessing-advantage bridge -/

example :
    (Game.guessingAdvantage ((LFSR.generator [true, false, true] 3 5).predictionExperiment 3
      (LFSR.predictor [true, false, true] 3 3)) : ℝ) = 1 / 2 := by
  rw [Generator.guessingAdvantage_predictionExperiment_eq]
  exact LFSR.predictionAdvantage_predictor [true, false, true] 3 (by decide)

private def idBitGen2 : PRG.Generator (BitString 2) (Fin 2 → Bool) := ⟨id⟩

private theorem idBitGen2_outputDist :
    idBitGen2.outputDist = uniformOfFintype (Fin 2 → Bool) := by
  simp [idBitGen2, Generator.outputDist, PMF.map_id]

example (i : Fin 2) (pred : PRG.Adversary (Fin i → Bool)) :
    (Game.guessingAdvantage (idBitGen2.predictionExperiment i pred) : ℝ) = 0 := by
  rw [Generator.guessingAdvantage_predictionExperiment_eq, ← Generator.advantage_predictionTest,
    Generator.advantage, Generator.realExperiment, idBitGen2_outputDist,
    Generator.idealExperiment, sub_self, abs_zero]

/-! ### 2. Word-level LFSR and `Game.WithinControlTimeUpTo` checks -/

private def tapsConst (_ : ℕ) : List Bool := [true, false, true]

private def lenPlus1 (n : ℕ) : ℕ := n + 1

private theorem hlenPlus1_poly : PolynomiallyBounded lenPlus1 := by
  unfold lenPlus1
  exact PolynomiallyBounded.id.add (.const 1)

private theorem hg_tapsConst :
    ComputableInPolyTime (LFSR.wordGenerator tapsConst lenPlus1) encBits encBits := by
  have htaps : ComputableInPolyTime tapsConst encUnary encBits := by
    unfold tapsConst
    exact ComputableInPolyTime.const [true, false, true]
  have hlen : ComputableInPolyTime lenPlus1 encUnary encUnary := by
    unfold lenPlus1
    fun_prop
  exact LFSR.computableInPolyTime_wordGenerator htaps hlen

example :
    Game.advantage
      (ProbComp.eval
        (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1)
          (LFSR.rerunDistinguisher tapsConst lenPlus1) 2))
      (ProbComp.eval
        (prgIdealGame lenPlus1 (LFSR.rerunDistinguisher tapsConst lenPlus1) 2)) = 1 / 2 :=
  LFSR.advantage_prg_rerunDistinguisher tapsConst (n := 2) (by decide)

example :
    ¬ Game.WithinControlTimeUpTo encBool lenPlus1 0 ⟨1, 0, 10⟩
      (LFSR.rerunDistinguisher tapsConst lenPlus1) :=
  Game.not_withinControlTimeUpTo_zero_states

example :
    ∃ budget : ℕ → StageControlBudget,
      Game.IsPolynomialStageSchedule budget ∧
      ∀ n, Game.WithinControlTimeUpTo encBool lenPlus1 n
        ⟨(budget n).tapes + 1, (budget n).states + 1, (budget n).steps + 1⟩
        (LFSR.rerunDistinguisher tapsConst lenPlus1) := by
  obtain ⟨budget, hpoly, hw⟩ := Game.exists_polyControlSchedule_of_isPPT
    (LFSR.isPPT_rerunDistinguisher hg_tapsConst) hlenPlus1_poly
  exact ⟨budget, hpoly, fun n => (hw n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩⟩

example :
    Game.Indistinguishable
      (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
      (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
      (IsPPT encBool) :=
  Game.indistinguishable_of_withinControlTimeUpTo hlenPlus1_poly
    (Game.IndistinguishableWithin.refl _ _) fun _ _ d => by simp

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinControlTimeUpTo encBool lenPlus1)
        (fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n) := by
  refine LFSR.not_indistinguishableWithin_wordGenerator hg_tapsConst
    fun tapes states T hT => ?_
  have hbound : PolynomiallyBounded (fun n => states * 3 ^ tapes + T n) :=
    (PolynomiallyBounded.const (states * 3 ^ tapes)).add hT
  have hneg :
      Filter.Tendsto (fun n => (((states * 3 ^ tapes + T n : ℕ) : ℝ≥0) / 2 ^ n : ℝ))
        Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, zero_mul] using
      (negligible_iff_coe.mp hbound.negligible_div_two_pow 0)
  obtain ⟨n, hn⟩ := (hneg.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  refine ⟨n, Nat.lt_succ_self n, ?_⟩
  exact_mod_cast hn

/-! ### 3. Linear congruential generator seed recovery -/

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
