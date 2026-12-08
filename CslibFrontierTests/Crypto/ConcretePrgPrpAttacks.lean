/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
import CslibFrontier.Crypto.Computational.PseudorandomPermutation.BirthdayAttack
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRG.LFSR
import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Checked tests for concrete PRG/PRP bounds, LFSR/LCG attacks, and birthday refutations

Standalone private tests exercising the concrete declarations added or updated by PR #11211:

1. **Next-bit guessing-advantage bridge (`Primitives/PRG/NextBit.lean`):**
   `Generator.guessingAdvantage_predictionExperiment_eq` on `LFSR.generator [true, false, true] 3 5`
   (`1 / 2`) and on the 2-bit identity generator (`0`).
2. **LFSR word-level concrete attack (`Computational/PseudorandomGenerator/LFSR.lean`):**
   exact `1 / 2` advantage of `rerunDistinguisher` (`advantage_prg_rerunDistinguisher`) and
   `Game.WithinTimeUpTo encBool lenPlus1` refutations (`not_indistinguishableWithin_wordGenerator`)
   against both constant `1 / 4` and realistic `t / 2 ^ n` error surfaces.
3. **LCG seed-recovery games (`Primitives/PRG/LinearCongruential/Concrete.lean`):**
   `seedSearch_eq` via `succProbability_seedRecoveryGame_seedSearch` on `⟨16, 5, 3, 2⟩`, direct
   instantiation of `succProbability_seedRecoveryGame_of_forall` and
   `not_succWithin_seedRecoveryGame` on `LinearCongruential.java8` (`1 / 2 < 1`), and the
   degenerate `w = q` (`P.q ≤ P.w`) upper bound `≤ 1 / 16` via
   `succProbability_seedRecoveryGame_le_inv_of_le`.
4. **Word-level PRP/PRF switching and birthday attack (`PseudorandomPermutation*.lean`):**
   `indistinguishableWithin_prpIdealGame_prfIdealGame` at `(n = 4, q = 8)` (`≤ 7 / 64`) and
   `not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday` refuting `ε = 1 / 3` on a
   growing-block cipher at `blockLen 1 = 3, Q = 4` (`min (12 / 32) 0.63 = 3 / 8`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgPrpAttacks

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

/-! ### 2. Word-level LFSR `WithinTimeUpTo` concrete refutations -/

private def tapsConst (_ : ℕ) : List Bool := [true, false, true]

private def lenPlus1 (n : ℕ) : ℕ := n + 1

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
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinTimeUpTo encBool lenPlus1) (fun _ _ => 1 / 4) :=
  LFSR.not_indistinguishableWithin_wordGenerator hg_tapsConst fun _ _ =>
    ⟨0, by decide, by norm_num⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinTimeUpTo encBool lenPlus1) (fun n t => (t : ℝ≥0) / 2 ^ n) := by
  refine LFSR.not_indistinguishableWithin_wordGenerator hg_tapsConst fun T hT => ?_
  have hneg : Filter.Tendsto (fun n => ((T n : ℝ≥0) / 2 ^ n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, zero_mul] using
      (negligible_iff_coe.mp hT.negligible_div_two_pow 0)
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

example :
    ¬ Game.SuccWithin
        (fun A m =>
          LinearCongruential.seedRecoveryGame ((fun _ => LinearCongruential.java8) m) (A m))
        (fun _ (bound : ℕ) (A : ℕ → ℕ × ℕ × ℕ → ℕ) =>
          ∀ s < LinearCongruential.java8.q,
            A 0 (s / LinearCongruential.java8.w,
              LinearCongruential.java8.next s / LinearCongruential.java8.w,
              LinearCongruential.java8.next (LinearCongruential.java8.next s) /
                LinearCongruential.java8.w) < bound)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine LinearCongruential.not_succWithin_seedRecoveryGame (fun _ => LinearCongruential.java8)
    (n := 0) (r := LinearCongruential.java8.q)
    (A := fun _ (r₁, r₂, r₃) => LinearCongruential.java8.seedSearch r₁ r₂ r₃) ?_ (by decide)
    (fun hs => LinearCongruential.seedSearch_java8 hs) (by norm_num)
  intro s hs
  simpa only [LinearCongruential.seedSearch_java8 hs] using hs

example (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (LinearCongruential.seedRecoveryGame p16Deg A) ≤ 1 / 16 := by
  simpa [p16Deg] using
    LinearCongruential.succProbability_seedRecoveryGame_le_inv_of_le p16Deg (by decide) A

example (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (LinearCongruential.seedRecoveryGame p1ZeroW A) = 0 := by
  simp [LinearCongruential.seedRecoveryGame, p1ZeroW, Game.succProbability]

/-! ### 4. Word-level PRP/PRF switching and birthday attack -/

example (adversary : OracleDistinguisher) (hq : Game.WithinQueries 4 8 adversary) :
    Game.advantage
      (ProbComp.eval (prpIdealGame (fun n => n + 4) adversary 4))
      (ProbComp.eval (prfIdealGame (fun n => n + 4) (fun n => n + 4) adversary 4)) ≤
      7 / 64 := by
  have h := indistinguishableWithin_prpIdealGame_prfIdealGame (fun n => n + 4) 4 8 adversary hq
  norm_num [Nat.choose] at h
  exact h

private def idPlus2Cipher : BlockCipher where
  keyLen := id
  blockLen := fun n => n + 2
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := by polytime
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  decrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (idPlus2Cipher.prpRealGame A m))
        (fun A m => ProbComp.eval (prfIdealGame idPlus2Cipher.blockLen idPlus2Cipher.blockLen A m))
        Game.WithinQueries (fun _ _ => (1 / 3 : ℝ≥0)) := by
  refine not_indistinguishableWithin_prpRealGame_prfIdealGame_of_birthday
    idPlus2Cipher (fun _ => 4) 1 ?_
  simp only [idPlus2Cipher]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrgPrpAttacks
