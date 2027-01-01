/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.NormNum

/-!
# Salted Fiat-Shamir NIZK: Closed Non-Vacuity Example

A toy Sigma protocol on `Stmt = Bool` with language `{x | x = true}` and challenge space
`BitString 8`: the verifier accepts iff the statement is `true` or the challenge is all-zero.
It is perfectly complete and has the unique bad challenge `0`, so every zero-advice `1`-query
adaptive prover has soundness error at most `2 / 256 < 1 / 4`.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.toySigma_isComplete`,
  `Cslib.Crypto.AIROM.SaltedNIZK.toySigma_uniqueBadChallenge`: hypotheses are satisfiable.
* `Cslib.Crypto.AIROM.SaltedNIZK.toySigma_rom_sound_lt`: closed `T = 1` soundness example.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

/-- Toy Sigma protocol: accept iff the statement is `true` or the challenge is all-zero. -/
@[expose] public def toySigma : SigmaProtocol Bool Unit Bool (BitString 8) Unit Unit where
  rel x _ := x = true
  commit _ _ _ := false
  respond _ _ _ _ := ()
  verify x _ c _ := x || decide (c = fun _ => false)

/-- The toy Sigma protocol is perfectly complete. -/
public theorem toySigma_isComplete : toySigma.IsComplete := by
  intro x w ρ c h
  simp only [toySigma] at h ⊢
  simp [h]

/-- The toy Sigma protocol has the unique bad challenge `0` on the false statement `false`. -/
public theorem toySigma_uniqueBadChallenge :
    toySigma.UniqueBadChallenge {x | x = true} fun _ _ => fun _ => false := by
  intro x com c resp hx h
  simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
  simpa [toySigma, hx] using h

/-- Closed `T = 1` non-vacuity example: every zero-advice `1`-query adaptive prover against the
salted Fiat-Shamir compilation of `toySigma` has soundness error below `1 / 4`. -/
public theorem toySigma_rom_sound_lt {Salt : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : AIROMAdversary (Salt × (Bool × Bool)) (BitString 8) 0 Salt (Bool × Bool × Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (nizkSoundGame toySigma {x | x = true} A) : ℝ) < 1 / 4 := by
  refine (rom_nizkSound_le toySigma_uniqueBadChallenge A hA).trans_lt ?_
  rw [BitString.card]
  norm_num

end Cslib.Crypto.AIROM.SaltedNIZK
