/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IP.Games.Repetition

/-! Concrete interactive-proof game checks: evaluated counts separating private from public coins
and parallel repetition. -/

set_option linter.privateModule false

namespace CslibFrontierTests.IPGames

open Cslib Cslib.Complexity Cslib.Complexity.IPGame

/-- The verifier with one coin that sends it and accepts when the prover's reply echoes it. -/
private def echoMsg : BitString 1 → ℕ → List Bool → List Bool := fun c _ _ => List.ofFn c

private def echoDec : BitString 1 → List Bool → Bool := fun _ t => t.getD 0 false == t.getD 1 false

/-- Against the echo verifier, which reveals its coin, an optimal prover wins on both coins. -/
example : bestCount echoMsg echoDec [(.verifier, 1), (.prover, 1)] = 2 := by decide

/-- The verifier that keeps its coin private, sends nothing and accepts when the prover's bit is
the coin: an optimal prover is accepted on one coin of two. -/
private def guessMsg : BitString 1 → ℕ → List Bool → List Bool := fun _ _ _ => []

private def guessDec : BitString 1 → List Bool → Bool := fun c t => t.getD 1 false == c 0

example : bestCount guessMsg guessDec [(.verifier, 1), (.prover, 1)] = 1 := by decide

/-- The guessing verifier, reading its coins as a list. -/
private def guessMsgList (_ : List Bool) (_ : ℕ) (_ : List Bool) : List Bool := []

private def guessDecList (c t : List Bool) : Bool := t.getD 1 false == c.getD 0 false

/-- Two parallel copies of the guessing game: an optimal prover is accepted on `1 ^ 2` of `2 ^ 2`
coin strings. -/
example : bestCount (ρ := 2 * 1)
    (fun c => repeatMsg 2 [(.verifier, 1), (.prover, 1)] fun i =>
      guessMsgList (BitString.listRow 1 i (List.ofFn c)))
    (fun c => repeatDec 2 [(.verifier, 1), (.prover, 1)] fun i =>
      guessDecList (BitString.listRow 1 i (List.ofFn c)))
    (GameShape.repeatShape 2 [(.verifier, 1), (.prover, 1)]) = 1 := by
  rw [bestCount_repeat]
  decide

end CslibFrontierTests.IPGames
