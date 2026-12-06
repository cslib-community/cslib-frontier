/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ParticipatingGame

/-! # An active encrypted link with arbitrary unused sampler distributions -/

namespace CslibFrontierTests.Crypto.ModLeveledParticipatingLaw

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Leveled Leveled.ModLeveledGameParameters

private def key (_ : ℕ) (_ : List Bool) : List Bool × List Bool := ([false], [true])
private def encrypt (a : ℕ × List Bool × Bool) (_ : List Bool) : List Bool := [a.2.2]
private def choose (_ : ℕ × List Bool) (_ : List Bool) : (Bool × Bool) × List Bool :=
  ((true, false), [true])
private def guess (_ : ℕ × List Bool × List Bool) (_ : List Bool) : Bool := true

private def encodedArtifact : List Bool := encPublicKey ([[false], [false]], [[[true]]])

private def scheme (other : ProbComp (List Bool)) : Scheme where
  keyGen n := pure (key n [])
  encrypt _ pk b := if pk = [false] ∧ b = true then pure [true] else other
  decrypt _ _ _ := false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private def adversary (otherChoice : ProbComp ((Bool × Bool) × List Bool))
    (otherGuess : ProbComp Bool) : Encryption.Adversary where
  choose _ word := if word = encodedArtifact then pure ((true, false), [true]) else otherChoice
  guess _ state ct := if state = [true] ∧ ct = [false, true] then pure true else otherGuess

private theorem active_calls : replayCalls key encrypt choose false
    ((sampleInput 0 1 1 0 0 0 0 2).1, []) =
      [.key (2, []), .key (2, []), .encrypt ((2, [false], true), []),
       .choose ((2, encodedArtifact), []), .encrypt ((2, [false], true), []),
       .guess ((2, [true], [false, true]), [])] := by decide +kernel

-- Index width zero selects the first positive-depth hop. Its challenge is inserted in the
-- splice. Only the resulting public artifact is queried, even though the other programs may
-- have distributions that no zero-bit seed can realize.
example (otherEncryption : ProbComp (List Bool))
    (otherChoice : ProbComp ((Bool × Bool) × List Bool)) (otherGuess : ProbComp Bool) :
    let E := scheme otherEncryption
    let adv := adversary otherChoice otherGuess
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E 0 1 1 adv) false 2) =
      PMF.pure true := by
  dsimp only
  rw [eval_game_eq_map_of_participating _ _ key encrypt choose guess 0 1 1 0 0 0 0 false 2]
  · change (BitString.uniformList 0).map _ = _
    rw [BitString.uniformList_zero, PMF.pure_map]
    rfl
  · exact fun _ _ => Nat.le_refl 1
  · intro tape ht
    change tape.length = 0 at ht
    obtain rfl : tape = [] := List.length_eq_zero_iff.mp ht
    rw [active_calls]
    simp [GameCall.samplerLaw, scheme, adversary, key, encrypt, choose, guess,
      BitString.uniformList_zero]

end CslibFrontierTests.Crypto.ModLeveledParticipatingLaw
