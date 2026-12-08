/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GuessCoinTape

/-!
# Linear partition of the actual adaptive encryption-game tape

The input contains a raw tape and two variable unary cutoffs. The three resulting blocks are
exactly those read by `publicKeyGameCoins`. This is a charged tape-partition certificate, not a
runtime bound for the callbacks or the complete reduction.
-/

namespace CslibFrontierTests.Crypto.LeveledTapePartition

open Turing.MultiTapeTM Cslib.Crypto.Homomorphic

private abbrev inputEncoding := encProd encBits (encProd encUnary encUnary)

private def partition (p : List Bool × ℕ × ℕ) : List Bool × List Bool × List Bool :=
  (p.1.take p.2.1, (p.1.drop p.2.1).take p.2.2, (p.1.drop p.2.1).drop p.2.2)

private theorem partition_linear : ComputableInDegree partition inputEncoding
    (encProd encBits (encProd encBits encBits)) 1 1 := by
  have hw := ComputableInDegree.fst encBits (encProd encUnary encUnary)
  have hc := (ComputableInDegree.fst encUnary encUnary).comp
    (ComputableInDegree.snd encBits (encProd encUnary encUnary))
  have he := (ComputableInDegree.snd encUnary encUnary).comp
    (ComputableInDegree.snd encBits (encProd encUnary encUnary))
  have hrest := ComputableInDegree.bitsDrop.comp (hw.prod hc)
  exact (ComputableInDegree.bitsTake.comp (hw.prod hc)).prod
    ((ComputableInDegree.bitsTake.comp (hrest.prod he)).prod
      (ComputableInDegree.bitsDrop.comp (hrest.prod he)))

-- No fixed cutoff or tape-length bound: every unary count and raw word is charged linearly.
example : ComputableInO partition inputEncoding (encProd encBits (encProd encBits encBits))
    (fun p => p.1.length + p.2.1 + p.2.2 + 1)
    (fun p => p.1.length + p.2.1 + p.2.2 + 1) := by
  apply (ComputableInO.of_linear partition_linear).mono 2 <;>
    intro p <;>
    simp only [inputEncoding, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate] <;> omega

-- This equality checks the real consumer, including the selected message and false tag.
example (choose : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (encrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (guess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (n chooseCoins encCoins : ℕ)
    (artifact : List (List Bool) × List (List (List Bool))) (tape : List Bool) :
    Leveled.publicKeyGameCoins choose encrypt guess bit chooseCoins encCoins (n, artifact) tape =
      let blocks := partition (tape, chooseCoins, encCoins)
      let choice := choose (n, Leveled.encPublicKey artifact) blocks.1
      let ct := encrypt (n, artifact.1.getD 0 [], if bit then choice.1.2 else choice.1.1)
        blocks.2.1
      guess (n, choice.2, false :: ct) blocks.2.2 := rfl

example (tape : List Bool) (chooseCoins encCoins : ℕ) :
    let blocks := partition (tape, chooseCoins, encCoins)
    blocks.1 ++ blocks.2.1 ++ blocks.2.2 = tape := by
  simp [partition, List.append_assoc]

example : partition ([true, false, true], 1, 1) = ([true], [false], [true]) := rfl
example : partition ([true, false], 0, 0) = ([], [], [true, false]) := rfl
example : partition ([true, false], 100, 100) = ([true, false], [], []) := by decide
example : partition ([], 100, 100) = ([], [], []) := by decide

-- The first row encrypts two different messages under the same destination key.
-- The second row leaves its last allocated seed unused.
example : Cslib.Crypto.Homomorphic.Leveled.keyLinkEncryptionCalls 7 1 2 false
    [([true], [true, false]), ([false], [false]), ([true, true], [])] [true, false, false, true] =
      [((7, [false], true), [true]), ((7, [false], false), [false]),
        ((7, [true, true], false), [false])] := by decide

-- The splice inserts the challenge between these calls without encrypting it.
example : Cslib.Crypto.Homomorphic.Leveled.spliceEncryptionCalls 7 1 3 []
    ([false], [true, false, true]) ([true], []) [] 1 [true, false] =
      [((7, [true], false), [true]), ((7, [true], true), [false])] := by decide

end CslibFrontierTests.Crypto.LeveledTapePartition
