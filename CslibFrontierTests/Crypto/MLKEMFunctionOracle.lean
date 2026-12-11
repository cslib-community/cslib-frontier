/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FunctionOracle
public import CslibFrontier.Foundations.Control.Monad.StateT

/-!
# Tests for the word-level ML-KEM oracles

The tests use `echoPKE`, whose messages and ciphertexts at parameter `n` are words of length `n`,
with no coins: encryption returns the message and decryption returns the ciphertext.

1. The domain tests `isMLKEMGQuery` and `isMLKEMJQuery` accept canonical pairs of the right
   lengths, reject wrong lengths, and reject the non-canonical word `[]` even when every decoded
   length is `0`.
2. The decapsulation oracle of `mlkemRomIndCcaGameWord` refuses the challenge ciphertext and words
   longer than `ctLen n` with the empty word, and rejects a ciphertext that decrypts to a message of
   the wrong length implicitly, with the key cached for `J(z, c)`.
3. `isOraclePPT_mlkemToFoWordAdversary` applies to `echoPKE` with an adversary that queries `G` on
   its challenge word.
-/

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability
open Turing.MultiTapeTM

public section

namespace CslibFrontierTests.Crypto.MLKEMFunctionOracle

/-- Messages and ciphertexts of length `n`, no coins; encryption and decryption are identities. -/
def echoPKE : WordPKE where
  msgLen n := n
  coinLen _ := 0
  ctLen n := n
  keyGen _ := pure ([true], [false])
  encDet _ _ m _ := m
  dec _ _ c := some c

theorem echoPKE_isEfficient : echoPKE.IsEfficient where
  msgLen := ComputableInPolyTime.id'
  coinLen := ComputableInPolyTime.const 0
  ctLen := ComputableInPolyTime.id'
  keyGen := (ComputableInPolyTime.const (([true], [false]) : List Bool × List Bool)).isPPTOn
  encDet := by
    simp only [echoPKE]
    fun_prop
  dec := by
    simp only [echoPKE]
    fun_prop

/-! ### Domain tests -/

example : isMLKEMGQuery echoPKE (fun _ => 3) 2 (encMLKEMPair ([true, false], [true, true, false]))
    = true := by
  dsimp only [isMLKEMGQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [echoPKE]

example : isMLKEMGQuery echoPKE (fun _ => 3) 2 (encMLKEMPair ([true], [true, true, false]))
    = false := by
  dsimp only [isMLKEMGQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [echoPKE]

example : isMLKEMJQuery echoPKE (fun _ => 2) 2 (encMLKEMPair ([true, false], [true]))
    = true := by
  dsimp only [isMLKEMJQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [echoPKE]

example : isMLKEMJQuery echoPKE (fun _ => 2) 2 (encMLKEMPair ([true, false], [true, false, true]))
    = false := by
  dsimp only [isMLKEMJQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [echoPKE]

/-- With `msgLen 0 = hkLen 0 = seedLen 0 = 0`, the empty word decodes to a pair of empty words of
the expected lengths but is not their canonical encoding, so neither oracle domain contains it. -/
example : isMLKEMGQuery echoPKE (fun _ => 0) 0 [] = false ∧
    isMLKEMJQuery echoPKE (fun _ => 0) 0 [] = false := by
  decide

/-! ### The decapsulation oracle -/

/-- The secret key at parameter `2` with public-key hash `[]` and seed `[true, true]`. -/
def dk : MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool) :=
  { sk := [false], pk := [true], pkHash := [], seed := [true, true] }

/-- The challenge ciphertext is refused with the empty word, whatever the caches. -/
example (st : MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) :
    ProbComp.eval (mlkemCcaFunctionOracle echoPKE (fun _ => 0) (fun _ => 2) (fun _ => 1) 2 dk
      [true, false] (.decaps, [true, false]) st) = PMF.pure ([], st) := by
  simp [mlkemCcaFunctionOracle, StateT.pure_apply]

/-- A word longer than `ctLen 2 = 2` is rejected with the empty word, without an oracle call. -/
example : mlkemDecapsWord echoPKE (fun _ => 1) 2 dk [true, true, true] = pure none := by
  simp [mlkemDecapsWord, echoPKE]

/-- `[false]` decrypts to a message of length `1 ≠ msgLen 2`, so it is rejected implicitly: the
answer is the key cached for `J(z, [false])`, read to `keyLen 2 = 1` bit. -/
example (k : Bool) :
    let cache : MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) := { jCache := [(([true, true], [false]), [k])] }
    ProbComp.eval (mlkemCcaFunctionOracle echoPKE (fun _ => 0) (fun _ => 2) (fun _ => 1) 2 dk
      [true, false] (.decaps, [false]) cache) =
      PMF.pure (encSilentOption encBits (some [k]), cache) := by
  cases k <;> rfl

/-! ### The reduction wrapper -/

/-- An adversary that queries `G` on its challenge word and reports whether the reply is empty. -/
def queryChallengeG (_ : ℕ) (challenge : List Bool) : FunctionOracleComp MLKEMWordOp Bool :=
  (fun r : List Bool => r.isEmpty) <$> (List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : MLKEMWordOp × List Bool => List Bool)
      (MLKEMWordOp.G, challenge))

theorem isOraclePPT_queryChallengeG : IsOraclePPT encBool queryChallengeG :=
  ((IsOraclePPTOn.query_take MLKEMWordOp.G (ComputableInPolyTime.snd encUnary encBits)
    (ComputableInPolyTime.const 1)).map (by fun_prop)).isOraclePPT

/-- Wrapping `queryChallengeG` for the FO game of `echoPKE` gives a uniform strict oracle PPT
adversary. -/
example : IsOraclePPT encBool (mlkemToFoWordAdversary echoPKE (fun _ _ => []) (fun _ => 0)
    (fun n => n) (fun n => n) queryChallengeG) :=
  isOraclePPT_mlkemToFoWordAdversary echoPKE_isEfficient (ComputableInPolyTime.const [])
    (ComputableInPolyTime.const 0) ComputableInPolyTime.id' ComputableInPolyTime.id'
    isOraclePPT_queryChallengeG

end CslibFrontierTests.Crypto.MLKEMFunctionOracle

end
