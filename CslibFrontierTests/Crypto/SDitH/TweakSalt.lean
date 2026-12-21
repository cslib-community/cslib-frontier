/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.SDitH.ExpandSeed
import CslibFrontier.Crypto.Primitives.SDitH.TweakSalt

set_option linter.privateModule false

/-! Checked 128-bit clients for SDitH v3 `TweakSalt` and `ExpandSeed`. -/

section

namespace SDitHTweakSaltTests

open Cslib Cslib.Crypto.SDitH

def stripedSalt : BitString 128 := fun i => decide (i.val % 2 = 1)

def tweakFive : Fin (2 ^ 24) := ⟨5, by norm_num⟩

def tweakSix : Fin (2 ^ 24) := ⟨6, by norm_num⟩

-- Little-endian 5 has low bits 1, 0, 1, overriding the striped salt.
example : tweakSalt .hashBased stripedSalt tweakFive false 0 = true := by decide +kernel
example : tweakSalt .hashBased stripedSalt tweakFive false 1 = false := by decide +kernel
example : tweakSalt .hashBased stripedSalt tweakFive false 2 = true := by decide +kernel

-- Coordinates away from the low tweak and high tags retain the original salt.
example : tweakSalt .hashBased stripedSalt tweakFive false 24 = false := by decide +kernel
example : tweakSalt .hashBased stripedSalt tweakFive false 25 = true := by decide +kernel

-- Both variant-specific high layouts override the original high salt bits.
example : tweakSalt .hashBased stripedSalt tweakFive false 127 = false := by decide +kernel
example : tweakSalt .cipherBased stripedSalt tweakFive true 126 = true := by decide +kernel
example : tweakSalt .cipherBased stripedSalt tweakFive true 127 = false := by decide +kernel

-- Distinct tweaks and tags remain observably distinct within a fixed variant.
example :
    tweakSalt .hashBased stripedSalt tweakFive false ≠
      tweakSalt .hashBased stripedSalt tweakSix false := by
  decide +kernel

example :
    tweakSalt .cipherBased stripedSalt tweakFive false ≠
      tweakSalt .cipherBased stripedSalt tweakFive true := by
  decide +kernel

end SDitHTweakSaltTests

namespace SDitHExpandSeedTests

open Cslib Cslib.Crypto.SDitH

/-- A concrete toy keyed permutation used only to exercise both source calls. -/
def xorEnc (key plaintext : BitString 128) : BitString 128 :=
  key + plaintext

def zeroSalt : BitString 128 := fun _ => false

def lowSeed : BitString 128 := fun i => decide (i.val = 0)

def nodeFive : Fin (2 ^ 23) := ⟨5, by norm_num⟩

example : (expandSeedLeftTweak nodeFive : Nat) = 10 := by decide +kernel

example : (expandSeedRightTweak nodeFive : Nat) = 11 := by decide +kernel

example :
    (expandSeed xorEnc .hashBased zeroSalt lowSeed nodeFive).1 =
      xorEnc lowSeed (tweakSalt .hashBased zeroSalt (expandSeedLeftTweak nodeFive) true) := by
  rw [expandSeed_fst]

example :
    (expandSeed xorEnc .hashBased zeroSalt lowSeed nodeFive).2 =
      xorEnc lowSeed (tweakSalt .hashBased zeroSalt (expandSeedRightTweak nodeFive) true) := by
  rw [expandSeed_snd]

-- The even and odd plaintexts differ in their low bit; the toy key flips that bit in both.
example : (expandSeed xorEnc .hashBased zeroSalt lowSeed nodeFive).1 0 = true := by
  decide +kernel

example : (expandSeed xorEnc .hashBased zeroSalt lowSeed nodeFive).2 0 = false := by
  decide +kernel

end SDitHExpandSeedTests

end
