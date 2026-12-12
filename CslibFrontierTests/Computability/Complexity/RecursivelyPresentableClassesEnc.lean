/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the `encProd` layouts of the private `enc_structure`
-- encodings in `Complexity.Classes.RecursivelyPresentable.Classes`.
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Classes

/-!
# Encoding layout tests for `Complexity.Classes.RecursivelyPresentable.Classes`

Checked equalities confirming the `encProd` layouts of all five private `enc_structure` encodings
in `CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Classes`.
-/

open Cslib.Complexity.RecursivelyPresentablePH Turing.MultiTapeTM

example (pol : Bool) (bits : List Bool) :
    encBlockState ⟨pol, bits⟩ = encProd encBool encBits (pol, bits) :=
  rfl

example (hasFirst firstBit : Bool) (out : List Bool) :
    encPairAcc ⟨hasFirst, firstBit, out⟩ =
      encProd encBool (encProd encBool encBits) (hasFirst, firstBit, out) :=
  rfl

example (level code : ℕ) (word : List Bool) :
    encPhQuery ⟨level, code, word⟩ =
      encProd encUnary (encProd encUnary encBits) (level, code, word) :=
  rfl

example (level code : ℕ) (word : List Bool) (clock : ℕ) :
    encPhClocked ⟨level, code, word, clock⟩ =
      encProd encUnary (encProd encUnary (encProd encBits encUnary))
        (level, code, word, clock) :=
  rfl

example (level code : ℕ) (word : List Bool) (clock cap : ℕ) :
    encCapInput ⟨level, code, word, clock, cap⟩ =
      encProd encUnary (encProd encUnary (encProd encBits (encProd encUnary encUnary)))
        (level, code, word, clock, cap) :=
  rfl
