/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Classes

/-!
# Encoding-preservation tests for `Complexity.Classes.RecursivelyPresentable.Classes`

Checked equalities confirming that all seven private `enc_structure` encodings produce the exact
same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Complexity.RecursivelyPresentablePH Turing.MultiTapeTM

example (pol : Bool) (bits : List Bool) :
    encBlockState ⟨pol, bits⟩ = encProd encBool encBits (pol, bits) :=
  rfl

example (hasFirst firstBit : Bool) :
    encPairFlag ⟨hasFirst, firstBit⟩ = encProd encBool encBool (hasFirst, firstBit) :=
  rfl

example (hasFirst firstBit : Bool) (out : List Bool) :
    encPairAcc ⟨⟨hasFirst, firstBit⟩, out⟩ =
      encProd (encProd encBool encBool) encBits ((hasFirst, firstBit), out) :=
  rfl

example (level code : ℕ) :
    encPhTag ⟨level, code⟩ = encProd encUnary encUnary (level, code) :=
  rfl

example (level code : ℕ) (word : List Bool) :
    encPhQuery ⟨⟨level, code⟩, word⟩ =
      encProd (encProd encUnary encUnary) encBits ((level, code), word) :=
  rfl

example (level code : ℕ) (word : List Bool) (clock : ℕ) :
    encPhClocked ⟨⟨⟨level, code⟩, word⟩, clock⟩ =
      encProd (encProd (encProd encUnary encUnary) encBits) encUnary
        (((level, code), word), clock) :=
  rfl

example (level code : ℕ) (word : List Bool) (clock cap : ℕ) :
    encCapInput ⟨⟨⟨⟨level, code⟩, word⟩, clock⟩, cap⟩ =
      encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) encUnary
        ((((level, code), word), clock), cap) :=
  rfl
