/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings in
-- `BQP.Counting` match the former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.BQP.Counting

/-!
# Encodings of `BQP.Counting` internal records

Checked equalities verifying that the 5 `enc_structure` encodings in
`CslibFrontier.Computability.Complexity.Classes.BQP.Counting` produce the exact same encoded words
as the former tuple encodings.
-/

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

example (reg path : List Bool) (phase : Bool) :
    encPathState ⟨reg, path, phase⟩ =
      encProd encBits (encProd encBits encBool) (reg, path, phase) := rfl

example (isH : Bool) (t : ℕ) (cs : List ℕ) :
    encGateFields ⟨isH, t, cs⟩ = encGateCode (isH, t, cs) := rfl

example (reg path : List Bool) (phase isH : Bool) (t : ℕ) (cs : List ℕ) :
    encPathStepIn ⟨⟨reg, path, phase⟩, ⟨isH, t, cs⟩⟩ =
      encProd (encProd encBits (encProd encBits encBool)) encGateCode
        ((reg, path, phase), (isH, t, cs)) := rfl

example {α : Type} (enc : α ↪ List Bool) (a : α) (p₁ : List Bool) :
    encPathPairPrefix α enc ⟨a, p₁⟩ = encProd enc encBits (a, p₁) := rfl

example {α : Type} (enc : α ↪ List Bool) (a : α) (p₁ p₂ : List Bool) :
    encPathPairIn α enc ⟨⟨a, p₁⟩, p₂⟩ =
      encProd (encProd enc encBits) encBits ((a, p₁), p₂) := rfl
