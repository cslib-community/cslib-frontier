/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings in
-- `FPAUS.FPRAS` match the former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.FPAUS.FPRAS

/-!
# Encodings of `FPAUS.FPRAS` estimator records

Checked equalities verifying that `encInput` and `encState` in
`CslibFrontier.Computability.Complexity.Classes.FPAUS.FPRAS` produce the exact same encoded words
as the former tuple encodings.
-/

open Cslib.Complexity.SelfReducible Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (x : α) (p t : ℕ) :
    encInput α enc ⟨x, p, t⟩ = encProd enc (encProd encUnary encUnary) (x, p, t) := rfl

example {α : Type} (enc : α ↪ List Bool) (y : α) (num den : ℕ) :
    encState α enc ⟨y, num, den⟩ = encProd enc (encProd encNat encNat) (y, num, den) := rfl
