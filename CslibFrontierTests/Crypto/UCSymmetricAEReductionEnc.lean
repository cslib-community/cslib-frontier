/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encRedCall` encoding in `UC.Constructions.UCSymmetricAE.Reduction`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction

/-!
# Encoding layout tests for `UC.Constructions.UCSymmetricAE.Reduction`

Checked equality confirming the right-nested `encProd` layout of the purely private
`enc_structure` encoding `encRedCall` in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction`.
-/

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (secParam : ℕ) (ch : aeExecWire.Channel) (payload : List Bool) (st : AERedState) :
    encRedCall ⟨secParam, ch, payload, st⟩ =
      encProd encUnary (encProd (encFinite aeExecWire.Channel) (encProd encBits encAERedState))
        (secParam, ch, payload, st) :=
  rfl
