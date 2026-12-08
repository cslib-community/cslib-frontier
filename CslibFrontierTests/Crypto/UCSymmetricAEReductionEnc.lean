/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- `encHandlerCall` / nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction

/-!
# Encoding-preservation tests for `UC.Constructions.UCSymmetricAE.Reduction`

Checked equalities confirming that `encRedCaller`, `encRedRequest`, and `encRedCall` produce the
exact same bitstrings as the former nested-pair and `encHandlerCall` tuple encodings.
-/

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (secParam : ℕ) (aux : List Bool) :
    encRedCaller ⟨secParam, aux⟩ = encProd encUnary encBits (secParam, aux) :=
  rfl

example (ch : aeExecWire.Channel) (payload : List Bool) :
    encRedRequest ⟨ch, payload⟩ = encProd (encFinite aeExecWire.Channel) encBits (ch, payload) :=
  rfl

example (secParam : ℕ) (aux : List Bool) (ch : aeExecWire.Channel) (payload : List Bool)
    (st : AERedState) :
    encRedCall ⟨⟨secParam, aux⟩, ⟨ch, payload⟩, st⟩ =
      encHandlerCall (encProd encUnary encBits) (encFinite aeExecWire.Channel) encAERedState
        ((secParam, aux), ((ch, payload), st)) :=
  rfl
