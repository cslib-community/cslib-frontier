/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layouts of the purely private
-- `encSaltedPSCaller` and `encSaltedInvCaller` encodings in `SaltedPrograms`.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms

/-!
# Encoding layout tests for `UOV.HashAndSignPolyTime.SaltedPrograms`

Checked equalities verifying the wire layouts of the purely private `enc_structure` encodings
`encSaltedPSCaller` and `encSaltedInvCaller` in
`CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms`.
-/

open Cslib.Crypto.UOV.HashAndSign Turing.MultiTapeTM

example (secParam : ℕ) (pk coins : List Bool) :
    encSaltedPSCaller ⟨secParam, pk, coins⟩ =
      encProd encUnary (encProd encBits encBits) (secParam, pk, coins) :=
  rfl

example (secParam : ℕ) (pk target : List Bool) (guess : ℕ) (coins : List Bool) :
    encSaltedInvCaller ⟨secParam, pk, target, guess, coins⟩ =
      encProd encUnary (encProd encBits (encProd encBits (encProd encUnary encBits)))
        (secParam, pk, target, guess, coins) :=
  rfl
