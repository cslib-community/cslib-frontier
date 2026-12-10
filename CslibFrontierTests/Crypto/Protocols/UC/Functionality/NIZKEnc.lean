/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` `enc_structure` layouts of private
-- `NIZKPartyPairIn` / `encNIZKPartyPairIn`, `NIZKPollIn` / `encNIZKPollIn`,
-- `NIZKVerdictIn` / `encNIZKVerdictIn`, `NIZKDeliverIn` / `encNIZKDeliverIn`, and
-- `NIZKDeliverPendIn` / `encNIZKDeliverPendIn` in `UC.Functionality.NIZK` without exposing
-- private declarations.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# Encoding-word regression test for `UC.Functionality.NIZK`

Checks by `rfl` that:
* private `encNIZKDeliverIn` on `NIZKDeliverIn` agrees bit-for-bit with the former
  `encProd (encNIZKState n) (encProd encNat encP)` tuple encoding;
* private flattened `encNIZKPartyPairIn` (on `NIZKPartyPairIn`), `encNIZKPollIn` (on `NIZKPollIn`),
  `encNIZKVerdictIn` (on `NIZKVerdictIn`), and `encNIZKDeliverPendIn` (on `NIZKDeliverPendIn`)
  match their expected right-nested `encProd` layouts.
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.Functionality.NIZKEnc

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

example {n : ℕ} (x : NIZKPartyPairIn n) :
    encNIZKPartyPairIn n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd (encNIZKState n) (encProd encBits encBits))
        (x.party, x.state, x.first, x.second) := rfl

example {n : ℕ} (x : NIZKPollIn n) :
    encNIZKPollIn n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd (encNIZKState n) encNat)
        (x.party, x.state, x.handle) := rfl

example {n : ℕ} (x : NIZKVerdictIn n) :
    encNIZKVerdictIn n x =
      encProd (encNIZKState n) (encProd (encSilentOption encBits) (encProd encBits encBits))
        (x.state, x.wit, x.stmt, x.proof) := rfl

example {n : ℕ} {P : Type} (encP : P ↪ List Bool) (x : NIZKDeliverIn n P) :
    encNIZKDeliverIn n P encP x =
      encProd (encNIZKState n) (encProd encNat encP)
        (x.state, x.handle, x.payload) := rfl

example {n : ℕ} {P E A : Type} (encP : P ↪ List Bool) (encE : E ↪ List Bool) (encA : A ↪ List Bool)
    (x : NIZKDeliverPendIn n P E A) :
    encNIZKDeliverPendIn n P E A encP encE encA x =
      encProd (encNIZKState n) (encProd encNat (encProd encP (encProd encE encA)))
        (x.state, x.handle, x.payload, x.entry, x.arg) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.Functionality.NIZKEnc
