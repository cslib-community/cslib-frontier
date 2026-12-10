/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` `enc_structure` layouts of private
-- `SendReplyIn` / `encSendReplyIn` and `AnonPartyCall` / `encAnonPartyCall` in
-- `UC.Functionality.AnonymousChannel` without exposing private declarations.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel

/-!
# Encoding-word regression test for `UC.Functionality.AnonymousChannel`

Checks by `rfl` that:
* private `encSendReplyIn` on `SendReplyIn` agrees bit-for-bit with the former
  `encProd (encAnonState n) (encProd encNat encBits)` tuple encoding;
* private flattened `encAnonPartyCall` on `AnonPartyCall` matches its right-nested `encProd`
  layout (`party`, `input`, `state`).
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousChannelEnc

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

example {n : ℕ} (x : SendReplyIn n) :
    encSendReplyIn n x =
      encProd (encAnonState n) (encProd encNat encBits) (x.state, x.handle, x.payload) := rfl

example {n : ℕ} (x : AnonPartyCall n) :
    encAnonPartyCall n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd anonInputPort.query (encAnonState n))
        (x.party, x.input, x.state) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousChannelEnc
