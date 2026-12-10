/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `UCSymmetricAE.ProtocolPPT` `ProtoCall` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT

/-!
# Encoding-word regression test for private `ProtoCall`

Checks by `rfl` that `encProtoCall` (declared via `private enc_structure`) agrees bit-for-bit with
the former `encHandlerCall` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.UCSymmetricAEProtoCall

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- `encProtoCall` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : ProtoCall) :
    encProtoCall x =
      encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.protocol aePartyPort aeNetPort).Channel) encBits
        (x.param, x.request, x.state) := rfl

end CslibFrontierTests.Crypto.UCSymmetricAEProtoCall
