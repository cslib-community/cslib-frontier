/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `UCSignature.ForgerCertificate` `ForgeCall` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate

/-!
# Encoding-word regression test for private `ForgeCall`

Checks by `rfl` that `encForgeCall` (declared via `private enc_structure`) agrees bit-for-bit with
the former `encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.UCSignatureForgeCall

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- `encForgeCall` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : ForgeCall) :
    encForgeCall x =
      encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits
        (x.param, x.request, x.state) := rfl

end CslibFrontierTests.Crypto.UCSignatureForgeCall
