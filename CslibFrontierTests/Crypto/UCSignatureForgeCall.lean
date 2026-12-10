/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding layouts of the private
-- `UCSignature.ForgerCertificate` `enc_structure` / `dec_structure` definitions (`encForgeFull`,
-- `encForgeCall`, `encForgerCall`) without exposing private declarations.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate

/-!
# Encoding-word regression tests for `UCSignature.ForgerCertificate`

Checks by `rfl` that `encForgeFull`, `encForgeCall`, and `encForgerCall` (declared via private
`dec_structure` / `enc_structure`) agree bit-for-bit with their nested `encProd` layouts.
-/

namespace CslibFrontierTests.Crypto.UCSignatureForgeCall

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- `encForgeFull` agrees bit-for-bit with `sigForgeCodec.enc`.
example (s : ForgeFull) :
    encForgeFull s = sigForgeCodec.enc (s.slots, s.pk, s.forge) := rfl

-- `encForgeCall` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : ForgeCall) :
    encForgeCall x =
      encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits
        (x.param, x.request, x.state) := rfl

-- `encForgerCall` agrees with the flat right-nested `encProd` layout `(secParam, pk, aux)`.
example (x : ForgerCall) :
    encForgerCall x =
      encProd encUnary (encProd encBits encBits) (x.secParam, x.pk, x.aux) := rfl

end CslibFrontierTests.Crypto.UCSignatureForgeCall
