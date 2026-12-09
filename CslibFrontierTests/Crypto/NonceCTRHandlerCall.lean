/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` encodings
-- `encCallerCtx` and `encHandlerCallNonceCTR` while leaving the encodings private.
import all CslibFrontier.Crypto.Computational.Encryption.NonceCTR

/-!
# Encoding word-equality tests for `NonceCTR` `CallerCtx` and `HandlerCall`

Checks that the private `enc_structure` definitions `encCallerCtx` and `encHandlerCallNonceCTR`
match their right-nested `encProd` layouts.
-/

namespace CslibFrontierTests.NonceCTRHandlerCall

open Cslib.Crypto Turing.MultiTapeTM

example (c : CallerCtx) :
    encCallerCtx c =
      encProd encUnary (encProd encBits encBool) (c.secParam, c.aux, c.bit) :=
  rfl

example (x : HandlerCall) :
    encHandlerCallNonceCTR x =
      encProd encCallerCtx
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encBool (encList encBits)))
        (x.caller, x.request, x.state) :=
  rfl

end CslibFrontierTests.NonceCTRHandlerCall
