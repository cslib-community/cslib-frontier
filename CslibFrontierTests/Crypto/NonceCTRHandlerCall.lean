/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` encoding
-- `encHandlerCallNonceCTR` while leaving the encoding private.
import all CslibFrontier.Crypto.Computational.Encryption.NonceCTR

/-!
# Encoding word-equality tests for `NonceCTR` `HandlerCall`

Checks that the private `enc_structure` definition `encHandlerCallNonceCTR` matches its
right-nested `encProd` layout.
-/

namespace CslibFrontierTests.NonceCTRHandlerCall

open Cslib.Crypto Turing.MultiTapeTM

example (x : HandlerCall) :
    encHandlerCallNonceCTR x =
      encProd (encProd encUnary encBool)
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encBool (encList encBits)))
        (x.caller, x.request, x.state) :=
  rfl

end CslibFrontierTests.NonceCTRHandlerCall
