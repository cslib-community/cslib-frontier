/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` migration
-- `encHandlerCallNonceCTR` keeps encoded words unchanged while leaving the encoding private.
import all CslibFrontier.Crypto.Computational.Encryption.NonceCTR

/-!
# Encoding word-equality tests for `NonceCTR` `HandlerCall`

Checks that the private `enc_structure` migration of `HandlerCall` produces the exact
encoded words of the former nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.NonceCTRHandlerCall

open Cslib.Crypto Turing.MultiTapeTM

example (x : HandlerCall) :
    encHandlerCallNonceCTR x =
      encProd (encProd (encProd encUnary encBits) encBool)
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encBool (encList encBits)))
        (x.caller, x.request, x.state) :=
  rfl

end CslibFrontierTests.NonceCTRHandlerCall
