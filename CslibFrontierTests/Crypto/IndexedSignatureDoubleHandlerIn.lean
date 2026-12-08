/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `IndexedSignature.Double` `DoubleHandlerIn` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Computational.IndexedSignature.Double

/-!
# Encoding-word regression test for private `DoubleHandlerIn`

Checks by `rfl` that `encDoubleHandlerIn` (declared via `private enc_structure`) agrees bit-for-bit
with the former `encHandlerCall` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn

open Cslib.Crypto Cslib.Crypto.IndexedSignatureScheme Cslib.Probability Turing.MultiTapeTM

-- `encDoubleHandlerIn` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : DoubleHandlerIn) :
    encDoubleHandlerIn x =
      encHandlerCall encDoubleCaller (encFinEnum Unit) (encList (encProd encUnary encBits))
        (x.caller, x.request, x.log) := rfl

end CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn
