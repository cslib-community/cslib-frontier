/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` migrations
-- `encMultiKeyVqHandlerInput` and `encIndexedWordInput` keep encoded words unchanged
-- while leaving the encodings private.
import all CslibFrontier.Crypto.Computational.MAC.MultiKey
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Encoding word-equality tests for `MAC.MultiKey` handler inputs

Checks that the private `enc_structure` migrations `encMultiKeyVqHandlerInput` and
`encIndexedWordInput` produce the exact encoded words of the former `encHandlerCall`
encodings.
-/

namespace CslibFrontierTests.MACMultiKeyEnc

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

example (x : MultiKeyVqHandlerInput) :
    encMultiKeyVqHandlerInput x =
      encHandlerCall encMultiKeyVqCaller encBool encMultiKeyVqState
        (x.caller, x.request, x.state) :=
  rfl

example (x : IndexedWordInput) :
    encIndexedWordInput x =
      encHandlerCall encMultiKeyVqCaller (encProd encUnary encBool) encMultiKeyVqState
        (x.caller, x.request, x.state) :=
  rfl

end CslibFrontierTests.MACMultiKeyEnc
