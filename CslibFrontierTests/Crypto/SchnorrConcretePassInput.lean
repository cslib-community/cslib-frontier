/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `SchnorrConcretePassInput` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete

/-!
# Encoding-word regression test for private `SchnorrConcretePassInput`

Checks by `rfl` that `encSchnorrConcretePassInput` (declared via `private enc_structure`) agrees
bit-for-bit with the former right-nested `encProd` tuple encoding. Ordinary-import client checks
remain in `CslibFrontierTests.Crypto.ConcreteSchnorrMerkle`.
-/

namespace CslibFrontierTests.Crypto.SchnorrConcretePassInput

open Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM

-- `encSchnorrConcretePassInput` agrees bit-for-bit with the former right-nested tuple encoding.
example (inp : SchnorrConcretePassInput) :
    encSchnorrConcretePassInput inp =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encBits (encProd encBits encSchnorrForkBanks)))))
        (inp.security, inp.clock, inp.queryBound, inp.pkLen, inp.pk, inp.tape, inp.banks) := rfl

end CslibFrontierTests.Crypto.SchnorrConcretePassInput
