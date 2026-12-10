/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of private
-- `PlainArg` / `encPlainArg` in `JointStateSignature.Composed.SimulatorCert` without exposing
-- private declarations.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert

/-!
# Encoding-word regression test for `JointStateSignature.Composed.SimulatorCert`

Checks by `rfl` that private `encPlainArg` on `PlainArg` agrees bit-for-bit with the former
`encHandlerCall (encPPTParam 2) (encFinite Unit) encBits` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.JointStateSignatureSimulatorCertEnc

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (x : PlainArg) :
    encPlainArg x =
      encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
        (x.param, x.request, x.state) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.JointStateSignatureSimulatorCertEnc
