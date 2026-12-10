/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encJucHybArg` (`JucHybArg`) in `JointStateSignature.Composed.HybridCert`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert

/-!
# Encoding Layout Tests for `JointStateSignature.Composed.HybridCert`

Checked `rfl` equality verifying that the private `enc_structure` definition `encJucHybArg`
(`JucHybArg`) in `JointStateSignature.Composed.HybridCert` matches its flat right-nested `encProd`
wire layout.
-/

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

example (x : JucHybArg) :
    encJucHybArg x =
      encProd (encPPTParam 2)
        (encProd (encFinite (Unit ⊕ Unit)) (encProd encBits encBits))
        (x.param, x.channel, x.word, x.state) := rfl

end Cslib.Crypto.Protocols.UC
