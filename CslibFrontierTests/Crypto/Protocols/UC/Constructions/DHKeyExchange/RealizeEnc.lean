/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `dec_structure` encoding
-- `encDhFlags` (`DhFlags`) and private `enc_structure` encoding `encDhCall` (`DhCall`) in
-- `Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize

/-!
# Encoding Layout Tests for `DHKeyExchange.Realize`

Checked `rfl` equalities verifying that the private `dec_structure` definition `encDhFlags`
(`DhFlags`) preserves its four-bit right-nested `encProd` wire layout bit-for-bit and that the
private `enc_structure` definition `encDhCall` (`DhCall`) matches its flat right-nested `encProd`
wire layout in `CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize`.
-/

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

example (f : DhFlags) :
    encDhFlags f =
      encProd encBool (encProd encBool (encProd encBool encBool))
        (f.started0, f.started1, f.released0, f.released1) := rfl

example (c : DhCall) :
    encDhCall c =
      encProd (encPPTParam 2)
        (encProd (encFinite (Unit ⊕ Unit)) (encProd encBits encBits))
        (c.param, c.channel, c.req, c.state) := rfl

end Cslib.Crypto.Protocols.UC
