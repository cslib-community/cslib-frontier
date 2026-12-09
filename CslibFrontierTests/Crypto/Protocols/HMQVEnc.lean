/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encHMQVShiftIn` (`HMQVShiftIn`) in `Crypto.Protocols.HMQV`.
import all CslibFrontier.Crypto.Protocols.HMQV

/-!
# Encoding Layout Tests for `HMQV`

Checked `rfl` equality verifying the wire layout of the purely private flattened `enc_structure`
definition `encHMQVShiftIn` (`HMQVShiftIn`) in `CslibFrontier.Crypto.Protocols.HMQV`.
-/

namespace Cslib.Crypto.Protocols.HMQV

open Cslib.Crypto Turing.MultiTapeTM

example (F : PrimeOrderGroupFamily) (x : HMQVShiftIn F) :
    encHMQVShiftIn F x =
      encProd F.encDDHInput (encProd encNat encNat) (x.ddh, x.alpha, x.beta) := rfl

end Cslib.Crypto.Protocols.HMQV
