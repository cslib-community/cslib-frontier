/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encDecodeState` (`DecodeState`) in
-- `Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndexPolyTime`.
import all CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndexPolyTime

/-!
# Encoding Layout Tests for `RowIndexPolyTime`

Checked `rfl` equality verifying the wire layout of the purely private flattened `enc_structure`
definition `encDecodeState` (`DecodeState`) in
`CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndexPolyTime`.
-/

namespace Cslib.PartyTensor.RowIndex

open Turing.MultiTapeTM

example (x : DecodeState) :
    encDecodeState x =
      encProd encUnary (encProd encNat encBits) (x.budget, x.rank, x.output) := rfl

end Cslib.PartyTensor.RowIndex
