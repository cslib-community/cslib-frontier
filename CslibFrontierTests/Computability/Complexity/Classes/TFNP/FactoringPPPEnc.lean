/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encOrderHalvingPar` (`OrderHalvingPar`) in
-- `Computability.Complexity.Classes.TFNP.FactoringPPP`.
import all CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPP

/-!
# Encoding Layout Tests for `FactoringPPP`

Checked `rfl` equality verifying the wire layout of the purely private flattened `enc_structure`
definition `encOrderHalvingPar` (`OrderHalvingPar`) in
`CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPP`.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (x : OrderHalvingPar) :
    encOrderHalvingPar x =
      encProd encNat (encProd encNat encNat) (x.modulus, x.base, x.exp) := rfl

end Cslib.Complexity
