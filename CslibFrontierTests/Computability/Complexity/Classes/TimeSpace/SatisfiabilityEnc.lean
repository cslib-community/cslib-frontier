/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encLocatedBit` (`LocatedBit`) in `Computability.Complexity.Classes.TimeSpace.Satisfiability`.
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability

/-!
# Encoding Layout Tests for `TimeSpace.Satisfiability`

Checked `rfl` equality verifying the private `enc_structure` definition `encLocatedBit`
(`LocatedBit`) in `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability` against
its flat right-nested `encProd` wire layout.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (x : LocatedBit) :
    encLocatedBit x =
      encProd encUnary (encProd encNat (encProd encNat encBool))
        (x.level, x.clauseIdx, x.bitPos, x.inBounds) := rfl

end Cslib.Complexity
