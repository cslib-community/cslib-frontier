/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `SCOracleCall` and `encSCOracleCall` from
-- `Classes.PP.Vinodchandran` to check its private right-nested `enc_structure` layout by `rfl`.
import all CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran

/-!
# Encoding layout tests for `Classes.PP.Vinodchandran`

Checks by `rfl` that the private helper `enc_structure` encoding `encSCOracleCall` (for
`SCOracleCall`) expands to the documented right-nested `encProd` tuple encoding (no public
encoded words change).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.VinodchandranEnc

open Cslib.Complexity
open Turing.MultiTapeTM

example (target : SharpSATTarget) (tape : List Bool) (prefixVals : List ℕ) (point : ℕ) :
    encSCOracleCall ⟨target, tape, prefixVals, point⟩ =
      encProd encSharpSATTarget (encProd encBits (encProd (encList encUnary) encUnary))
        (target, tape, prefixVals, point) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.PP.VinodchandranEnc
