/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `Reachability.Walk.Args` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk

/-!
# Encoding-word regression test for private `Reachability.Walk.Args`

Checks by `rfl` that `encMidArgs` (declared via `private enc_structure`) agrees bit-for-bit with
the public `Cslib.Reachability.encArgs` right-nested `encProd` tuple encoding. Ordinary-import
client checks remain in `CslibFrontierTests.Space.SavitchWalk`.
-/

namespace CslibFrontierTests.Space.SavitchWalkArgs

open Cslib.Reachability Cslib.Reachability.Walk Turing.MultiTapeTM

-- `encMidArgs` agrees bit-for-bit with `encArgs` (the former right-nested tuple encoding).
example {π : Type} (encP : π ↪ List Bool) (a : Args π) :
    encMidArgs encP a = encArgs encP (a.param, a.width, a.level, a.src, a.dst) := rfl

end CslibFrontierTests.Space.SavitchWalkArgs
