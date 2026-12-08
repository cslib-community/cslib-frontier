/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split

/-!
# Tests for `Encodings.List.Split`

Concrete checks computing the `encList` split at every valid index on a small Boolean list.
-/

public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Encodings.List.Split

open Cslib.Encoding Turing.MultiTapeTM

-- Compute the concrete split of a 3-element Boolean list at each valid index `k = 0, 1, 2`.
example :
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 0) ++ delimit (encBool true) ++
        encList encBool ([true, false, true].drop 1) ∧
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 1) ++ delimit (encBool false) ++
        encList encBool ([true, false, true].drop 2) ∧
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 2) ++ delimit (encBool true) ++
        encList encBool ([true, false, true].drop 3) := by
  decide

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Encodings.List.Split
