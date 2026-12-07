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

Concrete checks exercising `Turing.MultiTapeTM.encList_split_at` on small Boolean lists.
-/

public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Encodings.List.Split

open Cslib.Encoding Turing.MultiTapeTM

-- Split a 3-element Boolean list at each valid index `k = 0, 1, 2`.
example :
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 0) ++ delimit (encBool true) ++
        encList encBool ([true, false, true].drop 1) ∧
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 1) ++ delimit (encBool false) ++
        encList encBool ([true, false, true].drop 2) ∧
    encList encBool [true, false, true] =
      encList encBool ([true, false, true].take 2) ++ delimit (encBool true) ++
        encList encBool ([true, false, true].drop 3) :=
  ⟨encList_split_at encBool [true, false, true] (k := 0) (by decide),
   encList_split_at encBool [true, false, true] (k := 1) (by decide),
   encList_split_at encBool [true, false, true] (k := 2) (by decide)⟩

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Encodings.List.Split
