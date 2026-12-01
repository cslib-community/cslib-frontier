/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Tactic.PolyTime

/-!
# Automation test for `PolyTime.FoldBounds`

Checks that `@[fun_prop]` on `Turing.MultiTapeTM.ComputableInPolyTime.unary_sum` discharges unary
list summation through `polytime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolyTimeFoldBounds

open Turing.MultiTapeTM

example {α : Type} {enc : α ↪ List Bool} (f : α → List ℕ)
    (hf : ComputableInPolyTime f enc (encList encUnary)) :
    ComputableInPolyTime (fun x => (f x).sum) enc encUnary := by
  polytime

end CslibFrontierTests.PolyTimeFoldBounds
