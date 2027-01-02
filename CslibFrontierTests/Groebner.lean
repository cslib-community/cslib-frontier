/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (executable regression checks)

import CslibFrontier.Algorithms.Lean.Groebner.Remainder
meta import CslibFrontier.Algorithms.Lean.Groebner.Remainder

/-! Executable checks for sparse rational polynomial algorithms. -/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.Algorithms.Lean.Groebner

private def x : Exponent 2 := fun i => if i = 0 then 1 else 0
private def y : Exponent 2 := fun i => if i = 0 then 0 else 1

#guard (findReducible? [x] []).isNone
#guard (findReducible? [] [⟨x, 1⟩]).isNone
#guard (findReducible? [x] [⟨x, 0⟩, ⟨y, 1⟩]).isNone
#guard (findReducible? [x] [⟨x, 1/2⟩, ⟨y, 1⟩, ⟨x, -1/2⟩]).isNone
#guard (findReducible? [x, x] [⟨x, 2⟩, ⟨x, -1⟩]).isSome
#guard (findReducible? [x] [⟨y, 1⟩, ⟨fun _ => 2, -3⟩]).map (· 1) == some 2
-- A nonzero constant divisor has leading exponent zero, even without variables.
#guard (findReducible? (n := 0) [fun _ => 0] [⟨fun _ => 0, 7⟩]).isSome
