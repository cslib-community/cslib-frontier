/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (executable regression checks)

import CslibFrontier.Algorithms.Lean.Groebner.Leading
meta import CslibFrontier.Algorithms.Lean.Groebner.Leading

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

-- Lex prioritizes the first variable over a larger total degree.
private def yCubed : Exponent 2 := fun i => if i = 0 then 0 else 3

#guard (leading? [⟨yCubed, 4⟩, ⟨x, -2⟩, ⟨x, 1/2⟩]).map Term.coeff == some (-3/2)
#guard (leading? [⟨x, 1⟩, ⟨yCubed, 4⟩, ⟨x, -1⟩]).map (·.powers 1) == some 3
#guard (leading? [⟨y, 1⟩, ⟨yCubed, 4⟩]).map Term.coeff == some 4
#guard (leading? [⟨x, 1⟩, ⟨x, -1⟩]).isNone
#guard (leading? (n := 0) [⟨fun _ => 0, 5⟩]).map Term.coeff == some 5

private def divisors : List (List (Term 2)) :=
  [[], [⟨x, 1⟩, ⟨x, -1⟩], [⟨yCubed, 4⟩, ⟨x, -2⟩]]

#guard (leadingPowers divisors).length == 1
#guard (findReducible? (leadingPowers divisors) [⟨yCubed, 2⟩]).isNone
#guard (findReducible? (leadingPowers divisors) [⟨x, 1⟩]).isSome
