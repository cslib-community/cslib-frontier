/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.LinearAlgebra.Pfaffian.Wick)

public import CslibFrontier.Foundations.LinearAlgebra.Pfaffian.Wick
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Tests for the Wick expansion

An ordinary importing module evaluates the expansion through its public equations: on four entries
it is the Pfaffian of the `4 × 4` alternating matrix. Over `ZMod 2` the constant kernel `1` is skew
but has nonzero diagonal, and a repeated entry then has value `1`: the zero-diagonal hypothesis of
`wick_eq_zero_of_not_nodup` cannot be dropped.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.PfaffianWick

open Cslib.Pfaffian

variable {α R : Type*} [CommRing R]

/-! ### The Pfaffian of four entries -/

-- The three perfect matchings of four entries, in the order of the first-row expansion.
example (k : α → α → R) (a b c d : α) :
    wick k [a, b, c, d] = k a b * k c d - k a c * k b d + k a d * k b c := by
  simp only [wick_cons, contract_cons, contract_nil, wick_nil]
  ring

/-! ### The diagonal hypothesis in characteristic `2` -/

example : wick (fun _ _ : Unit => (1 : ZMod 2)) [(), ()] = 1 := wick_pair _ () ()

example : ∀ x y : Unit, (fun _ _ : Unit => (1 : ZMod 2)) y x = -(fun _ _ : Unit => 1) x y := by
  decide

end CslibFrontierTests.Foundations.PfaffianWick
