/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW
import Mathlib.Data.Nat.Prime.Basic

/-!
# Tests for `Classes.BPP.PolyDesignNW`

Concrete evaluation checks and strict `module` client instantiations for the explicit polynomial
Nisan–Wigderson design, executable block restriction, generator, and polynomial-time certificates.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

open Cslib Cslib.Complexity Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### Concrete evaluation of `evalPolyMod`, `polyRestrict`, `polyNWGen` -/

example : evalPolyMod 0 2 5 1 = 0 := rfl

-- Over `ZMod 3`, `j = 5 = 2 + 1 * 3` represents `2 + x (mod 3)`.
example : evalPolyMod 3 1 5 0 = 2 := rfl
example : evalPolyMod 3 1 5 1 = 0 := rfl
example : evalPolyMod 3 1 5 2 = 1 := rfl

-- Seed with true bits at positions 2 and 7; block `j = 5` reads positions 2, 3, 7.
example :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    let z : List Bool := [false, false, true, false, false, false, false, true, false]
    polyRestrict 3 3 1 5 z = [true, false, true] ∧
      polyNWGen 3 3 1 4 parity z = [false, true, true, false] := ⟨rfl, rfl⟩

/-! ### Agreement between executable primitives and abstract Nisan–Wigderson definitions -/

example (z : Fin 9 → Bool) :
    List.ofFn ((polyNWDesign Nat.prime_three (le_refl 3) (by decide : 6 ≤ 3 ^ (1 + 1))).restrict
      ⟨5, by decide⟩ z) = polyRestrict 3 3 1 5 (List.ofFn z) :=
  ofFn_restrict_polyNWDesign Nat.prime_three (le_refl 3) (by decide) ⟨5, by decide⟩ z

example (z : Fin 9 → Bool) :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    List.ofFn (generator (polyNWDesign Nat.prime_three (le_refl 3) (by decide : 4 ≤ 3 ^ (1 + 1)))
      (fun u => parity (List.ofFn u)) z) =
      polyNWGen 3 3 1 4 parity (List.ofFn z) :=
  ofFn_generator_polyNWDesign Nat.prime_three (le_refl 3) (by decide) _ z

/-! ### Polynomial-time certificate instantiations -/

example :
    ComputableInPolyTime (fun z : List Bool => polyRestrict 3 3 1 5 z) encBits encBits :=
  computableInPolyTime_polyRestrict (.const 3) (.const 3) (.const 1) (.const 5) .id'

example :
    ComputableInPolyTime (fun p : ℕ => evalPolyMod p 1 5 2) encUnary encUnary :=
  computableInPolyTime_evalPolyMod .id' (.const 1) (.const 5) (.const 2)

example :
    ComputableInPolyTime (fun z : List Bool => polyNWGen 3 3 1 4 (fun _ => true) z)
      encBits encBits :=
  computableInPolyTime_polyNWGen (.const 3) (.const 3) (.const 1) (.const 4) (.const true) .id'

end CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW
