/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.NormNum

/-!
# Reading the exclusive or of two bits

In any ring, reading a bit as `0` or `1` (`Cslib.BitString.bitVal`) turns Boolean exclusive or
into `a + b - 2 a b` (`Cslib.BitString.bitVal_xor`). This is how a bit shared by XOR is converted
into an arithmetic sharing; in characteristic two it reduces to
`Cslib.BitString.bitVal_xor_of_char_two`.

## Main results

* `Cslib.BitString.bitVal_xor`: the exclusive or of two bits reads as `a + b - 2 a b`.
-/

public section

namespace Cslib.BitString

/-- The exclusive or of two bits reads as `a + b - 2 a b` in any ring. -/
theorem bitVal_xor {R : Type*} [Ring R] (a b : Bool) :
    bitVal R (a ^^ b) = bitVal R a + bitVal R b - 2 * (bitVal R a * bitVal R b) := by
  cases a <;> cases b <;> norm_num [bitVal]

end Cslib.BitString
