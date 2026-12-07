/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators

/-!
# Signs of parity functions

Connects `Cslib.parityOn` (the Boolean parity of a subset of bits) with `Cslib.BitString.signVal`
(the `±1` reading of a bit): the sign of `parityOn s f` is the product of the signs of `f` over `s`
(`Cslib.BitString.signVal_parityOn`), combining `Cslib.parityOn_eq_sum` and
`Cslib.BitString.signVal_sum`.

## Main results

* `Cslib.BitString.signVal_parityOn`: `signVal (parityOn s f) = ∏ a ∈ s, signVal (f a)`.
-/

public section

namespace Cslib.BitString

/-- The sign of the parity of `f` on `s` is the product of the signs of `f` over `s`. -/
theorem signVal_parityOn {α : Type*} (s : Finset α) (f : α → Bool) :
    signVal (parityOn s f) = ∏ a ∈ s, signVal (f a) := by
  rw [parityOn_eq_sum, signVal_sum]

end Cslib.BitString
