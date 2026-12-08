/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-time splitting into complete rows

* `Turing.MultiTapeTM.ComputableInPolyTime.bitsCompleteRowsWithInput`: split a computed
  word into complete rows of a computed unary width, dropping any trailing partial row.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Split a word into complete rows at the given unary width, dropping any trailing bits.
At width zero the quotient is zero, so the result is empty. -/
@[fun_prop]
theorem bitsCompleteRowsWithInput {α : Type} {input : α ↪ List Bool}
    {width : α → ℕ} {word : α → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime
      (fun a => Cslib.BitString.listRows ((word a).length / width a) (width a) (word a))
      input (encList encBits) :=
  bitsRowsWithInput (unary_div' (length_bits.comp hword) hwidth) hwidth hword

end Turing.MultiTapeTM.ComputableInPolyTime
