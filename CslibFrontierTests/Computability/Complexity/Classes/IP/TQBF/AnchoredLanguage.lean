/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction

/-!
# Tests for the anchored language and the reduction from `TQBF`

Concrete checks for the padding function `Cslib.Complexity.QBFProtocol.padTo`, the reduction
`Cslib.Complexity.QBFProtocol.tqbfToAnchored` and the validity Boolean
`Cslib.Complexity.QBFProtocol.validB`:

* `padUnary` and `padTo` on small inputs, including the case where padding does not truncate;
* `tqbfToAnchored` sends a formula with a free variable to the fixed word `[false]`;
* validity of anchored instances is decided by `validB`: a wrong block length is rejected, the
  right one is accepted.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Padding of words -/

/-- A number above the width is not truncated: all of its `true`s are kept. -/
example : padUnary 2 3 = [true, true, true] ∧ (padUnary 2 3).length = 3 := by decide

example : padTo 4 [false, true] = [true, true, false, true] := by decide

/-- `padTo` does not truncate a word longer than the target. -/
example : padTo 1 [false, true, true] = [false, true, true] := by decide

/-! ### The reduction from `TQBF` -/

/-- A formula with a free variable is sent to the fixed word `[false]`. -/
example : tqbfToAnchored (.var 0) = [false] := by
  simp [tqbfToAnchored, Cslib.Logic.PL.QBF.Closed]

/-! ### Validity of anchored instances -/

/-- The block of a wrong length is not valid: the first formula of `⊤`'s tokens has one token,
not five. -/
example : ¬ (AnchoredInstance.mk .top 0 5 [0] 0).Valid := fun h => by
  have e : (loopInput QBF.top).tokens = [(.top, 0)] := by
    decide
  have := h.firstLen_eq
  simp only [List.drop_zero, e] at this
  revert this
  decide

/-- The block of the right length passes the Boolean validity check. -/
example : validB (AnchoredInstance.mk .top 0 1 [0] 0) = true := by decide

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage
