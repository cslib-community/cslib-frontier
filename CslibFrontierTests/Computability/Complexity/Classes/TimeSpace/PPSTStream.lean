/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTStream

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTStream`

Concrete checks for `checkMaxFrameLen`, `checkMaxFrameLenAux`, `checkMaxFrameLen_encList_iff`,
`checkMaxFrameLen_inO`, and `listLenNat_inO`.
-/

namespace CslibFrontierTests.PPSTStream

open Cslib.Complexity.PPST Turing.MultiTapeTM

example : checkMaxFrameLen 0 (encList encBits []) = true := rfl

example : checkMaxFrameLen 0 (encList encBits [[]]) = true := rfl

example : checkMaxFrameLen 2 (encList encBits [[], [true, false], [true]]) = true := rfl

example : checkMaxFrameLen 1 (encList encBits [[], [true, false], [true]]) = false := rfl

/-- Boundary case: an unterminated raw frame of length exceeding `cap` is rejected, while one
within `cap` is accepted. -/
example : checkMaxFrameLen 1 [true, false, true, true] = false ∧
    checkMaxFrameLen 2 [true, false, true, true] = true := ⟨rfl, rfl⟩

/-- `checkMaxFrameLenAux` resumes cleanly from `inBit = true` mid-frame. -/
example : checkMaxFrameLenAux 2 true 1 [false, false] = true := rfl

example :
    checkMaxFrameLen 2 (encList encBits [[true], [false, true]]) = true :=
  (checkMaxFrameLen_encList_iff encBits 2 [[true], [false, true]]).mpr (by decide)

example :
    checkMaxFrameLen 1 (encList encBits [[true], [false, true]]) ≠ true := by
  rw [ne_eq, checkMaxFrameLen_encList_iff]
  decide

example :
    ComputableInO (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => (encProd encUnary encBits p).length + 1)
      (fun p => (encProd encUnary encBits p).length + 1) :=
  checkMaxFrameLen_inO.mono 1 (fun _ => by omega) (fun _ => by omega)

example :
    ComputableInO (List.length (α := List Bool)) (encList encBits) encNat
      (fun xs => (encList encBits xs).length + 1)
      (fun xs => (encList encBits xs).length + 1) :=
  listLenNat_inO.mono 1 (fun _ => by omega) (fun _ => by omega)

end CslibFrontierTests.PPSTStream
