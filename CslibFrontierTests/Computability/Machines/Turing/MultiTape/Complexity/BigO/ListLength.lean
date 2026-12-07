/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength

/-!
# Tests for `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength`

Concrete checks for `frameCountT`, `frameCountT_run_encList`, and `listLengthUnary`.
-/

namespace CslibFrontierTests.ListLength

open Turing.MultiTapeTM

example :
    ComputableInO.frameCountT.run ComputableInO.frameCountT.q₀ (encList encBool []) =
      [] := by
  rw [ComputableInO.frameCountT_run_encList, List.length_nil, encUnary_apply]
  rfl

example :
    ComputableInO.frameCountT.run ComputableInO.frameCountT.q₀
        (encList encBool [true, false, true]) = [true, true, true] := by
  rw [ComputableInO.frameCountT_run_encList, encUnary_apply]
  rfl

example (l : List ℕ) :
    (ComputableInO.frameCountT.run ComputableInO.frameCountT.q₀ (encList encNat l)).length =
      l.length := by
  rw [ComputableInO.frameCountT_run_encList, encUnary_apply, List.length_replicate]

example :
    ComputableInO (List.length (α := Bool)) (encList encBool) encUnary
      (fun l => (encList encBool l).length + 1)
      (fun l => (encList encBool l).length + 1) :=
  (ComputableInO.listLengthUnary encBool).mono 1
    (fun _ => by omega) (fun _ => by omega)

example :
    ComputableInO (List.length (α := ℕ)) (encList encNat) encUnary
      (fun l => (encList encNat l).length) (fun l => (encList encNat l).length) :=
  ComputableInO.listLengthUnary encNat

end CslibFrontierTests.ListLength
