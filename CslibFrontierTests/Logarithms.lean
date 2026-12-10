/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.PolyTime

/-! # Logarithmic construction schedules (`fun_prop`, `polytime`, and boundaries) -/

set_option linter.privateModule false

namespace CslibFrontierTests.Logarithms

open Turing.MultiTapeTM

example (base : ℕ) : ComputableInPolyTime
    (fun n : ℕ => (Nat.clog base n - 1, base ^ Nat.clog base n))
    encUnary (encProd encUnary encUnary) := by fun_prop

example (base : ℕ) : ComputableInPolyTime
    (fun n : ℕ => let rounds := Nat.clog base n; (rounds - 1, base ^ rounds))
    encUnary (encProd encUnary encUnary) := by polytime

example {α : Type} {input : α ↪ List Bool} {size : α → ℕ}
    (hsize : ComputableInPolyTime size input encUnary) (base factor : ℕ) :
    ComputableInPolyTime (fun x => (Nat.clog base (size x), factor ^ Nat.clog base (size x)))
      input (encProd encUnary encUnary) := by fun_prop

example : ComputableInPolyTime (fun w : List Bool => 3 ^ Nat.clog 2 w.length)
    encBits encUnary := by fun_prop

example : ComputableInPolyTime (fun w : List Bool => 3 ^ Nat.clog 2 w.length)
    (encList encBool) encUnary := by fun_prop

example : (List.range 11).map (Nat.log 3) = [0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2] := by decide
example : (List.range 11).map (Nat.clog 3) = [0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3] := by decide
example : (List.range 5).map (fun n => 0 ^ Nat.clog 2 n) = [1, 1, 0, 0, 0] := by decide

example : ComputableInPolyTime (Nat.log 0) encUnary encUnary := by fun_prop
example : ComputableInPolyTime (Nat.clog 1) encUnary encUnary := by fun_prop
example : ComputableInPolyTime (fun n : ℕ => 0 ^ Nat.clog 2 n) encUnary encUnary := by fun_prop

example : True := by
  fail_if_success
    have : ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.clog 2 n)
        encNat encUnary := by fun_prop
  trivial

end CslibFrontierTests.Logarithms
