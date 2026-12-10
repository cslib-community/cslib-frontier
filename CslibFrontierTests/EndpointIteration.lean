/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Iteration.EndpointInput
import CslibFrontier.Computability.Circuit.Boolean.Iteration.LiveShort
import CslibFrontier.Computability.Circuit.Boolean.Iteration.EndpointPower

/-!
# Boundary cases for endpoint powering and checkpoints

Consolidated boundary tests for `EndpointInput`, `LiveShort`, and `EndpointPower`.
-/

set_option linter.privateModule false

/-! ## Boundary cases for powering with an input exponent -/
namespace Section_EndpointInput
namespace CslibFrontierTests.EndpointInput

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Iteration

private def fourCycle (x : BitString 2) : BitString 2 := ![x 1, !x 0]

-- At the cutoff the short branch needs a return. The first return is exactly four steps.
example : ¬LiveShortReady fourCycle 2 (fun _ => false) 2 := by
  unfold LiveShortReady
  decide

example : LiveShortReady fourCycle 4 (fun _ => false) 100 := by
  unfold LiveShortReady
  decide

-- Before the cutoff the prefix already supplies the answer, even on a longer cycle.
example : LiveShortReady fourCycle 2 (fun _ => false) 1 := Or.inl (by decide)

-- The last three input wires encode three, least significant bit first.
example : inputTimeIterate fourCycle 3 ![false, false, true, true, false] = ![true, false] := by
  decide

end CslibFrontierTests.EndpointInput
end Section_EndpointInput

/-! ## Boundary cases for endpoint checkpoints -/
namespace Section_EndpointPower
namespace CslibFrontierTests.EndpointPower

open Cslib.FunctionalGraph

-- The unique least rank is at the right endpoint of the window starting at 1.
example : IsEndpointCheckpoint Nat.succ (fun i => 3 - i) 2 1 := by
  unfold IsEndpointCheckpoint Function.Injective
  decide

-- With ranks 2, 1, 1 the right endpoint qualifies even though the first minimum is interior.
example : IsEndpointCheckpoint Nat.succ (fun i => if i = 0 then 2 else 1) 2 0 := by
  unfold IsEndpointCheckpoint Function.Injective
  decide

-- Tied ranks qualify a simple window, but a repeated state still disqualifies it.
example : IsEndpointCheckpoint Nat.succ (fun _ => (0 : ℕ)) 2 0 := by
  unfold IsEndpointCheckpoint Function.Injective
  decide

example : ¬ IsEndpointCheckpoint (id : Bool → Bool) (fun _ => (0 : ℕ)) 1 false := by
  unfold IsEndpointCheckpoint Function.Injective
  decide

-- A simple window whose unique minimum is strictly interior is skipped.
example : ¬ IsEndpointCheckpoint Nat.succ (fun i => if i = 1 then 0 else 1) 2 0 := by
  unfold IsEndpointCheckpoint Function.Injective
  decide

end CslibFrontierTests.EndpointPower
end Section_EndpointPower
