/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Commuting

/-!
# Commuting updates with adaptive table answers

The two updates toggle different coordinates and therefore commute on every state. The table is
conjunction, so the actual sequence of updates still depends on the initial state and on earlier
answers. The examples compare paths with different numbers and orders of true answers, and
check that dropping commutativity can give the wrong final state for the same answer counts.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MassProduction.Commuting

open Cslib Cslib.Circuits.Boolean.MassProduction

private def toggle (b : Bool) (x : BitString 2) : BitString 2 :=
  if b then ![x 0, !x 1] else ![!x 0, x 1]

private def andTable (x : BitString 2) : Bool :=
  x 0 && x 1

-- The premise holds globally, including states that a particular trajectory never visits.
example : Function.Commute (toggle false) (toggle true) := by
  intro x
  rfl

-- The same nonlinear table gives zero true answers on one input and one on the others.
-- That true answer can occur before or after the first false answer.
example :
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![false, false])) =
        [false, false, false, false] ∧
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![false, true])) =
        [false, true, false, false] ∧
    (List.range 4).map (fun t =>
      andTable ((oracleStep andTable id toggle)^[t] ![true, true])) =
        [true, false, false, false] := by
  decide

-- Check actual states, not only the answer count: both updates must be routed correctly.
example :
    (oracleStep andTable id toggle)^[4] ![false, true] = ![true, false] ∧
    (oracleStep andTable id toggle)^[4] ![true, true] = ![false, false] ∧
    (oracleStep andTable id toggle)^[4] ![false, false] = ![false, false] := by
  decide

private def setOpposite (b : Bool) (_ : BitString 1) : BitString 1 :=
  ![!b]

-- The actual replies are false then true. Reordering those same updates changes the endpoint.
example :
    (oracleStep (fun x : BitString 1 => x 0) id setOpposite)^[2] ![false] = ![false] ∧
    setOpposite false (setOpposite true ![false]) = ![true] ∧
    ¬ Function.Commute (setOpposite false) (setOpposite true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hCommute
  have h := congrFun (hCommute ![false]) 0
  simp [setOpposite] at h

end CslibFrontierTests.MassProduction.Commuting
