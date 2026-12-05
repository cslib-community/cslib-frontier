/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.ReactiveConcrete

set_option linter.privateModule false

/-!
# Concrete UC reactive safety theorem tests

Non-trivial concrete witnesses and instantiations checking
`CslibFrontier/Crypto/Protocols/UC/ReactiveConcrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcReactive

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Push

private def idlePushSystem : PushSystem 1 Unit where
  initial := 0
  control _ _ := true
  node _ _ := {
    State := Unit
    init := pure ()
    handle _ s := pure (Outcome.halt true, s) }

example :
    Game.SuccWithin
      (pushTraceSafetyGame (TokenState.next idlePushSystem) (TokenState.initialFor 0 []))
      (fun κ (q : ℕ) (driver : ℕ → List (Outcome 1 Unit)) => (driver κ).length ≤ q)
      (fun _ _ => 0) :=
  pushTraceSafety_stepBounded_succWithin idlePushSystem (TokenState.initialFor 0 [])

example :
    Game.SuccWithin
      (pushRunSafetyGame idlePushSystem (TokenState.next idlePushSystem) [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  pushRunSafetyGame_succWithin idlePushSystem [] _

example :
    Game.succProbability
      (pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
        { target := 1, delivery := .resume, log := [], halted := {1}, output := none }
        haltDivergeTrace 0) = 1 :=
  succProbability_unmonotone_trace_eq_one 0

example :
    ¬ Game.SuccWithin
        (pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
          { target := 1, delivery := .resume, log := [], halted := {1}, output := none })
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  not_unmonotoneTrace_safety_succWithin_lt
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1 / 2) 0 () trivial (by norm_num)

example :
    Game.succProbability
      (pushRunSafetyGame haltDivergeSystem (unmonotoneNext haltDivergeSystem) []
        (fun _ => 2) 0) = 1 :=
  succProbability_unmonotone_run_eq_one [] 0

example :
    ¬ Game.SuccWithin
        (pushRunSafetyGame haltDivergeSystem (unmonotoneNext haltDivergeSystem) [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  not_unmonotoneRun_safety_succWithin_lt []
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1 / 2) 0 () trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcReactive
