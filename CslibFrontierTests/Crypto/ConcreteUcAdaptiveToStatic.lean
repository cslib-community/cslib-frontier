/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete

set_option linter.privateModule false

/-!
# Concrete UC adaptive-to-static security theorem tests

Non-trivial concrete witnesses and instantiations checking
`CslibFrontier/Crypto/Protocols/UC/AdaptiveToStaticConcrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC

private def trivialAdaptSim : AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle _ _ := pure (false, ()) }

example :
    AdaptiveEmulatesWithin .static staticVsAdaptReal staticVsAdaptIdeal Polynomial.X
      (fun _ _ _ => 0) :=
  adaptiveEmulatesWithin_static_sep

example : AdaptiveEmulates .static staticVsAdaptReal staticVsAdaptIdeal :=
  adaptiveEmulates_static_sep

example :
    (adaptiveExec .adaptive staticVsAdaptReal sepAdaptAdv sepAdaptEnv 0 []).eval = PMF.pure true :=
  eval_adaptiveExec_sepAdapt_real 0 []

example :
    ¬ Game.IndistinguishableWithin
        (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv [])
        (adaptiveExecGame .adaptive staticVsAdaptIdeal trivialAdaptSim [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) :=
  not_sepAdapt_indistinguishableWithin_lt trivialAdaptSim []
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1 / 4) 0 () trivial (by norm_num)

example :
    ¬ AdaptiveEmulatesWithin .adaptive staticVsAdaptReal staticVsAdaptIdeal Polynomial.X
        (fun _ _ _ => 1 / 4) :=
  not_adaptiveEmulatesWithin_sepAdapt 0 (by norm_num)

example : ¬ AdaptiveEmulates .adaptive staticVsAdaptReal staticVsAdaptIdeal :=
  not_adaptiveEmulates_sepAdapt

example :
    Game.succProbability
        (adaptiveExecGame .adaptive staticVsAdaptIdeal trivialAdaptSim [] sepAdaptEnv 0) =
      1 / 2 := by
  rw [adaptiveExecGame, Game.succProbability, eval_adaptiveExec_sepAdapt_ideal_eq_half]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

example :
    Game.IndistinguishableWithin
      (adaptiveExecGame .static staticVsAdaptReal sepAdaptAdv [])
      (adaptiveExecGame .adaptive staticVsAdaptReal sepAdaptAdv.clampStatic [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  adaptiveExec_static_eq_adaptive_clampStatic_indistinguishableWithin staticVsAdaptReal sepAdaptAdv
    [] (fun _ (_ : Unit) _ => True)

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic
