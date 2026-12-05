/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.HybridFunctionalityConcrete

set_option linter.privateModule false

/-!
# Concrete UC hybrid-functionality security theorem tests

Non-trivial concrete witnesses and instantiations checking
`CslibFrontier/Crypto/Protocols/UC/HybridFunctionalityConcrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcHybridFunctionality

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC

private def emptyUnitIdeal : IdealFunctionality 2 Unit Unit Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ s := pure (none, s)
  onBackdoor _ s := pure ((), s)

private def emptyRes (b : Bool) :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty OracleSpec.empty :=
  fun _ _ => { State := Bool, init := pure b, handle q := q.elim }

example :
    Game.IndistinguishableWithin
      (hybridCloseGame emptyUnitIdeal.toHybrid (emptyRes true)
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Unit Unit)) ∅ [])
      (hybridCloseGame emptyUnitIdeal.toHybrid (emptyRes false)
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Unit Unit)) ∅ [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  toHybrid_close_indistinguishableWithin emptyUnitIdeal (emptyRes true) (emptyRes false)
    (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Unit Unit)) ∅ [] _

example :
    Game.advantage
      (hybridCloseGame coinLeakHybrid alwaysTrueResource
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) {1} [] coinLeakEnv 0)
      (hybridCloseGame coinLeakHybrid alwaysFalseResource
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) {1} [] coinLeakEnv 0) = 1 :=
  advantage_hybridClose_coinLeak_eq_one {1} (by decide) 0 []

example :
    ¬ Game.IndistinguishableWithin
        (hybridCloseGame coinLeakHybrid alwaysTrueResource
          (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) {1} [])
        (hybridCloseGame coinLeakHybrid alwaysFalseResource
          (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) {1} [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  not_hybridClose_indistinguishableWithin_lt {1} (by decide) []
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1 / 2) 0 () trivial (by norm_num)

example :
    Game.advantage
      (hybridCloseGame coinLeakHybrid alwaysTrueResource
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) ∅ []
        coinLeakBackdoorEnv 0)
      (hybridCloseGame coinLeakHybrid alwaysFalseResource
        (dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)) ∅ []
        coinLeakBackdoorEnv 0) = 0 :=
  advantage_hybridClose_coinLeak_backdoor_eq_zero ∅ 0 []

end CslibFrontierTests.Crypto.ConcreteUcHybridFunctionality
