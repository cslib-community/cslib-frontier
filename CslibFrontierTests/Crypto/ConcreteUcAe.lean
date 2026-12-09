/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryptionConcrete
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import Mathlib.Tactic.NormNum

/-!
# Tests for the concrete bounds on `fae`

Checks on `CslibFrontier/Crypto/Protocols/UC/Functionality/AuthenticatedEncryptionConcrete.lean`
that its theorems do not already state:

* the sharpness witnesses compose with `Game.IndistinguishableWithin.not_of_lt` and
  `Game.SuccWithin.not_of_lt` at the query budget `2` of `Game.WithinQueries`;
* at `κ = 0` the two challenge messages of `aeConfAttack` coincide and its advantage is `0`, so the
  hypothesis `1 ≤ κ` of `advantage_aeConfAttack_faeLeaky` cannot be dropped;
* `aeForgeAttack` fails against `fae` itself.

Every check is an `example`; the file declares nothing.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcAe

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- With the leaking backdoor, no error bound below `1` holds at query budget `2`. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (faeLeakyChallenge (fun κ m => m.length == κ) false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun Z κ => (exec (faeLeakyChallenge (fun κ m => m.length == κ) true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 1 2 aeConfAttack (aeConfAttack_isQueryBounded 1 [])
    (lt_of_lt_of_eq (by norm_num) (advantage_aeConfAttack_faeLeaky (κ := 1) le_rfl []).symm)

/-- At `κ = 0` both challenge messages are `[]` and `aeConfAttack` has advantage `0`. -/
example :
    advantage (faeLeakyChallenge (fun κ m => m.length == κ) false).toProtocol
      (faeLeakyChallenge (fun κ m => m.length == κ) true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ aeConfAttack 0 [] = 0 := by
  rw [advantage, eval_exec_aeConfAttack_faeLeaky, eval_exec_aeConfAttack_faeLeaky]
  exact Game.advantage_self _

/-- With unauthenticated delivery, no forgery bound below `1` holds at query budget `2`. -/
example :
    ¬ Game.SuccWithin (aeForgeGame (fun κ m => m.length == κ) true []) Game.WithinQueries
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.SuccWithin.not_of_lt 0 2 aeForgeAttack (aeForgeAttack_isQueryBounded 0 [])
    (lt_of_lt_of_eq (by norm_num)
      (succProbability_aeForgeAttack_acceptAll (fun κ m => m.length == κ) 0 []).symm)

/-- The same forger never succeeds against `fae` itself. -/
example (κ : ℕ) :
    Game.succProbability (aeForgeGame (fun κ m => m.length == κ) false [] aeForgeAttack κ) = 0 := by
  simp [aeForgeGame_eq_pure_false, Game.succProbability]

end CslibFrontierTests.Crypto.ConcreteUcAe
