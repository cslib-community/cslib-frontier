/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete UC Channel Functionality Tests

Non-vacuous unit checks for `CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete`:
1. Live non-vacuous execution traces (`PMF.pure true`) for `fsmt` status observation
   (`smtStatusProbe`) and `fauth` honest end-to-end delivery (`honestDeliverEnv`).
2. Sharp `q = 1` vs. `q = 2` confidentiality separation for `fauth`
   (`Game.IndistinguishableWithin.not_of_lt` refuting `< 1` bound `1 / 2` via `authLeakAttack`).
3. Sharp `q = 1` vs. `q = 2` authenticity separation for `spoofableAuth`
   (`Game.SuccWithin.not_of_lt` refuting `< 1` bound `1 / 2` via `authSpoofAttack`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcChannel

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

private def exactLenDom : ℕ → List Bool → Bool := fun κ w => w.length == κ

private def flipBits : List Bool → List Bool := List.map Bool.not

private def smtStatusProbe :
    Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send [true, false])
    let st ← queryAdv (.inr SmtBackdoor.status)
    return match st with
      | .inr s => s.submitted
      | .inl _ => false

private theorem test_fsmt_statusProbe_true :
    (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅ smtStatusProbe 2 []).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [smtStatusProbe, queryParty, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, fsmt, SmtState.input, SmtState.backdoor, exactLenDom,
    Finset.notMem_empty, ↓reduceIte, StateT.run]

private def honestDeliverEnv :
    Environment 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput AuthBackdoor) (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send [true, false])
    let _ ← queryAdv (.inr AuthBackdoor.release)
    let got ← queryParty 1 .recv
    return got == some [true, false]

private theorem test_fauth_honest_delivery_works :
    (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅ honestDeliverEnv 2 []).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [honestDeliverEnv, queryParty, queryAdv, corruptRouter, routeNet,
    IdealFunctionality.toProtocol, fauth, AuthState.input, AuthState.backdoor, AuthSlot.submit,
    AuthSlot.release, AuthSlot.read, exactLenDom, Finset.notMem_empty, ↓reduceIte, StateT.run]

private theorem test_fauth_confidentiality_not_within_two :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapAuthEnv flipBits flipBits Z) κ []).eval)
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 2 2 (authLeakAttack [true, false])
    (authLeakAttack_isQueryBounded [true, false] 2 []) ?_
  rw [advantage_authLeakAttack_eq_one exactLenDom flipBits flipBits [true, false] 2 []
    (by simp [exactLenDom]) (by decide)]
  norm_num

private theorem test_spoofableAuth_not_within_two :
    ¬ Game.SuccWithin
      (fun Z κ => channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none)
        (dummyAdversary 2 _ _) ∅ Z κ [])
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 2 2 authSpoofAttack (authSpoofAttack_isQueryBounded 2 []) ?_
  refine lt_of_lt_of_eq (by norm_num) (succProbability_authSpoofAttack_eq_one 2 []).symm

end CslibFrontierTests.Crypto.ConcreteUcChannel
