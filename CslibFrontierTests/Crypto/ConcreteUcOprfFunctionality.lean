/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRFConcrete

/-!
# Concrete UC OPRF Functionality Tests

Smoke and separation tests for `CslibFrontier.Crypto.Protocols.UC.Functionality.OPRFConcrete`:
* unconditional `0`-error ticket conservation (`foprf_ticketConservation_succWithin`) and the
  `1`-query `foprfNoTicket` / `oprfNoTicketAttack` separation via `Game.SuccWithin.not_of_lt`;
* unconditional `0`-error client-input privacy (`foprf_clientPrivacy_indistinguishableWithin`)
  and the `2`-query `foprfLeaky` / `oprfInputLeakAttack` separation via
  `Game.IndistinguishableWithin.not_of_lt` under `Game.WithinQueries` + `OPRFAvoidsPoll`;
* unconditional `(2 ^ outBits κ)⁻¹` unqueried-output guessing bound (`foprf_freshGuess_succWithin`)
  and `0`-query tightness witness (`oprfZeroGuessEnv`, `succProbability_oprfZeroGuessEnv_foprf`)
  via `Game.SuccWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcOprfFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF Cslib.Probability
open scoped NNReal

private def unitGen : ℕ → ProbComp Unit := fun _ => pure ()

private def swapHead : List Bool → List Bool
  | [] => [true]
  | b :: bs => (!b) :: bs

private def WithinOPRFQueries {Param AdvQ AdvR : Type}
    (κ q : ℕ) (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) : Prop :=
  Game.WithinQueries κ q Z ∧ OPRFAvoidsPoll (Z κ [])

/-! ### 1. Ticket conservation and `foprfNoTicket` separation -/

example (C : Finset (Fin 2)) (z : List Bool) :
    Game.SuccWithin
      (oprfTicketViolationGame (foprf unitGen (fun κ => κ + 1))
        OPRFState.used OPRFState.allowed (dummyAdversary 2 _ _) C z)
      Game.WithinQueries (fun _ _ => 0) :=
  foprf_ticketConservation_succWithin unitGen (fun κ => κ + 1)
    (dummyAdversary 2 _ _) C z Game.WithinQueries

private def ticketProg :
    ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Unit)
      (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Unit) (OPRFBackR Unit))) Unit := do
  let _ ← queryParty 0 .allow
  let _ ← queryParty 1 (.eval [true])
  let _ ← queryAdv (.inr (.deliver none))
  return ()

example {a : Unit} {st₁ : (execMachine (foprf unitGen (fun κ => κ + 1)).toProtocol
      (dummyAdversary 2 _ _) 0 ∅).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (foprf unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) 0 ∅).runFrom ticketProg
        ((), {
          secParam := 0, param := (),
          serverCorrupt := false, clientCorrupt := false }))).support) :
    st₁.2.TicketInv :=
  execMachine_foprf_ticket_conservation unitGen (fun κ => κ + 1)
    (dummyAdversary 2 _ _) 0 ∅ ticketProg (by simp [OPRFState.TicketInv]) hx

example :
    ¬ Game.SuccWithin
      (oprfTicketViolationGame (foprfNoTicket unitGen (fun κ => κ + 1))
        OPRFState.used OPRFState.allowed (dummyAdversary 2 _ _) ({1} : Finset (Fin 2)) [])
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.SuccWithin.not_of_lt 0 1 (oprfNoTicketAttack [true])
    (oprfNoTicketAttack_isQueryBounded [true] 0 []) ?_
  rw [succProbability_oprfNoTicketAttack_foprfNoTicket unitGen (fun κ => κ + 1)
    ({1} : Finset (Fin 2)) (by decide) (by decide) [true] 0 []]
  norm_num

example (s : OPRFState Unit) :
    foprfNoTicketOnInput (fun _ => 2) 0 .allow s = foprfOnInput (fun _ => 2) 0 .allow s := by
  simp [foprfNoTicketOnInput]

/-! ### 2. Client-input privacy and `foprfLeaky` separation -/

example : mapClientEvalInput swapHead (.eval [false]) = .eval [true] := rfl

example : mapClientEvalInput swapHead .allow = .allow := rfl

example :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (foprf unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) (mapClientEvalEnv swapHead Z) κ' []).eval)
      (fun Z κ' => (exec (foprf unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) Z κ' []).eval)
      WithinOPRFQueries (fun _ _ => 0) :=
  foprf_clientPrivacy_indistinguishableWithin unitGen (fun κ => κ + 1)
    (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) (by decide) swapHead []
    WithinOPRFQueries (fun _ _ _ h => h.2)

private def concreteMultiQueryEnv :
    Environment 2 OPRFInput (OPRFOutput Unit)
      (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Unit) (OPRFBackR Unit)) :=
  fun _ _ => do
    let _ ← queryParty 0 .allow
    let _ ← queryParty 1 (.eval [false])
    let _ ← queryAdv (.inr (.deliver none))
    let r ← queryAdv (.inr .status)
    match r with
    | .inr (.status st) => return st.pending
    | _ => return false

private theorem concreteMultiQueryEnv_avoidsPoll (κ : ℕ) (z : List Bool) :
    OPRFAvoidsPoll (concreteMultiQueryEnv κ z) := by
  dsimp only [OPRFAvoidsPoll, concreteMultiQueryEnv, queryParty, queryAdv]
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by simp)) fun _ => ?_
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by simp)) fun _ => ?_
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query True.intro) fun _ => ?_
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query True.intro) fun r => ?_
  rcases r with _ | ⟨_ | _⟩ <;> exact OracleComp.QueriesSatisfy.pure _

example (κ : ℕ) :
    (exec (foprf unitGen (fun κ => κ + 1)).toProtocol (dummyAdversary 2 _ _) ∅
      (mapClientEvalEnv swapHead concreteMultiQueryEnv) κ [true]).eval =
      (exec (foprf unitGen (fun κ => κ + 1)).toProtocol (dummyAdversary 2 _ _) ∅
        concreteMultiQueryEnv κ [true]).eval :=
  eval_exec_foprf_mapClientEvalEnv_eq unitGen (fun κ => κ + 1) (dummyAdversary 2 _ _)
    ∅ (by decide) swapHead concreteMultiQueryEnv κ [true]
    (concreteMultiQueryEnv_avoidsPoll κ [true])

example (κ : ℕ) :
    (exec (foprf unitGen (fun κ => κ + 1)).toProtocol (dummyAdversary 2 _ _)
      ({0} : Finset (Fin 2)) (mapClientEvalEnv swapHead concreteMultiQueryEnv) κ [false]).eval =
      (exec (foprf unitGen (fun κ => κ + 1)).toProtocol (dummyAdversary 2 _ _)
        ({0} : Finset (Fin 2)) concreteMultiQueryEnv κ [false]).eval :=
  eval_exec_foprf_mapClientEvalEnv_eq unitGen (fun κ => κ + 1) (dummyAdversary 2 _ _)
    ({0} : Finset (Fin 2)) (by decide) swapHead concreteMultiQueryEnv κ [false]
    (concreteMultiQueryEnv_avoidsPoll κ [false])

example :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (foprfLeaky unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ∅ (mapClientEvalEnv swapHead Z) κ' [true]).eval)
      (fun Z κ' => (exec (foprfLeaky unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ' [true]).eval)
      WithinOPRFQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 2 (oprfInputLeakAttack [false])
    ⟨oprfInputLeakAttack_isQueryBounded [false] 0 [true],
      oprfInputLeakAttack_avoidsPoll [false] 0 [true]⟩ ?_
  rw [advantage_oprfInputLeakAttack_foprfLeaky unitGen (fun κ => κ + 1) ∅ (by decide)
    swapHead [false] (by decide) 0 [true]]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (foprfLeaky unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
        (mapClientEvalEnv swapHead Z) κ' [false]).eval)
      (fun Z κ' => (exec (foprfLeaky unitGen (fun κ => κ + 1)).toProtocol
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) Z κ' [false]).eval)
      WithinOPRFQueries (fun _ _ => 0) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 2 (oprfInputLeakAttack [false])
    ⟨oprfInputLeakAttack_isQueryBounded [false] 0 [false],
      oprfInputLeakAttack_avoidsPoll [false] 0 [false]⟩ ?_
  rw [advantage_oprfInputLeakAttack_foprfLeaky unitGen (fun κ => κ + 1)
    ({0} : Finset (Fin 2)) (by decide) swapHead [false] (by decide) 0 [false]]
  norm_num

example (s : OPRFState Unit) :
    foprfLeakyOnBackdoor (fun _ => 2) OPRFLeakyBackQ.leakInput s =
      pure (OPRFLeakyBackR.leaked s.pending, s) := rfl

/-! ### 3. Unqueried-output guessing bound and `0`-query tightness -/

example :
    Game.SuccWithin
      (oprfFreshGuessGame unitGen (fun κ => κ + 2) (dummyAdversary 2 _ _)
        ({1} : Finset (Fin 2)) [])
      Game.WithinQueries (fun κ _ => ((2 : ℝ≥0) ^ (κ + 2))⁻¹) :=
  foprf_freshGuess_succWithin unitGen (fun κ => κ + 2) (dummyAdversary 2 _ _)
    ({1} : Finset (Fin 2)) [] Game.WithinQueries

example :
    ¬ Game.SuccWithin
      (oprfFreshGuessGame unitGen (fun κ => κ + 2) (dummyAdversary 2 _ _)
        ({1} : Finset (Fin 2)) [])
      Game.WithinQueries (fun κ _ => ((2 : ℝ≥0) ^ (κ + 3))⁻¹) := by
  refine Game.SuccWithin.not_of_lt 0 0 (oprfZeroGuessEnv [])
    (oprfZeroGuessEnv_isQueryBounded [] 0 []) ?_
  rw [succProbability_oprfZeroGuessEnv_foprf unitGen (fun κ => κ + 2)
    (dummyAdversary 2 _ _) ({1} : Finset (Fin 2)) [] [] 0]
  norm_num

example :
    Game.succProbability
      (oprfFreshGuessGame unitGen (fun κ => κ + 2) (dummyAdversary 2 _ _)
        ∅ [false] (oprfZeroGuessEnv [true]) 1) =
      (1 : ℝ≥0) / 8 := by
  rw [succProbability_oprfZeroGuessEnv_foprf unitGen (fun κ => κ + 2)
    (dummyAdversary 2 _ _) ∅ [false] [true] 1]
  norm_num

end CslibFrontierTests.Crypto.ConcreteUcOprfFunctionality
