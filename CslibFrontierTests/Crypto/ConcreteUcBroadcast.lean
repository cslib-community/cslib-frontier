/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.BroadcastConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for Ideal Broadcast (`fbc`)

Standalone private `module` client exercising all public definitions and theorems in
`CslibFrontier/Crypto/Protocols/UC/Functionality/BroadcastConcrete.lean` with concrete
non-vacuous witnesses (no `public import`s outside `Init`, `0` user test exports).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcBroadcast

open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def taggedTagAdv {n : ℕ} :
    ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool)
      (RoutedNetQ n (BroadcastInput Bool) (BroadcastBackQ n Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR n Bool)) :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun q cnt => do
        let r ← Cslib.ProbOracleComp.query q
        pure (r, cnt + 1) }

private def honestPollEnv :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (BroadcastBackQ 3 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 3 Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.broadcast true)
    let _ ← queryAdv (.inr .finalize)
    let _ ← queryParty 1 .poll
    let _ ← queryParty 2 .poll
    pure true

private def corruptSenderPollEnv :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (BroadcastBackQ 3 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 3 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptBroadcast none))
    let _ ← queryAdv (.inr (.deliver 1))
    let _ ← queryAdv (.inr (.deliver 2))
    let _ ← queryParty 1 .poll
    let _ ← queryParty 2 .poll
    pure true

private theorem strict_preserves_fbc_exec (κ : ℕ) (C : Finset (Fin 3)) (z : List Bool) :
    exec (fbcAudit (M := Bool) .strict 3 0).toProtocol taggedTagAdv C honestPollEnv κ z =
      exec (fbc 3 0 Bool).toProtocol taggedTagAdv C honestPollEnv κ z :=
  exec_fbcAudit_strict_eq_fbc 0 taggedTagAdv honestPollEnv C κ z

private theorem audit_step_concrete_check :
    (({ bc := { senderCorrupt := false } } : BroadcastAuditState 2 Bool).onInput
        0 0 (.broadcast true)).2.bc.submitted = some true ∧
      (({ bc := { senderCorrupt := true } } : BroadcastAuditState 2 Bool).onBackdoor
        .strict (.corruptBroadcast (some false))).2.bc.outcome = some (some false) := by
  decide

private theorem honest_agreement_eq_pure_false (κ : ℕ) :
    broadcastAgreementGame .strict (0 : Fin 3) taggedTagAdv ⟨∅, honestPollEnv, []⟩ κ =
      PMF.pure false :=
  broadcastAgreementGame_strict_eq_pure_false 0 taggedTagAdv ⟨∅, honestPollEnv, []⟩ κ

private theorem corrupt_agreement_succWithin :
    Game.SuccWithin (broadcastAgreementGame (M := Bool) .strict (0 : Fin 3)
        (dummyAdversary 3 _ _))
      (fun (_ : ℕ) (r : Finset (Fin 3)) test => test.corrupted = r) (fun _ _ => 0) :=
  fbc_agreement_succWithin 0 _ _

private theorem corrupt_agreement_instance (κ : ℕ) :
    Game.succProbability
        (broadcastAgreementGame (M := Bool) .strict (0 : Fin 3) (dummyAdversary 3 _ _)
          ⟨{0}, corruptSenderPollEnv, []⟩ κ) ≤ 0 :=
  corrupt_agreement_succWithin κ {0} ⟨{0}, corruptSenderPollEnv, []⟩ rfl

private theorem honest_validity_eq_pure_false (κ : ℕ) :
    broadcastValidityGame .strict (0 : Fin 3) taggedTagAdv ⟨{1}, honestPollEnv, []⟩ κ =
      PMF.pure false :=
  broadcastValidityGame_strict_eq_pure_false 0 taggedTagAdv ⟨{1}, honestPollEnv, []⟩ κ

private theorem honest_validity_succWithin :
    Game.SuccWithin (broadcastValidityGame .strict (0 : Fin 3) taggedTagAdv)
      (fun (_ : ℕ) (_ : Unit) test => (0 : Fin 3) ∉ test.corrupted) (fun _ _ => 0) :=
  fbc_validity_succWithin 0 taggedTagAdv _

private theorem honest_validity_instance (κ : ℕ) :
    Game.succProbability
        (broadcastValidityGame .strict (0 : Fin 3) taggedTagAdv ⟨{2}, honestPollEnv, []⟩ κ) ≤ 0 :=
  honest_validity_succWithin κ () ⟨{2}, honestPollEnv, []⟩ (by simp)

private theorem equivAttack_calls (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 6 ⟨∅, equivAttack, z⟩ :=
  equivAttack_isQueryBounded κ z

private theorem not_equivocating_ucWithinCalls :
    ¬ Game.SuccWithin (broadcastAgreementGame (M := Bool) .equivocating 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  Game.SuccWithin.not_of_lt 128 6 ⟨∅, equivAttack, []⟩ (equivAttack_calls 128 []) <| by
    rw [succProbability_broadcastAgreementGame_equivocating_equivAttack]
    norm_num

private theorem not_equivocating_customWithin :
    ¬ Game.SuccWithin (broadcastAgreementGame (M := Bool) .equivocating 0
          (dummyAdversary 2 _ _))
        (fun (_ : ℕ) (_ : Unit) test => test = ⟨∅, equivAttack, []⟩) (fun _ _ => 0) :=
  Game.SuccWithin.not_of_lt 0 () ⟨∅, equivAttack, []⟩ rfl <| by
    rw [succProbability_broadcastAgreementGame_equivocating_equivAttack]
    norm_num

private theorem tamperAttack_calls (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 4 ⟨∅, tamperAttack, z⟩ :=
  tamperAttack_isQueryBounded κ z

private theorem not_tampering_ucWithinCalls :
    ¬ Game.SuccWithin (broadcastValidityGame (M := Bool) .tampering 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  Game.SuccWithin.not_of_lt 128 4 ⟨∅, tamperAttack, [true]⟩ (tamperAttack_calls 128 [true]) <| by
    rw [succProbability_broadcastValidityGame_tampering_tamperAttack]
    norm_num

private theorem not_tampering_customWithin :
    ¬ Game.SuccWithin (broadcastValidityGame (M := Bool) .tampering 0
          (dummyAdversary 2 _ _))
        (fun (_ : ℕ) (_ : Unit) test => test = ⟨∅, tamperAttack, []⟩) (fun _ _ => 0) :=
  Game.SuccWithin.not_of_lt 0 () ⟨∅, tamperAttack, []⟩ rfl <| by
    rw [succProbability_broadcastValidityGame_tampering_tamperAttack]
    norm_num

example : (BroadcastAuditMode.strict ≠ BroadcastAuditMode.equivocating) ∧
    (BroadcastAuditMode.equivocating ≠ BroadcastAuditMode.tampering) := by
  decide

end CslibFrontierTests.Crypto.ConcreteUcBroadcast
