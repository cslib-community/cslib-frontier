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

Standalone private `module` client exercising all `19` public definitions and theorems in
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
    let mStrict : BroadcastAuditMode := .strict
    let mEquiv : BroadcastAuditMode := .equivocating
    let mTamper : BroadcastAuditMode := .tampering
    mStrict ≠ mEquiv ∧ mEquiv ≠ mTamper ∧
      (({ bc := { senderCorrupt := false } } : BroadcastAuditState 2 Bool).onInput
          0 0 (.broadcast true)).2.bc.submitted = some true ∧
        (({ bc := { senderCorrupt := true } } : BroadcastAuditState 2 Bool).onBackdoor
          mStrict (.corruptBroadcast (some false))).2.bc.outcome = some (some false) ∧
        (({ bc := { senderCorrupt := false } } : BroadcastAuditState 2 Bool).onBackdoor
          mTamper (.corruptBroadcast (some true))).2.bc.outcome = some (some true) := by
  decide

private theorem strict_execAuditState_clean_flags (κ : ℕ) :
    ∀ s ∈ (execAuditState .strict (0 : Fin 3) taggedTagAdv ⟨∅, honestPollEnv, []⟩ κ).eval.support,
      s.equivocated = false ∧ s.validityBroken = false := fun s hs => by
  have h1 := broadcastAgreementGame_strict_eq_pure_false 0 taggedTagAdv ⟨∅, honestPollEnv, []⟩ κ
  have h2 := broadcastValidityGame_strict_eq_pure_false 0 taggedTagAdv ⟨∅, honestPollEnv, []⟩ κ
  have ha : s.equivocated = false := by
    have hmem : s.equivocated ∈
        (broadcastAgreementGame .strict (0 : Fin 3) taggedTagAdv
          ⟨∅, honestPollEnv, []⟩ κ).support := by
      rw [broadcastAgreementGame]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s, hs, rfl⟩
    rw [h1, PMF.mem_support_pure_iff] at hmem
    exact hmem
  have hv : s.validityBroken = false := by
    have hmem : s.validityBroken ∈
        (broadcastValidityGame .strict (0 : Fin 3) taggedTagAdv
          ⟨∅, honestPollEnv, []⟩ κ).support := by
      rw [broadcastValidityGame]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s, hs, rfl⟩
    rw [h2, PMF.mem_support_pure_iff] at hmem
    exact hmem
  exact ⟨ha, hv⟩

private theorem corrupt_agreement_instance (κ : ℕ) :
    Game.succProbability
        (broadcastAgreementGame (M := Bool) .strict (0 : Fin 3) (dummyAdversary 3 _ _)
          ⟨{0}, corruptSenderPollEnv, []⟩ κ) = 0 :=
  nonpos_iff_eq_zero.mp
    (fbc_agreement_succWithin 0 (dummyAdversary 3 _ _)
      (fun (_ : ℕ) (r : Finset (Fin 3)) test => test.corrupted = r)
      κ {0} ⟨{0}, corruptSenderPollEnv, []⟩ rfl)

private theorem honest_validity_instance (κ : ℕ) :
    Game.succProbability
        (broadcastValidityGame .strict (0 : Fin 3) taggedTagAdv ⟨{2}, honestPollEnv, []⟩ κ) = 0 :=
  nonpos_iff_eq_zero.mp
    (fbc_validity_succWithin 0 taggedTagAdv
      (fun (_ : ℕ) (_ : Unit) test => (0 : Fin 3) ∉ test.corrupted)
      κ () ⟨{2}, honestPollEnv, []⟩ (by simp))

private theorem not_equivocating_ucWithinCalls_half :
    ¬ Game.SuccWithin (broadcastAgreementGame (M := Bool) .equivocating 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  Game.SuccWithin.not_of_lt 128 6 ⟨∅, equivAttack, []⟩ (equivAttack_isQueryBounded 128 []) <| by
    rw [succProbability_broadcastAgreementGame_equivocating_equivAttack]
    norm_num

private theorem not_equivocating_ucWithinCalls_three_quarters :
    ¬ Game.SuccWithin (broadcastAgreementGame (M := Bool) .equivocating 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (3 : ℝ≥0) / 4) :=
  Game.SuccWithin.not_of_lt 256 8 ⟨∅, equivAttack, [true, false]⟩
    ((equivAttack_isQueryBounded 256 [true, false]).mono (by decide)) <| by
    rw [succProbability_broadcastAgreementGame_equivocating_equivAttack]
    norm_num

private theorem not_tampering_ucWithinCalls_half :
    ¬ Game.SuccWithin (broadcastValidityGame (M := Bool) .tampering 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  Game.SuccWithin.not_of_lt 128 4 ⟨∅, tamperAttack, [true]⟩
    (tamperAttack_isQueryBounded 128 [true]) <| by
    rw [succProbability_broadcastValidityGame_tampering_tamperAttack]
    norm_num

private theorem not_tampering_ucWithinCalls_three_quarters :
    ¬ Game.SuccWithin (broadcastValidityGame (M := Bool) .tampering 0
          (dummyAdversary 2 _ _))
        ucWithinCalls (fun _ _ => (3 : ℝ≥0) / 4) :=
  Game.SuccWithin.not_of_lt 256 6 ⟨∅, tamperAttack, [false]⟩
    ((tamperAttack_isQueryBounded 256 [false]).mono (by decide)) <| by
    rw [succProbability_broadcastValidityGame_tampering_tamperAttack]
    norm_num

example :
    (equivAttack 0 []).support = {true} ∧ (tamperAttack 0 []).support = {true} :=
  ⟨by ext x; simp [equivAttack], by ext x; simp [tamperAttack]⟩

end CslibFrontierTests.Crypto.ConcreteUcBroadcast
