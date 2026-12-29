/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNetConcrete

/-!
# Concrete UC tests for `fSyncNet` budgets, zero-error bounds, and separations

Cross-`module` tests covering every public declaration of
`CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNetConcrete`: exact call budgets, pure
transition invariants, ghost monitor faithfulness and dummy collapse, lifted `execMachine`
invariants, unconditional `0`-error `Game.SuccWithin` guarantees, the sharp `q = 3` vs. `q = 4`
spoofing separation, delivery/eviction and PKI/rogue-key witnesses, and monitor non-vacuity.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCSyncNetConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def noopEnv : Environment 2 (SyncNetIn Bool) (SyncNetOut 2 Bool)
    (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
    (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool)) :=
  fun _ _ => pure false

private theorem noopEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 2)) (aux : List Bool) :
    ucWithinCalls κ 0 ⟨C, noopEnv, aux⟩ :=
  OracleComp.IsCostBounded.pure _ 0

/-- Exact call budgets for `fSyncNet`, `execMachine`, `exec`, and `dummyAdversary`. -/
private theorem test_budgets (κ : ℕ) (C : Finset (Fin 2)) :
    ((fSyncNet 2 1 Bool).toProtocol κ C).IsBounded 0 ∧
      (execMachine (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) κ C).IsBounded 1 ∧
      (exec (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) C noopEnv κ []).IsQueryBounded
        1 := by
  have hD : ((dummyAdversary 2 (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
      (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool))) κ C).IsBounded 1 := by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2
      (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
      (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool)) κ C
  exact ⟨fSyncNet_isBounded 2 1 Bool κ C,
    isBounded_execMachine_fSyncNet hD,
    isQueryBounded_exec_fSyncNet_dummy (noopEnv_ucWithinCalls κ C [])⟩

/-- `isQueryBounded_exec_fSyncNet` specialized to `dummyAdversary` (`1`-call) and `4`-call env. -/
private theorem test_exec_budget_spoof (κ : ℕ) (C : Finset (Fin 2)) :
    (exec (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) C syncNetSpoofAttackEnv κ [])
      |>.IsQueryBounded 9 := by
  have hD : ((dummyAdversary 2 (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
      (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool))) κ C).IsBounded 1 := by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2
      (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
      (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool)) κ C
  exact isQueryBounded_exec_fSyncNet hD (syncNetSpoofAttackEnv_ucWithinCalls κ C [])

/-- Pure transition invariants on `SyncNetState`. -/
private theorem test_pure_invariants (s : SyncNetState 2 Bool) (hr : s.currentRound ≤ 2) :
    (s.onInput 2 0 (.sendRound 0 {true})).2.corrupt = s.corrupt ∧
      (s.onBackdoor 2 .advanceRound).2.corrupt = s.corrupt ∧
      (s.onInput 2 0 (.registerKey [true])).2.currentRound = s.currentRound ∧
      (∀ {pk}, s.pks 1 = some pk →
        (s.onInput 2 0 (.registerKey [false])).2.pks 1 = some pk) ∧
      (s.currentRound ≤ (s.onBackdoor 2 .advanceRound).2.currentRound ∧
        (s.onBackdoor 2 .advanceRound).2.currentRound ≤ s.currentRound + 1 ∧
        (s.onBackdoor 2 .advanceRound).2.currentRound ≤ 2) :=
  ⟨s.onInput_corrupt 2 0 _,
    s.onBackdoor_corrupt 2 _,
    s.onInput_currentRound 2 0 _,
    fun hp => s.onInput_pks_mono 2 0 1 _ hp,
    s.onBackdoor_currentRound_step 2 .advanceRound hr⟩

/-- Monitor interface, faithfulness, and dummy-adversary game collapse. -/
private theorem test_monitor_faithfulness (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) :
    (∀ s : SyncNetMonitorState 2 Bool,
      s.event .pkiViolation = s.pkiViolation ∧
      s.event .unauthDelivery = s.unauthDelivery ∧
      s.event .roundInconsistency = s.roundInconsistency ∧
      s.event .stateViolation = s.stateViolation) ∧
    (fSyncNetMonitor 2 1 Bool).State = SyncNetMonitorState 2 Bool ∧
    (SyncNetMonitorState.input (W := Bool) 1 0 .readInbox ({ net := { corrupt := C } })).1 =
      some (.inbox 0 false (fun _ => none) ∅) ∧
    (SyncNetMonitorState.backdoor (W := Bool) 1 .advanceRound ({ net := { corrupt := C } })).1 =
      .advanced false ∧
    exec (fSyncNetMonitor 2 1 Bool).toProtocol (dummyAdversary 2 _ _) C noopEnv κ [] =
      exec (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) C noopEnv κ [] ∧
    syncNetEventGame 1 .pkiViolation (dummyAdversary 2 _ _) C [] noopEnv κ =
      (Machine.closeEval
        ((corruptRouter C ((fSyncNetMonitor 2 1 Bool).toProtocol κ C)).runFrom
          (noopEnv κ []) { net := { corrupt := C } })).map
        fun res => res.2.event .pkiViolation :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    rfl,
    rfl,
    by simp [SyncNetMonitorState.backdoor, SyncNetState.onBackdoor, h0],
    exec_fSyncNetMonitor_eq (dummyAdversary 2 _ _) C noopEnv κ [],
    syncNetEventGame_dummyAdversary .pkiViolation C [] noopEnv κ⟩

/-- Lifted `execMachine` invariants over `fSyncNet`. -/
private theorem test_execMachine_invariants (κ : ℕ) (C : Finset (Fin 2))
    (st₀ st₁ : (execMachine (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) κ C).State)
    {a : Bool}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet 2 1 Bool).toProtocol (dummyAdversary 2 _ _) κ C).runFrom
        (noopEnv κ []) st₀)).support) :
    st₁.2.corrupt = st₀.2.corrupt ∧
      (∀ {pk}, st₀.2.pks 0 = some pk → st₁.2.pks 0 = some pk) ∧
      (st₀.2.currentRound ≤ 1 → st₀.2.currentRound ≤ st₁.2.currentRound ∧ st₁.2.currentRound ≤ 1) ∧
      (0 < st₀.2.currentRound → st₁.2.pks = st₀.2.pks) :=
  ⟨execMachine_fSyncNet_corrupt_eq (dummyAdversary 2 _ _) C (noopEnv κ []) st₀ hx,
    fun hp => execMachine_fSyncNet_pks_mono (dummyAdversary 2 _ _) C (noopEnv κ []) st₀ hx hp,
    fun hr => execMachine_fSyncNet_round_mono (dummyAdversary 2 _ _) C (noopEnv κ []) hr hx,
    fun hr => execMachine_fSyncNet_pks_frozen_of_pos (dummyAdversary 2 _ _) C (noopEnv κ []) hr hx⟩

/-- All four `0`-error `Game.SuccWithin` bounds and `syncNetEventGame_eq_pure_false`. -/
private theorem test_zero_error_bounds (κ : ℕ) (C : Finset (Fin 2)) :
    syncNetEventGame 1 .pkiViolation (dummyAdversary 2 _ _) C [] noopEnv κ = PMF.pure false ∧
      Game.SuccWithin (syncNetEventGame (W := Bool) 1 .pkiViolation (dummyAdversary 2 _ _) C [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _) ∅ [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .roundInconsistency (dummyAdversary 2 _ _) C [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (syncNetEventGame (W := Bool) 1 .stateViolation (dummyAdversary 2 _ _) C [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨syncNetEventGame_eq_pure_false .pkiViolation (dummyAdversary 2 _ _) (by simp) [] noopEnv κ,
    fSyncNet_pkiConsistency_succWithin (dummyAdversary 2 _ _) C [] _,
    fSyncNet_honestOrigin_succWithin (dummyAdversary 2 _ _) [] _,
    fSyncNet_roundConsistent_succWithin (dummyAdversary 2 _ _) C [] _,
    fSyncNet_stateMonotone_succWithin (dummyAdversary 2 _ _) C [] _⟩

/-- Sharp `q = 3` vs. `q = 4` spoofing separation, behavioral witnesses, and monitor non-vacuity. -/
private theorem test_separations_and_witnesses (κ : ℕ) :
    Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
          ({1} : Finset (Fin 2)) [])
        (fun κ' (_ : Unit) Z => ProbOracleComp.IsQueryBounded (Z κ' []) 3) (fun _ _ => 0) ∧
      ¬ ProbOracleComp.IsQueryBounded (syncNetSpoofAttackEnv κ []) 3 ∧
      ¬ Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
          ({1} : Finset (Fin 2)) [])
        (fun κ' qZ Z => ucWithinCalls κ' qZ ⟨{1}, Z, []⟩) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ((({ corrupt := ∅ } : SyncNetState 2 Bool).onInput 1 0 (.sendRound 0 {true})).2.onBackdoor
        1 .advanceRound =
          (.advanced false,
            (({ corrupt := ∅ } : SyncNetState 2 Bool).onInput 1 0 (.sendRound 0 {true})).2)) ∧
      (let s0 : SyncNetState 2 Bool := { corrupt := ∅ }
        let s3 := (((s0.onInput 2 0 (.sendRound 0 {true})).2.onInput 2 1 (.sendRound 0 {false})).2
          |>.onBackdoor 2 .advanceRound).2
        s3.prevInbox 0 = {true, false}) ∧
      (let s0 : SyncNetState 2 Bool := { corrupt := {1} }
        let s1 := (s0.onInput 1 0 (.registerKey [true])).2
        s1.pks 0 = some [true]) ∧
      pkiStepBad ({ corrupt := ∅, pks := fun _ => some [true] } : SyncNetState 1 Bool)
        { corrupt := ∅, pks := fun _ => some [false] } = true ∧
      pkiStepBad ({ corrupt := ∅, currentRound := 1, pks := fun _ => none } : SyncNetState 1 Bool)
        { corrupt := ∅, currentRound := 1, pks := fun _ => some [true] } = true ∧
      syncNetStepBad 1 ({ corrupt := ∅ } : SyncNetState 1 Bool) { corrupt := {0} } = true :=
  ⟨fSyncNet_unauthDelivery_within_three_succWithin ⟨0, by decide⟩ [] _ (fun _ _ _ h => h),
    syncNetSpoofAttackEnv_not_isQueryBounded_three κ [],
    not_fSyncNet_unauthDelivery_corrupt_succWithin_lt κ (by norm_num),
    syncNet_unready_advanceRound,
    syncNet_delivery_and_eviction_witness.2.2.1,
    syncNet_pki_rogueKey_and_freeze_witness.1,
    pkiStepBad_overwrite_true,
    pkiStepBad_postFreeze_true,
    syncNetStepBad_corruptDrift_true⟩

/-- Direct tests for the step-monitor soundness lemmas, `SyncNetMonitorInv`,
`unauthPotential`, and `syncNetEventGame_spoofAttackEnv_eq_pure_true`. -/
private theorem test_public_monitor_invariants (κ : ℕ) :
    let s : SyncNetState 2 Bool := { corrupt := ∅ }
    let ms : SyncNetMonitorState 2 Bool := { net := { corrupt := {1} } }
    pkiStepBad s (s.onInput 1 0 .readInbox).2 = false ∧
      pkiStepBad s (s.onBackdoor 1 .advanceRound).2 = false ∧
      syncNetStepBad 1 s (s.onInput 1 0 .readInbox).2 = false ∧
      syncNetStepBad 1 s (s.onBackdoor 1 .advanceRound).2 = false ∧
      SyncNetMonitorInv 1 false (SyncNetMonitorState.input 1 0 .readInbox ms).2 ∧
      SyncNetMonitorInv 1 false (SyncNetMonitorState.backdoor 1 .advanceRound ms).2 ∧
      unauthPotential 0 ms = 4 ∧
      syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
        ({1} : Finset (Fin 2)) [] syncNetSpoofAttackEnv κ = PMF.pure true := by
  intro s ms
  have hms : SyncNetMonitorInv 1 false ms :=
    ⟨Nat.zero_le 1, by simp, fun _ => ⟨rfl, fun _ => rfl⟩,
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl,
      (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => Finset.empty_subset _,
      fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl, by simp, rfl, rfl⟩
  exact ⟨pkiStepBad_onInput_false 1 0 .readInbox,
    pkiStepBad_onBackdoor_false 1 .advanceRound s,
    syncNetStepBad_onInput_false 1 0 .readInbox (Nat.zero_le 1) (fun _ => ⟨rfl, fun _ => rfl⟩),
    syncNetStepBad_onBackdoor_false 1 .advanceRound (Nat.zero_le 1) (fun _ => ⟨rfl, fun _ => rfl⟩),
    SyncNetMonitorInv.onInput 0 .readInbox hms,
    SyncNetMonitorInv.onBackdoor .advanceRound hms,
    by simp [unauthPotential, ms],
    syncNetEventGame_spoofAttackEnv_eq_pure_true κ⟩

/-- Potential-bound tests for `unauthPotential_onInput`, `unauthPotential_onBackdoor`, and
`unauthPotential_runFrom_le`. -/
private theorem test_unauthPotential_runFrom_le (κ : ℕ) :
    let ms : SyncNetMonitorState 2 Bool := { net := { corrupt := {1} } }
    (unauthPotential 0 ms ≤ unauthPotential 0 (SyncNetMonitorState.input 1 0 .readInbox ms).2 + 1) ∧
    (unauthPotential 0 ms ≤
      unauthPotential 0 (SyncNetMonitorState.backdoor 1 .advanceRound ms).2 + 1) ∧
    (∀ {s' : (corruptRouter ({1} : Finset (Fin 2))
        ((fSyncNetMonitor 2 1 Bool).toProtocol κ {1})).State} {a : Bool},
      (a, s') ∈ (Machine.closeEval
        ((corruptRouter ({1} : Finset (Fin 2))
          ((fSyncNetMonitor 2 1 Bool).toProtocol κ {1})).runFrom (noopEnv κ []) ms)).support →
      unauthPotential 0 ms ≤ unauthPotential 0 s' + 0) := by
  intro ms
  have hms : SyncNetMonitorInv 1 false ms :=
    ⟨Nat.zero_le 1, by simp, fun _ => ⟨rfl, fun _ => rfl⟩,
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl,
      (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => Finset.empty_subset _,
      fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl, by simp, rfl, rfl⟩
  exact ⟨unauthPotential_onInput 0 .readInbox,
    unauthPotential_onBackdoor (by simp [ms]) .advanceRound hms,
    fun hx => (unauthPotential_runFrom_le {1} (by decide) κ
      (OracleComp.IsCostBounded.pure false 0) hms rfl hx).2.2⟩

end CslibFrontierTests.Crypto.UCSyncNetConcrete
