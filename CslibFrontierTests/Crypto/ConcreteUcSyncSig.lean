/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSigConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import Mathlib.Tactic.NormNum

/-!
# Tests for the concrete bounds on `fsyncSig`

Checks on `CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSigConcrete.lean`:

* `exec_fsyncSigMonitor_false_eq` identifies `fsyncSigMonitor ... false` with `fsyncSig` on a
  four-query two-party broadcast trace, and `SyncSigMonitorState` accessors evaluate cleanly;
* `syncSigForgeAttack` refutes any bound below `1` against `fsyncSigMonitor ... true` via
  `Game.SuccWithin.not_of_lt` at query budget `4` across `.invalidChain`, `.senderForgery`, and
  `.missingHonestSigner`, while scoring `0` against `fsyncSigMonitor ... false`;
* a three-query corrupted-sender trace achieves `.senderForgery` probability `1` against
  `fsyncSigMonitor ... false` once `sender ∈ C`, showing `sender ∉ C` in
  `fsyncSig_unforgeable_succWithin` cannot be dropped;
* `fsyncSig_validChain_succWithin`, `fsyncSig_honestSigner_succWithin`, and
  `fsyncSig_roundConsistent_succWithin` hold with error `0` even when `sender ∈ C`.

Every check is an `example`; no named declarations are introduced or exported.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSyncSig

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- On a four-query honest two-party round trace, `fsyncSigMonitor ... false` and `fsyncSig`
yield identical `exec` distributions, and direct `SyncSigMonitorState` accessors evaluate as
expected. -/
example (κ : ℕ) (z : List Bool) :
    let honestEnv :
        Environment 2 (SyncSigIn 2 Bool) (SyncSigOut 2 Bool)
          (RoutedNetQ 2 (SyncSigIn 2 Bool) (SyncSigBackQ 2 Bool))
          (RoutedNetR (SyncSigOut 2 Bool) (SyncSigBackR 2 Bool)) := fun _ _ => do
      let _ ← queryParty 0 (.sendRound 0 [⟨true, [0]⟩])
      let _ ← queryParty 1 (.sendRound 0 [])
      let _ ← queryAdv (.inr .advanceRound)
      let r ← queryParty 1 .readInbox
      pure (r == some (.inbox 1 [⟨true, [0]⟩]))
    exec (fsyncSigMonitor 2 0 1 Bool false).toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z =
      exec (fsyncSig 2 0 1 Bool).toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z ∧
    ({ sig := { corrupt := ∅ } } : SyncSigMonitorState 2 Bool).event .invalidChain = false ∧
    (SyncSigMonitorState.input (0 : Fin 2) 1 0 .readInbox
      { sig := { corrupt := ∅ } : SyncSigMonitorState 2 Bool }).1 = some (.inbox 0 []) ∧
    (SyncSigMonitorState.backdoor (0 : Fin 2) 1 false (.inspectParty 0)
      { sig := { corrupt := ∅ } : SyncSigMonitorState 2 Bool }).1 = .partyView 0 false [] := by
  refine ⟨exec_fsyncSigMonitor_false_eq 0 1 (dummyAdversary 2 _ _) ∅ _ κ z, rfl, rfl, rfl⟩

/-- With `allowForged = true` at `C = Finset.univ.erase 0`, no `.invalidChain`, `.senderForgery`,
or `.missingHonestSigner` bound below `1` holds at query budget `4`. -/
example :
    ¬ Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 true .invalidChain (dummyAdversary 2 _ _)
          (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 true .senderForgery (dummyAdversary 2 _ _)
          (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 true .missingHonestSigner
          (dummyAdversary 2 _ _) (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_allowForged (0 : Fin 2) 1 le_rfl true
          .invalidChain (Or.inl rfl) 0 []).symm),
    Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_allowForged (0 : Fin 2) 1 le_rfl true
          .senderForgery (Or.inr (Or.inl rfl)) 0 []).symm),
    Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_allowForged (0 : Fin 2) 1 le_rfl true
          .missingHonestSigner (Or.inr (Or.inr ⟨rfl, by decide⟩)) 0 []).symm)⟩

/-- Against `fsyncSigMonitor ... false` (`0 ∉ {1}`), `syncSigForgeAttack` never succeeds, and
all four `0`-error concrete `Game.SuccWithin` bounds hold over `Game.WithinQueries`. -/
example (κ : ℕ) :
    Game.succProbability
        (syncSigEventGame (0 : Fin 2) 1 false .senderForgery (dummyAdversary 2 _ _)
          {1} [] (syncSigForgeAttack 0 true) κ) = 0 ∧
      Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 false .senderForgery (dummyAdversary 2 _ _)
          {1} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 false .invalidChain (dummyAdversary 2 _ _)
          {0} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 false .missingHonestSigner
          (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin
        (syncSigEventGame (M := Bool) (0 : Fin 2) 1 false .roundInconsistency
          (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) :=
  ⟨by simp [syncSigEventGame_eq_pure_false, Game.succProbability],
    fsyncSig_unforgeable_succWithin 0 1 (dummyAdversary 2 _ _) (by decide) [] Game.WithinQueries,
    fsyncSig_validChain_succWithin 0 1 (dummyAdversary 2 _ _) {0} [] Game.WithinQueries,
    fsyncSig_honestSigner_succWithin 0 1 (dummyAdversary 2 _ _) {0} [] Game.WithinQueries,
    fsyncSig_roundConsistent_succWithin 0 1 (dummyAdversary 2 _ _) {0} [] Game.WithinQueries⟩

/-- When `sender ∈ C` (`C = {0}` for `n = 1`), injecting a sender-signed chain without `sendRound`
triggers `.senderForgery` with probability `1` against `fsyncSigMonitor ... false`, so
`sender ∉ C` in `fsyncSig_unforgeable_succWithin` cannot be dropped. -/
example (κ : ℕ) :
    Game.succProbability
      (syncSigEventGame (0 : Fin 1) 1 false .senderForgery (dummyAdversary 1 _ _) {0} []
        (fun _ _ => do
          let _ ← queryAdv (.inr (.inject 0 ⟨true, [0]⟩))
          let _ ← queryAdv (.inr .advanceRound)
          let _ ← queryAdv (.inl (0, .readInbox))
          pure true) κ) = 1 := by
  let F := fsyncSigMonitor 1 (0 : Fin 1) 1 Bool false
  let C : Finset (Fin 1) := {0}
  have step : ∀ {α : Type} {q} {s : SyncSigMonitorState 1 Bool}
      {v : protocolSpec 1 (SyncSigIn 1 Bool) (SyncSigOut 1 Bool)
        (RoutedNetQ 1 (SyncSigIn 1 Bool) (SyncSigBackQ 1 Bool))
        (RoutedNetR (SyncSigOut 1 Bool) (SyncSigBackR 1 Bool)) q × SyncSigMonitorState 1 Bool}
      (h : ((corruptRouter C (F.toProtocol κ C)).handle q).run s = pure v)
      (cont : protocolSpec 1 (SyncSigIn 1 Bool) (SyncSigOut 1 Bool)
        (RoutedNetQ 1 (SyncSigIn 1 Bool) (SyncSigBackQ 1 Bool))
        (RoutedNetR (SyncSigOut 1 Bool) (SyncSigBackR 1 Bool)) q → ProbOracleComp _ α),
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (ProbOracleComp.query q >>= cont) s) =
        Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (cont v.1) v.2) :=
    fun h cont => Machine.closeEval_runFrom_query_pure _ _ _ _ _ cont (congrArg Machine.closeEval h)
  have hr := F.corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigMonitorState.input 0 1)
    (onBack := SyncSigMonitorState.backdoor 0 1 false) (fun _ _ _ => rfl) (fun _ _ => rfl)
  suffices hgame : syncSigEventGame (0 : Fin 1) 1 false .senderForgery (dummyAdversary 1 _ _) C []
      _ κ = PMF.pure true by
    rw [Game.succProbability, hgame]
    simp
  rw [syncSigEventGame_dummyAdversary]
  erw [step (hr (.inr (.inject 0 ⟨true, [0]⟩)) _) _,
    step (hr (.inr .advanceRound) _) _,
    step (hr (.inl (0, .readInbox)) _) _,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [F, C, fsyncSigMonitor, SyncSigMonitorState.input, SyncSigMonitorState.backdoor,
    SyncSigMonitorState.event, SyncSigState.onInput, SyncSigState.onBackdoor,
    SyncSigChain.isValid, routedPure_inl, routedPure_inr]

end CslibFrontierTests.Crypto.ConcreteUcSyncSig
