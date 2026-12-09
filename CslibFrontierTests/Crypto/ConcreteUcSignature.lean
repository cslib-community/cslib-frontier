/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.SignatureConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import Mathlib.Tactic.NormNum

/-!
# Tests for the concrete bounds on `fsig`

Checks on `CslibFrontier/Crypto/Protocols/UC/Functionality/SignatureConcrete.lean`:

* `exec_fsigMonitor_false_eq` identifies `fsigMonitor false` with `fsig` on a concrete multi-step
  signing and verification trace;
* `sigForgeAttack` refutes any forgery bound below `1` against `fsigMonitor true` via
  `Game.SuccWithin.not_of_lt` at query budget `5`, while scoring `0` against `fsigMonitor false`;
* a five-query corrupted-signer environment achieves forgery flag probability `1` against
  `fsigMonitor false` once `0 ∈ C`, showing `0 ∉ C` in `fsig_unforgeable_succWithin` cannot be
  dropped;
* `fsig_consistent_succWithin` and `fsig_complete_succWithin` hold with error `0` even when `0 ∈ C`.

Every check is an `example`; no named declarations are introduced or exported.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSignature

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- On an eight-query honest signing and verification trace, `fsigMonitor false` and `fsig` yield
identical `exec` distributions, and direct `SigMonitorState` accessors evaluate consistently. -/
example (κ : ℕ) (z : List Bool) :
    let honestEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryParty 0 .keyGen
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 0 (.sign [true])
      let _ ← queryAdv (.inr (.deliverSign [true, false]))
      let _ ← queryParty 1 (.verify [false] [true] [true, false])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r ← queryParty 1 .pollVerify
      pure (r == some (.verified true))
    exec (fsigMonitor false).toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z =
      exec fsig.toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z ∧
    ({ sig := { signerCorrupt := false } } : SigMonitorState).event .forgery = false ∧
    (SigMonitorState.input 0 .pollKey { sig := { signerCorrupt := false } }).1 = none ∧
    (SigMonitorState.backdoor false .pollKeyGen { sig := { signerCorrupt := false } }).1 =
      .keyGenPending false := by
  refine ⟨exec_fsigMonitor_false_eq (dummyAdversary 2 _ _) ∅ _ κ z, rfl, rfl, rfl⟩

/-- With `acceptAll = true`, no unforgeability bound below `1` holds at query budget `5`. -/
example :
    ¬ Game.SuccWithin
      (sigEventGame true .forgery (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.SuccWithin.not_of_lt 0 5 sigForgeAttack (sigForgeAttack_isQueryBounded 0 [])
    (lt_of_lt_of_eq (by norm_num) (succProbability_sigForgeAttack_acceptAll 0 []).symm)

/-- Against `fsigMonitor false` (`0 ∉ C`), `sigForgeAttack` never forges, and
`fsig_unforgeable_succWithin` yields error `0` over `Game.WithinQueries`. -/
example (κ : ℕ) :
    Game.succProbability
        (sigEventGame false .forgery (dummyAdversary 2 _ _) ∅ [] sigForgeAttack κ) = 0 ∧
      Game.SuccWithin
        (sigEventGame false .forgery (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => 0) :=
  ⟨by simp [sigEventGame_eq_pure_false, Game.succProbability],
    fsig_unforgeable_succWithin (dummyAdversary 2 _ _) (by simp) [] Game.WithinQueries⟩

/-- When signer `0` is corrupted (`0 ∈ C`), routing `0`'s key generation through the adversary
triggers the `.forgery` flag against `fsigMonitor false` with probability `1`, so `0 ∉ C` in
`fsig_unforgeable_succWithin` cannot be dropped. -/
example (κ : ℕ) :
    Game.succProbability
      (sigEventGame false .forgery (dummyAdversary 2 _ _) {0} [] (fun _ _ => do
        let _ ← queryAdv (.inl (0, .keyGen))
        let _ ← queryAdv (.inr (.deliverKeyGen [false]))
        let _ ← queryParty 1 (.verify [false] [true] [])
        let _ ← queryAdv (.inr (.deliverVerify true))
        let _ ← queryParty 1 .pollVerify
        pure true) κ) = 1 := by
  let F := fsigMonitor false
  let C : Finset (Fin 2) := {0}
  have step : ∀ {α : Type} {q} {s : SigMonitorState}
      {v : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR) q × SigMonitorState}
      (h : ((corruptRouter C (F.toProtocol κ C)).handle q).run s = pure v)
      (cont : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR) q → ProbOracleComp _ α),
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (ProbOracleComp.query q >>= cont) s) =
        Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (cont v.1) v.2) :=
    fun h cont => Machine.closeEval_runFrom_query_pure _ _ _ _ _ cont (congrArg Machine.closeEval h)
  have hl := F.corruptRouter_handle_inl_run_pure κ C (onIn := SigMonitorState.input)
    fun _ _ _ => rfl
  have hr := F.corruptRouter_handle_inr_run_pure κ C (onIn := SigMonitorState.input)
    (onBack := SigMonitorState.backdoor false) (fun _ _ _ => rfl) (fun _ _ => rfl)
  suffices hgame : sigEventGame false .forgery (dummyAdversary 2 _ _) C [] _ κ =
      PMF.pure true by
    rw [Game.succProbability, hgame]
    simp
  rw [sigEventGame_dummyAdversary]
  erw [step (hr (.inl (0, .keyGen)) _) _,
    step (hr (.inr (.deliverKeyGen [false])) _) _,
    step (hl 1 (.verify [false] [true] []) _) _,
    step (hr (.inr (.deliverVerify true)) _) _,
    step (hl 1 .pollVerify _) _,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [F, C, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor, SigMonitorState.event,
    fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier,
    fsigOnBackdoor, SigState.acceptsKey, SigState.verdict, hasSignedPair, hasSignedMsg,
    lookupVerify, routedPure_inl, routedPure_inr]

/-- Consistency and completeness hold with error `0` even when `0 ∈ C`. -/
example :
    Game.SuccWithin
        (sigEventGame false .inconsistency (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin
        (sigEventGame false .incompleteness (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) :=
  ⟨fsig_consistent_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries,
    fsig_complete_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries⟩

end CslibFrontierTests.Crypto.ConcreteUcSignature
