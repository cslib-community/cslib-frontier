/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.SignatureConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Tests for the concrete bounds on `fsig`

Checks on `CslibFrontier/Crypto/Protocols/UC/Functionality/SignatureConcrete.lean`:

* `exec_fsigMonitor_false_eq` identifies `fsigMonitor false` with `fsig` on a concrete seven-query
  honest signing and verification trace where completeness overrides `deliverVerify false` to
  `some (.verified true)`;
* `sigForgeAttack` refutes any forgery bound below `1` against `fsigMonitor true` via
  `Game.SuccWithin.not_of_lt` at query budget `5`, while satisfying `OracleComp.IsQueryBounded · 5`
  and scoring `0` against `fsigMonitor false`;
* a five-query corrupted-signer environment achieves forgery probability `1` against
  `fsigMonitor false` once `0 ∈ C` and refutes `< 3 / 4` bounds under `Game.WithinQueries`,
  showing `0 ∉ C` in `fsig_unforgeable_succWithin` cannot be dropped;
* `fsig_consistent_succWithin` and `fsig_complete_succWithin` hold with error `0` even when `0 ∈ C`
  on an active Rule 2 -> Rule 3 consistency and corrupted-signer completeness trace.

Every check is an `example`; no named declarations are introduced or exported.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSignature

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- On a seven-query honest signing and verification trace where the simulator proposes `false`,
`fsigMonitor false` and `fsig` both evaluate to `PMF.pure true` (completeness overrides the verdict
to `.verified true`), matching `exec_fsigMonitor_false_eq`. -/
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
    (exec (fsigMonitor false).toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval =
        PMF.pure true ∧
      (exec fsig.toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval = PMF.pure true := by
  intro honestEnv
  have hM : (exec (fsigMonitor false).toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [honestEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, fsigOnBackdoor,
      SigState.acceptsKey, SigState.acceptsSig, SigState.verdict, hasSignedPair, hasSignedMsg,
      hasAcceptedPk, lookupVerify, Finset.notMem_empty, ↓reduceIte, StateT.run]
  exact ⟨hM, by rw [← exec_fsigMonitor_false_eq (dummyAdversary 2 _ _) ∅ honestEnv κ z, hM]⟩

/-- With `acceptAll = true`, `sigForgeAttack` (making `5` queries and `0` private samples) refutes
any unforgeability bound below `1` under `Game.WithinQueries`. -/
example (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (sigForgeAttack κ z) 5 ∧
      ¬ Game.SuccWithin
        (sigEventGame true .forgery (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨sigForgeAttack_isQueryBounded κ z,
    Game.SuccWithin.not_of_lt 0 5 sigForgeAttack (sigForgeAttack_isQueryBounded 0 [])
      (lt_of_lt_of_eq (by norm_num) (succProbability_sigForgeAttack_acceptAll 0 []).symm)⟩

/-- Against `fsigMonitor false` (`0 ∉ C`), `sigForgeAttack` has forgery probability `0`, while the
`5`-query budget `WithinExact5` still yields `Game.SuccWithin` error `0` for `fsigMonitor false`. -/
example (κ : ℕ) :
    let WithinExact5 : ℕ → ℕ →
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) → Prop :=
      fun κ q Z => (Z κ []).IsQueryBounded q
    sigEventGame false .forgery (dummyAdversary 2 _ _) ∅ [] sigForgeAttack κ = PMF.pure false ∧
      Game.succProbability
          (sigEventGame false .forgery (dummyAdversary 2 _ _) ∅ [] sigForgeAttack κ) = 0 ∧
      WithinExact5 0 5 sigForgeAttack ∧
      Game.SuccWithin
        (sigEventGame false .forgery (dummyAdversary 2 _ _) ∅ [])
        WithinExact5 (fun _ _ => 0) :=
  ⟨sigEventGame_eq_pure_false .forgery (dummyAdversary 2 _ _) (by simp) [] sigForgeAttack κ,
    by simp [sigEventGame_eq_pure_false, Game.succProbability],
    sigForgeAttack_isQueryBounded 0 [],
    fsig_unforgeable_succWithin (dummyAdversary 2 _ _) (by simp) [] _⟩

/-- When signer `0` is corrupted (`0 ∈ C`), routing `0`'s key generation through the adversary
triggers `.forgery` against `fsigMonitor false` in `5` queries with probability `1`, refuting any
`< 3 / 4` bound under `Game.WithinQueries` and showing `0 ∉ C` in `fsig_unforgeable_succWithin`
cannot be dropped. -/
example (κ : ℕ) :
    let forgedEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryAdv (.inl (0, .keyGen))
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 1 (.verify [false] [true] [])
      let _ ← queryAdv (.inr (.deliverVerify true))
      let _ ← queryParty 1 .pollVerify
      pure true
    Game.succProbability
        (sigEventGame false .forgery (dummyAdversary 2 _ _) {0} [] forgedEnv κ) = 1 ∧
      ¬ Game.SuccWithin
        (sigEventGame false .forgery (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro forgedEnv
  have hprob : Game.succProbability
      (sigEventGame false .forgery (dummyAdversary 2 _ _) {0} [] forgedEnv κ) = 1 := by
    rw [Game.succProbability_eq_one_iff, sigEventGame_dummyAdversary]
    uc_norm [forgedEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      SigMonitorState.event, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier,
      fsigOnBackdoor, SigState.acceptsKey, hasAcceptedPk, SigState.verdict, hasSignedPair,
      hasSignedMsg, lookupVerify, Finset.mem_singleton, Finset.notMem_empty, ↓reduceIte,
      StateT.run_map, StateT.run_pure, StateT.run_bind, Prod.map, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero]
    uc_norm [StateT.run]
  have hqb : (forgedEnv κ []).IsQueryBounded 5 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  exact ⟨hprob,
    Game.SuccWithin.not_of_lt κ 5 forgedEnv hqb (lt_of_lt_of_eq (by norm_num) hprob.symm)⟩

/-- Consistency and completeness hold with error `0` even when `0 ∈ C`: rejecting a triple before
signing locks later re-verification to `false` despite `deliverVerify true`, and a signed pair
under `0 ∈ C` verifies `true` despite `deliverVerify false`, with `.inconsistency` and
`.incompleteness` remaining false under `fsig_consistent_succWithin` and
`fsig_complete_succWithin`. -/
example (κ : ℕ) :
    let traceEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryAdv (.inl (0, .keyGen))
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 1 (.verify [false] [true] [false])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r₁ ← queryParty 1 .pollVerify
      let _ ← queryAdv (.inl (0, .sign [true]))
      let _ ← queryAdv (.inr (.deliverSign [true]))
      let _ ← queryParty 1 (.verify [false] [true] [false])
      let _ ← queryAdv (.inr (.deliverVerify true))
      let r₂ ← queryParty 1 .pollVerify
      let _ ← queryParty 1 (.verify [false] [true] [true])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r₃ ← queryParty 1 .pollVerify
      pure (r₁ == some (.verified false) && r₂ == some (.verified false) &&
        r₃ == some (.verified true))
    (exec (fsigMonitor false).toProtocol (dummyAdversary 2 _ _) {0} traceEnv κ []).eval =
        PMF.pure true ∧
      Game.SuccWithin
        (sigEventGame false .inconsistency (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin
        (sigEventGame false .incompleteness (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) := by
  intro traceEnv
  have htrace :
      (exec (fsigMonitor false).toProtocol (dummyAdversary 2 _ _) {0} traceEnv κ []).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [traceEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, fsigOnBackdoor,
      SigState.acceptsKey, hasAcceptedPk, SigState.acceptsSig, SigState.verdict, hasSignedPair,
      hasSignedMsg, lookupVerify, Finset.mem_singleton, ↓reduceIte, StateT.run_map,
      StateT.run_pure, StateT.run_bind, Prod.map, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Nat.zero_ne_one, Nat.one_ne_zero]
    uc_norm [StateT.run]
  exact ⟨htrace,
    fsig_consistent_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries,
    fsig_complete_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries⟩

end CslibFrontierTests.Crypto.ConcreteUcSignature
